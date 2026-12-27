import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s28567 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 756694357796782104) (lf 57349) (lf 57349)) (node (lf 96218878664843) (lf 9002920909869565952008) (lf 96218878664843) (lf 96218878664843)) (node (lf 129207314800843) (lf 115459727441956) (lf 129207314800843) (lf 129207314800843)) (lf 8855513644349823500462)) (node (node (lf 24740957921293) (lf 981879287706239020) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702701) (lf 6567806579146423091212) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 16778215532) (lf 14027399313) (lf 14027399313)) (lf 207816020156474)) (node (node (lf 14161191059) (lf 1135023665269669972) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287311026) (lf 6567779558648170446862) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16711885015) (lf 1098969576328986662) (lf 16711885015) (lf 16711885015)) (lf 3490065)) (node (node (lf 1319057) (lf 7748272096877392019464) (lf 1319057) (lf 1319057)) (node (lf 4228341791) (lf 130851816718356) (lf 4228341791) (lf 4228341791)) (node (lf 778329) (lf 1098976173398786098) (lf 778329) (lf 778329)) (lf 3195219))) (node (node (node (lf 2483200005) (lf 774708756574732316) (lf 2483200005) (lf 2483200005)) (node (lf 90673421238059478307651596) (lf 78074720927756) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 990906280989769868) (lf 137450094542886) (lf 990906280989769868) (lf 990906280989769868)) (lf 16846348531)) (node (node (lf 112711552868493) (lf 837768497676632116) (lf 112711552868493) (lf 112711552868493)) (node (lf 100617462112403) (lf 7453376395475658784780) (lf 100617462112403) (lf 100617462112403)) (node (lf 51132995624981) (lf 9224137738959569895460) (lf 51132995624981) (lf 51132995624981)) (lf 139105067245789)) (node (node (lf 810733705035423890) (lf 8855211858086892765208) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12416622761) (lf 7453250295785603809294) (lf 12416622761) (lf 12416622761)) (node (lf 138003542139083) (lf 891806191687614506) (lf 138003542139083) (lf 138003542139083)) (lf 3440927)) (node (node (lf 98967590576290) (lf 90169080578056) (lf 98967590576290) (lf 98967590576290)) (node (lf 1564857) (lf 8781397857995132813332) (lf 1564857) (lf 1564857)) (node (lf 1925283) (lf 9224317901636362715206) (lf 1925283) (lf 1925283)) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 810737553727979550) (lf 22541666230281) (lf 22541666230281)) (node (lf 34637770743847) (lf 6272559594774731063308) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405532717255) (lf 130853829984306) (lf 131405532717255) (lf 131405532717255)) (lf 1135043461982863540)) (node (node (lf 113810124972175) (lf 981884785264377910) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702591025331) (lf 1071933684510949388) (lf 134702591025331) (lf 134702591025331)) (node (lf 134705007206549) (lf 9224281854147646013476) (lf 134705007206549) (lf 134705007206549)) (lf 137455464202430)) (node (node (lf 6107389981) (lf 666609719321985036) (lf 6107389981) (lf 6107389981)) (node (lf 138001394393259) (lf 891790798793261070) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369933) (lf 1098971775352242218) (lf 8389369933) (lf 8389369933)) (lf 3457327)) (node (node (lf 6715398561535624495238) (lf 7748371176069194350600) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 47834058006599) (lf 7748524305053594992660) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584161865) (lf 1071967769371410506) (lf 7584161865) (lf 7584161865)) (lf 3473785))) (node (node (node (lf 2885787659) (lf 918826693899681832) (lf 2885787659) (lf 2885787659)) (node (lf 105015105872015) (lf 9396092940) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465229) (lf 135253487173706) (lf 5436465229) (lf 5436465229)) (lf 9150697582724241866934)) (node (node (lf 97316511015049) (lf 1080973872671359048) (lf 97316511015049) (lf 97316511015049)) (node (lf 1499191) (lf 9076464695083194810382) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 8781451911086266007590) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3449251)) (node (node (lf 990895282853224588) (lf 6124949611188743929864) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4094074925) (lf 1125977980356329486) (lf 4094074925) (lf 4094074925)) (node (lf 6376087631) (lf 909824988243640370) (lf 6376087631) (lf 6376087631)) (lf 3211591)) (node (node (lf 92919941079177) (lf 7453286321284087955464) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 9224317874148572020756) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930605) (lf 9224480037820018114642) (lf 68727060930605) (lf 68727060930605)) (lf 734173610343907344)))) (node (node (node (node (lf 1138823) (lf 819744752580083736) (lf 1138823) (lf 1138823)) (node (lf 8633913991695816810658) (lf 8781596009781667708936) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1053962173263995018) (lf 134151425392676) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 111225898279995991998988336)) (node (node (lf 42334217805837) (lf 819750800632234030) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686313) (lf 765688909715030028) (lf 11879686313) (lf 11879686313)) (node (lf 1522263958689046546) (lf 137455463252086) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 16980598971)) (node (node (lf 29139004497941) (lf 1135024764781297750) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 738668411462385678) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 1125991174495895590) (lf 14564368537) (lf 14564368537)) (lf 3408153)) (node (node (lf 1466531) (lf 9076437670186895654920) (lf 1466531) (lf 1466531)) (node (lf 12819325111) (lf 6272631656766815633428) (lf 12819325111) (lf 12819325111)) (node (lf 106390194915959185433296928) (lf 9224443991430813040690) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3342675))) (node (node (node (lf 4764803079) (lf 837759151358033948) (lf 4764803079) (lf 4764803079)) (node (lf 95119232770189) (lf 6567680478356856487948) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232104534031) (lf 115460130095146) (lf 52232104534031) (lf 52232104534031)) (lf 16846315699)) (node (node (lf 918828891648401546) (lf 954862087988478004) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8929043885775664726162) (lf 8781541968785162420236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771155) (lf 801730900873592868) (lf 134704738771155) (lf 134704738771155)) (lf 139104597278908)) (node (node (lf 954862087519273109) (lf 7600815248872875294748) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16711622825) (lf 9002776797980024717326) (lf 16711622825) (lf 16711622825)) (node (lf 138003407855819) (lf 909820590197129258) (lf 138003407855819) (lf 138003407855819)) (lf 3227943)) (node (node (lf 1324087980348211239) (lf 111059801817096) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1548465) (lf 765693307761541140) (lf 1548465) (lf 1548465)) (node (lf 958569) (lf 1107994367903989830) (lf 958569) (lf 958569)) (lf 3408241))) (node (node (node (lf 79791760605864921497911300) (lf 918823944785068062) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026049777679) (lf 7748299120674179547148) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 111063962566726) (lf 131405532717199) (lf 131405532717199)) (lf 2023543)) (node (node (lf 7600842263877932630150) (lf 900822190994817082) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702322573477) (lf 1071933684510982156) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254343) (lf 1098968476817358884) (lf 65426915254343) (lf 65426915254343)) (lf 1056893)) (node (node (lf 6107389971) (lf 1319016) (lf 6107389971) (lf 6107389971)) (node (lf 138001260109995) (lf 909805197034340366) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853197) (lf 1098971775352274986) (lf 14832853197) (lf 14832853197)) (lf 3309875)) (node (node (lf 8486322024707295297670) (lf 6567788562548890320904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1468220762355195910) (lf 9002902902068126203924) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 62129453998121) (lf 1107996566927278154) (lf 62129453998121) (lf 62129453998121)) (lf 3244411))) (node (node (node (lf 5033287691) (lf 981877088682983464) (lf 5033287691) (lf 5033287691)) (node (lf 8781505959783715651750) (lf 6567779557548658819084) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7583965261) (lf 130855977467986) (lf 7583965261) (lf 7583965261)) (lf 113643749955258445145505848)) (node (node (lf 7674566190327676371080) (lf 963882481382768716) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424633258023) (lf 97866064740366) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568621101254) (lf 8781541983078813581350) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3211529)) (node (node (lf 122608365592719) (lf 7748263089678137262088) (lf 122608365592719) (lf 122608365592719)) (node (lf 8389107741) (lf 1125977980356362254) (lf 8389107741) (lf 8389107741)) (node (lf 6375989279) (lf 9076707909254282559538) (lf 6375989279) (lf 6375989279)) (lf 3342663)) (node (node (lf 828759099802173604) (lf 8781451894593591590920) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 114912455614601) (lf 1107966880113295380) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792233005) (lf 1126034055449444456) (lf 68726792233005) (lf 68726792233005)) (lf 810737552788455440)))) (node (node (node (node (lf 1335435) (lf 927831143637172248) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 1098953083654569992) (lf 1417261) (lf 1417261)) (node (lf 12249124504285802504204) (lf 108862791794726) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 16175186128)) (node (node (lf 81000834017453136196747268) (lf 927837191689322542) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16174686377) (lf 7305712370893166362636) (lf 16174686377) (lf 16174686377)) (node (lf 120410819158163) (lf 8781397866791225835556) (lf 120410819158163) (lf 120410819158163)) (lf 16846250203)) (node (node (lf 46732801187861) (lf 1117024659922944112) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639543) (lf 7305658328797149446158) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 7453286339975785627690) (lf 1794139) (lf 1794139)) (lf 3244315)) (node (node (lf 3557105701) (lf 6567707497755597504520) (lf 3557105701) (lf 3557105701)) (node (lf 12819292335) (lf 738671709997269012) (lf 12819292335) (lf 12819292335)) (node (lf 1810649) (lf 909835983628353606) (lf 1810649) (lf 1810649)) (lf 3318163))) (node (node (node (lf 9597689991) (lf 954852741669879836) (lf 9597689991) (lf 9597689991)) (node (lf 846773498580123812) (lf 639588120148426764) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 100949364644900102929432590) (lf 134151828045866) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68727597867061)) (node (node (lf 17043571204103) (lf 1116991674574110772) (lf 17043571204103) (lf 17043571204103)) (node (lf 33538661834789) (lf 909804097791148044) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510330785941) (lf 891802893421166628) (lf 121510330785941) (lf 121510330785941)) (lf 16846282975)) (node (node (lf 84628054252200188107194376) (lf 7600815249972386922526) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341811) (lf 7748434229762512535566) (lf 4228341811) (lf 4228341811)) (node (lf 1126020867820241098) (lf 9076707904856236048426) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3522857)) (node (node (lf 100617059377319) (lf 130851011411976) (lf 100617059377319) (lf 100617059377319)) (node (lf 1450145) (lf 7453286327881157722132) (lf 1450145) (lf 1450145)) (node (lf 958501) (lf 1107994367904022598) (lf 958501) (lf 958501)) (lf 3539313))) (node (node (node (lf 110512261243017) (lf 1080953531370700830) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524477583) (lf 9002677717688710758412) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606491791) (lf 130855172161606) (lf 131406606491791) (lf 131406606491791)) (lf 205616661053494)) (node (node (lf 1187857) (lf 963872585778118714) (lf 1187857) (lf 1187857)) (node (lf 134702859460773) (lf 9076870017950147264524) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104422856315822150) (lf 9224471005331995918372) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 3195139)) (node (node (lf 10404369013426501074954) (lf 93467146256426) (lf 10404369013426501074954) (lf 10404369013426501074954)) (node (lf 1126004373065261226) (lf 945833994053369870) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 16980353237) (lf 7453376416366379712562) (lf 16980353237) (lf 16980353237)) (lf 3350935)) (node (node (lf 22542605918217) (lf 747672312182259720) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 909808495569223700) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943787) (lf 1071972167417921618) (lf 16040943787) (lf 16040943787)) (lf 3391869))) (node (node (node (lf 9597722763) (lf 783720904101576748) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 9002749775282748817420) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 884840) (lf 14027448525) (lf 14027448525)) (lf 136905775325369)) (node (node (lf 1204243) (lf 1135019267223158860) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 9530310670) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901719) (lf 8781559997477323096102) (lf 8120901719) (lf 8120901719)) (lf 3293453)) (node (node (lf 999903581619609742) (lf 9076428662987640897544) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12685058221) (lf 91269397528596) (lf 12685058221) (lf 12685058221)) (node (lf 14967070879) (lf 8781596032871411892274) (lf 14967070879) (lf 14967070879)) (lf 3260747)) (node (node (lf 828759099802157192) (lf 891787499989942280) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 972891882211819656) (lf 1125981278891245588) (lf 972891882211819656) (lf 972891882211819656)) (lf 1648379043718479918) (lf 918823943845543952)))) (node (node (node (node (lf 1409359877) (lf 1080953530968047640) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964965) (lf 1125974681821478920) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980237) (lf 11140956198) (lf 13758980237) (lf 13758980237)) (lf 16577896691)) (node (node (lf 112710479093899) (lf 1080959579020197934) (lf 112710479093899) (lf 112710479093899)) (node (lf 1378131176279400466) (lf 801717706734059532) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 1089990970819895442) (lf 7453250307880231714852) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 68727732084845)) (node (node (lf 117108525670547) (lf 6420151563962208682000) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639157) (lf 8781397854696597929998) (lf 12416639157) (lf 12416639157)) (node (lf 8255135827) (lf 8781451913285289263146) (lf 8255135827) (lf 8255135827)) (lf 3391773)) (node (node (lf 99517413531813) (lf 666607518889443336) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564847) (lf 6567788569145960087572) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 945864780378947654) (lf 1925351) (lf 1925351)) (lf 3490145))) (node (node (node (lf 13355835527) (lf 1134996726765027356) (lf 13355835527) (lf 13355835527)) (node (lf 846773498580074636) (lf 9224011624975863758860) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405666967751) (lf 111062620389426) (lf 131405666967751) (lf 131405666967751)) (lf 139104933028053)) (node (node (lf 43433863667727) (lf 918834390481076278) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987412501) (lf 8781596011980690964492) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443449557) (lf 909817291930681380) (lf 16443449557) (lf 16443449557)) (lf 16577847487)) (node (node (lf 7969822190145161560200) (lf 8043708252224643252268) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8254873651) (lf 9076599803072016171022) (lf 8254873651) (lf 8254873651)) (node (lf 8389369947) (lf 8781596028473365381162) (lf 8389369947) (lf 8389369947)) (lf 3309867)) (node (node (lf 127004935774343) (lf 6125057697579801018376) (lf 127004935774343) (lf 127004935774343)) (node (lf 1671368) (lf 8781451901190661357588) (lf 1671368) (lf 1671368)) (node (lf 16577781959) (lf 945866979670638666) (lf 16577781959) (lf 16577781959)) (lf 3375481))) (node (node (node (lf 900812294652502150) (lf 810740302842593320) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403384971431) (lf 97865930522636) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092566125297806) (lf 13556842570) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 136905775440087)) (node (node (lf 82209907429036952849055752) (lf 1135009371618508858) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9002857885867424759972) (lf 666610817155891214) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631495) (lf 7305712385186817523750) (lf 122609976631495) (lf 122609976631495)) (lf 3293443)) (node (node (lf 121506572181645) (lf 130852689133672) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094124085) (lf 78072574181390) (lf 4094124085) (lf 4094124085)) (node (lf 16980353181) (lf 8781541989675883348018) (lf 16980353181) (lf 16980353181)) (lf 3473729)) (node (node (lf 57727112224777) (lf 765686710423339016) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035941177416278150) (lf 945837292588253204) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1126030764498567338) (lf 1071972167417954386) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3539325))) (node (node (node (lf 13624270987) (lf 918828892922937388) (lf 13624270987) (lf 13624270987)) (node (lf 7583703085) (lf 747674510937079820) (lf 7583703085) (lf 7583703085)) (node (lf 14027432137) (lf 16778215528) (lf 14027432137) (lf 14027432137)) (lf 136905708208312)) (node (node (lf 417811) (lf 1117005968225271886) (lf 417811) (lf 417811)) (node (lf 135801968418983) (lf 135249460641806) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901705) (lf 8781596026274342125606) (lf 8120901705) (lf 8120901705)) (lf 3293455)) (node (node (lf 270353) (lf 6124958618387998687240) (lf 270353) (lf 270353)) (node (lf 16980091053) (lf 111060607123476) (lf 16980091053) (lf 16980091053)) (node (lf 1827023) (lf 1098976173398753330) (lf 1827023) (lf 1827023)) (lf 3490125)) (node (node (lf 1342097980676988938) (lf 9076689871766028861448) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1486237360156401674) (lf 91270471270436) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 132507191861423) (lf 1080953530431176720))))) (node (node (node (node (node (lf 90117) (lf 774708756306296856) (lf 90117) (lf 90117)) (node (lf 129204361732267) (lf 9224281838754483224584) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053962173398221003) (lf 11006705700) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1974385)) (node (node (lf 42333143965709) (lf 1080958479508570156) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702697) (lf 7305676342096147333132) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 135255903092846) (lf 16174948497) (lf 16174948497)) (lf 1702428837122097210)) (node (node (lf 14161436819) (lf 981902377450422358) (lf 14161436819) (lf 14161436819)) (node (lf 1107986675685277862) (lf 7305649321597894688782) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14564384921) (lf 1125991174495862822) (lf 14564384921) (lf 14564384921)) (lf 3277077)) (node (node (lf 1351843) (lf 639585920856735752) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 134150351650836) (lf 4228309039) (lf 4228309039)) (node (lf 778321) (lf 1107983372787744818) (lf 778321) (lf 778321)) (lf 3227987))) (node (node (node (lf 1105927) (lf 783715955829489692) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307602444) (lf 6051171644292049518604) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695823) (lf 97867943788586) (lf 1695823) (lf 1695823)) (lf 16577880275)) (node (node (lf 112711552966797) (lf 900818892459933748) (lf 112711552966797) (lf 112711552966797)) (node (lf 133602945179827) (lf 7748524300655548481548) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327135158293) (lf 7305712384087305895972) (lf 64327135158293) (lf 64327135158293)) (lf 139105067245757)) (node (node (lf 954848893111279762) (lf 7600842268271616311320) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12416622745) (lf 765690008958222350) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066955) (lf 891806191956049962) (lf 122610245066955) (lf 122610245066955)) (lf 3473695)) (node (node (lf 1368103) (lf 91268592222216) (lf 1368103) (lf 1368103)) (node (lf 1564849) (lf 9002758786880050085908) (lf 1564849) (lf 1564849)) (node (lf 1990819) (lf 108858899759174) (lf 1990819) (lf 1990819)) (lf 3309935))) (node (node (node (lf 40133852274697) (lf 819744752982736926) (lf 40133852274697) (lf 40133852274697)) (node (lf 25841409253391) (lf 6567707499954620760076) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813078204559) (lf 134152364916786) (lf 113813078204559) (lf 113813078204559)) (lf 1117027414004367540)) (node (node (lf 113811198697611) (lf 1080963977066709046) (lf 113811198697611) (lf 113811198697611)) (node (lf 103915996995749) (lf 1098955282677825548) (lf 103915996995749) (lf 103915996995749)) (node (lf 16443416725) (lf 9224317882944665042980) (lf 16443416725) (lf 16443416725)) (lf 137455464071358)) (node (node (lf 3959676947) (lf 738667307118895116) (lf 3959676947) (lf 3959676947)) (node (lf 105015911276715) (lf 9002902898769591320590) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241755165) (lf 1107978974741200938) (lf 6241755165) (lf 6241755165)) (lf 3195187)) (node (node (lf 8486322024707362447522) (lf 738665112659066888) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 47834057990151) (lf 891794097059708948) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584161833) (lf 1107996566927245386) (lf 7584161833) (lf 7584161833)) (lf 3506553))) (node (node (node (lf 5033271307) (lf 927833893154439208) (lf 5033271307) (lf 5033271307)) (node (lf 131404458746023) (lf 9396125708) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436465225) (lf 137452510462026) (lf 5436465225) (lf 5436465225)) (lf 2039929)) (node (node (lf 114908697059465) (lf 1117002669690388552) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772796967) (lf 90169483231246) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917878962176198) (lf 7453376409769309945894) (lf 999917878962176198) (lf 999917878962176198)) (lf 3482023)) (node (node (lf 8117414157133615890572) (lf 6567671468958578475016) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094074909) (lf 1071934784022609934) (lf 4094074909) (lf 4094074909)) (node (lf 6376087583) (lf 909824988512075826) (lf 6376087583) (lf 6376087583)) (lf 3227975)) (node (node (lf 97318121808009) (lf 7748434226463977652232) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027399367) (lf 81371109064724) (lf 14027399367) (lf 14027399367)) (node (lf 62129722466349) (lf 130849266565224) (lf 62129722466349) (lf 62129722466349)) (lf 756694357259911184)))) (node (node (node (node (lf 1204359) (lf 837759151089598488) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 9224317867551502254088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053962173398212746) (lf 135250937036836) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 111225898279995991730552880)) (node (node (lf 80999653353768227677749252) (lf 837765199141748782) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879686289) (lf 8781415867995595816972) (lf 11879686289) (lf 11879686289)) (node (lf 1522266157712302098) (lf 6272640672762163413028) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 139105067163867)) (node (node (lf 46731190542357) (lf 1080983768276009050) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655861) (lf 8781388847497343172622) (lf 3825655861) (lf 3825655861)) (node (lf 16711885001) (lf 9003083055948826001446) (lf 16711885001) (lf 16711885001)) (lf 3424537)) (node (node (lf 1351717) (lf 81372987424776) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 7305649324896429572116) (lf 12819325103) (lf 12819325103)) (node (lf 1827037) (lf 9224471013028577312818) (lf 1827037) (lf 1827037)) (lf 3391829))) (node (node (node (lf 2617368583) (lf 900809546141335580) (lf 2617368583) (lf 2617368583)) (node (lf 97318390243469) (lf 7453124193896525578252) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028197556239) (lf 11409358890) (lf 61028197556239) (lf 61028197556239)) (lf 16309182643)) (node (node (lf 918828892453707914) (lf 963869287243235380) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8929061900174174208146) (lf 9076689873965052117004) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 119311307530389) (lf 9002812838871671652388) (lf 119311307530389) (lf 119311307530389)) (lf 16846348527)) (node (node (lf 1253401) (lf 6863008536317934354460) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 9224137726864941989902) (lf 16711622809) (lf 16711622809)) (node (lf 999920078253867210) (lf 909820590465564714) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260711)) (node (node (lf 1324083581899038726) (lf 115457848393736) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1548449) (lf 9002776801278559600660) (lf 1548449) (lf 1548449)) (node (lf 860197) (lf 1126008766681907270) (lf 860197) (lf 860197)) (lf 3457393))) (node (node (node (lf 92918464454791) (lf 927831144039825438) (lf 92918464454791) (lf 92918464454791)) (node (lf 91277957943850287122137102) (lf 666609717644263436) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131406606491847) (lf 115462009143366) (lf 131406606491847) (lf 131406606491847)) (lf 66528440148023)) (node (node (lf 7600842271574581174410) (lf 918836589504331834) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 101716973625493) (lf 1098955282677858316) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003847) (lf 1107975676206317604) (lf 65426781003847) (lf 65426781003847)) (lf 1056889)) (node (node (lf 10404224882845128212490) (lf 1319020) (lf 10404224882845128212490) (lf 10404224882845128212490)) (node (lf 855787295844221098) (lf 909805197302775822) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16980353243) (lf 1107978974741233706) (lf 16980353243) (lf 16980353243)) (lf 3326259)) (node (node (lf 1384489) (lf 7305658325498614562824) (lf 1384489) (lf 1384489)) (node (lf 1468220762757849094) (lf 9076689878363098628116) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 66527500509225) (lf 1126010965705195594) (lf 66527500509225) (lf 66527500509225)) (lf 3277179))) (node (node (node (lf 352267) (lf 1080956280485314600) (lf 352267) (lf 352267)) (node (lf 8781442908838841073806) (lf 7305649320498383061004) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436448785) (lf 134154512400466) (lf 5436448785) (lf 5436448785)) (lf 113643749955257345633878072)) (node (node (lf 7674638256168252850316) (lf 981896879892283468) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11437512784544570728498) (lf 108861181181966) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1108007568553951430) (lf 7748542329347709157414) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3178765)) (node (node (lf 104464343359630) (lf 630578721601978376) (lf 104464343359630) (lf 104464343359630)) (node (lf 12685107381) (lf 9003083042754686468110) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 9224281861844227407922) (lf 14967070935) (lf 14967070935)) (lf 3162443)) (node (node (lf 792726454291169416) (lf 9002812823478508863496) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119310502125705) (lf 1071938082557493268) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 1126035154961088616) (lf 1957999) (lf 1957999)) (lf 819744752043212816)))) (node (node (node (node (lf 1335443) (lf 954852741401444376) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 1107960283043528712) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432139) (lf 111061815083046) (lf 14027432139) (lf 14027432139)) (lf 16175186096)) (node (node (lf 95117487743115) (lf 954858789453594670) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686353) (lf 7453286323483111211020) (lf 16174686353) (lf 16174686353)) (node (lf 1089990970954121427) (lf 9002758795676143108132) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 16846119099)) (node (node (lf 46732801122309) (lf 1135039058432458864) (lf 46732801122309) (lf 46732801122309)) (node (lf 8120639541) (lf 7453232281387094294542) (lf 8120639541) (lf 8120639541)) (node (lf 6241869899) (lf 7748434245155675324458) (lf 6241869899) (lf 6241869899)) (lf 3277083)) (node (node (lf 2751766533) (lf 7305577260705321746440) (lf 2751766533) (lf 2751766533)) (node (lf 12819292319) (lf 9002749779680795328532) (lf 12819292319) (lf 12819292319)) (node (lf 1810641) (lf 8781560015069509140550) (lf 1810641) (lf 1810641)) (lf 3375457))) (node (node (node (lf 11208302727) (lf 963859940924637212) (lf 11208302727) (lf 11208302727)) (node (lf 792728653582860428) (lf 8781289767206029213708) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858300615) (lf 135251339690026) (lf 114912858300615) (lf 114912858300615)) (lf 66528305913909)) (node (node (lf 25840603766799) (lf 1135006073083625524) (lf 25840603766799) (lf 25840603766799)) (node (lf 33538661834773) (lf 9224281840953506480140) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443416787) (lf 9002902910864219226148) (lf 16443416787) (lf 16443416787)) (lf 16846282943)) (node (node (lf 828750302635262088) (lf 7600896320263237877800) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4228341803) (lf 801718805977251854) (lf 4228341803) (lf 4228341803)) (node (lf 1126021967331868874) (lf 9224281857446180896810) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3195179)) (node (node (lf 96218610196615) (lf 134149546344456) (lf 96218610196615) (lf 96218610196615)) (node (lf 855787295642878112) (lf 7748434233061047418900) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 16577847527) (lf 1126008766681940038) (lf 16577847527) (lf 16577847527)) (lf 3211639))) (node (node (node (lf 756688309946753158) (lf 1134996726899245086) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 131403519221927) (lf 9076464693983683182604) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125297862) (lf 135253218738246) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16712130791)) (node (node (lf 9346855575561) (lf 981886984287633466) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859460757) (lf 9224443970540092112908) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748167) (lf 7305676356389798494246) (lf 119311441748167) (lf 119311441748167)) (lf 3219847)) (node (node (lf 1946329101) (lf 93465736462369) (lf 1946329101) (lf 1946329101)) (node (lf 1126003273486450858) (lf 945833994321805326) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14832803997) (lf 7748524321546269409330) (lf 14832803997) (lf 14832803997)) (lf 3375425)) (node (node (lf 57727112241189) (lf 8781397851398063046664) (lf 57727112241189) (lf 57727112241189)) (node (lf 118210990497927) (lf 909808495837659156) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250187) (lf 1098993765584797778) (lf 16846250187) (lf 16846250187)) (lf 3416479))) (node (node (node (lf 11476770955) (lf 810742501865848876) (lf 11476770955) (lf 11476770955)) (node (lf 3288719405) (lf 6567788564747913576460) (lf 3288719405) (lf 3288719405)) (node (lf 14027448521) (lf 15972810856) (lf 14027448521) (lf 14027448521)) (lf 136905641107641)) (node (node (lf 172051) (lf 963883580894396494) (lf 172051) (lf 172051)) (node (lf 135802102669479) (lf 9530343438) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401625) (lf 9224281855247157641254) (lf 5973401625) (lf 5973401625)) (lf 3326221)) (node (node (lf 270367) (lf 5460875831733246869512) (lf 270367) (lf 270367)) (node (lf 12685058205) (lf 93468420816916) (lf 12685058205) (lf 12685058205)) (node (lf 14967038159) (lf 9224317890641246437426) (lf 14967038159) (lf 14967038159)) (lf 3293515)) (node (node (lf 1400875) (lf 891787500258377736) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 9003083046053221351444) (lf 1663051) (lf 1663051)) (lf 201218077605934) (lf 927831143100301328)))) (node (node (node (node (lf 2483101701) (lf 1134996726496591896) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898317) (lf 9076870015751124008968) (lf 33538124898317) (lf 33538124898317)) (node (lf 121509793849485) (lf 130853024677926) (lf 121509793849485) (lf 121509793849485)) (lf 16846332147)) (node (node (lf 112711552835723) (lf 1116988376039227438) (lf 112711552835723) (lf 112711552835723)) (node (lf 1378133375302656018) (lf 8781451896792614846476) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 1089990970954113170) (lf 7748398213060121411620) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 114852675792889672658288700)) (node (node (lf 99516339658901) (lf 7600743184681767469072) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639145) (lf 9002758783581515202574) (lf 12416639145) (lf 12416639145)) (node (lf 8255135819) (lf 9002812842170206535722) (lf 8255135819) (lf 8255135819)) (lf 3440925)) (node (node (lf 810742502202319010) (lf 8781316786604770230280) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1564831) (lf 7305658332095684329492) (lf 1564831) (lf 1564831)) (node (lf 1990887) (lf 945864780647383110) (lf 1990887) (lf 1990887)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 756694358199435294) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 81373255860236) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 115460666966066) (lf 114912858267791) (lf 114912858267791)) (lf 139104933028021)) (node (node (lf 81605370723237347941498886) (lf 927841589735833654) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64324987297813) (lf 9076743917160580661260) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368533) (lf 8781559996377811468324) (lf 14564368533) (lf 14564368533)) (lf 16577716415)) (node (node (lf 3959676957) (lf 8855401020266358947884) (lf 3959676957) (lf 3959676957)) (node (lf 8254873643) (lf 7453376396575170412558) (lf 8254873643) (lf 8254873643)) (node (lf 6241820749) (lf 9002956957358282653738) (lf 6241820749) (lf 6241820749)) (lf 3326251)) (node (node (lf 100617059360903) (lf 6567779555349635563528) (lf 100617059360903) (lf 100617059360903)) (node (lf 1736904) (lf 9002812830075578630164) (lf 1736904) (lf 1736904)) (node (lf 16577781927) (lf 8781596046065551425610) (lf 16577781927) (lf 16577781927)) (lf 3408249))) (node (node (node (lf 1138699) (lf 819747502097350696) (lf 1138699) (lf 1138699)) (node (lf 105015105904783) (lf 108861046964236) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125265038) (lf 13556875338) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16577781975)) (node (node (lf 79724190736521) (lf 927851485340483656) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424759956) (lf 666610817424326670) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068499) (lf 7748434242956652068902) (lf 135804653068499) (lf 135804653068499)) (lf 3318163)) (node (node (lf 846764701413179532) (lf 134151224066152) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4094124077) (lf 1071934784022577166) (lf 4094124077) (lf 4094124077)) (node (lf 9298154428528259072156) (lf 9002902918560800620594) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3506497)) (node (node (lf 89464347826477860678565896) (lf 765686710691774472) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1035945575462789254) (lf 945837292856688660) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584194637) (lf 1108000964973789266) (lf 7584194637) (lf 7584194637)) (lf 3383707))) (node (node (node (lf 13624500363) (lf 927836092177694764) (lf 13624500363) (lf 13624500363)) (node (lf 3288670225) (lf 747674511205515276) (lf 3288670225) (lf 3288670225)) (node (lf 16174948557) (lf 15972810860) (lf 16174948557) (lf 16174948557)) (lf 136905573990584)) (node (node (lf 679955) (lf 1135020366734786638) (lf 679955) (lf 679955)) (node (lf 135802505322663) (lf 137448483930126) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 9224317884044176670758) (lf 8120901657) (lf 8120901657)) (lf 3408145)) (node (node (lf 1319071) (lf 6567680476157833232392) (lf 1319071) (lf 1319071)) (node (lf 16980091037) (lf 115458653700116) (lf 16980091037) (lf 16980091037)) (node (lf 14966972575) (lf 1107983372787712050) (lf 14966972575) (lf 14966972575)) (lf 3359055)) (node (node (lf 1342104577746755594) (lf 7748542312855034740744) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1486237360290619402) (lf 93469494558756) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 16040943823) (lf 1116982327450206224))))) (node (node (node (node (node (lf 155653) (lf 783715955561054232) (lf 155653) (lf 155653)) (node (lf 129205167038635) (lf 945830695518486536) (lf 129205167038635) (lf 129205167038635)) (node (lf 981897982156300426) (lf 11006738468) (lf 981897982156300426) (lf 981897982156300426)) (lf 62129856946281)) (node (node (lf 42334217707533) (lf 1135001675037114412) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702673) (lf 7453250294686092181516) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 137454926381166) (lf 1728595) (lf 1728595)) (lf 207815952777274)) (node (node (lf 115460667506835) (lf 1080981569252753494) (lf 115460667506835) (lf 115460667506835)) (node (lf 1107989974287311014) (lf 7453223274187839537166) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564368585) (lf 1071947978162143270) (lf 14564368585) (lf 14564368585)) (lf 3293461)) (node (node (lf 1368227) (lf 639585921125171208) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 135249863294996) (lf 4228309023) (lf 4228309023)) (node (lf 1056863) (lf 1125997771565662258) (lf 1056863) (lf 1056863)) (lf 3277139))) (node (node (node (lf 1006706695) (lf 810737553593761820) (lf 1006706695) (lf 1006706695)) (node (lf 97318390292645) (lf 6124958620587021942796) (lf 97318390292645) (lf 97318390292645)) (node (lf 61028197556295) (lf 108863060230186) (lf 61028197556295) (lf 61028197556295)) (lf 16577880243)) (node (node (lf 774704907479523466) (lf 918833290969448500) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 6863008549520194945170) (lf 891789699013197836) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544308438262711230484) (lf 7453286336677250744356) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 139105000128700)) (node (node (lf 954862087250813074) (lf 6863008534118911098904) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16711622837) (lf 765690009226657806) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356819) (lf 8781541985277836836906) (lf 138003676356819) (lf 138003676356819)) (lf 3490079)) (node (node (lf 30239724216359) (lf 97865662087176) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564833) (lf 6567806583544469602324) (lf 1564833) (lf 1564833)) (node (lf 133056612319394) (lf 1071965570348154950) (lf 133056612319394) (lf 133056612319394)) (lf 3342703))) (node (node (node (lf 40134926016521) (lf 837759151492251678) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049810471) (lf 7305577262904345001996) (lf 61026049810471) (lf 61026049810471)) (node (lf 131406606491851) (lf 135251876560946) (lf 131406606491851) (lf 131406606491851)) (lf 1135041812513849524)) (node (node (lf 6420178585566483398790) (lf 1116992774085738550) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702859460787) (lf 1107962482066784268) (lf 134702859460787) (lf 134702859460787)) (node (lf 9003002018649834406036) (lf 90167202086948) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 137454927200446)) (node (node (lf 6107160595) (lf 76973061971980) (lf 6107160595) (lf 6107160595)) (node (lf 138001528610995) (lf 9224263827654508593166) (lf 138001528610995) (lf 138001528610995)) (node (lf 8389369885) (lf 1125993373519118378) (lf 8389369885) (lf 8389369885)) (lf 3227955)) (node (node (lf 8486285992611741450374) (lf 9002749773083725561864) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1468220762757857351) (lf 891794097328144404) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66528037642313) (lf 1126010965705162826) (lf 66528037642313) (lf 66528037642313)) (lf 3187075))) (node (node (node (lf 122891) (lf 954855490918711336) (lf 122891) (lf 122891)) (node (lf 131403384938639) (lf 130851279847436) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965263) (lf 14093713490) (lf 7583965263) (lf 7583965263)) (lf 66528440393833)) (node (node (lf 114908697043081) (lf 1135017068199903304) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424767508519) (lf 91268994875406) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568621101266) (lf 891803992664358950) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3514795)) (node (node (lf 1302559) (lf 7305541231908302716936) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 1098956382189486094) (lf 8389107765) (lf 8389107765)) (node (lf 6376054863) (lf 8781560004074392862770) (lf 6376054863) (lf 6376054863)) (lf 3260743)) (node (node (lf 101716168319113) (lf 801715507442368520) (lf 101716168319113) (lf 101716168319113)) (node (lf 14564270279) (lf 1071938082557460500) (lf 14564270279) (lf 14564270279)) (node (lf 8389500973) (lf 1099009158747635816) (lf 8389500973) (lf 8389500973)) (lf 774708755769425936)))) (node (node (node (node (lf 1335431) (lf 900809545872900120) (lf 1335431) (lf 1335431)) (node (lf 8633913990596238000266) (lf 74774039298056) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 93469628776486) (lf 1679437) (lf 1679437)) (lf 111225898279994892218925104)) (node (node (lf 81000833945388945089052676) (lf 900815593925050414) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686381) (lf 9002776796880513089548) (lf 16174686381) (lf 16174686381)) (node (lf 1522266157846519826) (lf 6567788577942053109796) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 139105067032763)) (node (node (lf 46732801155093) (lf 1117012565295038554) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655849) (lf 9002749776382260445198) (lf 3825655849) (lf 3825655849)) (node (lf 14564270233) (lf 9224443984833743274022) (lf 14564270233) (lf 14564270233)) (lf 3473689)) (node (node (lf 29140078370853) (lf 6051198663690790535176) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325087) (lf 7453223277486374420500) (lf 12819325087) (lf 12819325087)) (node (lf 1827033) (lf 7748542346939895201862) (lf 1827033) (lf 1827033)) (lf 3359063))) (node (node (node (lf 4764852231) (lf 918823944650850332) (lf 4764852231) (lf 4764852231)) (node (lf 103915460010125) (lf 7748272099076415275020) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197523471) (lf 11409391658) (lf 61028197523471) (lf 61028197523471)) (lf 2007157)) (node (node (lf 918828892453732493) (lf 981883685752750132) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8929061901273685835922) (lf 9224263826554996965388) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832804051) (lf 9224173767756588924964) (lf 14832804051) (lf 14832804051)) (lf 16846348511)) (node (node (lf 10330573028833030774804) (lf 8855392004271011168284) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1531963) (lf 7305712371992677990414) (lf 1531963) (lf 1531963)) (node (lf 1126021967399051474) (lf 8781559999676346351658) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3309863)) (node (node (lf 1324087979945549830) (lf 9127657480) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1515697) (lf 9076563777573532024852) (lf 1515697) (lf 1515697)) (node (lf 958573) (lf 1071965570348187718) (lf 958573) (lf 958573)) (lf 3482023))) (node (node (node (lf 92919001391241) (lf 963859941058854942) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318524510351) (lf 666609717912698892) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439662223) (lf 13288407110) (lf 122609439662223) (lf 122609439662223)) (lf 205616728432694)) (node (node (lf 7600842271574581174406) (lf 927843788759089210) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 134702591025317) (lf 1107962482066817036) (lf 134702591025317) (lf 134702591025317)) (node (lf 65427317907527) (lf 1098968476817391652) (lf 65427317907527) (lf 65427317907527)) (lf 1056881)) (node (node (lf 10404368998033204068362) (lf 90167201529889) (lf 10404368998033204068362) (lf 10404368998033204068362)) (node (lf 9224227824150620029098) (lf 8781559984283183562766) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853149) (lf 1125993373519151146) (lf 14832853149) (lf 14832853149)) (lf 3424565)) (node (node (lf 26940786663461) (lf 7748380183268449107976) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211393167559) (lf 9224263830953043476500) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846282987) (lf 9003083075740035301450) (lf 16846282987) (lf 16846282987)) (lf 3309947))) (node (node (node (lf 614411) (lf 1116985077504344104) (lf 614411) (lf 614411)) (node (lf 8781505959783715651726) (lf 738667311950757900) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436416017) (lf 135254024044626) (lf 5436416017) (lf 5436416017)) (lf 136905775554777)) (node (node (lf 7674638256168252850312) (lf 1080976071694614604) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11437512784544570728486) (lf 111060204470286) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1777753) (lf 909818391173873702) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 122056529404046) (lf 630578721870413832) (lf 122056529404046) (lf 122056529404046)) (node (lf 12685107373) (lf 9224443971639603740686) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 945853785262669874) (lf 14967070927) (lf 14967070927)) (lf 3195211)) (node (node (lf 828755251310133384) (lf 7453376393276635529224) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14027399305) (lf 1098959680724369428) (lf 14027399305) (lf 14027399305)) (node (lf 62129856700463) (lf 1126034055449444460) (lf 62129856700463) (lf 62129856700463)) (lf 837759150552727568)))) (node (node (node (node (lf 89070240874630) (lf 963859940656201752) (lf 89070240874630) (lf 89070240874630)) (node (lf 33538124898341) (lf 1071931485487726600) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724082829) (lf 115459861659686) (lf 114912724082829) (lf 114912724082829)) (lf 132507124760752)) (node (node (lf 112709673787531) (lf 963865988708352046) (lf 112709673787531) (lf 112709673787531)) (node (lf 1466419) (lf 7748434228663000907788) (lf 1466419) (lf 1466419)) (node (lf 981902380739747986) (lf 6567806592340562624548) (lf 981902380739747986) (lf 981902380739747986)) (lf 9298289549712696230074)) (node (node (lf 83417800140907063963435012) (lf 1135043456478969976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120639529) (lf 747675610448707598) (lf 8120639529) (lf 8120639529)) (node (lf 67626072694859) (lf 801734199140040746) (lf 67626072694859) (lf 67626072694859)) (lf 3293467)) (node (node (lf 3557138469) (lf 7748299118475156291592) (lf 3557138469) (lf 3557138469)) (node (lf 1564855) (lf 9076536755975767752724) (lf 1564855) (lf 1564855)) (node (lf 1777873) (lf 9076707920249398837318) (lf 1777873) (lf 1777873)) (lf 3408225))) (node (node (node (lf 13355786375) (lf 981874339434151964) (lf 13355786375) (lf 13355786375)) (node (lf 846773498580123788) (lf 9002650696090946486284) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 131405666967755) (lf 137450362978346) (lf 131405666967755) (lf 131405666967755)) (lf 8389566517)) (node (node (lf 43432789811215) (lf 837769597188259894) (lf 43432789811215) (lf 43432789811215)) (node (lf 29140480991253) (lf 945832894541742092) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916693) (lf 7748542328248197529636) (lf 14295916693) (lf 14295916693)) (lf 16846151871)) (node (node (lf 972878685320454292) (lf 8855364989270316662824) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 3959840811) (lf 801718806245687310) (lf 3959840811) (lf 3959840811)) (node (lf 1810525) (lf 945849387216158762) (lf 1810525) (lf 1810525)) (lf 3244331)) (node (node (lf 127005338443943) (lf 135249057988616) (lf 127005338443943) (lf 127005338443943)) (node (lf 14295867593) (lf 801722104512135188) (lf 14295867593) (lf 14295867593)) (node (lf 16040911047) (lf 9076870049835984470086) (lf 16040911047) (lf 16040911047)) (lf 3252619))) (node (node (node (lf 900803498022609030) (lf 774711505823563816) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 105015105904807) (lf 9224038646573628030988) (lf 105015105904807) (lf 105015105904807)) (node (lf 8191291231262545068174) (lf 137452242026566) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16712130775)) (node (node (lf 82209907429036952849072140) (lf 1080966176089964602) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134702322458773) (lf 81373390077966) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415315) (lf 7453250308979743342630) (lf 135804250415315) (lf 135804250415315)) (lf 3227907)) (node (node (lf 85837127663781805736230924) (lf 1125997771565187105) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1126004372998078634) (lf 8781596013080202592270) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980353229) (lf 891810589734125618) (lf 16980353229) (lf 16980353229)) (lf 3408193)) (node (node (lf 57727112241161) (lf 9002758780282980319240) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575865450695) (lf 8781559987581718446100) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16846250155) (lf 1108000964973756498) (lf 16846250155) (lf 16846250155)) (lf 3473789))) (node (node (node (lf 13624254603) (lf 819749701120606252) (lf 13624254603) (lf 13624254603)) (node (lf 3288719401) (lf 7305658327697637818380) (lf 3288719401) (lf 3288719401)) (node (lf 16174948559) (lf 16375513192) (lf 16174948559) (lf 16174948559)) (lf 136905708437720)) (node (node (lf 3422724115) (lf 981897979403911246) (lf 3422724115) (lf 3422724115)) (node (lf 105015642841255) (lf 130851414065166) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901717) (lf 945847188192903206) (lf 8120901717) (lf 8120901717)) (lf 3211535)) (node (node (lf 270365) (lf 78074452492296) (lf 270365) (lf 270365)) (node (lf 16980091061) (lf 97866467393556) (lf 16980091061) (lf 16980091061)) (node (lf 1827031) (lf 97863783481394) (lf 1827031) (lf 1827031)) (lf 3342667)) (node (node (lf 32438747504683) (lf 8781541966586139164680) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081294923) (lf 9224443974938138624020) (lf 50033081294923) (lf 50033081294923)) (lf 16175194319) (lf 963859940119330832)))) (node (node (node (node (lf 1409392645) (lf 734173611149213724) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964941) (lf 9224443968341068857352) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027432077) (lf 134151559610406) (lf 14027432077) (lf 14027432077)) (lf 16443662547)) (node (node (lf 95118293082253) (lf 1135002774548742190) (lf 95118293082253) (lf 95118293082253)) (node (lf 1378133375436873746) (lf 9076599801972504543244) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1744981) (lf 8781415881189735350308) (lf 1744981) (lf 1744981)) (lf 114852675792889672121417788)) (node (node (lf 117108525703317) (lf 6420178589958019465240) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416639129) (lf 6567806580245934718990) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439179) (lf 9076599818465178959914) (lf 121510733439179) (lf 121510733439179)) (lf 3490077)) (node (node (lf 94569275629730) (lf 9002677715489687502856) (lf 94569275629730) (lf 94569275629730)) (node (lf 96718788214909369626001440) (lf 747678908983590932) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1892515) (lf 8781596043866528170054) (lf 1892515) (lf 1892515)) (lf 3211631))) (node (node (node (lf 891803995215036551) (lf 774708756708950046) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 26941189349415) (lf 6051198665889813790732) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967695) (lf 11946229810) (lf 131405666967695) (lf 131405666967695)) (lf 136905641074869)) (node (node (lf 81605370723245044522893318) (lf 954863187500105782) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 93091568025198314593222676) (lf 9224317869750525509644) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443482325) (lf 9002920925262728740900) (lf 16443482325) (lf 16443482325)) (lf 16040845503)) (node (node (lf 6107160605) (lf 9298239972726016966702) (lf 6107160605) (lf 6107160605)) (node (lf 103916399648939) (lf 7748524301755060109326) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369941) (lf 9224317886243199926314) (lf 8389369941) (lf 8389369941)) (lf 3457325)) (node (node (lf 127005875364007) (lf 7305649318299359805448) (lf 127005875364007) (lf 127005875364007)) (node (lf 1736908) (lf 9076599806370551054356) (lf 1736908) (lf 1736908)) (node (lf 15503777959) (lf 9076743951245441122378) (lf 15503777959) (lf 15503777959)) (lf 3424633))) (node (node (node (lf 1006739467) (lf 837761900606865448) (lf 1006739467) (lf 1006739467)) (node (lf 131404458746027) (lf 111060070252556) (lf 131404458746027) (lf 131404458746027)) (node (lf 8781650092016033906830) (lf 130855440597066) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577781943)) (node (node (lf 97316511015053) (lf 963880282359513160) (lf 97316511015053) (lf 97316511015053)) (node (lf 9002839869819446395028) (lf 8781316789903305113614) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164807) (lf 801732000116785190) (lf 135804116164807) (lf 135804116164807)) (lf 3326211)) (node (node (lf 990879889489035404) (lf 5239505895649074839560) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4094124061) (lf 1098956382189453326) (lf 4094124061) (lf 4094124061)) (node (lf 1826911) (lf 9224263847445717893170) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 97318121824421) (lf 9224137723566407106568) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035945575865442438) (lf 8781596016378737475604) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7584194605) (lf 1126015363751706706) (lf 7584194605) (lf 7584194605)) (lf 734170311808974864))) (node (node (node (lf 909820592747806859) (lf 954857689941966892) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 7583703081) (lf 8781397853597086302220) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 16375513196) (lf 14027432081) (lf 14027432081)) (lf 2056315)) (node (node (lf 5570453523) (lf 963886879429279828) (lf 5570453523) (lf 5570453523)) (node (lf 855785096552530086) (lf 6125057700878335901710) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14564384981) (lf 91266713714726) (lf 14564384981) (lf 14564384981)) (lf 3440913)) (node (node (lf 1319069) (lf 7305550239107557474312) (lf 1319069) (lf 1319069)) (node (lf 9298010295745849426076) (lf 9932963860) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1826975) (lf 1125997771565629490) (lf 1826975) (lf 1826975)) (lf 3457359)) (node (node (lf 1342104577880973322) (lf 909801898499457032) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 120410416455883) (lf 97867541135396) (lf 120410416455883) (lf 120410416455883)) (lf 16040911023) (lf 1134996725959720976))))) (node (node (node (node (node (lf 1161938600137375748) (lf 810737553325326360) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 6862972516324592599178) (lf 945830695786921992) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1053955576194228362) (lf 130852890460196) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 111225898279995991999184944)) (node (node (lf 42333143932933) (lf 810743601377476654) (lf 42333143932933) (lf 42333143932933)) (node (lf 16174686383) (lf 765688909446594572) (lf 16174686383) (lf 16174686383)) (node (lf 50033618231379) (lf 135256305746036) (lf 50033618231379) (lf 50033618231379)) (lf 16980599003)) (node (node (lf 1220629) (lf 1117010366271782998) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161190) (lf 738668411193950222) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711885013) (lf 1098969576329019430) (lf 16711885013) (lf 16711885013)) (lf 3375385)) (node (node (lf 1400995) (lf 9002650693891923230728) (lf 1400995) (lf 1400995)) (node (lf 4228243487) (lf 137448886583316) (lf 4228243487) (lf 4228243487)) (node (lf 778273) (lf 9076870038840868192306) (lf 778273) (lf 778273)) (lf 3293523))) (node (node (node (lf 2617319431) (lf 819744752848519196) (lf 2617319431) (lf 2617319431)) (node (lf 103915460059301) (lf 6272532573176966791180) (lf 103915460059301) (lf 103915460059301)) (node (lf 43435743043599) (lf 111062083518506) (lf 43435743043599) (lf 43435743043599)) (lf 16846315731)) (node (node (lf 918820095555379338) (lf 927840490224205876) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8929061901273753084066) (lf 891789699281633292) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14564368595) (lf 801730900605157412) (lf 14564368595) (lf 14564368595)) (lf 139104999932092)) (node (node (lf 954862087519248530) (lf 6862900449926877265948) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12416524441) (lf 8781415869095107444750) (lf 12416524441) (lf 12416524441)) (node (lf 138003676356811) (lf 9224263843047671382058) (lf 138003676356811) (lf 138003676356811)) (lf 3211559)) (node (node (lf 30239724199943) (lf 108860778528776) (lf 30239724199943) (lf 30239724199943)) (node (lf 1548473) (lf 765693307493105684) (lf 1548473) (lf 1548473)) (node (lf 893033) (lf 1098987168515031110) (lf 893033) (lf 893033)) (lf 3375473))) (node (node (node (lf 40134926082057) (lf 900809546275553310) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049810447) (lf 7453151215494289850380) (lf 61026049810447) (lf 61026049810447)) (node (lf 122609439694991) (lf 137450899849266) (lf 122609439694991) (lf 122609439694991)) (lf 1135043461982617780)) (node (node (lf 7600770206283894702214) (lf 1135007172595253302) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 99517816152213) (lf 1125976880844701708) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 1071946878650482724) (lf 1761367) (lf 1761367)) (lf 135255903944894)) (node (node (lf 6107389983) (lf 11141128230) (lf 6107389983) (lf 6107389983)) (node (lf 138001528610987) (lf 7748542316153569624078) (lf 138001528610987) (lf 138001528610987)) (node (lf 14832853205) (lf 1071950177185398826) (lf 14832853205) (lf 14832853205)) (lf 3277107)) (node (node (lf 8486322021408760414342) (lf 9076536749378697986056) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1468216364308684806) (lf 8781541973183208931348) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 66528037642281) (lf 1071967769371443274) (lf 66528037642281) (lf 66528037642281)) (lf 3219847))) (node (node (node (lf 2885804043) (lf 963862690173468712) (lf 2885804043) (lf 2885804043)) (node (lf 7010555477762724118670) (lf 137448349712396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465169) (lf 14093746258) (lf 5436465169) (lf 5436465169)) (lf 113643749955258445950812216)) (node (node (lf 114910844559497) (lf 927853684363739212) (lf 114910844559497) (lf 114910844559497)) (node (lf 34638307680295) (lf 93468018163726) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108004270019068102) (lf 891803992932794406) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3547567)) (node (node (lf 10551960982613844549646) (lf 7453115184498247565320) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8389107757) (lf 1107963581578444814) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 9002920932959310135346) (lf 6376054815) (lf 6376054815)) (lf 3293511)) (node (node (lf 6789194545579406164104) (lf 801715507710803976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512009) (lf 1098959680724336660) (lf 13490512009) (lf 13490512009)) (node (lf 7315497005) (lf 1126030756914511976) (lf 7315497005) (lf 7315497005)) (lf 783715955024183312)))) (node (node (node (node (lf 1204363) (lf 918823944382414872) (lf 1204363) (lf 1204363)) (node (lf 8633913991695749628042) (lf 1071931485487693832) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928551710733) (lf 97867675353126) (lf 59928551710733) (lf 59928551710733)) (lf 132507191877809)) (node (node (lf 81000834017446539126980612) (lf 918829992434565166) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879653521) (lf 9224137725765430362124) (lf 11879653521) (lf 11879653521)) (node (lf 120410953392339) (lf 747687705076613156) (lf 120410953392339) (lf 120410953392339)) (lf 16846315739)) (node (node (lf 46731190509573) (lf 1135026963804553306) (lf 46731190509573) (lf 46731190509573)) (node (lf 3825655833) (lf 6567788565847425204238) (lf 3825655833) (lf 3825655833)) (node (lf 16711884953) (lf 7305712387385840779306) (lf 16711884953) (lf 16711884953)) (lf 3490073)) (node (node (lf 3020234789) (lf 6124985639985762959368) (lf 3020234789) (lf 3020234789)) (node (lf 1564859) (lf 7748371182666264117268) (lf 1564859) (lf 1564859)) (node (lf 1827025) (lf 909835983359918150) (lf 1827025) (lf 1827025)) (lf 3424599))) (node (node (node (lf 4765048839) (lf 927831143905607708) (lf 4765048839) (lf 4765048839)) (node (lf 6936768500368374268044) (lf 639588119879991308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465358) (lf 130853293113386) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68727597867093)) (node (node (lf 1171471) (lf 1080962877555081268) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 909804097522712588) (lf 1482805) (lf 1482805)) (node (lf 134705007206611) (lf 891802893152731172) (lf 134705007206611) (lf 134705007206611)) (lf 16846348479)) (node (node (lf 10330573028833030774792) (lf 8855401011470265925660) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 34638576115755) (lf 7453286324582622838798) (lf 34638576115755) (lf 34638576115755)) (node (lf 1126021967399051466) (lf 9002920928561263624234) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3326247)) (node (node (lf 1324087980348203014) (lf 9127690248) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1515681) (lf 7305712375291212873748) (lf 1515681) (lf 1515681)) (node (lf 892965) (lf 1098987168515063878) (lf 892965) (lf 892965)) (lf 3506545))) (node (node (node (lf 110512261177481) (lf 981874339568369694) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403519221931) (lf 8781316788803793485836) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405532684431) (lf 13288439878) (lf 131405532684431) (lf 131405532684431)) (lf 1684412239320891446)) (node (node (lf 7600842271574514024582) (lf 954865386523361338) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103915996881045) (lf 1125976880844734476) (lf 103915996881045) (lf 103915996881045)) (node (lf 12617996333166656897094) (lf 1125990074984267812) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3162371)) (node (node (lf 10404369013426366857226) (lf 93465468026913) (lf 10404369013426366857226) (lf 10404369013426366857226)) (node (lf 1126004373065261234) (lf 9224281842053018107918) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832804045) (lf 9224480015829785559082) (lf 14832804045) (lf 14832804045)) (lf 3359031)) (node (node (lf 31338833174565) (lf 747672311913824264) (lf 31338833174565) (lf 31338833174565)) (node (lf 127007486189767) (lf 7748542319452104507412) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943819) (lf 9076897073632771997770) (lf 16040943819) (lf 16040943819)) (lf 3342715))) (node (node (node (lf 5033517067) (lf 1134999476013858856) (lf 5033517067) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 8781388846397831544844) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965201) (lf 137453047332946) (lf 7583965201) (lf 7583965201)) (lf 136905775554745)) (node (node (lf 7674638256168252833928) (lf 1117004868713644108) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107957927) (lf 115458251046926) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401673) (lf 909818391442309158) (lf 5973401673) (lf 5973401673)) (lf 3260685)) (node (node (lf 122058542678175) (lf 8781280757807751200776) (lf 122058542678175) (lf 122058542678175)) (node (lf 12685107357) (lf 90169885884436) (lf 12685107357) (lf 12685107357)) (node (lf 1827035) (lf 945853785531105330) (lf 1827035) (lf 1827035)) (lf 3244363)) (node (node (lf 828759099802173576) (lf 7748524298456525225992) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14564270217) (lf 1107966880113328148) (lf 14564270217) (lf 14564270217)) (lf 201218144985134) (lf 900809545336029200)))) (node (node (node (node (lf 872488965) (lf 981874339165716504) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 1107960283043561480) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738507) (lf 11140923430) (lf 14832738507) (lf 14832738507)) (lf 16174940336)) (node (node (lf 95118293049483) (lf 981880387217866798) (lf 95118293049483) (lf 95118293049483)) (node (lf 32439284441139) (lf 801717706465624076) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089988771796639890) (lf 7305676355290286866468) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 2072701)) (node (node (lf 83418980840616371454885892) (lf 5829855753602429288464) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120639513) (lf 747675610717143054) (lf 8120639513) (lf 8120639513)) (node (lf 6107586635) (lf 801734199408476202) (lf 6107586635) (lf 6107586635)) (lf 3326235)) (node (node (lf 3557072901) (lf 666607518621007880) (lf 3557072901) (lf 3557072901)) (node (lf 12819226783) (lf 9224110708565712601108) (lf 12819226783) (lf 12819226783)) (node (lf 999920078052524192) (lf 9224281872839343685702) (lf 999920078052524192) (lf 999920078052524192)) (lf 3440993))) (node (node (node (lf 11208351879) (lf 1080953531236483100) (lf 11208351879) (lf 11208351879)) (node (lf 846771849111306380) (lf 9076437672385918910476) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912858300559) (lf 108863597101106) (lf 114912858300559) (lf 114912858300559)) (lf 68727329169461)) (node (node (lf 43433863553039) (lf 900819991971561526) (lf 43433863553039) (lf 43433863553039)) (node (lf 64324987412517) (lf 945832894810177548) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319253) (lf 909817291662245924) (lf 134704470319253) (lf 134704470319253)) (lf 16577847519)) (node (node (lf 972878685320454280) (lf 8855256905078282829868) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 67623924949035) (lf 8781451897892126474254) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241869901) (lf 945849387484594218) (lf 6241869901) (lf 6241869901)) (lf 3260715)) (node (node (lf 100616656707719) (lf 137448081276936) (lf 100616656707719) (lf 100616656707719)) (node (lf 14228750536) (lf 801722104780570644) (lf 14228750536) (lf 14228750536)) (node (lf 16040911015) (lf 945866979402203210) (lf 16040911015) (lf 16040911015)) (lf 3309943))) (node (node (node (lf 900812294115631238) (lf 783718705078321192) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 96218744414351) (lf 93467883945996) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781587041621250719886) (lf 115462277578826) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16712130743)) (node (node (lf 82209907429036952849072136) (lf 1116994973108994106) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 6936804533563976614036) (lf 6051198666989325418510) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 765703203097755686) (lf 135804250415303) (lf 135804250415303)) (lf 3260675)) (node (node (lf 103914386137229) (lf 1107994368642302022) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 9224317870850037137422) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 891810590002561074) (lf 14832738461) (lf 14832738461)) (lf 3440961)) (node (node (lf 26940786647049) (lf 9076545756577952743432) (lf 26940786647049) (lf 26940786647049)) (node (lf 963883583378350214) (lf 9076707892761608142868) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15772246187) (lf 1126015363751673938) (lf 15772246187) (lf 15772246187)) (lf 3506557))) (node (node (node (lf 11476787339) (lf 837764099630121004) (lf 11476787339) (lf 11476787339)) (node (lf 7583703087) (lf 7748380185467472363532) (lf 7583703087) (lf 7583703087)) (node (lf 14027448465) (lf 16509747304) (lf 14027448465) (lf 14027448465)) (lf 1121531563521802424)) (node (node (lf 5570207763) (lf 1080977171206242382) (lf 5570207763) (lf 5570207763)) (node (lf 135802505322675) (lf 134149948997646) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385241) (lf 945847188461338662) (lf 5973385241) (lf 5973385241)) (lf 3244303)) (node (node (lf 270361) (lf 6051171642093026263048) (lf 270361) (lf 270361)) (node (lf 12684992669) (lf 108861583835156) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 1071954575231877170) (lf 14967038111) (lf 14967038111)) (lf 3457357)) (node (node (lf 1342104577880981547) (lf 9002902895471056437256) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1486230763086635018) (lf 9224480003735157653524) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 16175194287) (lf 981874338628845584)))) (node (node (node (node (lf 2483134469) (lf 756694358065217564) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 5460875833932270125068) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738445) (lf 135251071254566) (lf 14832738445) (lf 14832738445)) (lf 16443662515)) (node (node (lf 112710479126669) (lf 819754099167117364) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816619602099) (lf 9224173754562449391628) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972369429) (lf 9002776810074652622884) (lf 48933972369429) (lf 48933972369429)) (lf 114852675792886373586534460)) (node (node (lf 117110136348821) (lf 7600770210677578252312) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622839) (lf 7305676343195658960910) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139091) (lf 9224173771055123808298) (lf 138003542139091) (lf 138003542139091)) (lf 3359007)) (node (node (lf 98967322140834) (lf 9076464691784659927048) (lf 98967322140834) (lf 98967322140834)) (node (lf 1564861) (lf 747678909252026388) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 9076743949046417866822) (lf 1990891) (lf 1990891)) (lf 3244399))) (node (node (node (lf 1122313) (lf 783715955963707422) (lf 1122313) (lf 1122313)) (node (lf 61026184060971) (lf 6124985642184786214924) (lf 61026184060971) (lf 61026184060971)) (node (lf 122609439695047) (lf 11946262578) (lf 122609439695047) (lf 122609439695047)) (lf 1135043461982863572)) (node (node (lf 96217938927759) (lf 963870386754863158) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973740197) (lf 76973062553612) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832803989) (lf 9076707901557701165092) (lf 14832803989) (lf 14832803989)) (lf 137455464202462)) (node (node (lf 6107144211) (lf 7822257256844736544822) (lf 6107144211) (lf 6107144211)) (node (lf 138001394393267) (lf 891790798524825614) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241820701) (lf 1071950177185366058) (lf 6241820701) (lf 6241820701)) (lf 3506477)) (node (node (lf 127005875298439) (lf 7453223270889304653832) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630279) (lf 9224173758960495902740) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 111057923014730) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3449251))) (node (node (node (lf 106507) (lf 900812295390167080) (lf 106507) (lf 106507)) (node (lf 131403384971407) (lf 115458116829196) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 134153975529546) (lf 1712209) (lf 1712209)) (lf 16577650871)) (node (node (lf 114908697059469) (lf 981894680869027912) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002857884217955877012) (lf 9002677718788222386190) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 801732000385220646) (lf 135804653068487) (lf 135804653068487)) (lf 3350935)) (node (node (lf 990895282853224596) (lf 76974940848136) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 8389107771) (lf 1107963581578412046) (lf 8389107771) (lf 8389107771)) (node (lf 6376087639) (lf 7748542335944778924082) (lf 6376087639) (lf 6376087639)) (lf 3547567)) (node (node (lf 101716168335525) (lf 7305712368694143107080) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 9076743921558627172372) (lf 1646665) (lf 1646665)) (node (lf 68727060930637) (lf 9076870056433054236754) (lf 68727060930637) (lf 68727060930637)) (lf 734172510832263184))) (node (node (node (lf 1155085) (lf 963864889196724268) (lf 1155085) (lf 1155085)) (node (lf 7583703057) (lf 9002758782482003574796) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 16509747308) (lf 16174948553) (lf 16174948553)) (lf 68727731871803)) (node (node (lf 12013707411) (lf 981901277938794580) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 6272631653468280750094) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384969) (lf 1071947978162110502) (lf 14564384969) (lf 14564384969)) (lf 3457297)) (node (node (lf 1319065) (lf 7453124191697502322696) (lf 1319065) (lf 1319065)) (node (lf 4228341815) (lf 9932996628) (lf 4228341815) (lf 4228341815)) (node (lf 778333) (lf 1071954575231909938) (lf 778333) (lf 778333)) (lf 3539279)) (node (node (lf 102816082665643) (lf 909801898767892488) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314784459) (lf 108862657576996) (lf 129207314784459) (lf 129207314784459)) (lf 16040714415) (lf 734172511369134104))))))
set_option maxRecDepth 524288 in
private def p28567 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62415442a783120a9a152c18905490aae0c482aa82e305ec0b8420d830e0832107c187041d082e0c3820a9e0b05fc782477986ee1de2739c07b1ce532de14e874703f5115e22b8cb69e9f3d3c6ba85ab19513d3e2d785a7194d1d4e3a9839c8ebf30142d58c708ebb0e743af875c9d130a740fe87479d121d1a7a6c5b5089e3d2e01c83dc9e9301c406d80a89e8f0cd471f4f45866a07ea725ce15091632e62068e4a88bb036c06344578b56169c65c426f88ba163c22b426b84d60e8c1374edd830e3b727a1c61d0b493d0607e84889e7f01dc12b8037019d3bc60c380771de139f631385a49c1700b470547738d0a39f43b946d78dae001a79ec51909151be63c886f89e7714646f94f39806a005236ac6d5000d3cde20c84069e6b00cc00a47cb8f421f2a799cdf90e651e7e3da879e9e63387c1fd4f2f8a2e390a39dc05f0e753cb60368f248db3001c36c872c9e571ed43cf85f29bfb01bc6fe4e5f8d0a397c2464761800e1d843e386d09d5b1f1c7564f298b3a0052793c76d0be61e763e3879c9e4b146c1fd4f23881e0874709ce1303f53c8600e808e9c3b03ec24546f7817a001c70e86f69e3f0a2c0754f1d8be20fdc78dce110f453c662b786c69e2f15d42704f159bee07da491c47112453c4e23c85490b2d182e366860a9e2312040754f0f84ee18220b1c17d02c507fe0ff8eae9e1b0a2c11a4f0b8206126a784c3690d393c1e38f87069e0b0c7477a4f038b16163c2104f0189fe15cc77fc4730b2d3bf60b9846101721bfe2c486ff02cd3bee279812c9df30adc15d8bae9def01d42024ef58a0604d2779c2411cc93bc612b820e9dd701cc00a47018f5e1e6c3804ed58a8a3b54775869e9ddf0f9c1dc4eed82ee0c5c27d812d1dae19aa775c7d70e3b1e6c38e4ee98c321692773c3e700b13b961da863e9cc7171c18a860d9cc61832771c3e700ad3b8619d81fa9dbf0da42a2869b0f76199a76ec0311d913b6e08180149db301ec00a4757873a04bc3ab870b8f7e1c2a3edc75707391bf60bb813101b21c2c3df86fc8e9f1f6c3a74ed78f861c3e3cd870e8e6301e43984ed586d205523e9c6310fa51bfe38f87928dc71b8c37f47a78f4e1c7e3ed871e8f671f1c3d94ed383c2067a768c72b1c460a62767c59f0c7d067e0c1819e9d9b047c31f4ecb89860ef215ec17505791eae37187aa8e6300dc00a46e78dce1cc204dc09b00291f4e1b2869e8f771eec3e8c7d30fa13b2603b80149d8f01a41fb4e2d81fa38b2762c48d0f0b001c3c287a10dad3b0e2da83dc9d831cd43c14ebf9c8e0f2275ec51509153aee2bc85969d730e7433486e10ead1c6638c81549d6f154c0af4eb589fa0eea759c36f02bf05f40af4def875a0e846f7491d816e02d448e4eb18c361692757c28104693ab63b083c89d5714142624e578486395a3dec4730ada3aa43de859707fa14141de4ea98a8e15241de492387fa115248fc91f0166248a3aac75507393a9e30285f08f7b11cc3de8596998714241dd416d82f605b23dec3e508a91b8637087bc8e33162438c87d30f291e662a9878b8aae0ef23bcc17d0aae028c0b0473f8fa61e2a372c6e50f321622111c3670a8217a411184110e7e1e6c3bc4cc19986145c6604ea581320ef2751c50b0cf13a8619c8c949d3f0d1431482f5054d3a7623f86168e9b0d1417a862905591c6e1d1839f04610af60aa82bd0e361efc3a64e9b8c42169274cc5d50b493a5e1da80ac9d2b16f42d2413382fe04ca0b5c17b02d53a4e28683ba9d2315543544e8f80760052746c1830596077c0cf4e8582423a140934e798b9a39e2745cba90b5a2eaa744c7a10e6d3a1e20683f89d0b1424741413782fe143409b4e8382fe04da740c76f0f0539fe38a8e7d8f221f3273dc7270ed939e62da85a49cef175c2d24e758ba239ba739c5d7081539c62e9840a9cdf16cc2d246d38ec21b4c3b683f69cd706242ea8e6a9cdb137424d4e6b8692083a734c5cd0b49399e2da8cc69ccb1b343058e63873a1eac3d687589cc312d424c4e5f8f061f263da87c89cbb01cc11480a49cb718942d2478d8fb61e323bdc7db0ef5384e7098e149cb301d420c80a69caf38dc72ace170e65394e16a81a09ca316cc3304e4d9c9a0f1a3b3c7910ecd38de033824303f91c46079801d0e76001c70e87108e7703cc71b46df8dbe1cea727c7390db7001c36cc6db0db137f61fd8e131bf9381e70383c68e5f1b7c39746f58f8e1bd2726c7670f221cb2725c49d077939261e38e4787be0ee2722ce410795390e26583cb1be639063b087c70f011dbe3da876e9c7f0ba414e4e3d8c52169271dc419077938e602f8153003a024271bc153029d38d614d8e2b09151e1e3c887869c671e843c24e31805e06b2717c24503f138b6246829d1c571e1c3c887489c5300ac12481ae822f03cc0a9801d022d389e0d78e258e4e1d0a3e2c2b705351bae3e286ea9c471e843a34e2187f2387e003876f1c3b1ed436a4e1b81b600c470cc0710191385e39381aa9c2b01bc1fc4e138e7238463c887729c1f01b41fd4e0d81b60fc2705c3fb1c130f2c703cdf90ed9381603880db0191380e2d08e0180e200c400a4dff80e200526fec06b03f937ee39c81fc9bf31f1c3b047358f6a1cd26fbc7330e4f1f1c3934df580d609140fe4df381f612326f8c02f035d37be0c2818704cd) (ReplayFast.packedGroup 6 0x405607e82e903521ca439587351c4607e47aa82988bcf01bc2f3901383f2404672587389b4f16b42d38da6a01f169c6aa500d9fde0a441dc900b88f6185a804c3e703dd401e07e82e91991401639987270351400e2d685a7158540067dc81830b9a16943148eb10b5a169c7ad8d789f1318a41618f889993067c0ce82af04220a643a381f88f8f33243e34fff8a1204d27f9c0f51fe53e66157819e9efb37fc155833f04693d46164819e9c0b3df47028ebf8b4e319270cc02d1ea1381666487c7048608ec2d38ebf1eda381470c83df077210347b34e199ffa3e643b24e0580de3d9c7b5840d081e108c1de83b9154a141470c8e0501be0fc275fcb3f09963afa7fec4cb1f453fee07b8ff29ff311d41ec4ff3804e3e027becf7d1fe63fde2d38dd09fe73ee47848dd38b5a169c6e94f7d9efa3fca7bdc1a1055608447bd4ff5864207ba7bec5b51efa3fce2d38c729fe30b241544f7d9f723c242e681830b4e3d6c7be4fef9d3a0a44146819c9fdb0b340cf4feb88fa3c7a7adc0fd00de392c39c87491eb52e6607e80f717313fa63ba86df0ee2388c7f3c0f91eb53f9601d803915f93ed67da87749fc7040c1564fb780de3edc2ed85e70be207e436f87a49fc3388c36b4fdf88723ec27eec695072a3c627edc10305553d462138f509fb307ec7ebc74705350c1e3138013060d3f5620683bc8a4b124c26383bb07be3e8a183c3bb077a126424b84ff0a490c0e18383a106053d467a883c69e8f03e47a34fd3828e02f2292c5251e253f4625983ba9f9f13642cb4fcd892615d41dd84ff09d13f2e28f85250b2d3f2625983bc9f8f189c24d4fc581ba02927e1c3fb1f833a042454fbf8b9a3ac27dec7351ef53dae28b8f6a8df31be439c4fbb8f0a12227dbc06f1f6d3ee62d78fae9f6f0fdc78e87750bba3ed636f81f89f670f9c1dd4fb187c60f627d7c5a718053eb612381f89f5711c41dc4fa98052268a1e2c42507893e9e1748e888e4b1c941ce4fa5848600ac0d74fa3805e0f227d0c0f714853e7e1dd83b909fa153c2cb46778a0219da7cec2b705313e6e1ef849d0775193e32785cb03593da619682e105593afe0178f690a2e247c70a8781081a37e475f4f999c66247a7cbc629031239e27cac51107f13e4e12181f89c971e1c708851701f6392a7c8c1cb033933262d38cc89f1f1ce40fc4e09805a109c70483f6999333246394f8d8db61d2414c4f8180321b72664ccc9030a16dc2e68f811efa17347c5c5b71dd93e2619f82aa9f0333247c085b71f0e3e242658e2c9f1316b46d34f878b9a16dc0c28eb09f0b0b340ef819e9f0317342db81851e123e047bec5ad1efa16927c0c5b71f0238b27c1c299021a3d027c0c4c71d8616dc7c082e10bfe07227c0c4231cc53dfe23e80ec859f0b3c0d04f7d8c5235e27bdc32d03f53de62db82531eef07740e24f75883e0ef27b9c5cd0b6e061471e408f81a6023a664ccc90b4e16bc6634cc98b4e33227b8c4cb17fd33262e685b7030a16bc6644f6f85c20722664c5ad0b4a186c6644f6d899631327b5c3fb1ed33a0448f4f678a2e247c7408e149ecb09940e24e2d80de145c48f83350f0638b439a82e103fa08ec0e44f638c361a8434a4f61804a034c00b86d50dda023a7afc0251359398e07e806f1cc53d7619a8cb68f8f1f1c60c4f5b866a3d5a7acc21103413c262e685b51dd9341e2d48d068f8f169c3e34efd86da08d253cc3871df91f1e48e806f191e33fc67e8f5919ba18a47ad85171e12247c3c187350ede0fe42d6840d081e179c6808a7903f60ef40cf87c7065a06841dc84bd05560a9c144822d02be003c18d81ef009e029a7adc2c91df53d6667e8cff123a323c0378f090a2e0cd448f87830e6a1dbc0fd85e707f13d5e0fd829b1eab08447a9c2af03413d461fb8f0f87be10341dc4ead9d5a1b423e9c02d0fa53c262e684cb19ca16d47768efb8b5a3402776c1831d613b7e1f3803500a93b5620783f69cc7145c19a83fb053a37ce3a58774923f145c6f9491d8b5e16ac67e47d3884e0f2a3e3c40d1d951efe2a4852c8f6b09f4731471982ea1c623d6c6c91dbd1e860ba8ed4857b0d8c15e479b923a247a3cbc6cd1e1d1e563658eec8f2705dc77d47918d923c223a8c6cb0fa519ae365866a8cd31b2c334415582ea0552333c6cb0ccd03660bc80d881ab05e406a46078d9a181a098c177026104b60bb812c825f05dc097469b8d921a6a34fc6c90d3d1a76364869c8c131b3430447258f361c9236ec7510db91d2e3a8874a8e2f1d4438b46f38ea21bca38ac7910e291c163c887048de31e44378477d8f5a1df23bbc7ad0eed1d063d687408e7b1eb439e478f8f7e1e3a389c7a10e251c0e3d087028ddb1ed437646e98f8e1ba22c4c7970b111d6e3ca85888eb31e4c2c4439d8eb60e72367c7590739001e36780068dbb1b7400346d18da2001a06bc17901ad059e0b98166924715b44914f1f83023c7a788c1811e213bd60bf8ef483ff0db40ff4e9f83123a7a3a6c1850e9903be0c080ee81d3060407440ed830203b2075c18101d505760be815c82b705f40ad416182fa05820b7c17b02dd08260c38208840f061c103413982fe04e209ac17f026907060c281c0838b06140e242ad83120ab20e3c185038d07260c281c8838706140e1419d830606720cdc183033506860c181a08553)) (q (ReplayFast.packedGroup 6 0x419486650e58ade1a4c36150e38bae0e641c79044a1c3142c28383baa1bf175c1c88389208940961cc9024a08f01ec2eb90c903420674106836b208d43761ca86c2a1b701ec2eb8eff216d43661438616a1af15ac2cb90d589fe3ad2869cf010ae60eec27e85969dff0ef420483b90a0a15b42a38efea14715ac85150cd845240f486290cd03413f0e28a8fc2a19b0dac86650d18ba2082a867c5b50c01411e2eb904704160e2c866c2830765432e2ab8162a1930684190819ca18f07940cf50c5845240f419081a0a18713f427447178e2e1dd2846c03b211943060698048a17f11fc30a50bd83c242ea132c0370b6e09940e450bb833a0dc40cf50b980760f7285bc07b080d42d62388458a167089c72e8373034142c6280867aa15f15e436250258af240927f4c5bd1fd142b62b6857309353dae2658f6aa1570de41d950a98a523f1a853c20f06da082a852c48305261852851c4ff1e25428621583faa13f0bcc1d9509d882e0f942cb509b8636425284cc20f212a082a84bc5990391411e2eb9046a12b0a241b683b2a127146c3425091838a07042cc8389041d05fe0c0817f00660784029508f80ce1b72809c62b092d17e623a85f9202542362de83d8a11711fc30850898aee05b2843c4fd210b15cc2cb50838a521022840c629055541fe16482a6a0fb1b640d6507b80e2036c7a480a720f30ddc0af50778a0219e283ac4fd091e1392839c3290cf541c618986310ccd41b62ba906ca0df15dc1c9c39302dd41b61ca865f0d8541ae0c18014a0d30de435350678c3e0b141534e6f8a1e04d2310c6211cdd4196039820b07160832831c5490a9e12621aac0ab014e0a2c07641598b2205642588353824e048c1918e8285bf0d4c1cf835485bb0b7c1d382dca0c300b41e3505f806640e40f080a100ad41762888423081539de0c38e7683ef3e440fb4731830a1cc282dc44308153bae0c38eea8a57123c295505981b601523e0c31709f619a430587ab0f81415e1e38f0f2061415625a83bca0a7057c056505180e602a2827c077041541363708588a09700ec0e3504980ce02ea823c07b0419411603d820e9e6f01d479b504387be4106213802d1c0e3b1a81fc03b07b540f6114819ca07700cc0f080589d33061c74c4ee3806a3b8a81cc1e10339396e0c48e5a9c6b03f471a4fb580de3ed27ccc1cb1f313ed67da83f6a06f092401581aaa06b00d41ed50338fa21d6a818c06f07ed023e02e808e9ec301747b0502f80c232da816c1e100660712815c06103f140a60308337196d409e0148f7ca04b17fc36340e9801203ac074828f00b1408e0ae816106e60492810c5470a5d407e03c8014a0370ddc11a5013850e18527f4c03b03913ede1cb81709f4f014419381389f170f941dd4f7d8ec20f1a328c0f90ca13dee06780c71edf0a140774e4b804e27ba6e9c027134d0a86150819a92b708ec7b74949884a0fda3a6c245084a3eda0d4c5a703523192328c3351f4d06a63a685a70b5a179c7dc81f3204619440e581a918ea256c164894892b7186c0ee81df0c92068480d822d1f16130c0828e9f0f6d06a62d385ad1f72256c3148c7500de0b240d0821103520b84153832d202207ea0d4cc17048a06a4725872c92b7169c037902119b91946328901292930b5408247b792920eca3a6c5e7203a169c7dc818300de07cc32480150e9a2d446e98071156a087420787b71ada3fa419a80f907ee07ec65b84250e6e0b841748d991c4633d42de829b1f0a07240e382af0506406c0d047b78c36060c16481a1033e0a247be474d9f72060c00a85e7203a169c2d68649203e408c32881df03c207743db85170e9a0b247bd8b33043a01c454b474d9af2256c7c4874d07653dee03782c905aa2ccc5da89e500e2006454b840f02a638547b6c0910de61dd23dbc06f1c961ce43db8d790c523dea3dbc1a103e6186c80d8f7b00e22cca328c06f033a084472587390f6e07e411d81c5038216f41708f6d0ca1408e7ad8fb8a03f169c2d68fb900de3d6c80f9021848a40440fc85dd1c961e8c2f7501f80de340466e901f1c96186c39c8f7aa02701bc0ce819f0422407c1229012a03f34041648cdca03b10ac1238fb6a037186c0cc82350d46191432084b90cf13d9e07e8f66a00f0d7c34d8fcf8fa21d527e6cb7d003226b2702ce4f03f525660a980910d431bb436a45e79f9a179c7dc86490b4e256431385ad1bca401c1668e050c4e12cc1dd83e507c63a8c7e5863f09261a847e74f9184223e427accf5903f53f367e685e6a0330a2411a501786d60d2a7e6c5a71f72060c2e686270b4a16d47e690158b5a31d27e6cfb90c4e19247e6500789663e2e7c583ba9f9b12cc1dd8e051f17067c32183291d45381631384b3059a0eec7e68ea30d0e18fa395c16f019d179e2f3872b1fed37c61b8828107651f1e2da83d88e571f1c2f38e051f72060c0378df10396169c6e98f091b3200bc0d587290e561cd471181f90422068472982af05922f646b680f51ecd37c67dc87c70bce3814037819d033e08440fc87330b4e374c3938f09059236646b682e91be11f1e2f38fb90b4e17346e98f8b19e9179e70285e71f721f1c03785ad0b4e379480381cb202a35dc16481a10422404a803c19f0592401c6bb50019c9e07e27b3c2e90531179e70290010b6a179c2d38f6d1ecd) (ReplayFast.packedGroup 6 0x184c84582930522015a8eed1cf02022dd2705c4271c15476e1a3820e9e9310347a4410f821e053a3e2cc6502022df23a3c219066a3d143a387c4a3b30cdc0fe4f4580d63d121e1c3c3123d475e5b78101180147565bf810118cd381e70383f6a3a71dd44a44091843a02428e8c21d03f5473e61d80ff16f5473652f810314b1472e2bd816e9b030aec6c051bb87be46ea5d5c2b7056a2eaa8e4c05d0db5471e76881aca0b314142849058a38b00a44d951c383de066a8e0c7271c6146fe01489a4a37b0ad45d451bb81a2015a8dcc7391f2546de01680650db546d60e4831b0389029606d80a49ecb07847b24e459c8a12221e4c4cb0791323665381d5191946be06d800b235d46ce1a4820ca363145c0369146a35f41648b3d16700ad04ce0998052a35b00a44d551ab85f219828d4c39702dd469e12c81c88797132c1e54133826604d42868056a34b0294054855702bd468e2b69020a343074c0e88982a33f0a3414980a88f7f102c203856b0f7d3dfe0528f7f0155467616c83730245466e12981c2a32b0dcc1b8919507520dcc1b880ed014946661b582d89c5738ac2445197872237c28cac0ab08fa02928c9c389076545be20a916ea0f341e405450858816448c8425191871607228c7c3c115d546362b8816ca3172ba419a8ae6a31310945a551878476070a8c2c3990d89429e12c90a6a30703d414d4e1d8a2e387271ac517066a38d28c0c51707f144a6220840b2252101a8bfc103055145f62a3854f081145ee2838674a2f3140c092505d87964174246517786923f6a843c5292106421c205517589ba125a8b9c51700da38828b8c32d0476083a8b7c41b0b2d45b6851840aa28f1e142454e1980d238627f3c06b1fcd1d5e0bb9146894b13dc252460d82ee1d5a0bcc1790c193ae60bb8eb88ca301ac32847b58d961ed2826c1772099451603591449e4b01d4792503b83c240ea7b5c06d1ed543d62da90f49ef305fc7bc509d87c6427277fceff080d38260348e088f430da43d0515f88e2457a299c27f0a65182e13b860aa2130c6c884511d83064472709c06f1c25023e00b808e8c431734310509184aa4242384c4fb0e11443e2a2910ea27700dc89d4f0b89860eea0f6c62b1e1507ae0f683ad03d5440601691008583187c160511580ea44528b5c31d026941d62b59074a107174c841507f8c3e41fa8b4c02f03553b9e01a8ee68f2315143c851638bae458a39fc38f0e7d44ce2839132a25701dc895417b80f205ea85cc5bd2171446e1cd911aa07f16f481f50138206404a737c32b1cdd43961c790e4a0d3155483450458bae41127d3c50d1f4d3f8e3158fe29fb718ac7ed4e538306394a7acc61f059241fc1968f58a1cf071c0e481df03ba439a8b3c3270269459623b80eaa2c701ec204516186f215443534e95830a3a528afc473077118261d183ad05f914ce23780d50e021822298c5330b1614c28aec61f0c8519a627c85c50cd1456e14082668c1717b43055159967e2d6c2128b48a2af16648aac413077211cc203473f8d2615bc3624709862e19a2252c10b0262129439f87088eaf13ec18b87568c1b09fc237860ca2a701d420451518b7616928a7c5b31dd139b63118e6ca29b1124889460984fe18227dac42b048e3ed275cc31709f63ae28a5c5d50d291d3e03f80d885d71d4c3a782eaa09b1b2c18b84fb209a19a28a4c6e30d9d0bb63a9874f05d9451e18787258e4a059a8a2c2450ca13c9620c8f37081243dc3de83b88ee70c6418246d380da0ce428d87731e490f1621283bb077a0f7c20686d30789450e87e85969ec715247b151418a9a057a89fc54d20f144f619e82ab001e08327c9c0671f2544ee12b81c4a273091c2f851378aee05ba89ac05901d942de2eb90b6a2670c9431e867aa2630a2c077512f80ca03e436e512d897212f42cb512b8ba2097c1074ec581fa3b12894cec321461f1a893c02f0db902ee37a80baa24b0f6c23983dca2471024238840aa24315242104f2380c23c8a81ac3e72069447e012842b1e6144760c3823310f1446e2be86c2a2330b2430f8644a22f096c12683b2a22b1064202509b8712068484d819ea10f11c431390630c4e3f1c8438498a227173c20551118aa20bc62aa83bc85830bc416082a683030cb414d417b830205ec01c8443018d05f60c0817d01491f6e38587daa21f0da434d510d863a071a295c3210632071a066c5470ad614aa065c0cb00120332885c54d02c508de029805909023c7a119c233075208da884c319033d441e02c805309fe12042cb44eb84fe11bc30544e789d61634273510589fe1382881c0b3070e059a880c02b004a272a79ec0fb1e7943fe20c83b8a1fb141427e83daa1f716f401d85310a5e15b426c83dc845708ac11683b2a1f30e542ba865f0d8d43de03c8443080d0f361e690d30772153c1dd50f587ba18042e6906c9ff33a747fc86169ecb00dc2db8f64a1e742fc30a848300ad3a6e2dd8e9aa1e3173c2248406a1df0a2c0ce4f798b6e00cc0f09039205a3de40cf82631be240ee019903b0646067a81dc0531e2240ea866c6a90b161b1a6acd0cd1ab210ac2168d509ab335942138d5882d70e6c0b5454b8a961a9a84fc395213e1b02876c631188543ae3538644a1d308341078227044a439e12a83b2a19b2cdc5968425165d4196114820b041a))) (q (q (ReplayFast.packedGroup 6 0x6240c282fca5bf202c00a4943843208744a152dd908a0052956c09f25591eee3dd866aa5b711f41dc52a989064aa296cc0730452081a96bc22525ab078c0ce52318056472491852a38c3e0b2495151c980564722969c4c30249406e144901aa5a3154c26247978b7a40b239ec4af253d088613c873d0f5608841228796a59f018400e86d0a3270c648c952cd866a3f5c7a252cb81f61b6a964c24503553dde01b85bb04a23dda8cbc3192366465c7354195866a1ce43a48f45032a0a6a327c7b30e4e37e401784cb05d2193c7fe52c78342067415781cb238d4b1609081250aa6058212fc07704be0052660c61f055509762a3856f0b2d093e12e824e996b330428d851919694b0e004820ea287450c22d52c18bae01ec1a18255041d343603d85d721d133ee24d84db060933ce686851b19e133ae6798cfb0a3633aa679c51919e54afe315810309314a5e8be929687fb15241fe852ea5774aec29847739fc61dcc7ed52bd9d5214b295dc52d0a9242da95cc00f1cd54ade2c884e8a54f077495351cb818a472c064517f8c5645fa95ac03703814ace2418614a56315640b052af8c4a18a436052ad8aae0582955c57b018205b2954c29301d54a9e112819ca54b002c30f82c905524a8e84d82aaa54318740059293092d4a7e30e8498a53b142c33a529b8c36191431f850b064a19e294cc61d0966125a94bc4fd2109409e1f09026a52b151c27e856b0b2d4a4e94983ba99af448c75d840a991706140c18c8b0b56335a48fc91f1d024602851d0a3082e3c042055293877a428c24c52919146229c1e088aa99f3090c1238cf8a51f226443885e111393cd60c28f34a51b090c1248d18a51716e493b429d85aa067a0d7c72d0e920a740d752898b72332a943c7690f1241723abc3850ead29e62b48a7882ff00cc0bf4fc181f63f02912c4732449382e0348e0a894b14fc25241798d9a05e2904c073241145460c29150a05b00cc816417b80f205ea3a3c0f90e8d421e2e99086a0770eb481d4159820205623d0c6c90f41496e2dd925aa3e300e48f851a78b6e469a853c5d1214d46ce2ea91b28c171194305528581b600c402b52838072407a940c24316153ca601c80791e5149fe36685eea4fb0c8c16c4ed9830e3b6293dc0371d9149e62e98e9b830a3a6a93bc1831dd1093e12783b2a4570a241bc82349de316647784f299e5248aa93ac5a715993b0e2208ec2a0cb01cc832417d80e605f2939ce830b220582938c07704191f2e0c387caa45701e42218039245549be2b5852c9e97110c7a5526d85d23e92935ca3b01fe2962934c02b15d5499e017920ca41317549045265859a431a7b5c4251ed549863b287691c461cbc7b392611c7d424619a926282ff42f40bf81e1207208948484e2b899638ac24487810f121c9c3a592611ecd498e017824503ed49861578297033e072c7184e2b899638ac71f41f79e2a0abc14d87430e8a1c9c39a81f703553c560cf81a10396084478a81aaa4bf13f4330525d833e06840ef822aa4b70bec13081c8a12342441d952598b9e453a72fc4cb1cbd495e3e8869e9cef1a5c36b4e758c3239da3e5c6191ce91a5e71187cb05361a5c34151518c324542770c06b1dc1495628b8d329b2f14646cb525385923d440d081e504560d14928c2f720fd493e28b8e0ea49b0b240d0524b851e03b291dc641218e48ea924c24316a9491e30d8e98a48b0e3c1a552438db238a2920c2e91c5148fe1228b22a47b174c776523b8a0e19e27e0c5171f82460291cc24703f947862dc91e0a46f1e34268523580de0fea919c6df23dd447e034911e99e7145c67952318e5a06b2917c5750d8939f62e68e7c96e7308c07f8b72a3fb47f4634522d98da04045c2522b87b205ec1ee4e6380ce398a914cf991ecd489e2a98354859f089c16752178e72485a912c5930b1e11e42968404a41b1b5c36d920ca05b05fc816521d988e03fc5c3516d848a1b6c3968739243905ee0bd844322da43da14ec29d04760cb482251b99e7a1e0e3c191b90f11488e61c80ff16f1482e1148e5282fb05f4905522185c23d6290fc245243b07e47c881aaa43708a40d052198baa083a734c6291cd1485e3a48fe6a42b146c1fc51618c8645843204e3d8ba638f2909c6291d3140b685e902d03c240e40e3819f05020e4429583b2a42314ac6f8520f8baa3bb2906ce230e723f9a7a9cf530535478633091e107b9482e2e89064a41341940bec22902f9481e113920585a20682901c6450c7e0c9483b5201a0ee190a894c5cf225146e639a874b1fcd1a5e34b91b8a3ff0cd419c8ca0a3730abc3224cb3857232ca731c02b237138b61cc85ff215d256e19a85171c5a131c1ee84231cc6256c6fe51fd82022e028fdc36f02b51c5e03787169e9308447a451f980da01ac68851f780da01ac69551f589ba0f728f9c6d9206d1136226843b0b2d47c626f844d07b91c5e70a871702a147be28b87890eea247c26383dd0846383a515c05f145547b60308a92a3731b6c8dc51eb890a06a278ec42b1e3947a612390009beb0cd46fa51e78722099a8efc40b23be101a895c3391a4d097e005800f089e44ac7a6825f019e0e3489b5171a2e206ba8f2c2191e89478e33091e1872a42ba8efc3fd211a428c85c44d789ae0f6a8eec1d5035546060369180a39f473c08191dc8c27) (ReplayFast.packedGroup 6 0x35e62d18645031235e2667c185030e0a041344bbb83a602942d186450312209415a8d789747029400981270b46191440e8189177629fc05285a30c8a074c5f34a7f8312060c0c3886f103e1e8419a807f042e217442a836d06960e8c117481d8b62207405285a3030a2e8c15a8335104a22840a98ccf0c8a3dd453f4ccf8312061c0c280110a9e0e3c1a5836d015629ea5d1c1850312337a40ec5b1014a164c2c585a3030a20745d188ffa25a191240ec0a50b26162c00992f9024d02962d08189030e207499a8f630149106e07e829a814b4d140c48183030e029420d88ff06720cec64a821f1a2d23fe99e93350a924d1c2c5882911a6004c0068011027a4b743ebc39b02dd106e99e93350a924d149a380a50022004c2d19063001a16840c1841b11a620a4040813d0fda4b740b587d70182085c2058cb488374d14052807f0306061c20d8ca1043e333a3ebc0110b42061c69e85172556102c699441b8312060c10b83351959029699e93350a924d1c99d80a5107223640b8c141121d029699a8549268e4cb40b880a5119e050447f417180264cf499a8549268e4d142d190630312060c0c38829106a19fc0b8841b196a1f5c92a8d3c8faf0cd410c8d8482e306240c39328814b4cd42a480a502e21f5c0b893350a924d1c86cd33f11a51f5e33f934282e3029400893350a924d142d1933b265a207431f83250c5a164c2c5800d02e2041c16987a10bc2436433f87d71215436600893470b464cec996881d0c7e0c942c9858b001a23543ebc16b07360ecc36290d9052617d406441718b464cec996881d0c7e0c942c5818903060b5c1cf816e814b4d141b3933d266a15249a385a326764cb440e863f064a18b499c85910b1614d40c48183030e443c3eb871d02aa041c08582d7073e4d244698817027604e44278171014a4ca69948a8e814b004405253498026003400881411cde4b7a9a2d3350a924cf499c882111024d149a3814110ed4d1e0c4818705bd4d1699a881d0b4206240c38f639ec60dac9225341a682345c19c8d4ca6830cd419d8d84a6530cec19a8a9e999f060c0c393412652333a99ed32d0f152076996878b267a20740c48183265a0b74009812306460b641b5839f1d52234c2c5816f268704ec42753418312061c5678a99066e2a2299ec81d1d5220d240ec0130312060c99682dd02460c8c16c836b073e162c40e83230312060c16c836b00260e7c2c5933c903b20a40a3816f10394cfe09e8844a67b0034008813d028205bc96e533ba65a0bc2041c081010621e299cd32d0306061c99bcf7504654cd699683bca667060c0c38232a66300fc097532f86964b7a996c5930b1606240c1912d25f20b72995c5b115954ca610b8d4ca64f06240c183a9075a0b5a992c8390bd220b271ac189030e2ac455b8a991c6a2a22991c9cf14260ba44f2532184fe035a16dc3a9075a0b6a98fc101096a4a4a98ec5bd217244947c1c56d0b2d39e60088e789d1f0614747478181ee1d0c3c08f82a63715641bd815e933b26744dd89c5057226324cec99d13d60aec4c8499d856e0ad44ce4a119422270c15b89e4a63315cc1dc84711f3d468e24b91a309354c5e30e92a389664a4e9498496a0870ef41dd840d20850e961d292a2a54b0e949525293874a4a4a908c3a52421093e1d2824ea5f30e9497c50ab874a42aa94bc3a5252d335e1d28cd6a10b0e9484252a1874a4a82686c3a51a19465e1d2919684bb0e9412e5295874a4a528c9c3a52325428e1d290a2a2870e948a15253874a494a92ec3a524b941961d29064a3bf0e948ef444d874a1132843c3a5210d45be1d2916ea2530e94894512d874a44b2873c3a521cd3c961d28f2484570e9411550e9874a43a2883c3a5220d445e1d29116a13f0e9484f509b874a426a1e6c3a5079942661d29098a12b0e9484a50d7874a435a869c3a521a5411e1d29046a1b70e9486d509d874a427277fc3a51dfd37c61d28df0860f0e941834f9f874a3e7a7e5c3a51f953c4e1d28f129e030e9478047bd874a1ef275dc3a51d75165e1d2859687670e941d95315874a4c4c203840b076a4a541ea531387c64c4620983b8a61f0e9401c807907ae4a54205514d80f24532986c0a122611d86016876120c143c687883d8879f0f3c1dc530b8c4e124a796c4251e594a7e28a83f8a1e316e427250d180f243c26fdc6db1bf5252e01d8ed88f6f090c43843b184b243421d7c02d0db50eae259929e874b0ebc1d583b1074a1edc2d3894a9d3316e474c4ed580c63b52984c62906920ab2980c3491fc5012698080489d93061c7645307805e1b648b453058856493a97ed2fd1c6d4c0e2128e069fc33f8414d53018dd21b4297fcf9325fb37dc7d252fb9c9e3b8297cc4bb097e165a97bc62505514bd619492f3851207ba80fc031203d4bc61c783509fe3187c7f852ef8a9e1312976c1df057e067a855c19f03420774855515da1c219e2352c2c922b9147e35286a90a3e154495f52eb8a0e125a974c1c9006607c2973c1c705060722972c6a50a961cf435352e38a06142424b52c3851e03ba58cc1c3038216649614b1196262c642128b10a10306643224e518d8a394436141198aa60ddc04b815f023200526cbc33f210136364a68d971b19253628b851b1b4110c61e08430928b01d400a49439286253410b8944a5c3)) (q (ReplayFast.packedGroup 6 0x168c009800d0b3a13641ee856d09350ae60c18c0b0b5631da145c1d100364c1a109c185030600fc0208212844311ac2a080d50d3a1f4437d421383d6216209cc111021a1ffa06cc86b10da171442f40a5814a153c2a882210666036414588f1110a022410940d9814a15442a782210666154c09c80d90312060c4109325195212f425f8ccd05722e42145c13901b2060c0c3828b05e218d464f42f18516084c09c80d903060bc431a8ccc85e3088419985a1002202948be854f027203640c48183043a21e425f840f05e10a2e25e80a484270044052854f0aa6088419980ab01b2060c25e84bf0425088605285510a8e03642d185a10312060c0c3869504420a2c236832f0a3632548ff88d288db004c05285470e7a12c42d0801122fa04e406c818903060bc66528b8d057232f2145c013014a151c110873d0962168c2d085510d2a04e406c8189030632b45cb82b919a108862d08011014a45f42a8854701b2168c0c48183030e1a5423688d30ab23a8429a40a585e202920b8c1831969029609c80d9014a168c0098183030e19143c5812704422e4c0b89337051505c611080a50b46191406c8183199a060c05285a30c8a03641108171043a3dd453842219eea05c405280130f16049c09c82210c6a2402183c2b91951088609c80d90306061c31b8839022208cc3188884842729c409c80d90312060c51e82b914d105c62d180a50c8a04e406c80130312060c0c38c95193e0ae41108b8882731e64888813902e2029445980d90b46004c0c18187042619144548127193e2e2434c84a319420c1c64d4213a22202942a38212827312bc3c58ea9095e04e49a3867d014a004c09388251152168c32288b301b2060c0c3855b083e08cc43986310216201c06c80a50b2206140c4818322d6181c44f8309065622c431784f50f5a324c1748caa8c632e4410e8a3c8c0f164409a41399d5204e22acc33b0a6b06240c1818723fe32b209cc0a5027112be05285470aa6084e09c80a5116602942a988250a9e229406c80110306084c43980ab0bd2022453642138022060c0c3823306da084a236c5a30b42060c34a8cb486d3087c207911c851721f4088882081b316bc06c4213814e0a2c11840d98b26162c10992f9042603640b881870b26162c1b4912d17550da610980d902e2164c2c58189030e2e9415d912d1a35084e06c8171042606240c391bd1a2d084e06c8171014a168c0098189030e049c2ac86451a2e0adc6a44171814a004c109817104431e2c0934171814a084c2d1822102e20bc432242218426168c0099293014a084c45481871a6e128c5d44213814a00440c3854f0aa6151c452882502720ccc43980ab01122a2209cc8ad027220920b8c1871a9103663cc80d882431ce438a814e81b3060c0c38121266e029411080d90243048405282210022153c2a38d79066621cc055821726561684008917d093a12bc71a41398282228206cc8a90b4604848888645116605c42c8887301b241cc10b88071162042c31787a081b3029411081710026049c7d388a30b220c9c09c804d0fd211b401f88a90b460484888864511660da429a887320e6085c10988b101b218bc92b86fa8443444405285930b16168c47f9111014a164c2c5818904424be43aa44c189f21302090c17102420a442c9861689830c4c3a886310f7504860528825222205c40c281830442153c09083a9074e07a2110c5a30026062432281270ea904860528825222220e41b2883702e214d400981890c0e048409384c1064e151c41a8221268e20a433f8d85056e37b2110c82d08d220e42d181850022168433e86950d3a0e3c11087d48c0f20dc4168469014a2094888883906ca05c429a85a3030a00442d081890eaa18b432286410d3e151c19487d50c0e1a541c78221a12a0ecc05588210506085c411822114f5181e2a385a1002245f49a38bbb0c0d05c68888170851b0de40c18187051a08c23aac755056a36023aacbb7056e2fb2303cbd317e20cbe28d833b11a505c60528189030e20740b8832f1166209442c836902ea07340e781d30eaa0b7c05288b30d9214d40c281870cfa1a741c787d50fb21eac3ae8241110e09a42f585f70c0e22ba3aac189030e0e8c3bf432f82e22e8c2a3854f0b4200448be881d0312061c19781cd039e074c0c68333110a208443c888102ea0e3c3aa877f87520d2a3aac3650d92164c29a838f0eaa17ac3d488830bee17d4438887b048609042b0846107ea1d743bf842e8f5317ac1b2818908d2181c73287a904821f44438869f0bfe0adc43d83f51ac51d560c281870c2a09a4441887108d2091477943338312061c4aa432f8312061c19783330eaa25561b692448eab00440c480ab15310cce03f8217266621520b8cba30a8e20740b8881f10ba0504434432f856a0adc53f4171839e07342a380a50a6a0644459882511420da43aa832f0b42168c34a8189066605c43648755106a19fc34e89551f9d1d5636481750eaa1f4419d879082e305c441c4d79914205044564bbb8022151c2d0917d014a06244128829106a0ad415d867f1ad6362c28b84af1ae52e8e2d8881d014a2e8c5dd8859103e04444324bbb814a004c09381cd039e074c5dd8d79116604444804d7982ea02942c885350d920da434f87d90eba35e415a82e71152227c085916b100d) (ReplayFast.packedGroup 6 0x15fc2ae8013001a061400881890306202440388011022158440b86c321ca1a1c33e92df10360a5c1bf83590c621a6c64687d903ae1d7204fc183030e0cac1d383ad09ee027c33f4163808a203204fc32b09ee027c3ee853b101e0ca44008325100e0c7c40480bf0cde168c0068185030616740c681630c8a0ed41ec880d008a1a6434f416386520cac27b8801064a201c0c68211013e1f740098011074e18e40928813234a058a31bc75b0c61058e052818302c61ffc09c8081147914ee195832910020c9440380a5002600440c183a7075a103429d8639024a204c31b8719100602a40c68163027228f238cc183030e08c229dc7dd0306061c1d383ad103614ec33fc231100514ee2068011030608440c680850bd202a453644f7813e02fc3378673030a06240c1818706520c9418f832b074e0eb43bb874f10b6216443187e308ce19fc117885506c21e04430808509ee18e443785e914f62a641748acc89ef21640528013024a21940b184f7021a14ec40f89410e3119fe194874f013e1ddc05f8673001a16743bf867f10c11dfe0088183030e0e9c1d6840d0f151d3e3a78777013e02fc33980110306061c192831f074e0eb41d080410fd61dfc3c0878b846202a23c0c00d0b3a19fe23c83f10cfe0f723bfc7e9030a06240c18187045e1f940c68c8d052e0d2c3f6474f8eee027c009832506564b4c327c0bf0cde19cc0c48329064a0c7c18483a70c9e18e43a7885b10b221943ad810d13211d3e0c186310e9e1d6c3c088bd021a265c0e9898c8e9f18c405281850fd2229c3bf88a908ce09ec4c784f7021604bc412870d02c61b8c3a7464f8b46191425981890306193c42d88590ea21d6c2d589ba8eb7060c3c082e90eb6271a3c0c185030626e415a898e8c9f06140c186310f020fc4327858f13ae272c4dc898f139a138415a84cb11551e06052800d0b3a0f747d886348c6306240c186308eef027c05f866f001a06240c1859d06520c9418f83d90776130c7e88781116e217c17887770ea2193c0e989ba8f031e0402380430fc51e062ce800d07b206243bb864f0d3e16ac4f2464f83061dfc327875b056a216c0e989968c9f26344de89c71386270417484cb0c9e1e023bfc183113e21643a882e903a6271a3bbc185030626e42d589ce8eb70ad4174899e8ea306140c493228c6318c44dd473d8696232238bc189030e0d2a178c041008e1fba04fc013064a0cac96980bf0ce6027c1788fd08df70a5c9974631830a0624318469f8312060c4dd8ca307c2329a34cc9c705d226e2318c9c903a62792178c0a509020fc417885968823215c0c68870813f19cc052841108fa165c2be809e86670f046c642bd85d22e120b8c85b008e22da04fc0bf0ce6104423e800d0b3a0e841d6832b01de03b433f83dd07e20e9c1928329261a027c318807f014a165c3168185002216840c481870612033c134856f0d62335c1a68171077618e419982bd115a4a446c642bd8a8a042415e85ab16f919fe05286358aea165a318c0a50b2e201c4008803031a15d4408800d030616741ee881507e220341e08bfe882310441dc45f990f60f0443f44e7905620cc1e0882e88d304340848830882302fc33980a5001a1674240859707e215d41ee433390a6236409d8838817f19bc339862d014a00340c28329064a0c7c1958309074e0eb401f805300b212042cb855d066618e42fc8ee7076a12cc26184e70af218c42088909103621bc2798607025e0694383889d0e3e37bc05f80af10a60e140b34411801a016402983a7075a0d9431a8469101e20442a084610c6e19fc34f84110eee1f5233fc183030e177c2f48e9d0462248231bc0a50306061c03f822f02c6200c04487fe8c6b02940c18187074e0eb447988e90a82118431a869f0faa1ddc208807f045e058c43f8089106518d60c18187074e0eb42ef85e91d3a08c449d446982ee00fc0c28309074e0eb42798607025e1c2c23485410a72151443088eb105a0694885888f01b637ba234c6c90b123a7423488e708ca23b2234c46108d223da318c183030e202445c88c7117e22ec0bb854108c21b241b284f30eb61f4434f85df0bd23a7411889368c5f21a441d814710b917e6052800d00b2014c24085970612216445986c9100e05dc44f855d007e06141da83e7096622942738541115613cc097870b0c0e16240d2846108d2221c45385f9115d181e6088c1f09963052199c67306560ca43378325063e0ccc1de453f9002069440244a590ea027441341719042209440f8835031a05c2199c013024a0294006805900a612042cb8333007e18b40c1818706120e9c1d6853f045e432c1f3860709ce1294454887d102620c4084818d16dd12960c1862f094a2084412818d02722dba317c183100e200c40a8139031a2e547b88b8e8a7f0034029862d061201fc050809f01b637bc0098125007e0614303853f112622f44548813106206940848b708a7f061429f8823104e20940d2813916e114fe29f84a5100e200c09c818d0579181e4328801094a207a189c6330626199a2adc18503120c0a2acc24315f112be2d18013095d154e97c83ba8aa3168c00984ab092d14d607a82b5238d12c645f83c1116d12be28284ff092d128e052800d0b3a0f6c3e3857308db10e42cb446b866a1c5a199c5a30026125c2b5849885e3)))) (q (q (q (ReplayFast.packedGroup 6 0x5d42a290330f21143e14890be89eb0c3c097431389ea0c4a233c17308ce02d42b486fe86570cac2878e828dfb15f40b746fb88f2165a373c47d261910c62b2843088df11bc990454d8dce1534691821f15051b9e6588a6b043a325a34fcd211a461814692454d8432085c553415d8a9a057234dc36b07160eca34cd191212919ce01d85bd21ea072230bc03b0b7a0714825819f033a12961c8921086c7129c2cb434da08e089c95392c125da0eca18fce3b252a4452178c5cf03b7106477f4163894e3a4a04fc4b32541010e0218579013d055628580d788e6165a04fc043014a43848af8596808f0bc40b187dc8087011c02181d701ae0d34021809f014a0034194832506560eb402c850b253a165c30b8185030e0e9c1d683a10d6e0d8c1348155114e22bc44385ed034a306a0aac187030a1adc1348189030605540ed831f034a322c1238b0f056e2c6a18fc183030e08c420841db830a060c0ed8c8f0b52324a0edc5a3002600442d08183034a1ab42ba856f0816225c24d8cb482ab301c084c10903a6379415b8d768213055468540d7808e0d3404f80a5001a06140c48183030e0ca4192831f06560eb41d0889f1176042406b80590a164a742cb81db11861adc13488890bda342c6488155856e3382084c32b063e202445d8325008e0d34021809f014a00340c28183030e0ca418483a7075a0e840aa805300b2142c94e859703b6230c35b8269111204240e983630bda4a0464e4363830e0eb41d081850d6e09a400680110afa033a0edc3ad0c2d055618f8325113e011c021809f0312060c50881d30b522712084c183030e227c461888904fa182c3d787b10e3a1b9c0ed818d10ea08bc050807f094a22e41b181090a8605522bfd01d183114fe45d81a5112113de29f8808808f0d34021809f014a00342ce832b007e43842cb80470afe1f7402284f7101915fe1a680a521c2165c023803f0086027c006859d05e213de33a83f10427137c1ee4047875a0d3401f80ed0426010c04f81850312060c0c3859d06520c7c19583a7074213dc2bf8673008e05c414b873c8ce7004c00680110312061c1d383a10df62022327c5f704d1084e01f834d0086027c052859d064a0cac1d688070426011c3f488a301da142c2bf85968b0f1e9c0b3457f8a1619d48f883f0869b010c192832b0afe0d344038213008e1fa424088a28aff0cac194857f0b0b0034029848100b10d362c2864f09020cac18f83290086161c2ca809f002600340c280110312060c0c383a7074219d427b86ab052e0d343f6804125bd193e2c2832b063e0ca402185870b2a027c0c2818903060e9c1d0867509ee0a5c0c481870ce6011c32788c88ce7004c00680110312061c96f864f8d560d322c2c32b063e0ca40218587013e06140c18187075a0e8413485850c62193c3398699100a20342f680451032120c3ee4699808e0bc444684830bda2382339c811008e236a327c1871916060c0c28631001a004424080c90c9e19c640280410fcd193e123863795fa16c458d463199fe0764648462f816e2c422c3c80902e2010424087ea8b0b14fc0d280470082223424087e68aff075c02140d79392275415b89b88087027c2bf867500860c941948859013e0034195850b00b2035a2bfc671065202940068189030e0cac1d383a10afe161402c84810b2e1ab42b7857d069a18ba2c2c043064a0ca442c809f01ad160e23e858189020ee22bfc32900860c9442c809f001a0cac02980d68ac3165c1bfc47b08fe0ee2175c7e3001a014c43180111076031c05a897481af06240c189a1134a0adc4d9404386520cac4008177064a216418f885b06120e9c1d080d70ac21924021848108fe1f8c435827f0d9a1c5c42e829706fe0d6417540439002217c02192db0fc51586870809f0ce915761748333986e132c61d40d7a1c2027c33a832921c2035c01f865510c602942cb85a30026003400885a10b3a0f7443383f10d5a15bc42f840b10d2126c199453b8fc610a6021885e83af06140c181d7135909ee0c28183017e1d440ebc9a103a6268a05fc1850312060c27b80bf17f204c60ec8c16817f074429d409f813e19cc05f40d7814a3aea05fc0a522be3aea04fc66f0ce602942d1800d0b3a0ca419283a1013e15742cb80bf10c615942b0886710d21b0c3438645091e3ec427040bf8ce6029404f855d0b2e161c2c2857f0cde18b42d1800d0b3a0c9418f8309074202fc44f88a70aca158445588ad0d864394343867d11421914459837f06be123c34d84e10fb20f643ae848104f61fa205fc3a106120cac18f8325065218b433780bf013e075c33980a50aba165c1d3869f01ae18c40c4818711760a5c1a588cc81af02fc18f83290cde027c33980a50aba165c1d0830906560c9431681d70d3e18c42c18581002216840c18187074e0eb42b08637090211e434c864f080e09ec08386fd026201fc386822f0dc6035c0578429016e37bc20889be8c6f027c2b08565063e0ca43378673014a15742cb83a106120cac192862d017e075c34f8013001a16741ec871925a618da38cc5a3118222fc36184e10d0e123c322469f830a06240c18047008213dc33f85610d3212040b888df052e439446446998fd61fdc14b90e50fd919fe46d84810fe514ee0ea82e9199513de64681d103b233720ebc5870b0a) (ReplayFast.packedGroup 6 0x60c1b982d71d9a0b6204ec84d184a23441c085a3001a060c0c3859d07420eb41d38043120e395440a835911560c6419088bf0cc2219c13a80bf06ba0d6c419887f045e0274029827a84eb06140c3827504fa22543278904817f1b2c05f860c86b3395440a8043120e1b2c1d683a1109a30944688381030a06240c383591c920c0c18d86490d56219c134889504ea3ae42e385cb120a42fc46e4e49855e010c4838c2511a2168c0c48e49117d39560218907184a23442d18189063a0c8c45f88ab1c930a5c4818687121232ce32090ec92072344426814712053096426838f0d26240c0c48187027a0d2c1b78832923b24745fc4bc9899630925c5cb8b056a0adc5e44b8b99662e2a3aac00d0b3a0f6c28587549c6b4b6c0634ccd801a00444a98fab11e52e467e58fc68eb306140c481870716200c1a54755814a00342ce91251f060f720aac1550775118e27783c108c648dc3ac45e98bc617a448943078312060c3aa8b91060e333270fc1890306466241cc43d0b2d150e2a085431071050686c8141268537de36686cb122137b62b786949b170e6c0674a73808e075a41bca29006e29ca415c0f92599139e41b84e71056208c41785ed0b92369248dc0b316b524661cc8df0922f15242b585968f371e6c48d8917017224626c0cc5318c2109c57c47098ada1484219859689f71c2427d8ed7025935e62dc84dd07a935261f783bb0a12015269dd0db0826105c86b90d31ce51cfe8bf862b03da404c899873e9a3715ac27485910a5d342e980919722ed334607d8517223d0bce17d82f3076512de25b8124999700e42dc91f4997b174c2948402996b288c10e8b08996310ac7e98892995b002c40c83da9957137421f84330b72165c0aa850707b6002c3fb4ca98c46126a090cee106760482652c5d720c9328660c8c9f8b4e305a64dc5a71831066e1d9822b03c6066a64bc34707651f1e01c87c6992b00c403880db23950a8e01782a29927090c7c9802b1ca9323e37385812585323601d85bd038931ae01480170db50aae31483491cd6003c1554bbb81f23102151d2c91bee0a8a5d5c2e903591e7e216903704921ca43cf85f0974b42741de4ba395322e5e2d38a96972b031c8d480c89727003c98b4b8fa5d207a215dc2b50576310a31dc3750c7514ee28583ba85d704ac29d82ea85230a440f446398c7245ea5c6c24504922b9a318cb890c62274a5c4c1d103a6283a5bdc5550d4d18ee192863b05b12c6e78985271e052a0e2c7859509c51a2e3458ece94ff3c041dc4a7b881a3922538c4130b2d201e2e98f3721fe38ec23988068e7f3f8c33085b30e7d29ae16a8e53053a4bd4321452ba5ce0724295869a94d301e48434a3d89361264508c4d9095a165a4ebc05f0e21275620b8413087e42742dc84d70b2d271e053913f015127162cf86429383166c32142138b72084a4a9c4730902031a4a7c437080d0bc603a82f088db253c2d389528897112c23649bfa07e4c648464535804e14d24dec4cb091126ee26985969373276c2d389d8931b00dc92d49558ad614ba4a0ca0f0b4e285249dc263072a072249bc03b20d5248e0028003066e3f62490c229000a4b641968f52920342cc8d2433f80e23f12152c10307490a867bf825381da164c0af41ff83fe0a841cc92ed04a60ecc1b6869b034107fe0ff82a5036a0672152c1ff07324abc97682a50d8a48bc360858d2356493433d42a585420e6419f81ff12010a861cc92ed054a4abc0ff82a105860ecc480c283033923fe6368c570352319a460cc5b0b4e3162150c2a7055606c415042a59ee60e64976825307660b0c460839925da094c1d982c31fb617fc30f862524ba1b0c2c5858d0ade23fc0d882a5001e03fc88984c51e060ef247fd2ed04a60ecc161819e91d334dc2d68d3a91b703cc5bd48c7831239a20ffc39925da0a041d9822b03fe37c495788c1854e06c485d433f867e0d241d992ed04d122f615f8df091533c9c44948a38ece384470c431f87ba3ec418f489380d24282440c281046121f62b88fb6906b01e482d48318b72137424d849707ba44942b6854721fa165a413c36b232520962b684710b2d207611283b3071e0e64107481b85060eb41d185d5213120662b98f9e902f141c92f480f876a41ea406c49d081a3f02403c5d3225a0ed4293840890070e7c1d482668fff019c91c47f78c46126424b851d09aa165a3eec00b001212d4730859f08120eec1da8499092a167c85144a59f5a10b4799906085470914815429f86320bfc1cf82d8837b0a7c1518fdc837706ec0de84a48fb331ac2d68c668fab0c9c0f7455788f20fc204cc7790aae41ac0d0809906e605823e8c5d30c363a523ddc07b210d1ec68ce81248f5f0ea41d682d88f5b037c05347ab896a45d23d4d02302451e9e94b84988f43140c091479981c6031a3c8c3dd224a3aea3c5c52909311e0649183bc8dfb0e6c37e477f86360eca305c6c90702401a218c4630861161e30580b9070e161a3bbc3850ad2059a136ceaf05020e7c136475d869e0b7c1c5820a857b0af45b8475b87321b0a3a7c4ad07791cf61748f8c8e3b11042e793130b6a12b425393150b2e002426c8ec28e0316d42d28e79001a44a21c4c389212913ae275870108dd0e961d28ff08e330ca41d94717a06201bc70f470d86da0ecc1a382348a8b)) (q (ReplayFast.packedGroup 6 0x1b2c15d812f0b42004434991230b460e3c0e8859d001a449429b82b90d56198413792e106360c742c281311076218c53c885685771a4c1c7868903a204bc22f809d0312061c427890d121e05cc2b386cb09e20aec47585410b121b84838901711590aee04e8693109e159c486812f0b420044891838f03a21674006912508e211e423d847d11ea0aec06381cf0d56360215dc84f11ea237c48582bb112d0b96273881e85af214c48a88e511f6244c44e82bb8b8a161a0ebc5670aca212a0e8c59d001a04bc892809d0026074424290a91f8e144434386930c92117c0c281890306061c33e81d70576322c6088c13128e303c5fc84c9099a01bc7dc80f9032a0cd438a88d90a8a053a15dc2e9052706240c18f4e83af06240c28303001a00440c38843116a075c45d902508ee22243f580c5051702cc8c541d790860e040c28189030e075c8c580b90515075e4218567001a0044057895302ce22dc39084ef07821e3c26741d18c9206240c283030b3a00340979125013a00440c181870c0e157442181d109962f240eb88bb0526031c06f854d046621d2149c185030e2bac121828b816a22243f58399050f0a1413341d783120614181800d0022409423b8889018a090c57541d1830a181c0c48303001a00440c38c291896074445b83c11176409423b8889018a090c57741d1908600340088953090211cc57787eb016a22ea097c12f050e330c006859d050e0f6c009809d014a168c0c285970d5a15bc24d8607014a165c35682b90026168c05285970ade126c75d800d0b3a0a1c1ed81d1013a06242ae88bb0022029475d800d0b2e1ad435881cf019e16842b78cd70b3a0a1c1ed81d10312356417481d6850f04bc00681d1013a02940c280110b42167428682930f22165c75d86ad0ade1ad43588cd7039e033c14388431176222405c81d716210a1e0c281890c0e157415c41d7814a165c75d81d684eb31b41748c3a83af22ec421800d0022061c35a86b1039e222406780b9171a2bd20e7c00d030a00440c3826904d60a14063412f83a202942d1859d025e073c3568597102e14ea0e7c04322b904be04e81d10b4606140c48183030e167433081cf025e07ac42d883b10da20041c284f10c960c444da8c451866307c60581d70e0e1ee40968667020e0ad431682dd10b1075e2b3871f0f1a059c2688067048603e4145412f830a060c48e859d0b460744330812f18ee073c2d58274825f00fc0e7859d0b460744330809d03120a1c14982bb06660ba44218809118a216c2b384f3062e04bc0278f0703ad0aee052800d0b3a0fac3c8429380263f1c2578fca850f07440e78275013a004c00685a3030a06240c1859d07b6016402a828f03d20c841438c37187a132c61d8fc70d0e19042d48c42850f003400882e91086202446288b7113e0ad415b87950b8a230c95985f70bea222406788bb0172463a13ac03f0b3a168c330809d002600340c281890306302c5fe8c0305d2210c40488c510b6159c2798317025e19943838c090e3e075c147804f03d20f6c1908f710c8230043438fc683af210c00681850022061c3f5910311120e648128283018e099a0e7c59d0b460744330809d001a00440c48183030e072c098805300b2075c0e78c0b17fa2fec60182e9118a171c461829321e617d42fb8889019e090c57141cf839600340988059007e16742d186610312060c0e981cf18ee30f41748809118a13cc097870f0f8619ac31682b7113e0b7414383eb095e09d46264287814a168c006859d0f22313498f8275899631920ebc013001a027405281850b3a075c3c885970c0e15bc7e341d7830a0fac257860683a302940c28189030e0e5413a83ad0612010c18d8319063a0c0c32486ad0d56165c134800d0c2a0a1c09883ef00b104c60c282bb03ae074409842bb830a060c0eb8bf903aa300a143c1850306061c42b828717f6301c1228bf8850f200442c886d0b46004c0c4828701b21414092864310ca0aec3198b82850f30f415a84fa84eb0e5497041d9830a060c13a81d503b22bf213dc243048e33fa13ac18503062c1c0e88b14839b09d40c28189039a2c3a13ac1850312090c1238ce0842b06240c38215191508be0068011045d05e60c2818702f209a2117c0e3018908569468b1c839b091459b417981ce00340c28011030e09ac141895300ad027604e81cd0d5e4b8445f86ab109a30944688381030a06240c18187045e308c5fe8c0f1882091444a8269199e0a0c142828710fe219c3fa89050432085418681d302f108be2ce85a3039a027435792e10cc222fc61288d1109a06240c181870cfa0a5c455863b12120cd409d8c8b10660b8c0b9818903060dcc16b82d90766047c316827111fa14f430541cd984a23440c28189060622fc0e68335030e322c1748c32839b3094117890712061a1c468890906be1b243aa85110312061418188bf013a21341c081730306061c6228c2317fa303c61b82e504f609d438f875304e207340f4886684f706140c380af048622541cc902504ce0a1447980b50fe909d60c48185181e00bc6228303117e213405285a300262ba43bb88f31c86333475d92eb187508be331809d184a234442689030d0e09d411789090cc6168c0c48cb3115509d60c48185060622fc468884d052e22ac117c0bf027620ca05fc5a30312) (ReplayFast.packedGroup 6 0x61c2ce829101aa11d423880c722b6180417584710b3a1684300818503061344144818d03d1035699984c9052202942cb845f00fe0d7c02080110306061c33e80a706ee08c413883ad05120a0427782eb017e139c0068011018a168c3208109027a035411088ef114a171c21440d59bee214448887f9115e244c0b98387062a03541b291488443168c3208221116622c42ef85c716b1088621485c70ff6088448a44298312060c5998b07056e2d7209ec887113222743f38221111d04262d18641014a04f4084846305a63c044438899113a223c44d888d050a15042ef84c0821302942148f01021113be0088183266613240c380a706ee08c414080a50b2e01042d0859d0c021aac21cc43909d1139e41d87e310ae21bc430886b10b202cc110c3650bbe088223ac04109fe11d2268c429099f003402b8011018a118c266885710d617b443144cd850a10f2264c575008111d602080a508f218d2236c13d10961fcc059889088d321143f680b31115118e09e82d311210a2e5b585b1161504260c281890306229c1458109198d10f60ec89828853003402b8185030610a41428631198d10a60068011018a20ec3f1885701b2246a1f5c59507d2138a143c185030e0a1a1c0c3a7171d0df632a84e886bf0e6c89b8040819b4c44066435d88ea11ec2034357808642c2199ceb50b2d0cae46285cb116d020e0c38183046606145198a8b01061edc53e430d830629b42d58abe85d7195436342e59716356c77c8ca280831bf402042d3830e09241238c8a808f011c3f18429100104e609c846910250aee0c4818324f90a460c181870e35020e0c1818714de2a2c10c8ac8810302040418878851723e42e388f6850b0a1448885c911c50a162e385cb11c105e62e387c081070204041882081030a140408178850b1f7c042882c845f060c0c3894308d9079e137818911ee230c46a88af052e35620bcc0830fe102262f481788107020c04487e483af06140c1828f009a079a0e8c0850bc614ca0c6c00d030a060c193805503d505e644185df110904be0c181870fea1f943f987ef07821532073c43d001a00442d0859d0192120c3004041825e16541428043008219e204ec00d030a00440c181870506079c3cc826680830a14021859d001a04bc892809d030a061c35786ab0cae0a4402080e702f20a0c134417988ee11cc238845f0026003400885a10312061c33e82d704de448c343869302f22144424885325ba177c61f8335185905e60c681d102f2222c059817482f3159c0b98189030e462c059888d111e2274277835f02f107460c4818711aa0a2c44c418d8ace05cc3f887ef0ffa1fb4277835f0ff205e62a086cd0bbe40cc34e4175830a061c0bc40e7830a061c0e782d701ce212c44888f70d9a09dc0ba87f3016605e65738ae5048a2bd20bac8bb11220e0c0b9818301a20a3c33f81f1076613bc01f804d06ae204427a830f0fb5039e0e782d703061674073813d051e2e3a09ec18d107e02dc3f040e7830a00442d0818715d62b9457a83c1084a2e34576888d08f2101a020c12f0b3a003489282850d5e1aac32b8291030a00442d08183008205e411780e700ae11cc23c82eb080e0ccc186813d02ea063457181d315e1063605c80b50fcd05d6609842715c904f60c287f3112214fc0598ae481cf0a14097809d0b3a003489286ab0cae1abc14880410b0a39bc0bc822f008607442ca85a3030a060c0c3848108fa11dc07380e503ae0ecc33d86a305a61914119811d06fa0b94349817505760ccc1869291027a0f042fc853f031a2fe209ec13d11bd0c360c2818318222ffc0e98c4c8577217c435886310c21b342a1846280830cac2c1800d030a00442d081870576254c239847904d6101c175835906ba0c3402086710fe617b43fc430d830a268c4d3830d13510d760c284f70f362b921acc1850306306c5c48c0685d706140c3826b10761f8c435886310ae17b405a8af4857729cc7d582ea8523061400885a108ea11ec241847f039e101c148832b05760bac02389a3134e26a44d8830d884a14fa175c2eb10010aee02182ba8523010c0c2818305220c32199c18500221684421883f034a0ccc240847308f21f8442584070c5d0cce42881871916061442385c904f62c52186c00d090611fc02b42bb830a060c148428583a204bc2c7800d030a00440c1828512a60b5c1cc830d0d5610f42fb80c701c631dc09881eb01b10a160e881850306061c15d839904d6099c35585ff05060a146058c1f15f231dc0e9883b10c602d43f142bb857607440c48187066630cc622835d066a222a199c2bb025e168c0c3859d0d5e1aac33092e106360c742c2813110ba215c1998c8b171a30ba199c33503990aee0e8812f0b4616741c7833305760d6444d835d0cc24b8418d831d10da1614098435d830a061c6198559183d0d663ac8333825e00441c7800d0b1e254c16b830d087a38d2186c5a3030a06240c3859d0d8e09a4304866085af003400880c508ee033a15dc1d1030a061c15d826b0d560ae215dc09d0576157c09785a100221a4c89185a3071e1a240e8859d001a44942c7845f061a0ccc238847908f6180416b86c70a721984970831b063a1614098880101b24132199c4f10d96157c47888490572223c29c81730d560e1c13786ff0172239a186c09d09e2))) (q (q (ReplayFast.packedGroup 6 0x36420b8c42d084e371a0b0c183030e04e4584413185ae21c40068183030e167409890b508f2224423683d902722c2c5828425160504e609c8b1f04322d0209cc13904322c9c2128b20827346245b14131830a060c1dc83ed03d5046e07281850306061c141811b04d104b67808faa82370e840f440e586be010405285750d661aac0728596811313f43d0404d86be1324044804d0082029435986ab06ee03962d0859d0b2a0394307828308721802072c595014a00340c280110b42061c08d84a309d10226020818303120034009835f01120b7407285a30b420b641ba8e1f0d2a0134355812d0a060e7c26487af014a06140088187023604e2096d0750f61039604484c90312060c16e810701ca1ebc02680d506be0104052800d030a00442d0818707420c2402183230d56441c08d8161025a21d442d832b101205c40c789c2825b05cc06a83850262217c42a886d100213e4365812d0e1e07341ce836706b621bc344885c839b09e4139886b0bee215a0b0c1311075046e78084ff0502165c27480c708fe099c8674089808215d4020811b09fe0294780804d0bd603541af800d030a00442d08189030e16742cb828108be11e44a9847f0d56180435988031bde1aa417f867702c20734044884910f222e447788ed11e221840b9838506c217843da40898b46022498f8306839b210443987e9115e229c45280b503a105860528041023613fc2cb804d0d5600342ce8fdf2209046e08d83ba8273013402084a30d5613a208dc04d008213f425186ab099213a2026c04121f20132072c041030a06240c1865f053d02ae0c2818705a628941228a26809b02ac020804d014a29fa06ccc9d04863242066c21f042e351a059c83d01661f92055c041014a0134780857308e20cca026c35f009a0e640e74081830a060c0c381cd161501361af804d01024294236408180220d7c00680cf01aa06240c1818702360204008835f001a033c14880ab066a060c0c380cc8157060c0c3888b01560914066cb290b622bfa055c185030618da026c08100220d7c00680cf01aa060c02680ab02720334145818701b2039443d8891117607d414b8c8b114e06941908862827300441af800d019e03540c48183030e046e580811d163a21c410c8b34819b020402680ab00220d7c00680cf01aa06240c180cd01b2039442588bb052e229c09d82d906e620ba072cdf701ca21444888883118622640b98569070a0c441ad82730e4903960c481830bda21c441f888906b609e42b482970eae221c40282dd023604ec41140d991aa222c2f688cc819b060c0c38b2716162dac3a38b6281570d5c020404d80820d5c17580a50d520d7c02080d501020294264846d05020bac06c828f0b3a06140c181e906420d94006801303d601341ec8011019e131c2d185a10d2a14440558f9f08fa0394066840702c24b140f3823102720c1c3028b8b1c162f52055c59d001a029414083d91f3e029423e80e502c202aa06cc59d001a0f64142846d0022033c2d181890306036413d836505760b743d79135263e2a0a175c59d001a0294020808109920d7c236828107b2004406780d50b4616840c1839f07520e9c1a5837506e61a541758b8f01b202ac23e89170a0644d2055c0110b42060c0c38407015608c418a82d310e22244216854c862b060c0c3831486970294020808109920d7c2368281050a03541b28357074e0ea40c1859d171e036413d428189fe12042cb427b830a061c14082d304f634fa140c1890306222c2088297194d0206008835f001a033c06a80410312060c0c3859d05020d642648381071e1a24175834b07520e9c1b5836f015602047888b8f01b20fac1b282d3251e104466243eb885204f44434081802202ac00680cf0312060c0c3846d010228a451a8a23144e1d1c5184381802200340678183070202ac954846d010228d42d88a228703029400980110312061c1b78eb3069605841d080a91c3e120c2cb84fd22f10d66264828106be0104052835906ef43542cb43598312060c0c3859d08fa11e423d838f05d60d2c26783a907010a061ac800d050200441af80cf00820a44236847d09923e7a1b2c887114e02e4420435985020ee218acde51a7e331c3a38de2850303541af831507520dbc23a8280862b06240c392448523060c14542818022003406780ab1e2211b40408a3281ab010405280d5050213fc2408634850b210c45d80b911110a0699980d501420ee2118c1891ab20474448422190c602e441d40d58082435406a42158b2a3e7a06cc28501b1073657f824515f904760e6821481ab03541bc8183030e04741448230823b0a0406a8221051a4ccc1bc835f0212003402b8053008202942d18013002215d4343859708f2029c0af83eb023a1262146c041014a3c042b98fab0b2d0a0611080d506f20a34999821106be010405285a3002600340c280110b42061c2ce829104e2456c30086ab1e021a1c75d8057094611c478b80a70932057c31c811d050a1334023875113b24bfc4e74271818e114441c422181aa0d7c41d86890d0e21740a38868827b06140c38b15247e2d6a06ad333014a00440c181870992165c06a847b233e029c1bb8230821306140c38011001a031c135818306b2118c0ec843d12ee074c4bc40d5814a13242cb835f008200340c280110b42) (ReplayFast.packedGroup 6 0x16d42ca84790d5613941ea41e9888216d41ec85cf03d21a3c20186b121391236007800b225102ae0208e3c8107020c51380ab15fd121e2da84410b9e002498a448383ba077c1d9448183ba077c92e847f85a20eca176c94705d911d630d86a30c8111be1dd92ef077111b6144871888cf06740cf8211055e248a0d7c2e9035d118e8be85050b2d0936126825b1be21a6c938423984720822070c3b3222e00c403b80e12395074e01d81d288bf01a436d444f884635e221ec629055a1a542e690f88873040c28f83751b2d10a671b8f691f491046174833725f9100607e83fd89964a1a154c0410c410a2e14582a887d7140c48b43e98b2a163c8788a82879f02847f5439d89fe138a1c6c0670486385c3684091881e054c00e8090863f002c00784191c7643fc18f8ef71dde0f3c87e83e3088610fc9138596863f002c792859908020c7a198c05f003a054c24f84a1071a3df436b8007090e1c4c3758711029a02341988466871b017c1c4c01d1d590e060078e3b21fe3cdc1bbd17d0a0a0dce223859686df38ec20c849122c50dae25484d509250da60058359001e0f64109909d0b2e3aa420243678ba63ac21b2c21d1ec10d861f284d307b50d7e222859686bb1be4824435b80da2c4a195c32b15ca009c4ba432b80560caa1acc3e509ad0d5e193910c86970d2c6b9851b1abd0d2e28b85191ad50cce1d18300865700944d14315803a1b5a186c42b260a0c2e78d8ea6860f103c00e821685ff14448a642eba4663b8216cc00b001e036c64a838d01890aee17990e6853f01bc8ec41298ef204a2106c75d04190a4628e8596851b01a41248f1c851714ac156425d8a0a0972142c5491e0614ba0e9c54721fa074a13dc03b0b7a09e681a83e704e620641ec4273a2be3ec2133c5bd12b5097e03a8806824301ac09042318b6e24ea117c2271039088621588a8843f110c98742198072097a10bc0fb22e5083e07d91b083eb01b490a41e98ba61c020f3c0670949074e01d931c83a33d947bc418d81f6236a0b0c6270f1504f60338fac827301bc0fc41318b6a3f7a042c5b7010904b622787c6823b1524412411b8b7247c2084c0fd1c5503962ba866081b31204027924a8167002c00780cf018e02cc96d8f6e81ab175c79b40b38016003c4a98f7a810b002c00791a704b20ec42e881c5236a0e241074081804e477202bc40f00c61454710404d8ada0ff2020c04121aa036402080a50c6a00342ce828d0b1e015c020804d0d56020423c8fdf1f924412040c28d0b1e015c355859d009a010400680b280af020404280d506be029400681850022061c2cb80e508f211f402b80c7021209ac42b40e5801a00440728953077103962d08011080e00340c281870b3a09ac4388891111e22642f18fb102c1036605284c90ac102ce1ec8fd109c1020e65a8217043228c2040c041014a16842ce823b051a02042ba85610c01020602080a50c6a00441af823b001a0a3406780830102021406a81870b3a163c059847b08f211f41ec805702122154431886b015604e42f6916f146502ce00885a1080e02cc2c080a88167020411d818503a202cc122813d019b169c58b40b38306061c57f8b21164a0da4513408384760d7c02080a5010615d42cb812d0b421674300848308d9020e16980d5008202940068185002216840418243016615cc2b5908519e2039468284df09b20ae48f58cf88167020c12180d905a603541af80a5030a165c6828219107a02cc05c847710f5020e06c82d3015e08ec04280d506be029400881870992165c08d847708e202a405980cd0105046e0c38c8b01b20b4c11081d31a7d021602085750109039606c8185048634146788ce90432109c43d4085823608ec072835f0082131c0528013030a00442d081870b2e0b5c08e8085210e4214288818d010204c40f385af1649079e12285af162d04c65b18b2702622d520c6c0130022421c08e823b009a01042638185030e0b4c06c818d191634e401580651d8a007c4038082831b090c67c8d05026303f42468ec123c9036616981850306061c06c4085814a165c020812d010902ae10b821f16490216098835f023608ec052859705ae03540728041002206341ef828108f211b4054808103a202ac2f6887b0cfe021447341d196c62d341b48082831f09145b1418d81ca0d7c08d80a50b2e010402680d5026206340c741cd8752057a0c6c59d001a0f6413b86cd047602942cb82d7030a060c0c383b9083a3c2c23e846d045e02040f5818d027200fc02a81e910961fcc2378f05264e0e1c37188bb114e0c2c1b086ce831f08ec16b883d10f602e42f680810b5e2d8a098c35f023602942cb80d501ca0104098818f039a143c1dc41cd84760b5c0528851110629fc00681850306061c2ce88f70172020409c83d907d207aa0c7c23b05ae00340c3859d216a11ec23c847d11ee220c1ec846d02720202098c0a50b2e010420980a50022168453f84068237035402080a5002600442d0811b0262421c84285270b2e063c1ae8898831f02942cb80110b424214438818f1122209423b888f0fce02a42f180850619063e0528597001a00442d0859d0846101c23c83d909c504c6020857501aa046c43880e506be0294006859d0b2e0b5c098848108fa120c23b888f113222441ec85e302c305840b88dad0856)) (q (ReplayFast.packedGroup 6 0xb7c0c28303017e234c45a88d10c0e09d4174810d8a32322205cc00d013a011c052859d1d8610cc8a18f8b0b2d027602080471c5a02e404e810d011102760238041014a168c009809d234626ec22a410d808e15b4020818703120b7c05f888b11a60af41218aed0a362bea05cd15f008d02d602080a5002216842c7852d224502762d180132159011e05f80470082061c0c482df002216840c188cd013a101c20580b5111604340a0812f082a02e42ef4141813a00442d0856f081504be02080a50b46004c29692e30b2d02e6108800d0b3a0f7400885a1080e060c0c3841508fa11e405c812e821b060c0c383eb082a11f411987ed10ee02e605b8082816b1684008809d0816101c020818703120b7c4668047030a060c401888110ee004c0088041030e062416f800d10fa4b7405285a3030615bc1cc852d050e4b8c3f6916f016a020a04ec041014a085400980110082061c0c482df001a05ac96e88cd008e02940c1859d11a60434281857520da165c04e888b0172050435f86c50caa0e841d181d907ea232c23d847d08f22e3c26841d9830a061c2b58b4c8283029428185970b4216741bf8600813b15d40098011001a4b744668041030a061c1358def0bee1d6c1cc85eb11aa1954143809d11ae05043f6410d8026168c24d810c8283217405a81d90b8e13aa023c0470082061c0c482df014a07ac05f814111a608562b7852e8283004c0088041030e062416f8215001a4b744668141111602e416e8b2b0a362c8216ec041030e062416f88cd0026004410a800d25ba050444580b90a220b741978aec85bb233444580b900822bea0a0c5110082061c0c482df042a02942d1818510060504414931f02bd0af60208187184e146c61a4297830a06240c3860923cd08562d18013231a422424d41eb808e04360208531030e062416f80bf11a6043428d851918ad0436631851718dd02fe0208293030e02fc19c8c34817f0cd41494089808214c4149818703120b7c0c28ceb19160cd446940478082029400885a10816011c2464059830a306a023c5a10022102c203852309921684008840b0a46101c02080a5002600340c281830b3a1654257816d008e154404484ab0f52049426a850102ae4ab402a92e5017e12440f586111bde1342023c5a10022102c02085a30026011c25484970a02190c31f83750a95011e0c3859d001a12bc1ec8189008204342998595052606140c182dd042a4a4414b82bd0c120e5417e831b00b244d4023899c857b12c445d42158b4200442058523095e0852086c59d001a12bc1ec85a10022102c1498041030e062416f8013030a060c46492df119a178416e82e511420f04468848f09aa233c181810d057a22d22f0c595052601040c3818905be168c00981850952125c2c188cf0a020c0c31f88b526360af408588288bbf08cc43b45cb877200442d0847308c517262d18013002216843d3849a8adb0104052856d0a5d0b960c1818905ba01040c382df0a660b944504081805e0f8472680808b8b091c6fd458b87f23a0475e43cb805a0f2a251c087029d0976256825d094516261bc82350a96458a1bdc37b2561161e7f783b88b0b12e471d45838c461fdc291849886bf10d41af458186720a6a2a1c075096a160c2a18581138d160e25681ed14fe445221bc4731d750dce21b83728af70ee41de902d0a0a0fc22b5c56b0492091c66a456b962609145904403876e100a2b0c0c50af6114a0e9c62b0206074a262c58b0b1a13122afc59b0b3e1802251c5b91952002c3c843b7894e0f941db44038abe4c4c201843f0945157e28785990b3e0ef425384ad07720f8c2a18597093610fc00583dc8a83150487b44718c4616e42388e6d09260ed4656455d9b8216a46e643638a9e0d8a2accfcb261515362cd853b0cf20e9c19290ea8a77166c4e0853b0c7d151e01c83d68a8b062476d4543894e0a4229fcf4b0a8616642b8853e8a8720d42a0c5991e9514fe0598f288a7b41a43538375034114ce299912b1a1d14ce299833b1ab914ee1ba86a685b70b6c1b8c3710469125625a8101092914e6259861d092514de2dc86231956478a299c339066a349a295d20316f60e9c1ba92008a1f136426984c90a56136426984c914220ef2201d3130522100a1e9c075063e143c00a83d321fd14ae1f183b88a3b0a2477e450f883201d42d080a5080e3c0487f44fb863e251227bd1110d4d13d625a8fb289e7187490185551f9113c6270859689df12cc7e484e10df60eea273c41d0771138e1d4828920a513862568f7489af0f8c1dd417b8ba64c4c01c8079106a110c0bd821f0ad63cdc7d980ee899f0fb42cb40d7899212b465e80d7077113365c98fc921463f42077cb9501de3dbc1d1872a8993105c53844c1a16e1c248b144a580f2253a251c74f0b2d1286216876720c1127e311931e83a716f424b81d30935121e39786df085111061f38f0a87ab08747a242918a460a420f4c4410b6a173c0f49313090e002488984070a46147484e859709a60f52243c71d088216d41ec8ec3093e0ef20f4c4410b6a121c0f4911300120f64761849f8aea4272248c75b0d8618041d1900a83d3121c2a481e9091b15bc29644878882173c20181e9080e0024761856b257907a6220848d03d200248438e710a42149c2e784070922165c2438f8a8923) (q (ReplayFast.packedGroup 6 0x43fc71d8f3722ae0dda070c0e1222e0d1c90c431d887e0c4e2938e72862337446ea91451a690c3e0188014861314a42e982fc860703e40798b7485fb133429c4043801e420c891841700860eec851849285db38947ce42e59c2248d216fc5c30be10b762598fb285af142c1f842d3884a391424e83c4857b00dc0eb41bd8baa10e48bb81bd26010ae6896863e824b049415bc6230b221634297836a856b188c1b5866d0d150ac626e86231cda125c2b79020852f13741b083db224a0f747e584710e9e10da023c04700a9060e0c187d2852701bc3c28ebc850f449c8e9400d801a39f2140c00d09f509f60068f4284f300341b34277801a3efa13ac00d24b1026e006809a8433003410c4273801a407a08cc00d0231092e0068f38847f003493d4233801a4a0a10ac00d229d07c60068e0083d7003477441d9801a3ac20ebc00d1bfd00560068014839f00342d241a7820606962599299075613cc4aa4195806a09e2062c0c501cd06460c88f8c8313040c18141879e561ca20c1c511030506161ef92848307131c0f641798056117a09bc2d51ca63c2c09b812881cb16ec33080e515060e747cf405185aa394c7858051025105d62dc83e7006a05d20bbc5b9001605d61ed827309be3e7a0aad26102a904a626181290779055608481419f363ff2097cfbb1f363ab2095c2e91f1a1b6c157872d033e072c5d5412589663f242ab83ba823b027c5c9854481cf027c29c8fc906c204741ee40c589ba136426984b309e6135c2cb40c18056490a05fd17f21363f6a05cc00d128902d62938521077602961f784ce813b018c1c440898d22396a041c4b31f920eec20683df260501661ef8fd080ab459c02a40478a12141402a40438842129c2e98cd6808345640208dc1084e3692020c42d0856363a009c3371fc100461748c60801b00342d58010801b003414980410306061c8ff4011801a0a4c19a800d052601040c383391a8900360238041030e062416f800d0022016405c801311aa17d437e80ce802701040c3818905be02742ce85a3016a029402c86b7008e02e40738597102e233c27688b511160e0c32480af0026003400885a10c0609dc30084490ada234c24c8089034a217405f87ed01820a3c96e856302ce020c390804306421b8446b8313114102fe02c80470172027435c800d002203448e540b98172027402c86b70fad02e6020818703120b7c02c85ff119a02e44688565013a1adc2d180b50d72394445a85eb008e02bc0528013001a004496e838502ce1c8c3be84311192142c4a98596817301040c3818905be01642ff88cd0bee235423286cd013a1adc05a88b50c9217ac02380af014a004c00680110caa235c18880b925ba031c0b985690502232433484f90f721f0c3bd86e5085e0fcc289852f11a502e604e80590d7244da05ac0b500b201040c3818905be02e471685f5111609dc46a40b9813a016435c80b5008e01040c3818905be00340c280110dfa0bf4067831b0bee217413e88d4816b1bf404e80590d724b8400980110082061c0c482df001a4b7404e865711ae1b2c83688d10c9201642f58047015e0a4c184831d06320c6c96f88a110ba02d41c3888b0bfe17dc46688d508ca05e205ac56702e6059c390871f0e161d4c1598792813b010488d82930082061c0c482df014a168c009800d030a167404e875b0b1a15d42b7879111a2156c24d88b50c0e0ba415c409d8082061c0c482df0026004400692dd00b2011c052888b019e031416b844908a217d475d856d21ba1b0c46a84ed11a60e841d182770ac6020e020818703120b7c45a888b070e01642f58047015e0a4c009800d0022060c0b387210e461c2c3a0824b05c6069442e81d703e24cc496f40598082020c35f808300b2011c020800d002215f43608399019d020e02c8047001a0044041857d0d76073c067408380b2011c020800d00221b148c28d8a80b301640238041014a020c04e8e2d0af242bc1cd82d7025e165a04ec0410af21afa041c04100b2168c2ce83950ab6478c02192e080b315d4020818703120b7c02c91851115016602c8047001a08ec008906f019e020c27e80a51e020eea02cc23b008e01040c3818905be0164405850301060e6c89b4083814a003400880cf05ae15cc2cb40598082061c0c482df116a0e0c2638293008206140c1818700b2322c6108bf9183603e411f809d05361d242d88787183a3cec0418c14813b060c0c28bf9061e05dc0958293002600442d082af056e0ad41588c1d16e20bb404e81250c92022483a9296813b060c0c28bf900260abc15a84b716e101662638183030e069c02c824517f616c46188083030e010461a818905be0294614851924de234a041c5a300264a8a02cc2930082168c0c48183030e32146038bbb185e01ac0ca87870db63cec0108c69263e2e02023c041030e062416f8185017e011c135888b02ea0b4c05a8c1a808f011c05280591e02027421a881880b302fc0c38185008e0274041844504d601040c482df111605d41698059016b090c6174083813a011c02085a30026020c2e48497009a172a041c1850312011c0b680a5013a02d42cb80b9025e182414b85a1002201042968409030e0b7c0c180bf083245941198469010621da097c0a50b46167440b81550cc102e605280410a5a02e414981870312) (ReplayFast.packedGroup 6 0x9740788e6d0a2208820dec49f04ba03d45c0419181ce02640c88c41085609242f987a31c2212442068c3f0b5a3f24621419181ce003404c81d30c3a064407892a2832301a4015845f0dba1cb43ba8fc9032210342488c8281cf16d419e84dd06b630fc07381bc86b70cf4034809900560d6c24f825d01ea10da1adc069013200ac24f852104b90cf60c3828b030e074a177c0bd024d074e07c8099001a00ac22f80690e5a11940c8c73d1f322eaa09fce631f220d1a060cbb70b4e2ed205ec19f20360682006c39d15c600341ce8c070322030404c839d085602f45fd810300d2189c2ea93090692342c1708073027d064604c802b001a0e745fe8c07225e10ac12487a50be5003600680c18182040c0c883f30561069e08182b0832303041f981a703a5061e2da80c48183074c06085b909ba039a060cf4f03a60304203861d013216ac5af82dd263e0ba44c191a10a6a2b62060c1d30132061c06285b50b5601a430e8c0b180e0ba498f80c101ea2dba0c3c099077e0bbc0c88e67030e0faa0c8c069005631dc07c819085df03140e94187885609240c39240851730fc0dec5ad188504c62d584ec813306f42de80c5013218ac0de81d3007616f4081828b05ea04c47c484830c2d074e2e483c4826304c40de8099007618ac2de810305160bbc17a83f303a6156c162d2a707660b0c19e8fda83a717242a84131813206f401d81d309a6040c3158131147a15b448b83bc847316a45f641bd81320d6c0de81030ad239b4288802302461374809856b094e16845c88f3107c6113a0dec3b7037a2b9460d857f181906f61ad80990baa08e41ad8099076e06f211cc10322ee4c241a48d0b05920b143b9807304710ede04c85b5118e0d6e04c810307e60ac404c8c1707e6169c0d38d0682470fcc1ad40998bc2178c1db8123060603c42e2803b0b7a06541b080988247178461e40999d1a12d482a8e830132048a2f1cc0f0bc303e41dbc3b70b7a178406285c98b4e17222f0c5bd018a405463845df8b5a35022e5c5a7166917262d48c7c88b315e42fd84588b8f16b45ac45c58b562ff22d7c5a9136516962d68de8876f1694066c0cd1629097631184dd0b7209742888ca90926002c87e84ad0f21097636e877509ba3cc41fc8423081a35e41de83b707c609722d2cc170b4a24742d78c1700d21b743ba85b11e12169c2e245b18b62305a2d7c5af182e16962d285b08b5f01a436e87750b5e16c406285b500d20fcc7e4840d092233cc1fc45c59a0a3f2420684908b63169c683459d8e921ce42ce45af80d21b743ba85af1a0203147e485b5081a124467f45af8b5a33f22d2c2dd0655168e21586d28b4303cc5b8459d866e3d5a2c4c59f20c90d6e034835a81af129c06b453783d214da222c05d08890e1601583848afb41a42c4415581fa0552271c28f09c513ce25984f28123017c04843698b720da2133c03b04cd0ad625482b486fb14041be41298252394a2b7c413077915b62538a108a7b155429e456b8c461eaa2b4c62310610146028829c8acf105c1de436b8c460daa1acc5b906b115960348cb08ac301b428d8f308ab7176474a4551982e300c2de80c509d9126e4d2802515d1051e03680fb093504fe0608e29027e051a2a5c119014d151621d8fb089af002c26b452d8cde190a294c0772431148607a8b7c8a27169c6b745098b522e0a281d15f0ac10e6e1cd8d7a89fb0aa456244fb80723b2227ccd610b4e358a276c5b118e913563b38e1109a913ae91682a923f9137e017820e89af41648d744d5884a29ec4a444d1936a0aa44d844cf98a60aa462844cd81ee2ec2260c0f3175d12de035805f150906160e5818489632f442d38bd2895f10347ca852481ff2ce407f8ae0895716d40ca44a5884a493a24dc6dd0eea493a248c42b1d8d0bb64c382ed1311123e2d48b42891b2bc42d48af685db0ba41768baa801b16d4006416b8e5e1d2c0b541918da21c9c1748191175510c69208d30817b019401580bc84730e8c1c88238852f16e414b41479cf6224a05ec243017a10c46fd81471e6111ee1f383b9101a3eca238cbdd05522f7a234ca130b4e285a232cc870b5a31fa22acc730b4e31ea228d27515890f064fe85a713fd0b961548bd6849f0aa463041498ec61cd409e414585ca0f020a1c24f23b60eca05ec24302921bd405e8143028a37f20a4c7330eda38dc0a49234841f083c24e83bd081a085a0b5c2e922e238fa09fc5110292051409f869502d60dec493444980da019451540438c4e14a42e98042888b00ac00b80d307c20754024443996fa10de2d38b7e886b1ef487f4433987e169c61e443180ce00ac12186f6885f019c2e24429820a09ca20acc03081716a460443f5961a16a458343d9873a0fd20d7c3d9035d0e1e18e8386880f2c1c2d38b0887eb3ebc60243eba51232ba1ecc7870ece132c82e43c5873a300a1e0c72d0e7210a20e6c5a7185503b61aa81cd01d90eae0178e471ef90e762d585af18e10e6e1548d76828305044de438d80be019451740a181422e521c3c4c909810e1603291f28707169c5b14381806a0a021bfcba90b4e2e9a0bdc5d3106a149c22190f7007205ec84e83d686ef017c0358065144d0dd620c84a507010d9e013897c865f1974153432186420cba1a3c02b07190cbe87f84191e6e1ef48a9432180ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x446088814e895f12cc2578fc8896b0eec1b7c4792241058e3dd836f0085035603d84b5002a159c3ee87810a4603540b145e98a0214ea2efc0fd0bbd178e01b8ed88bc302d420b83ef0b450b7e12488a30e5a1e8c16f90368573186433682b8828f10940a34183805e060a2efc5190672397a243cfc3035f1274821418381fa175c03d81ae828b121c0a287690305172695f90c303d9171600b820e8b871da43ba8e1885a7132c16945b591461ce22d5c06f0e2e3c3c7be458180c2160400b8e4e8b4701e41b98e708b4312e425e912d06e6149c7384441802e11022c1c7851e79160603091d08aff00a42bcc017025f132c097447d867211f22b6c4191c7612f483d456ba44a0fc22aec61d263d153e3b48524879710b41e54543885a44e2294ce4113790c5602f831488fb14644eb445f803a47220b1d0b70f52058c26444578832150c71d4081885a0924040444180520f84756443b9d7a1454203c49d1d0e0ef21fac02508bd0fa611d852887af00ac36c926c875b0cdc098439d880e2c8a075c1950b6a16641f383bb0772153c01a9065001a3c0c21090b507d20f5a02ac3e7006a110425c805508fa03ac1d6828f1ffe3b9a177c2d505dd038e88b85288043008407184f8825b37142d38dca8043038c010839d08ae0f7477781950b3241941f383bb0a9e00d4220842122be11f41eb8ee31dbe079477a40218ad6038c21d83f502ea0f9c096803507763bbc2a7839d0ada15e4269855d228a00822bcc3bb093a12e422683d7098e3d043c1847a8adb32fc64c914519750fd60ba80e30ad610ec1f380fb006a06541dd8eef0b6a12741ce83f50f12122426383d70af242d223dcd290b4e34aa1fac72f0dbe1d2c23d8fe707ea2c822b5c0e304f60a5a289c5a71ac112ae01592311f323e3223dcc991bea32ea21dc0e3001a0c466db85a71b71038e23d84ab001a038c146c5131ad9038e1f3800d07b205d414680e308760c442d3856d0ad637622b6c3e707b200340ba828d01c610ec18885a71a6d15ae00691451bb510ee00689bf093d038e0ca859907ce0eec1dc854f006a01dc83284211e0610ec0718b94851b00340ba83e7077226fc1468dd10b4e3762146c40d093e0a3426ecb510b4e2d4a146c491051a1db43939241206e170c6ea449f99ea169c67b430b8616493a1edc74b0e5e48a45d543c581f216021dbc5a914010a5e24f8cec818b142c1db400d801a00e41e285b909ba0f6c7a68ccb0236188c14b91e30a1603141db4297801a00e414b43b7876e19ea08bc703022d15a628d833b1e45156e2d38c7687a301dc11480db12010f161e283d1037915462a285ad158600745f34545957e00745f145378b4e3bea29acc2b0a1f169c61645098072151227ac9e5092b169c4f344598d420242201cb5f0b4e2d9a006c00d0a1e100c20c8431092a1162276c5a718f104c60158130876f0e84362435786ae3a0a010cdcf0b52370a006c3b7004200341ee402180420f461e883d8876f00341db83dc89b313646e144e78b52359a26cc5a71b91134e69785a91a51116620b845903790e1600c81d50709127e2d38cee892b143c20184190862105c989853706d235e41da858288b303142598fd107ca1532227d03f217210fc84e4431808642a21fac4311a590fce035806516410f7662f85a918b10ac61588019003a25ba1b0c49f089d0036006811d03790bb61f184e685bb0b7400c801d12c50b764c88017148500361e2800c8563293c00b899a834b28fc00b898e82b32a1c2d48a8c8263090c0fb400d87e60034010c62309ba16e4158800b224a0f7422c81ce803f32dc10892c680370cdc0fb400d89a604c4006801b05ba13d41fa802115a9006e098800d000a00041f984950202007c0d283f500364684176897a803f003424a801f07e6142427685bd06c2056224ac49512ee00844b944958036006456b4159a0aa056420e90fb0b2e136424a44ed89da2bf200fc5350036007c4ae453592ee005c511450980763f94276c01b12f104c609884d387a206f224fc019003a257a227c98b082b005c51d440b9af609762d38d828443169c66f41a793ca005c54b41979a12169c68141938032273c2d389d0830f061c4b8801d133d061e00b801914a5039e00b801901cd04c6006813117fa006c01089a509ea2dd2098c131030e064c16e8414832712141f989a10032475c0d281bc830f008400d8187170a13d44da4187800a00041748193032e3b445d5413182622fe42de8c03018a102a098c01b026226dc13d8c208263061c00d81a705ba04c20d3c5a31361061e0c3813081cf29442d48a4a8133169c4b5400d80da0032044c2e9258d00361f9800d013202240d3409981ce2ba4073800d0b7202640d1849f032a2b5419580f504b9003611080e7001a02640d181bd0c3a12cc16e8ae915f24a4c19580f1025510de3968739243d101e2d38b2487d72cd42d38b3287a318747e484b3018a14f47c5920309263aa42a6408989ba16e404481ec878b06f41dbcfc9096603141dd8f8b08f20f442ac435b833e4bcc0d0433d8b4e35fa073c0e70443040c00683a50379074e2848b7c81d3169c5f44095806a0f9c7778edf002a11f404a80e8837b06f42d685a918e106f663e85a718e9064661685a70bbd039e0c885b9018a0a2c073819100d2026401581bd0492) (ReplayFast.packedGroup 6 0x159c71c83bb0bba0f7c198892c8d431b4c3ae85c50ee61d7438387730b4e1a8469a4707951234dc6958d2300c6449c383475d8da61d7420ac01908291dee2d38a4a8ee712cc98b8fc90776010c23c84210b220fc238dc02724190b5e369877305ae171600c801714810b5e2e2871b0c3a12cc7e483bb08260b5c3be471b8ee61dec38d805f0bd11df629e8ee48ef71dcc38d85a7150e1dcc013812b0e36169c3698d350ef6353c23e8bac8ef718646a287798dba1e2419c8f3d0a32127473b471b804e1b4c5448d371a9a11f45d445c58ee6009c2e2861d09663f2429e84b70c8a1b6c1578c350e920f122e2c4b70ee6009c36d8749004e068c38d8d330b8a34f238dc3c5055e068438d819e8eef083c69547738da60d843aec02700d648323adca3702aa28b23acc5a715491d5e00b806124191ad601386d30d6a483400c801714991a0619b86dd1c0a1f3c2f286808eab1b4c3a8c0f1262e1d3e07d87288e8f0fc43a0c58d09fe14bc29c472f866e1cbc7f046cb8d96255c174864c8e7b03d436d8749066e460c397cf551c091cae07e80f713211ca607983a981f22eca1b6c3a906da470a029c19d21763c3402947258846381a38ec0f91fc10a0e112819d0506081a341c71d258911860178c36853f3cf461a42238a2a01bc07e833705363f643a487451c221cd43e486a9246a0a7c3418461047a088a391c33b0a36384a390c0fb25f51c769398e848ca70a242e981cf046a194c23a471b851208d41d381ee8c9f193c6c7401f85d2007a38cc02113c11c5e115819c8e23169c6cc40e38e1a038a387c0fd09150ff6011802713da27cc8f589ee87b703f401783db07f91c2e39786df243d12ee25d8f8a8e1300ac01389848e0f1e243ba8703a30232e470e41db80ea076a255c05d09551c0612292488dff16a44fb46bf9b4e1afa293c58d0a4d05ae017816a83b7174c0ed46fd80e210743d6401f866a03e4017801e8def186c37b46fb96ce05545a946f98b4e281a1c1c38316b51bde261805114d51a466888d130d223472372d043249e12743b88e331c39111604084451515069e6b68d7b034e03ec09745799abe27845498d6901f615e2371c0f9066a04c2370c1551a951b660fa8df307891b4e0d185538aa60f62284ca3112da2afc0408ac8849b00bc934420b849a082a1b3c9eb0b5a279a1acc02b06cd046e08d80390b720d6428485968d9f2d8419b8b328d9b01bc0178437084a1d9c70890568d9337141d68b48880f14542ce8e110f0e101a247c48f167d171654785c513b91b0e90b80f90db51b0656585a9157d1afe6d785a91b451ad6030806f15611ab619b80fd0261063e0fb8131031d1aae5178017130512ae00b84aa8d53145470a46a19a52276454380270b8916863b883390d2d154e0de829d80a20a721b3c02f06cd07ee03581fa816700e42218233043e0a042d080b30aee111a14ece53053a04a414487d4897f154c1dc83bd097e02922a9c417082602942a9469d802e015a2d2c5a70b4906ae121802b0b861cbc36f81ab1f223e4a304c5a71ba917e60d0819f0422072c64945c9806218222a3c00d0a8d0e1607983848b434c4c2fc456780f216821ebc06707ad034e00b80d2881300342e442b98b1a0ae2162d2ed05890da6989836886eb0dd4204431581e60c521bec57506f904a616a81288a7f40ec1ec44ad895a159a198c0fb0661111e223853e81c301dc07044f38ba2187410a84f28b0732e475e456f8dba1dd43c4843a8a770ba47138f668a1703ec2c1448780d2121a0b5c16b0d090bf600e812e8523187425982fd039e15bc2b382910a76142c7e84529867238fa0a1c5d50285051621381030c5605121e4c52907911a6e57885a715e51a562d38d9a8d2712cc8214487884e121a0d7c427005a132c0d78e448d23109c797468f81e62ed2218cfa11529035e218857501ad0f0e0368e110f0e4b2c1e1924e8d1700b409746858ed21e2419044cd899a357a33fc1cb230d19ee36886d51bf21dbc70c435d81f630ea1aac02d085a091c1ae813c81db03b483c835486430f247cd89bc8203166419040d58202035233bc02912e919c656c85a715b5101e2038ebc8cd712cc71d46698a1a0fc2333c5a71b65160e03285828ccb260c2d3898481a7009402e80d3009110d62d38d568813003c79b8419086a1022231c5bd001e174c98991df087e32b42318ba48cc72a942d38aa68cc32d0432fc5a7167d196e4f985a713e1193e2d38d908c9703d407e8bc08c77348c31cc5a71a4118de62685a7189d17a62d38a868a9b020c6bf44f3839e187425984f309260ef42a4852f0b1a1532279c4b309e617a42a640dd81ba469231ac5a71b6d135e31a84d686f73f74153415d86f647ec0ae86948c6b12f44074633884a3b522d1d00f1aad149e29385a28c6334dc2d38d348c5f3cf47608ee08c4301ac07c8e4f1e8912de03684b68c2b132c630460f82de3cfa306cbd90b4e2f6a305c0291351182606d81328c0f00a44db46038b4e352a2c0c33b0b01180675f8c668bff0b4432245fb9d6e4afa023c047077517e601c844300f2087c14080ee885f009421745f789660eec1f683ef0cb615622faca690ba60dd402145f39d560ef22a3c0770bae110c41a90f70f7e4aec2a383b51c7614fa2f6c73b1cfe1a1210fc3e7032a3ecc9898599043d)) (q (ReplayFast.packedGroup 6 0x24611e801f05ae050401786d50dda449c048405780ae169c6be423d803e168a044cabd003a2f8203cc2790ba601e48ab8eff0ace02220b9d3171f9212cc07883bb224e0fbc58d854e827f3f2425982850a49043e21282de81170ef41dd83ef099102262f083ba803f007c29a4047805e00d631880350b4e1dda01ac20f1a51007e00386d3003e008401a817507ce087c77781e901f2022c000810f01120f3c023410f821e00743718a36821f1b4c3718ae0811703e404583d706620ba40308335228a32dc10e8b62811703e41a38402803f022c00280030002090404580050002007c122821a816b000c000870a803f043c04586d3003e0074127401f8da6043c045813f000e007c37180b502cf2b242d38ac0816b035c154875b229a434409280b50826159a09fc13f0552059a00fc08b0006043c11e801f000a4244369827f003a0b947ad817309d64c5c1598bf30b521542159c2a908c909fe002909114ca0aa493a84fc847b022c00280030002043c369823d048a059c154813f04830ba404482111eb908f604580050002086e19a81f682e705cc00e847082e72aec1548ab882cf2aa400e8bc6827f2aac00e8bca8117043c369808b01ae006c035810f0116035c93386d30e521b4c325813f03460cd490b871502ce1afc2f58df50c3609e439b85bf1c460a6c15781a10ca6067a0b3c1730b4e36945528167167d05ce5538b411b5a059e17f873a8297169c530408b80d6022c0a5802f0d85052e3698b76811701ac07a926701ea01ac087920d0046022c0a58627066a37d439b8e2305360abc0d0819f0d7e406491584b30bfd052e08784cf0c9e04562f38c4e81171c7408a824501ea04fc19a921702a637d474486f10e2a053c0a587330e6e0b9c17181730ac6059c3ce8e230e3e49fc14d82af056606843a985ef042209fc045411581ea04fc214864905d20cd490b81531e8e194481787050e2a053c0a58743047a0904108821b02e6158c3d9816703421b2c38f82af0ea6045418b864c885310a41548d951eb6367a214cd931eb63672087c4a30eaa001c369810f0df2001c3aa84a314ce043e002800300021b4c19b813103ee09140878b770da610a4242870f04e619c2387d1d50b4e1f12214c6d3003e10a456c8add15c216a413a8ade821f0014001859d0e2a1d9c00e8a5b021e04941488fc9096618741ff8524821f007400283370006043c11144a38eaa1b4c2518a670df300745c344a38da600140018001000e0cdc2ce86f9026207dc38a8e1104761d5c2518a1f0e1e291a251c0070da61d5c00180050b3a384438a8337094612c23abc00500020cdc0fb823b00061be42ce8e110e2a04c400e8a5d14421c3e00280030a36383c0fa8151084610340b283b9009e032a087d1b90a32043a111cab50b4e2ada089c01d04461454089870e8eab03e403592670c6d1ca65e185a71789199e3338daa8d2b1a546cc471d95423d6c551471b84ea06f21a3c02b068e3e64383c33500d61c7237cc4670e5d128e28d84a303e9001e00386388d831cac07a89948d6b3d6c4b346a18b5e26b231cc9ad0c23169c4d745e994163d6c50145cf8df228122e2c019002e2922119c06304650eae36d8437075510ee09f85e882c335440978d6881af010c06b8160850f00649064233884a08cc14342e585ca2f52127cb8105522e12073c24f18b9001e00386d30605001e073800705150eae09f8b3681cf001c0738190846710341d540e7800e039c0308125a0061b02073c0070da6039c38d40078da60494006874f024a001c29a823300ce018425b817b066328bc2d38a308467009c36984151e121b6c21b8454800f049400386d3001a1d3a00dc0fd0e51001e092801b000e11120d3c5a71a2d057668f843b1a21001e035812500361b4c16e80270db610dc00381e90af1001e013812500361b4c16e80070dd61b745d1800d01231b4c04883308037006c29a40c988860da4119401b804e05740f481a70b8a483409f80c91472006c51940c980b64c4c0f48039088608cc1b480c903ee0cdc56785a7158d032611d824501922b4489880888b8b009c36980190562295400dc2450035069e013875682bb1ad40d3815d00de16062d38aae834f009c00b821d0c41057600680270da6483400c8a491eb6291a092c75502490506369874e824b0574222806b02ba04943b9802718761b4c16e85a30dba1e243b481410da60b7436d84370b461dcc2c08d830b4e069a048c5a70121160615485799afe169c6bb412582ba0494222cd170b4e3452092c15d024a01ac36982dd004e1b6c21b85790b9e09d414885c5088a35742c08d568bd32cb4598812f167115e66c48a9b0b0235fa092c15d024a0b5e03791ec824b057409282d709663f241dd8f03050a11e421092b70a710b5e36982dd004e1b743ba85c505ae15e4198840f06960fe22e2ca91152a04bc54e4445987604bc6224125824a009c369815d05ba1b743ba8789088a2a543818a92888b0b7436e83310b4e001c3758091976a02446b043318eea1e246b787031ac50b5e6ae8d531aae1a746a8415d8eba057402f85e91511057616b86d30eba1714013812b18661d743508773055230b431c85e902ba1114615415d804e1b4c2e285a7000e1bac13c85d30c361b4c69a8ba712a22c8c0a980791dfe455c0ae840d0c22) (ReplayFast.packedGroup 6 0x79619682ff03c9096e80c851d073e0c1415341ad804e06b20fdc0191361079603581fb0e661cd439392c90daa282400c8bdc83c7169c6d441ad805e0ff44fc41358b8a0acc4ca4087810e06f409a82c90c3e4b5c0bb81a1044e45841d982e70686494433c419181e61b543b781f4826b06f4164861f034604860d0825b033d04662ca8134811308a40398ff5051e4692043c1a3011204840f28089007a18c4017819102423d440f181cb059206849528089010e046411a922b0a3a419c88c82e1093a06b43968787053d0646149812183220226090861f059206848b08f5106520a240d181ef0112048404382c903423d4495281188243021c044803d0da60404090819505bd048603a84190da600f471d90ff0a0a4b4477f82d9222a39647558593098a0bc4706845a811306f41648089010e1b4c0d181210342067c1d2821103960a2407882350afa075c1cf83a720ce44641708305093a09d418a862f14aa2f341518bf4862b18bc17b81ad0e4e4b3c53342f7805e3152172c993002e291216cc3ff1d5217cc1dc4159805e374a044c087034602240ac81210592187c0d09161045a0b9c7a8832903460d6c01e82e51ea20ca416481a1045a11b495280b90cf209d417b907f065a0e2c78a82d90e010b9e2c885070d4e446208cce3b21fe04640278e5882b302240d18121007a0b9c55e80610da62f840448da1074a3d4407881cb02b10b9e04482e70346048217fc02713550b9e04482c9007a3d440d081cb0422312c0eb8ee120fe1ccc17091c085cb00bc62542df80ea38ec98983d30202106487f8eab1e96489a159c5c5003a25a20cdc02f1c9505de15f90c6810f068c04381770336079631d81219ea20b240d082890c3e04841d2419b832205de04381a305be06f41d2861f1ea20b240d0828903363124090c1770c8241a4777812083370b240d0861f05260acc7a8829303ca0b240d08211074a003c952861f007a2534172822d033645848ae82f720fe0cb4709840d07720ef4027854a85cb315416481a11ea2187c1448211046a48ac2ff849d0c5d0486164812106b508f6013823c85bf021c01e81a301120e9430f8f51059206841449161189605de194900902ee4572159c1751dde3ecc834923a85273d4416481a10512068c0f7812187424424149907e810f021c159812105be11ec7a882c90c3e06848b0832903460d6c7a882c90c3e06848b08329045a11b41d280f122ba0bdc83f838b05b20b8e61a848715cd0b7e0c882b3810e068c0de861f1ea20b240d085f922c20ca4159835b1ea20ca416481a1045a11b41d2915d05ee41fc1c582d915d90ace04381bd00d604847a882c90c3e06848b08329045a11b48ae82f720223d62156cf510592187c0d0825ba2c20ca41ad423d81ee01bc00c8ffb0479048604480871ea20b2430f81a122c20ca4116846d22ba0bdc978907e811300f43ec4087810e309c14a8089074a021c52b8121003a2dca090c03d010e137c614408781120e9414a8087244602241d2808701e23d440e584b702b22972043c0890592068410884b7074a03c4017829504b60ab4935921d0a2a048439180870e410ab612d82c9034208447a881cb074a03c40ac8a6720223b8212dc3a5052a473c7a881cb074a03c414a91cd02b300bc00e92cf0db61c9c39c92211c61022604484d3007a022401786d311d23a2c0ac8239803a083a044c03d0da612dc1ee802f024a022412d820f003a08e42a2425b8ad21692044c25b17c202246ee82a181e6116213fc01d002e266212dc33b0a3615a44eb8bda83af068428e819e822f09142f8403d807a09fa05fc01912d500f601780bf055e0a9401e86d303ae18ac081811717da169c5f34117a526127408b41d7807a02fc157862b02064a4c24e82a5005e045c2d686d30b522f8a08bc1250097045c18a403d82061b4c05f82c3057e075c01e822900e640f47758e5d00960a3c1d98f7f0686096c96c403d807a0a940c8403d88ae00f2149c351074e0d44161836c83af45042fd40dd80e203720a2c2a1234900f605f82c3057e00f40a2824f068a0e547f14145807a02fc15f82c30c56040c94984a7054a1b4c28f8eb7028a1bf47e58b91087a0d141d9822b067d051601e81a3001a02fc15281d707460d147fa8fe3033a0b8410892ff0289075e01e82a5017e0b0c28f800d0206075c15f862b2526129c27086d3076608ac0ce81cb09c610747e58b91087a0cb472b8145828a123a01ec03d020607c413f82a5028b0f740a2848c83db2d742d38b64839f16a42e3403d84fe07cc05f82bf058618ac0819293094e138415286d3034600f41d9822b033a072c1a884e31fc6103420e82e109e238c467d872d0a22384470a83dc807b068c36981f3039e09fc05f83a31fea06740d1806b042218ac0819293094e003401e809b07720f7c1f8858f204207b420484c705ee3e8c1568fbd0ec5073e05f82bf058601c40e780dd876608ac06e41cf817e0b0c31581032526129c0068eb70dfa13c435e85d9039e16fc17b84db0e7d09fe152800d0d7d093e1d9822b25a9075e01181d706b1024600f809117461b4c00e80c08123007c5d186d3003e02443a780610b4600bc36d8437051a04bc2058241851609d42bc4091803e1b4c16b8091153e2a542188a91152600bc893823d85261dd424e8fd50d51))) (q (q (ReplayFast.packedGroup 6 0x12c68b8a9905ae1b3400e812f1afe360c154809080af012c02b80ef189e00bc07a81bd027e0074031812b0466449c3b4814f1bb61f2c6ec414f837a18747e484b3096a149209fcab704162b24036808281df015c025803d1aae00f40de8a9900c600bc6b7820b0a99015e01e801f00ad038601e801e80af012c01e8d57037a00f43698751007a001c017804b00ae018c00e86dd0ed20382071c7750ed206f430e84ae81c306f401e8d6f0c3a05cc09f4057807a2a62025c0570096169c6c7409d80ee027202bc05701c2012c07a82c101c61d6400e80ef0056197a077c063037a1b740c887750f9603ba071c0f5037a1d6400e8063081e085c01385a713e2145c0a9918125ae49943b880e30e2636ac19c814e832304ac0f140e1837a0b0402b804b0322007407a80e105b2018c12686dd0eea03be76a85a7008103860de82c100ae012c0c882d90e220b0403b840f00c6007402b80f5037a187404f8fc909663c0c1dd84790842114c2aa80ef172a17fc93280e101a2013c0ce82111e421bb437586d50ed607d417b42d9837a1c44105c7cb09660a3c2794191954618747e484b3081a3c0c1dd84792242108429c85910aaa13a4322863f055e196436c92471559027610580e28097015c160804b013a03d42c08635005e06442d38dc105b201045a4845f04921e8c2f885db0bba0aca16cc1bd02aa370c30c801d005e03d403b847d00be371410580e3059a19bc7f6864103961a241f493068417089440d819c832305540de87cb0b4e370a071c0770baa082c11380e2813b02740178307013a018c017805701ea00740de812b0466012c16081911fed082e10581a083231f2c304409d8096015c160802f037a06443e5809d0b4e2b04155c425094a1db43b88df91c660f1c7cd8e1c832302740aa85a7158902762d38ab4809700bc02b80f5058206f430e8fc909663c0c1dd84792242108429c85250b2215543b1876509d2191431f876f1c461f2c1578659248e02741e28ab3003a012a04ecfc909660eec23c91210a72131c1ef809d1f921034036808307f2146c569405780ae00f48074057853e064401e8513003a00bc01e80630b4e35b407b8057025e08cc1cd429f807a2e5a0c8c2c1037a00f4369861d1f9212cc2068f030776118423c9121084214e42c8855509d218fc3e58659248e0a7c6a882ab152235740318190853f06f47e484b3077611e48908539098e0f7c98b80f10c3a00f429287630ede144c04e829f153d0b0601e801f007a403c01e82c105b203dc16f802f0b4e34546b082d70e9a0244097839a85bf00f400e8b9685b300f400f82c1007a344c6a98a951abe0b5c017801d05410b060de803d1f9212cc1dd84b708f2448400f81bd262e00f42308539098e12cc1dd83df01e2169c6aa8389152d022e20983630115026600c809882f700342eb8835088605ec22392ba82230ce428c80f70a16019436b8fe10e26044215fd047081a084415940f3a1b6411c206821101e60ace00e805f12b10aae16e801d00422a42025c05f005e449c0258769093a0eec1de836f0a490a8e0368190853f3cb454d428f801a0eec1de8f0308f2448421092b726150a263b3921683f7128421b41d793ca075c6b641e594260aa450741d7847a35f20c2c7271bf200bc1e3818522d106b601e809081ff03d426640ab81f21302043c019003a259201ec0870c5200f42e981ad069201ec05581fb208a0a0c0f280ff03ae409485b41e5a0fe3d4486f877e83af18a42e981fb01560d240f280ff1d22438c78c914a835b021c01e81bd035a0b242e9862904be06840cf81d72456194c1bd425b805e00ac5a0403d810e18a401e85d5069207ec12d82c9198241fc155800f07220a0c3bf8f5084b7021c314803d0baa07ec1a4825b03ca0a2436390cd1bd90a26043803d01fe484a0f2c1e52425096e1ca839925724c220f2c5d5069218a40fd85fd0556082415f822503c907ee16182272279079635983b281ff0d2431480ff001e46cc73586af117a0cba07fc65d2611037e5e7801913f500f629a86d303ca12c40de82c90da607942fc83a5033e068401e828f010e01ac9528629052a068c07f81ad01be05dc8ae825b09ae1a9206fc3a501e2003c16481a1033e0a24952835b07420e9c194831b04d2472c11a86a520fe3d6437380df097a12e4196873907721c541f8844d019e059428b815081ff03fc8f58ada83cb06f41d282c9033e072c0d08211051e021c03586290da6068c2fc81ad03ca05dc8ae825b0d4a08ac26b834520fe0b841c18245200a38ba0f2c2c9074a03c40cf81cb034208440d1835b063641fc7ac832d0e661c9c0f280270c71079696481fb1c0906b60de82c9033e068414780870c52068c14f80870592067c31481a306b60ca418d86410d1241fa01ec28f037a0a541d2803d035a473a01ec1bd074a0b240d0803d0bf2067c04386290da6068c0f2817722ba096c35284d715dd07961d280f10592067c0e581a1042200f436981a306b60c6c0f2907e835b06f4164819f0342021c31481a31f2e06b414fc17704b60a4e359822a835b0e9407882c9033e0684108808700d600f40d1835b035a0c6c83f832d1c0a00644d5428f810e06f416481a1033e0a24147925302ee1c3480c907f0cae11d2147c2c9033e021c31481a306b60b0419486890c81) (ReplayFast.packedGroup 6 0x31c052c5a71b8d02460de804b00e23f242598141083a0eec1f8836b0d0e0ae2038c0350c9e031c01a804b037a0294038847b045240f40ae81cb04de04b40488dbf008237045a48db70f3e177429885191271024601785a71b8e2d2c0b8879f206e17047264071806a06f402580c700e203d40178619012203bc09686c9066e169c0c740ef822608ec0fb83370259029609f84b309c2038c1dd86bb0149031e01a80c70c9d015e30c81a100ae0d6a063c04b02fa00d423d81bd009616cc13b8619006a00f4369807101ea0244063814f0d92169c6e583ad1695038e932822b240a093a063c5b304ee3f24270841d056e1adc2cb4091805e00d40de81a302420abc1e080190e0d01c601a804f807a13e2023c091022d00d601a804b008e482431d804b008e013c01a80711eb61a52038c1bd24123f2420e8071027218ec03781bd09660eec7e4840d02b20fc427f85390a2238543ba8e111fe610dc4fa4071a41218ec0de85eb013e04540de85cd042a314a01ac071005e013c0258047241200d40a080c701c603bc1ce85a7021e351a071c04b008e013c038803502824824063802f022608ec07180ef9a7e0aac69a40e3805e038c2d3817281c734dc69c84251d4e1e8c03684d4818f06f490485cd042a031a01ac04b00e200bc0278047241203bc07182a9006a276469f8d350032051a01ad209005e169c4ed80190069038e90480c7818e169c06dcd4302aa34d2063c6e11a6d024605a87a480e304c4027804b008e48240a0809100e206ac3668f5b16a901c60de9265034601c406d8031022608ec0718423018e0e5c11592d504d1024636981bd007a1734048821502f2169c0d58b5f02aa2d420bcc1ab0df505060de81399f9212cc270841d07760fbc05285750ab104c6023804f00de03d409882a90272006493341398d9a2502098c04b008e013c077806f005e03d4098801902563d6c63641318d9a04c42d38a0702aa285a098c1e502aa2812077c1bd0c363f24259841d07760fc487084ff0c7e1a1c29c404f807a013c07740e380de0614399876d02723d241fb404f8096011c904803d009e111401e81ab07d5013e02581bd008e482401e86d3005e013c04880e30d9a15e2071cd171a2a346421280e31a26044c11d830a822700c406d80710a06386a071d1f90105024601880db1a9201c40a78fc909661384277841d0ab215dc138404f8096011c904803d088a00f43668579037a068c369804f033a068486482d10225013e0de82770da6186c116829307420b347f6846d1382190425e84b90d62165c98d86fc808f038c0238091009604c40a0804f0ccd0506039903d24360abc0d180f51fea0a0c196829b0e92062c0bc86608263011c02580e3012203d40a081910c76199c03783370b3a38443c381310b061aa2098c131167906460de9265007a18747e484b309c2103429e83bb0c7e0294299806d22ba136c29c851107f21dc43ba86970dbe349c71b8b448283038c1ac80470122064431d40e3809606f436981a30282486c862903d05a2038a0a0c6d3009606f401e8141029e011c04886d3037a012c0a0863b03223d6c0cd41918cce01bc07a872f0317006432d4141828204fa023c04b0122011c0c586d3037a08a4039903d24360b440c881cb02fa00bc07a803d0346075c027820b00d2228c2e1872d0e92078c893420b96ae0aac5b6404f837a40f490d82d1045201cc369804e83c745a411d8920809f0abc8d2804f0772103436c41d7a4360b4481e80731fea0e8c1a78282832312cc1dd80d92349038e1e880e303dd062e025804702bb06f4369921b05a20f44862903d0346044e0718ff4808f057402380910096064407a811305c618c2089c0f500de06ac93381131eb62d5a089c06f01ea062c2ce8787022613720c8c1bd24ca18747e484b309c214f41dd80a50bfe18fc12786bb22b905ce1558d4682bb1b4c0de804b008e050401e814e8283036c03892650c3a17247e484b30a7a17fc84091a4808f02440a0815d02e60064023417382ba006407a806f24cd05764dc802f01ea01bc0ae872f0bd1057603780f5031617a42ce87870226173a0a0c04b037a04fe7e484b309c210743a383ba812300f404880ef9aaa00f421a409180961b4c048817d207a072c07783d1007a0fac451872d206e15e2077c04b012206f436981a3011340f490d82d10111038e1d180dc812300f404880e30282012c01e809101c603bc09f806f088904fe369802f007a1b743b487751c32053c1f540ef807a47e401786dd0eea1e2401e84f501de05740eb823d0b4e3612071c02f037a4c5c078806d0dba038a048c04b007a00bc00c809109ea04fc0b982ab0af105ce01e8d130d9a35c209fc0910da600f4017813f029e0fac0d58690829f01c4082830e827f024400286d3007a06f410a80ef027e0fac0d584871a3d04fe0828e0281df00f41464091837a18747e484b309c2107429e83bb0bfe18fc322874107e20c9427786790d76093a02bc66f22c1012e02b804b18b5015e077809100ae012c0de803d1aae2a9c00e820f004e096c4f99265013a145c6d983390bd903be017809100ae012c077823902aa00bc0de8acd0f960aac56440ef805e03dc0de803d153200740318233025e35fc3e58d828123012c048803d003e355a048c03d003e00bc02b80f7090a)) (q (ReplayFast.packedGroup 6 0x1c87f83df0cd600f41788057067901160088007083201141e98540808b001c00881bd0b0a1b4c335856d21fe097c03a856a805f01140ba8011000e3294369804f06fe1b4c00881bd04ea013c01e801f00aa2ed45f28bc317b2091401780fd0435015600f804f008a0154038c6d30022001c0de825f0ada169c3698bdb17e21ab456d404f809e01c40088007194a30aa038c011000e076c027807101ea00440de8275000e011436990ff0ada0f7c044808b1b560eb459f408b807a00bc93186cf00ce07ea044cde7075a2d6a038c03d1aaa00440de8275007a35dc12280071aea329402286d30346106471d90ff01c612f42b6858707be0e7c1358b3303ce1a9c2f285dd1279013e0278011000e3294287404f8022001c0ed804f00e200440de8275010303d40088007194a00f42d3825b2682063a038c05500bf00440038ca5007a069a02ac04f003e004402a803d000e43fc1ef8057886a1b4c01e874f005e015c05a908f0b95015e3b483c70b4e10b459a4055807a0904008404f802206f400380450da615b2022c011037a001c36980450192011e03a84191c764c4c25e80ec808b004400381db004f001c008801f037a01d487f85850ad5007e0de80070cd60042003c011037a001c02a80470da60114003800d009e2f6c07e81bd0022007c2eb928b17de293413f8999004e017c095404f800e06f40088055000e06f4008801f01160044003801f0a8e011c36980450022001c0de801f0bae4a2c07482e90b4e19c4525899701f212aa023c09d000f00440de801f0bae01ec0038045007a1b4c038860d0182011c2d38bc507b62fba023c0110da618345e1818317d1001e003801f002203bc0de401f8da6011401e801f0181001e3698045002206f413a803d0346001c0238bc517c62fac4cc808100ae2b6a023c0450da600440de803d000e175c03d81a300ae3bfc8238071081a08443a7804f0ef6169c7b08ad8808b06f4008804501c2022c0088045037a01540228047004e00ac00880e10a8e260c2d38708808f022400880e10bae01ec02380f5057e3bfa044c01101c201140de808901170c7498980c68113022c00880e1008a07a40de80551a7605ec0448ac9157e28c41c2896c811303840088045037a34ec02a817b008e02642d38089145d022e022800d044501160238011037a068c02280e101fe02ec00890db208e0844206808b01ea38e43778e230216169c6d885291b65042e6d485291b55022e00890db208e0844206808a81ff491c2df861b208e089c11290db082e104c03d8143059a3fb41948643097244b41af83128177004407081bd0bae01c403d8045008e03d4331822302d61142022c04701ea00440de81a301c2436c823840d0422015c02280ef06b20aca045c0f5005e0aca022c1a3037a0044070805704ea011c07a8663005e03bc284808b02ce0cc42d3842d049225ac1c68761260e1b4402280ba81df411c2eb807b24ca08ba045c0990a1102260888ac680af411c113822521b6105c209808b00ae14f493282b90766022426440e181c2011e04e8046818f0e1c8968f8a813b00f436981bd0022015400390db1a7605ec8238211081a00343a7809d07d63d8427a40559dde3ecc10f8054813b00f414f8a988123186433684a90c7d011e01e80470b45022e30c90db0826159c04e82cd0a59011e01780470022411c10886d321b610340de85d700e200f43a782b31745022603d803106e605a488b80ce80af411c2eb807b00ae0b34117407181ae0a42023c03d0b4600f4222802f037a00f404480070da60044038874f035a01e40358047003a0eaa023c02f007a2a5c54c8a9b145218148b6842d008d022601e85a3002206f413a8089007a001c369807900e21d3c017808b1a262a0468e837705f9022e01781bd002200f4003808900f21b4c038874f00d62e8c00e843a811300f403881ad088901c60de8011007a001c932861d1f9212cc06b808b0a7a148c31f853909b64572008c0110da62dfc36985a716f9013e2d3899680230044460404b80320f0201acc79066e30aa008c06d009e00d401e80110042012c038802701ea006436d874903460224039921b207a0abc7fa81810505022607a86db037a14d46388681086e31e47848c7280e300340de86d3034628140448f5b13b1012e027803501ea00f4008802100e2006401386db037a169c02592091e1214d421b8c7a80e300340de86d3034602242d389db1eb6281a027c06d009e004401e8021006a01c44d68019004e03d40958c7680e3013c01a80f500e2009c00c81d50b4e41f41748c7e80e3004401e80210c21013e008803d004200d403680e10c7200640de86191d3203d4006804b18ca31c401380f514c21a7463c404b804e00342d38c670ade320201ac03d0865004601a864f006a004402780c68023013c0d180910b7e012c0de827d002217540384091806a193c01a804f0122031e01e84f909b205541884091809605f4008c091009e00d402581bd007a1b4c0d193171f9212cc0a08189083a0eec61383f10cd24a6c27f931b0a721a3427c8011066a24fc495810b12490246027804b037a01c630e8fc9096604fc29e83bb24ca3a8c31f404f806a193c0258071241200d423d8035018e024402780ef0da600f401a80ff21223702077c6d3007a00d407f9091006a) (ReplayFast.packedGroup 6 0x35c02c4087810e0b92050c685030d027e6af84cd05ba0582045c025002e4302041c01b0b61016600e896080370034259861d003619f408e804d1f92020c1ec8007077613fc02c40839f92010c026801b0c3a12cc0069317077603c427f83d90776103433e800701060a5c28d808a812305647d440439f92006c33e804d0c3a12cc7e884ff00861322026c01b0cfa12cc29c83bd02620132045c5a103e901660418c0e809b0f64003800d013e12cc30e8b93003619f41de8fd10a7215243a08083052e14bc2b8840d009a11e41ef811d050a14f432282af07e2016422e90410199016636c8cd8805731641f089a8803700ac00d861d096600341dd8fc900b20f64041c4791f0a0fc481690390b7641a48ae863e80b312cc1dd8059003616443a040598036187425984ad05220eec7e4847907fe124c27f85970087136c295402b803e308400dc01f013e1574184801b1f92010c01c802b052d00e61ec903903c23e14045402b803e006c021869b061212cc2ae800d024600e43498b9b19ce04b40158a750baa00741508cd2808712cc1dd83ed07de15645c9809f001a045427480430aee15cc22e401b80b2024434d8309001a3f24206801b0396028404183d9033a1dcc10882291892079c61340a19f92103400d81cb01221a6c00680a507b202840ce8773042208a48208fb50c750296048869b1f921034006904100a9006e048869b0036020c820800d0122006c041805501431a6c04f800d1f0e0f640508773208248246d68db50bce3492041c309052e3e1c0528dc08037024434d830909662e4c30e855d001a17ac13780cf00360a5c1ec83bd07764a6c3b98f8508f24c6c060915d07e20e8c321858d09fe3dfc0b6930b03321a34327842d125224c409d89328037033c00d8295001a024418485eb04de1a6c2598b930c3a1574248842b0eea1b7c04183d907764a6c84587731f0a4c6c82080c1241245741d186431efe08440cc813d0d3e24d2041c0690aba0034880808301562e6c7c089ca819f0244184800d01420a5c195812301063042050c4b3001a033a00dc30900360282067ce9b077a0eec15a85568037024434d806909221dbc98b855d001a03c4081849b01061b5400d8bae81430f6415284f8812312cc5c9861d013e157400685f502724c5c08e8fc9077603c4206847907be0f64904809101ba02847c3826107e2163427f84532616033c5ca851102ca0e4c06881c1039604fc0a191bf187a169c4f38bb723ee006402441438bea04e498b811d1f92103425983bb07b2027c904809101423e1c006855d0c3a11e406e83f109fe4c2c2888b9304c2163422980cf02ca04fc0a185a701e230ac2358c58828747dc62d89af18f600a4041413f81e200340a0813f1891050600685a2827f01b41fc87710e26054419a863a814317d4259813907763f2423c800d0aba18741ec809101ba2e4c04f86b3014103761dd83f101ba4a6a048c4b307763f2423c85f51726187404f855d001a0aa409f83f10142024406ed0e10d46190c16680dc81430e8c1d0847907e207bc2c6819d08a6028209fc98d018104e6006877282630ffc1484043a62e12cc021828e825b0eec1f683ef1f9210345c9809f1c7613bc14b84e1025a003402a412d984215642638f010aee117470480cc822b0eec1f783ed1f92188c2ac84db0b2e155408a863e82571bdc29b40db81b63a0a090c5150b150466163921a80570034259877300560a3a08bc11719c610ac6744117885a109c67841158caa14041be800d09c9044e29f83d903c200cc7699039205a074413683710b760ccc0e0411187b2044408992ed0b76189417c92f7033e0a9c00586990341044e08883d9091a013e30f92ed22ba013c3208e9f215504461ec82c90919043e2dd81ff0391042e97682f521de0eca084d0771d4640fa080cb6116a22d2402b8b2281ff42ec88483b281df10942b040ed836a0822074c67715d5038e12b904e81c341941ec40db86460c9c0cf40d7807e00640d240c987b201ec12c83b1214e4114871822f25da0d3a063c1db01ad03067c284810e2d02ee0f0817f033e14fc18c8257256902d695380991a1902a6953904701521c3468640a980f600541a681631d1a041204ed0e901330d0464b408b879e04ca044c133046e046478f4081a05a0f62038c27700bf007c2db8ca080af01bc07e840680ab33942d38ce6809f45840d04047853a16c2022c0f901f6336a01ec06723d100e60168c10805f16e40f5402b8bee0762013c72b13c5007e00383d8803700644ef401180ea106487f80d90151001e0de8011000e329401e801b003e345401786d3020219ac06d8d21004e0f4c7a5401f802206f400386d3003e009c00880070072007e015801f008a006c0088007194a38ec24e8631021218ea022c011000e329400d802f0c0500ae02f801b808a001c00881bd0da6006c013c10100a9006e008800703b6007c013804f00ae006c2fc8243055e011c2088dd7005614ea023c027009e00bc3698be91bd603d41d6401b809e009c022803d0da61b3c00d8b3f24c62d6a013c027000e00441c08027000e004402281bd0da6011a013c011000e076c013801f008a013c02b808100e100e601c828080af00441788006809f00f461e8007002204040de86d3008a013c02ac195008d013e0228011037a)))) (q (q (q (ReplayFast.packedGroup 6 0x2e7a034c04d052e0154010812d019a018c29b867d055a0a745cc898f147e009434e4063809a0a5c09680cd00d200840418073045240f41769209218a486c9258197055e4144206849f253e1dc40f78e2305060cb420d806319be04645cf40638b4e011c5ce4021809a0a5c03d80f7025a0334034802100e603cc09292090046065c0c9856e804301ec09680cd00c602340268107025a268c0108fb3012a05dc7ff408d809a0a5c00c8025042e02342078cd114f902366688d0480f7020c60a406380c60864041805f020e05f40ca8a77139a04d403d8197011a020c0268297081e33da046c0cd004a0134151829680f701c42d840638432033402f8107032a018c03d802513a101ee0be805f032a0164026820f052d018e083817d00be065402c80f7009a0a5c10c80cd00d21744031856f032e01c429b4063809a0a5c0128961081e0074026829700c603dc28b8153042e4604063876b0ee208443758713011a1cec0a6832d016249c40664077804600b4066807700290136026808300f5002e00582ee8263002c341412d801613ea093c00b06a504960058eea8247002c11f411d80160af204ac00b012902e600580b8822f002c49b411580163a3a04dc00b0135044e00583a4821f002c139410580163cd2081c00b1d0903ce005824a81e3002c39840ef801607c2074c00b1db90386005849681bb002c24c40b38016049a00ac00b002901ee03d849f009b0134074869a809b01341ec407b99420f64026800b0e62175c03d9151091901ee00583d90e6203742eb807b1dfe10348238211069a0fac3308015004603840e7833103da3e14059840308021bcc71c8ad481d3002c2f140dd8016252a06dc11716210276112809c81af0a5436040d5a1d20f62048c3bf012103462ca82b8818f3db41fc40c581a6049205ac9c50c8e3bb435340b380a204da057d2a70b760aea04ec5bb01a1023e0cc81c703760712042c9ff04ce276a02bc9d913ca099c4fe404f959e2da40698a1880732b2450a80d316c5003e95385d50139002e03c800f0016001c7dc400f8016001c3af400b801e00e4005808500ae013c47f8c28809f00e4460804f001e023c61680a99eb60f62047c00f039a015c042800b0352156a027c057010a003c01c804f001630e461f8c23187647ac6224057809e10cc300803911820f64007808f0b4e30b402b8c80811f30ac632805718f1021665083d9037a16ec027800b0086041203fc4bd0bfd010e81681291e1614341ab400f80722304027807f090a0414021800f011e0f640428e8d02fe02bc63d80a9135d02be047800f00fe12141ec804f020a3a340bf80850086169c63989ad015300a4155408f80fe013c2428553020901fe3008079803606f2021c63707b2013c0038ca1007200844df83e501b6010c09481bc8087003402781048073010c01c807f01aa023c03c8c7f1902319c05485df189d02a61ec800b18e2013c2de89bf04f60f941ab85a918fa04a40824079811e01e42d383d901e231344df827b063e185c1ef89ad14c2072c06980b315e101e606a80391d7e13b403f85a70bbe31da01cc08f08c618dc06383d9011e00e403f85d306ea03c4057807918fe319c5318c71135e132c030844080f3031c03c8ebe8073174c1ba800b0152003c77f8417009e3b4c81c811300720b6c29384be80f3174c1ba807f01e2169c0de8c7714c2018401c857f135900e600785d31dfe002c0288079007102be2e9837500160f6404780a90a6901fe03f8043808606f203fc01f0c9201fc33e85d3015e3a6c64d407f803e0f64005807f016a031460c80d71859031600f83d9001603140e680d7a54e411c068c227057503166068e750b6102d600f80b480ff007c03f80b58b76328203fc71b00fe034438d801f07b2306453180c50169034600f83d9193e03140a580b5801e106487f92250af501fe00f8ca107b201fc0de8f77131a013c30c8f85076642ec16881a121564204261810480ff0f6438d80c5205a0354030807f001603c40de80b5081a104c29e80d105720d5c09483610e5e029605280e8816b186431683d90e36031481680d500c201fc0f98649001603c400783b9077a15ec765849d0b1e11cc1b084050a22035c31e81a1042209b40e482e12052315463780b5228d035e07282fb0d890316005800f262626fc1b489d5079a10fc1de8eff225a167c06291e081ab013c21940d199022bec1b289b68193050461d40b58052471430389b50ba64542057cc1718f249e463b40ab9b3e03bc6ef40658332081a027c1bd0016023c1ec80650592013a047c01f1941019617c810e80bb1484347404d80ca02d41a6804d0bae3e14746874f00f64194054802321b6411c108840d01760174047406580ca175c832834d00f602ec86d804d0192455469d844f015e02ac2c683f1077612740688f0b020a005401180d50e9e411c10890db081a175c832836101ae03cc52f40d78daa1bb471c850b14cd035630683610a162e1a068c07b0bae455486d8d3b089e419405d80af009a0324055858d07e2411c2378e8d045d033e07c835c81574af422d8e72809b436c69d844f00f6175c057906501760d3406a804d014a0c0c2eb906500ba411c10890db081a023e04786a10032074a052c02d004a269a02ec05d0249023e36a86ed024a023c3504059834a) (ReplayFast.packedGroup 6 0x27405580311ad2132c0778a931eca35940f08037217a139c932800b00362ec40ad81c102a6358c30980530c0a3c1449740ab93c2044c1db409d8156020c04c809d022616ba055c0830132125404ec03104ba00c47b280ef09963dac48f8a9b081e35fa04cc083012e26b41ec80991eca00c46bb8d611af63dac6aa409987b2007c04a8cdc8107020c03c828c806300c41ec408387b2044c04c403182ee00c40f08083217a04cc00d810b0381026603c87d8812f03c41ec810f000e272404ac1130b61024601d828104ce2f52046c26717a102260ce819f05e20dc2043c5cd1dd90136131804c81070f641638ed280ef26c40128af480e73f5c0fe407187b2163c781857a80171b4c00084c30015019603c81011665016605e810280ab047430b89bf01b212ec08b803b1d1a40b402a808f00b23a5c0934059823e3a9202ac1a1012e040a026c3d90b6e120c8cd83b2808f0d548dd81e68027019c009404589061c5a00ec01d017e292a00ec01d002e265a010c05b002a00dc1bb401b84a209841d9400f98720fcc5bc873d18c5003600f8001837a00040068033001201c402383d9254e011400782290289003e00083d91f0a008400d800e808b481c1ec4021801a00241ec80010ba208bc1d8400f808a0f640008f85254e003c168838f0765003e000800d006601c41ec8045008e3e14004800f0076008c02a8021009a06840cf8211044e08140e5915101060cc48ae84f700e6191c032849d167601dc5a3404580020034019804707b23e14004800f254a00ec011807100aa4a9c010804d01aa167c2e880450422089c11482030766016417d8b190396006c041833100e601945a78b2f0ef22d1a032c6d50ede019459e8b550c662d4a039c0730d55020e041836114ba19ec52d408380c6196c4d683c10cf601ce2d3827e80c73d8478780d280b300041ec92a71f0a0114113800d0012035410185d10b3e003c02c909f163101660cc915d22c10116006800907b200040ce81b3040d003600083d9254e06f47c2806300b200342ea920f01320114076819c808b01340388045000206f41ec806300b2003490785bd1f0a003c953920900aa011c010822704020ecc1ca8f850c3645740e081990c86127400d80a500e60d846248c5700ef18547dd4073814a01cc1588087026a0b4c0c340738dae1b4436e8e331bf20194039806880cb1b543b786d71c661c0a031c1bd07b2018c000400d80020f640de8f85254e019411383b304aa00340e58c8d00ed00361ec8001037a3e140238065044e01c411480550042003403bc07100ca00041ec81bd1f0a4a9c11383b3008e09541148113008a0154010804d0036457403b91610b36427c8734077814a0abc0cc836103821b54170876f1f1a356404f834b07f501ce62585c318ad01a65758aef06422be2006c00d0b7a042404789bf07be13dc323849d06c218e40348e33010501a636b80250d3501961ec8001037a3e14089807100aa011c9538021033a06840e582af05a200541d9807304aa0194034800d02123fa417089bf00f601dc1ef849d09360a643a4878701071804245851909da013a03bc3611f1a10ca032c00107b24a9c0de8f8503420b441d982550b36167c03290e680d306f400d8071014a01141ec8001002a01cc0de8f8500aa011c010804d22ba01ec24e836100d201dc086914680ef36f40558de080d30f640de8113008a00049538f8503420b441d98255002a01cc1578055008e0084026808300ee0cb484f80688107451c0978d8c80f718fc29e83bc80ef04d436d8fe10f9a35cc8498d5e80e3048c0004069a12e0822022c00107b24a9c2e88259234e01140d08065904e0822022c0010b6e09648da83d9254e089c02283b280b3005403980010246011c1ec81e100b20672031c0af013a481202cc53f0111015602a804707b200040c682c505ea0d0c7f140558606011e1ec8001254e013402a8073020a08a42c4920b0232045c0918f7f02ae016415782cb023e003c1d9820d04aa16641038047065a029403180dd1a360382031c0cf05160a6c3a584650fb21a1435f4059a4360f6202ac00107b23a3402a83d900020b3c769813080ab0f6416a81bc808f00041ec92a70766095405782fb0012070c1c78064808b08c4000402187b20004953805b009a01140bf80470452486c0918f7f232a0154729802080ab01b41ee4047800201340918448808b0114000804d07420e9c0ef92ed218a0d3c2248ef12275011602d8001009a175400783a103be40f405d8449006e038c12b91cb2262163c23b860e8043094c8d24001800201ec010804d052e01dc10740018b620f640008197241201ec01083bf009a0a5c022829d00b203a406680db0dc901162d8800100e2065a000c00100c601540418045004201a4048400180aa020c0228069011a0004023807b0042013414b82ab13a502362d883d900aa020c022817d053a0164034c07b0042013414b80e9090e0332023c0210052018c00b801907b201ec010804d052e011c51f817d05562e82031c04d052e01b403d805501060114026856f052d01562d88113123900861ec8055009a04b40758083093e0154031812d019a0084026829700d2263c02c8025041d01a604680690256065a046c05500d2065c04686f70b6102360108b9e80d301a402a8021008e)) (q (ReplayFast.packedGroup 6 0x7c0de8f8504560474108800b0226016c03a874f008a3fa411d82630092015c03b80b100fa0244038804a80fb0f640de8113188101c6133809280af01e4049801f1fd208ec0fc8739037a0f64089800b0e9e3b4c08e80570b4e01c45bf801915e60fd462d4071801a01a604284f480af01e40068093037a0f64089800b0e9e3b4c08e8af100ae3d7c01e8019011a01b2024c079037a0f64089800b0e9e3b4c08e80550b4e2bc47af8049017d015603c8c6680930f64769800b1f99011603c809307b206f4089800b0e9e01d402d8009001e0ee41ef8043093a3b4c7c2801f04560474108863700d2079c0168049008a1ce40fc823b0392166c02f85bb1d4645846ec8dbb0bce377a024c079012618dc08e83d91da6067c0e5800b037a002402d807500d200b40f381130e9e007c1e48071009201cc0e4823b00aa16d40fc407380be16ec50d4049805a00640578761016e0122038c0750012007c03885bb07320722038c09300160f640de8113177a3d6c5eb406980f20f640de811300161d3c017802900d2006456a40698126003402ed18b1c09003e03c8043093a0f64769811d042210341da8419013626fc0118637001e2bbc08e8aed0cca014602883e115e10146049800b07b206f4089830300de04849818afb1f0e2bd2007c63707b23b4c0de800b0226014401880550056024c00683030792079c5bc80e70032003a02ac3d91da60f02018c09300ce002c1ec81bd02260c0c21381af2082014c09085ab1f9a0f840184051812601e431b800b07b206f408983031da6025421390410b56173c03c801907c22f62022c09300f2019c00586db1146037a021c3d91da606f40cf822d077a0eec7ba841d013600ec0dc83f121c202d2005c1bd07b23b2c2618e5305aa002c05180b28073024c1e383df077210348188d6107c22782018c4d1136d00be03c8093130225fc7ad897a804b00bc039401f837a007c012898d07b204747bb80ff036216ec040910901e2186404c81a12156323c0688645097a046c038816f0b2e457c0654025804a0f648848395060100be19a8092804b01a41ec401f87b200c43cb89bf0c2e0f7c0e5801f05ea0444089804500a202ec056401f8062007c34d802f01260f642de805501f2045402d87970c7200941438438805f0034049801f07b200c401d80f90d36045402d861703ba072c4df83df0f2e16f4170802f073e0284056823500860684157807d05321d1439a80b9066e32dc3ff805d0b4e00e205cc09307b2185c0e589bf07be1e5c02785a707aa2b1a017c01f07b200c407c869b0c2e077c180800d07b2185c0ef81dd039626fc1f183df00761e5c05080ad013200bc30c90ab0c8a01f489685d9087e084a056c0c50d410176049801d00ba3e340568025043a25aa056cabf01a6283203ec00d022a1f4403e40a1801a0454045c1e900f9007e574800d0062022408a801f00fa024c03c824707b21e5c2de8055017601b4055871913c60c344f3406d89f2024c03c8247085601b45d98bb506162eda036c093004a091c08a805b00321b74368842f0eea1bd42b2401f80f2024c018808907b200ec3cb85bd011601540368d7113d235945dc801f23dd01b603c8031137e0f6430b803b0b7a01540ee8ff9011206c40ef80d907ca1e5c339844b1eea107c25e92d1015a126c108822b0d660d9c61c83d9007616f402a83bf01420064064806d188d028603c809317660bac5df408b801a00c4044807d022902261ec8617039626fc1ef81150f2e07a403a83eb0112022c03c89e71ade2a6407d80d28117024c10e8b968113024c044813d0e661ba427a808b1745022603c8a9b1ae227a407d806280630f640188069822606f2018c0310865016603c830300b2169c5998d6d0d1635ea02cc079166a35bc3458d8280a300341ec8e8d058e0bd402280588063024c31b83d9017a06f47c280310142014405280cd00d2033c1ec8f850182014417d80d500320e8c04480b909610226049800d00060b841ec81b7037e067c6648467055e091c14c874b01ae09e40448bf481af01e45eb8685179d0356049800307b203041d182e101aa036c6648467048e035c0df89a9001a09e40448a1c81b706dc06bc0b90781035604983d9019f228c90b40cd837a0f640508f8500620334028c3d9020a00cc0f08050819b024c1ec80bd0c6e01a48db921680d3024c0de83d90142030417d80bd242e01e405287670f0e01a2050c09307b202840ce819f04220abc41540c780f2137205fc07901262d4401e8dd0814306dc1ec82e1017a005405081a1042202fc04940a180f20f640db801500b607740f081bd006202f431b82e1055e0b4417980a505323e343a580a1026902fe02d8f5c817b02f403c80fd0fb102f603c80fd01ea0a541d4803180620f62013c07901ae009a05dc079031902c68008092815f024c03383af1f1d02ae03c800d00ae2812023c047012502760498149079502667c2847e812f024c1e1921680db03ec036856e812b01e462b4093801a14d2041d15d21c23e1433a40318062002a00fc025003d014e7da8f0f03cd0146099809320710116976925d05860112018c1291d963c2c028850d083a0fc200fc0f70032423a000c3d90132007c00080950441000604c80010062277c08986fe806300c421a40018132020c00f8001012e) (ReplayFast.packedGroup 5 0x94044400f837a0f6400181a105a23e1400f8fe900360134005811306062ba4036807c800b00340de83d90006044c81c80ab0b4e01a402a400387b206f47c2801f000618dc7f4800500360de4007811b0c3201fa007c09300f2000c31b801f1fd20f6408a8005018642e426381bd1f0a006c1bc805b042208ec0fc87390f0e002c08983030b7a00ec04781090c8e12742448600800b00340018637022a003c045800d003e000c31b8fe9001e09b2001c07900160f640de81130e9e003400783d9003e009c0498079005600b400280610006008402f800f0422002c00e807314120ac4097402b800600842dd800f003e00c433280790b9e03c41e0800181260efc0548000800b01e40498003004216ec02f800f04220f640de8113003e0014015803112d2257407886b48063003401383d88057003400783d90042000c02f82110016007c00e896f004f00cc0f090bd1d5e070200ec093005a0f6401e813d03ce1ccc3ce85430b82007401981e1008d001603c83bf00022a5454e8a9b013a28a2001c093004216ec02f800f00160f640de8113034600fc0148003000a0c0c011805b00c2019c41b8014804701e41df800b07b206f408986d50dba1dbc3b48017013e00e42128d71025e361a00bc00b07b206f408980f100b10016049821100521884001c079005200fc01085bb00be003c108800b0006001409a801700320ac40c3809d05a6287c0788a468043003c0058023082a024c0138023004200b4033800f0422002c1ec81bd0226007c18180af007a1cbc11d81c30396018c532808714cd009e01180210102003c108800b07b206f4089801f05ba0c0c52c80af0cfe018a011c08107b206f408989a50102002c010800f06c2024c1ec81bd022602040058027005a019c847872f0ed21dd470c89a9247a26da010c00d00f20204007821100160f640de8113003e1d3c011803701e20724010823b06c202c48df860b012e46b2011c07901260f6400f800f001606f4089874f0102084401180150392016c11d81f90e720cc4635866480470034049802306c20ddc02e400f84220f640de8f85003e047400781990c2e01141ef83b921fe417c04d8049012601e400583d9037a044c181802307be0eec24e83b9081a18dc02f85bb005601bc0188aef15f20b4c57a4031812601e4029803118d1012e2d38170808b024c1ec800f0332185c31b8211008a079c025805f08a9012e1ec800f033206f47c2801f009324640e14045801e0844049811d07b206f4157811310562ba2021c3c915f1003e1ec822d037a0474005819f008612f400783b901b201140af80a6808b01e404983d91da6))) (q (q (ReplayFast.packedGroup 4 0x1ae42344009812601e400f800100be0f64001819d037a0684168848304c60724004800b02260c0c002903904ca029431b81dd018e109c2d581450269000603c809300d6003c002863707b2000c0d082af2072002c0de811300360474000860b013e0d843834001812601e41ec801b023a06f4089800b0e9e01ac00780050c6e000c81c80010052007416e8022803b024c007806b07b2006c08e80050c6e00040148f5b012601e41ec81bd0226002c3a780050c6e000c0d082af207204d43838022800301e41ec80050c6e000c81c80011355006e03c809307b206f4089800b0e9e003c0028637000640e400d802f135211a40d78a09203a281a00dc079000a18dc01483d9037a044c005874f00060684157801b004200741ef83e107720eec206849d18e600945a8805116910096049806b048e0092010c3d9037a044c0058005003618dc0208021009601e404983d916aa3d6c5a64021885a1094576401d812600a414483c68037024c03c874f00d618dc6ac8c3d204e169c00c8b7e801f00341ec81bd0b7649dc2ec83d9000606740de81a105a21abc24140058036001404983d9022a06f400f800303423fa400d800b02260c0c02d823b055e0094007401b8126002c1ec81bd0226007c0018303022a016c0d082d11f0a3fa400d823b055e) (ReplayFast.packedGroup 3 0x13e4049800b003e000413283d9000640e400480050c6e06f40d08aed02260abc18183c10036029419b8013083600643a580d6801300341ec8003003e00040de805f010e099400286372072044c004800f00ca00741f08974803b024c007806f00be0f640de80870226000c0ce801f201a006c041800b03420b442418303000a40e413280a504c618dc021849d077a01ec20687250abd003e049805f07b206f404381130006007c00d800b0606001481c8265014a18dc21381af0b56003c00c848717ed006e1ec8003033a06f40d082d10d72120a007c3d9001606f40898003033a068416884830606001431b81af2072)) (q (ReplayFast.packedGroup 2 0x400283d9000640e40d090e122660ef41dd841307e1002e04983d900060004078819d002240e400581bd02260c0c00281cb014a18dc0d082af0012005c3978fe1001a169c02783e114310036006803480130f640019039000203c40ce801100160d82000c009012a0f640de81130002017c043800918c6) (q (ReplayFast.packedGroup 1 0x40de800b04f206e400a805b0b76001481c80f1014a18dc0d082af00121c1c00b400b81260034035800a801b01e40068005037a007c30c80e4801b) (ReplayFast.packedGroup 0 0x1ec80071942024c1ec8003033a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28567 : (runProg 6 (evenMask 217) (s28567,get4 s28567 0) p28567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h11 h13 h50 h66 h75 h77 h98 h116 h118 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s28567 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4058,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1071,Z6860,Z1071,Z1071⟩,⟨Z1911,(R (R Z7313 u11 11) u75 75),Z1911,Z1911⟩,Z2836⟩,⟨⟨Z261,Z4350,Z261,Z261⟩,⟨(R u96 Z1229 96),Z6971,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),(R (R (R Z7391 u11 11) u75 75) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R (R Z3127 u53 53) u57 57) u63 63)⟩,⟨⟨(R u65 Z441 65),Z4666,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1409 u75 75),Z7084,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u112 Z2274 112),(R Z7620 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3397⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6741,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1575 32),(R (R Z7184 u11 11) u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2457 48),(R Z7724 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4130,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1119,(R (R Z6885 u11 11) u75 75),Z1119,Z1119⟩,⟨(R Z1974 u118 118),(R (R Z7331 u11 11) u75 75),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u113 Z2930 113)⟩,⟨⟨Z289,Z4426,Z289,Z289⟩,⟨Z1283,Z7001,Z1283,Z1283⟩,⟨Z2143,Z7511,Z2143,Z2143⟩,Z3190⟩,⟨⟨(R Z506 u66 66),Z4962,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1450 96),Z7110,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2329,(R Z7654 u116 116),Z2329,Z2329⟩,Z3463⟩,⟨⟨(R (R Z934 u66 66) u114 114),(R (R Z6765 u11 11) u75 75),(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u96 Z1644 96),Z7223,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2517 113),Z7781,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3823⟩⟩,⟨⟨⟨Z158,Z4202,Z158,Z158⟩,⟨Z1159,Z6905,Z1159,Z1159⟩,⟨Z2015,(R (R Z7349 u11 11) u75 75),Z2015,Z2015⟩,(R Z2994 u114 114)⟩,⟨⟨Z335,Z4494,Z335,Z335⟩,⟨Z1337,(R Z7023 u116 116),Z1337,Z1337⟩,⟨Z2181,Z7545,Z2181,Z2181⟩,(R (R u127 Z3259 127) u128 128)⟩,⟨⟨(R u13 Z628 13),Z6035,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨Z1501,(R Z7140 u118 118),Z1501,Z1501⟩,⟨(R u48 Z2362 48),(R Z7675 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3540⟩,⟨⟨Z983,Z6799,Z983,Z983⟩,⟨Z1770,Z7258,Z1770,Z1770⟩,⟨(R u50 Z2640 50),(R Z7804 u116 116),(R u50 Z2640 50),(R u50 Z2640 50)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4278,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1191,(R (R (R Z6926 u11 11) u75 75) u116 116),Z1191,Z1191⟩,⟨(R u48 Z2032 48),(R (R Z7375 u11 11) u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3049⟩,⟨⟨Z385,Z4574,Z385,Z385⟩,⟨Z1360,Z7051,Z1360,Z1360⟩,⟨Z2236,Z7584,Z2236,Z2236⟩,Z3333⟩,⟨⟨(R Z721 u77 77),Z6718,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1530 32),(R Z7162 u116 116),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2403 48),(R Z7706 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3644⟩,⟨⟨Z1018,Z6831,Z1018,Z1018⟩,⟨Z1828,Z7277,Z1828,Z1828⟩,⟨Z2749,Z7832,Z2749,Z2749⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4074,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1090,Z6865,Z1090,Z1090⟩,⟨(R Z1922 u97 97),(R (R Z7317 u11 11) u75 75),(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z2864⟩,⟨⟨Z267,Z4374,Z267,Z267⟩,⟨(R u96 Z1238 96),(R Z6977 u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2107 u33 33) u57 57),(R (R Z7397 u11 11) u75 75),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,(R u127 Z3135 127)⟩,⟨⟨Z471,Z4686,Z471,Z471⟩,⟨Z1413,(R Z7090 u118 118),Z1413,Z1413⟩,⟨(R u112 Z2281 112),(R Z7626 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6746,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1599 96),Z7203,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2471 48),Z7729,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4146,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1127,Z6890,Z1127,Z1127⟩,⟨Z1992,(R (R Z7336 u11 11) u75 75),Z1992,Z1992⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z296 u66 66),Z4442,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1304,Z7005,Z1304,Z1304⟩,⟨Z2165,(R Z7517 u118 118),Z2165,Z2165⟩,(R (R Z3210 u118 118) u128 128)⟩,⟨⟨(R Z511 u66 66),Z5080,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1457 96),Z7115,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2338,(R Z7661 u116 116),Z2338,Z2338⟩,Z3501⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z6771 u11 11) u75 75),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1649 96),(R Z7233 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R Z7785 u116 116),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,Z3827⟩⟩,⟨⟨⟨Z164,Z4218,Z164,Z164⟩,⟨Z1167,Z6910,Z1167,Z1167⟩,⟨Z2019,(R (R Z7362 u11 11) u75 75),Z2019,Z2019⟩,Z2999⟩,⟨⟨Z349,Z4514,Z349,Z349⟩,⟨Z1342,(R Z7027 u118 118),Z1342,Z1342⟩,⟨Z2197,(R Z7554 u116 116),Z2197,Z2197⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u13 Z637 13),(R (R (R Z6270 u11 11) u75 75) u116 116),(R u13 Z637 13),(R u13 Z637 13)⟩,⟨Z1510,(R Z7146 u116 116),Z1510,Z1510⟩,⟨(R u112 Z2376 112),(R Z7679 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3560⟩,⟨⟨Z988,Z6807,Z988,Z988⟩,⟨(R (R Z1789 u33 33) u51 51),Z7262,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨Z2647,(R Z7810 u118 118),Z2647,Z2647⟩,Z3869⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4294,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1196,Z6948,Z1196,Z1196⟩,⟨(R u48 Z2044 48),(R (R Z7379 u11 11) u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3077⟩,⟨⟨Z401,Z4598,Z401,Z401⟩,⟨Z1375,(R (R Z7057 u11 11) u75 75),Z1375,Z1375⟩,⟨(R Z2240 u75 75),Z7601,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3352⟩,⟨⟨Z770,Z6724,Z770,Z770⟩,⟨(R u32 Z1535 32),(R Z7166 u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2410 48),Z7710,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3651⟩,⟨⟨(R Z1037 u116 116),Z6835,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1851,(R Z7281 u116 116),Z1851,Z1851⟩,⟨Z2754,(R Z7841 u116 116),Z2754,Z2754⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4090,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,(R Z6871 u116 116),Z1095,Z1095⟩,⟨(R Z1950 u34 34),(R (R Z7323 u11 11) u75 75),(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R (R (R Z2887 u116 116) u118 118) u128 128)⟩,⟨⟨Z272,Z4390,Z272,Z272⟩,⟨(R u96 Z1245 96),Z6983,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2116,Z7497,Z2116,Z2116⟩,(R u127 Z3145 127)⟩,⟨⟨Z478,Z4710,Z478,Z478⟩,⟨(R u32 Z1420 32),Z7098,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2295,Z7635,Z2295,Z2295⟩,Z3445⟩,⟨⟨(R u50 Z898 50),Z6753,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1603 96),(R Z7210 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2477 112),(R Z7771 u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4162,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1143 u118 118),(R Z6896 u118 118),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z2002,(R (R Z7340 u11 11) u75 75),Z2002,Z2002⟩,Z2959⟩,⟨⟨Z305,Z4458,Z305,Z305⟩,⟨Z1312,(R Z7011 u118 118),Z1312,Z1312⟩,⟨Z2169,(R Z7534 u118 118),Z2169,Z2169⟩,(R u127 Z3251 127)⟩,⟨⟨Z591,Z5200,Z591,Z591⟩,⟨(R u13 Z1478 13),Z7121,(R u13 Z1478 13),(R u13 Z1478 13)⟩,⟨(R Z2346 u77 77),Z7665,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3515⟩,⟨⟨Z967,(R (R Z6775 u11 11) u75 75),Z967,Z967⟩,⟨(R u96 Z1655 96),Z7240,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7789 u118 118),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3832⟩⟩,⟨⟨⟨Z187,Z4238,Z187,Z187⟩,⟨Z1180,Z6914,Z1180,Z1180⟩,⟨Z2023,(R (R Z7366 u11 11) u75 75),Z2023,Z2023⟩,(R (R (R Z3025 u51 51) u57 57) u63 63)⟩,⟨⟨Z353,Z4530,Z353,Z353⟩,⟨Z1351,Z7032,Z1351,Z1351⟩,⟨(R Z2214 u11 11),Z7565,(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3319⟩,⟨⟨(R u13 Z644 13),(R Z6471 u116 116),(R u13 Z644 13),(R u13 Z644 13)⟩,⟨(R Z1516 u77 77),(R Z7152 u116 116),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u112 Z2386 112),Z7697,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3613⟩,⟨⟨Z992,(R Z6813 u118 118),Z992,Z992⟩,⟨Z1799,(R Z7266 u116 116),Z1799,Z1799⟩,⟨(R u113 Z2720 113),(R Z7819 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4314,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1201,Z6956,Z1201,Z1201⟩,⟨(R u112 Z2058 112),(R (R (R (R Z7383 u11 11) u75 75) u116 116) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3088⟩,⟨⟨Z406,Z4614,Z406,Z406⟩,⟨Z1390,(R (R (R Z7062 u11 11) u75 75) u116 116),Z1390,Z1390⟩,⟨(R u48 Z2248 48),Z7608,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3378⟩,⟨⟨(R Z774 u77 77),Z6729,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1556 96),(R (R Z7175 u11 11) u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2431 112),Z7714,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3666⟩,⟨⟨(R Z1041 u116 116),(R Z6850 u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1869 u116 116),(R Z7286 u118 118),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R Z2810 u51 51) u53 53),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4106,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1102,(R Z6877 u118 118),Z1102,Z1102⟩,⟨(R u98 Z1957 98),(R (R (R Z7327 u11 11) u75 75) u118 118),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u113 Z2921 113)⟩,⟨⟨Z282,Z4406,Z282,Z282⟩,⟨(R (R Z1278 u17 17) u57 57),(R Z6987 u118 118),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R Z2134 u97 97),Z7504,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3163⟩,⟨⟨Z492,Z4737,Z492,Z492⟩,⟨(R u96 Z1440 96),Z7103,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u13 Z2314 13),Z7639,(R u13 Z2314 13),(R u13 Z2314 13)⟩,Z3452⟩,⟨⟨Z920,(R Z6759 u118 118),Z920,Z920⟩,⟨(R u127 (R u96 Z1607 96) 127),Z7216,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u113 Z2511 113),(R Z7776 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4182,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1147 u118 118),Z6900,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2009,(R (R Z7345 u11 11) u75 75),Z2009,Z2009⟩,Z2984⟩,⟨⟨Z320,Z4478,Z320,Z320⟩,⟨Z1317,Z7018,Z1317,Z1317⟩,⟨(R u98 Z2176 98),(R Z7541 u118 118),(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R u127 Z3255 127)⟩,⟨⟨Z617,Z5483,Z617,Z617⟩,⟨(R u13 Z1485 13),Z7126,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨(R u48 Z2351 48),Z7669,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3524⟩,⟨⟨Z972,Z6793,Z972,Z972⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z7244,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2615 113),(R Z7798 u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3858⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4262,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1187,(R (R Z6921 u11 11) u75 75),Z1187,Z1187⟩,⟨Z2027,(R (R (R Z7371 u11 11) u75 75) u116 116),Z2027,Z2027⟩,Z3033⟩,⟨⟨Z379,Z4546,Z379,Z379⟩,⟨Z1355,(R Z7047 u116 116),Z1355,Z1355⟩,⟨Z2226,Z7579,Z2226,Z2226⟩,Z3325⟩,⟨⟨Z715,(R Z6658 u116 116),Z715,Z715⟩,⟨(R u32 Z1520 32),(R (R Z7158 u116 116) u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2390 112),Z7701,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3617⟩,⟨⟨Z1005,(R Z6823 u116 116),Z1005,Z1005⟩,⟨(R Z1814 u97 97),(R Z7272 u116 116),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z2731 u118 118),(R Z7823 u118 118),(R Z2731 u118 118),(R Z2731 u118 118)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4334,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1216 32),(R Z6965 u116 116),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2067 112),(R (R (R Z7387 u11 11) u75 75) u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3103 u116 116) u128 128)⟩,⟨⟨(R u13 (R u1 Z423 1) 13),Z4638,(R u13 (R u1 Z423 1) 13),(R u13 (R u1 Z423 1) 13)⟩,⟨Z1401,(R (R Z7066 u11 11) u75 75),Z1401,Z1401⟩,⟨(R u48 Z2259 48),Z7614,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3388⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6735,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1560 96),(R (R Z7180 u11 11) u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z7720 u116 116),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3677⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z6854,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z7307 u11 11) u75 75),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z2823,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4062,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1072,Z6862,Z1072,Z1072⟩,⟨(R Z1918 u97 97),(R (R (R Z7314 u11 11) u75 75) u116 116),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2840⟩,⟨⟨Z262,Z4354,Z262,Z262⟩,⟨(R u96 Z1232 96),Z6973,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),(R (R Z7393 u11 11) u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R u65 Z452 65),Z4674,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1410 u75 75),Z7086,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R u112 Z2275 112),(R Z7622 u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3417⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6742 u116 116),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1577 32),(R (R Z7185 u11 11) u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2458 48),(R Z7725 u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3701⟩⟩,⟨⟨⟨Z88,Z4134,Z88,Z88⟩,⟨Z1121,Z6887,Z1121,Z1121⟩,⟨Z1977,(R (R Z7332 u11 11) u75 75),Z1977,Z1977⟩,(R u113 Z2933 113)⟩,⟨⟨Z293,Z4430,Z293,Z293⟩,⟨Z1284,Z7002,Z1284,Z1284⟩,⟨Z2146,Z7513,Z2146,Z2146⟩,Z3191⟩,⟨⟨(R Z507 u66 66),Z4971,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1451 96),(R Z7112 u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2332,(R Z7655 u118 118),Z2332,Z2332⟩,Z3464⟩,⟨⟨Z936,(R (R Z6766 u11 11) u75 75),Z936,Z936⟩,⟨(R u96 Z1645 96),Z7224,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2519 113),(R (R Z7782 u116 116) u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3824⟩⟩,⟨⟨⟨Z159,Z4206,Z159,Z159⟩,⟨Z1160,Z6906,Z1160,Z1160⟩,⟨Z2016,(R (R Z7350 u11 11) u75 75),Z2016,Z2016⟩,(R Z2996 u114 114)⟩,⟨⟨Z342,Z4498,Z342,Z342⟩,⟨Z1338,(R Z7024 u116 116),Z1338,Z1338⟩,⟨(R u98 Z2182 98),Z7551,(R u98 Z2182 98),(R u98 Z2182 98)⟩,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨(R u13 Z630 13),Z6045,(R u13 Z630 13),(R u13 Z630 13)⟩,⟨Z1503,Z7142,Z1503,Z1503⟩,⟨(R u48 Z2363 48),(R Z7676 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3555⟩,⟨⟨Z984,(R Z6800 u116 116),Z984,Z984⟩,⟨Z1783,(R Z7259 u116 116),Z1783,Z1783⟩,⟨(R u50 Z2641 50),(R Z7806 u116 116),(R u50 Z2641 50),(R u50 Z2641 50)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4282,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1192,(R (R (R Z6927 u11 11) u75 75) u118 118),Z1192,Z1192⟩,⟨(R u48 Z2035 48),(R (R Z7376 u11 11) u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3052⟩,⟨⟨Z386,Z4578,Z386,Z386⟩,⟨Z1362,(R (R Z7054 u11 11) u75 75),Z1362,Z1362⟩,⟨(R Z2237 u75 75),Z7597,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3335⟩,⟨⟨Z723,Z6720,Z723,Z723⟩,⟨(R u32 Z1531 32),(R Z7163 u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2405 48),(R Z7707 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3645⟩,⟨⟨Z1027,Z6832,Z1027,Z1027⟩,⟨(R u98 Z1845 98),(R (R Z7278 u116 116) u118 118),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2750,(R (R Z7833 u116 116) u118 118),Z2750,Z2750⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4078,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1091,Z6868,Z1091,Z1091⟩,⟨(R Z1923 u97 97),(R (R Z7318 u11 11) u75 75),(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2865⟩,⟨⟨Z268,Z4378,Z268,Z268⟩,⟨(R u96 Z1241 96),Z6978,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2108 u33 33) u57 57),Z7489,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3139⟩,⟨⟨Z472,Z4694,Z472,Z472⟩,⟨(R u32 Z1414 32),Z7091,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2285 112),Z7627,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3434⟩,⟨⟨Z883,(R (R Z6748 u11 11) u75 75),Z883,Z883⟩,⟨(R u96 Z1600 96),Z7206,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2472 112),Z7731,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4150,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1133,Z6893,Z1133,Z1133⟩,⟨Z1993,(R (R (R Z7337 u11 11) u75 75) u116 116),Z1993,Z1993⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z298 u66 66),Z4446,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1305,Z7007,Z1305,Z1305⟩,⟨Z2166,Z7519,Z2166,Z2166⟩,(R u127 Z3248 127)⟩,⟨⟨Z565,Z5127,Z565,Z565⟩,⟨(R u96 Z1458 96),Z7117,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2343 u77 77),(R Z7662 u118 118),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3503⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R (R Z6772 u11 11) u75 75),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1650 96),Z7235,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z7786 u116 116),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z3829⟩⟩,⟨⟨⟨Z173,Z4222,Z173,Z173⟩,⟨Z1173,(R Z6911 u116 116),Z1173,Z1173⟩,⟨Z2020,(R (R Z7363 u11 11) u75 75),Z2020,Z2020⟩,Z3009⟩,⟨⟨Z350,Z4518,Z350,Z350⟩,⟨Z1347,(R Z7028 u118 118),Z1347,Z1347⟩,⟨Z2203,(R Z7555 u116 116),Z2203,Z2203⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u13 Z639 13),(R (R (R Z6274 u11 11) u75 75) u118 118),(R u13 Z639 13),(R u13 Z639 13)⟩,⟨(R Z1513 u77 77),(R Z7147 u118 118),(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u112 Z2377 112),(R Z7680 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3561⟩,⟨⟨Z989,Z6809,Z989,Z989⟩,⟨(R (R Z1791 u33 33) u51 51),Z7263,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨Z2648,(R Z7811 u118 118),Z2648,Z2648⟩,Z3870⟩⟩,⟨⟨⟨(R u13 (R u1 Z211 1) 13),Z4298,(R u13 (R u1 Z211 1) 13),(R u13 (R u1 Z211 1) 13)⟩,⟨Z1197,Z6950,Z1197,Z1197⟩,⟨(R u48 Z2045 48),(R (R Z7380 u11 11) u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3078⟩,⟨⟨Z403,Z4602,Z403,Z403⟩,⟨(R Z1383 u11 11),(R (R Z7059 u11 11) u75 75),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R Z2241 u75 75),Z7605,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3372⟩,⟨⟨(R (R Z771 u75 75) u77 77),(R Z6725 u116 116),(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u96 Z1546 96),Z7167,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2428 112),Z7711,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3661⟩,⟨⟨(R Z1038 u116 116),Z6836,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1853,(R Z7283 u118 118),Z1853,Z1853⟩,⟨Z2787,(R Z7842 u116 116),Z2787,Z2787⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4094,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1096,(R Z6872 u116 116),Z1096,Z1096⟩,⟨(R u98 Z1951 98),(R (R Z7324 u11 11) u75 75),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R (R (R Z2888 u116 116) u118 118) u128 128)⟩,⟨⟨Z276,Z4394,Z276,Z276⟩,⟨(R u96 Z1247 96),Z6984,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2130 u97 97),Z7498,(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u127 Z3147 127)⟩,⟨⟨Z479,Z4714,Z479,Z479⟩,⟨(R u32 Z1426 32),Z7099,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u13 Z2304 13),Z7636,(R u13 Z2304 13),(R u13 Z2304 13)⟩,Z3446⟩,⟨⟨(R u50 Z899 50),Z6755,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1604 96),Z7212,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2478 112),Z7772,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4166,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1144 u118 118),Z6897,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z2004,(R (R Z7341 u11 11) u75 75),Z2004,Z2004⟩,Z2962⟩,⟨⟨Z308,Z4462,Z308,Z308⟩,⟨Z1313,Z7015,Z1313,Z1313⟩,⟨(R u98 Z2170 98),Z7536,(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z612 u75 75),Z5365,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u13 Z1480 13),(R Z7122 u116 116),(R u13 Z1480 13),(R u13 Z1480 13)⟩,⟨(R Z2347 u77 77),Z7666,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3519⟩,⟨⟨Z968,(R (R Z6776 u11 11) u75 75),Z968,Z968⟩,⟨(R (R u96 Z1658 96) u128 128),Z7241,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u113 Z2612 113),(R Z7790 u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3852⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4246,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1181,Z6915,Z1181,Z1181⟩,⟨Z2024,(R (R Z7368 u11 11) u75 75),Z2024,Z2024⟩,(R u127 Z3030 127)⟩,⟨⟨Z354,Z4534,Z354,Z354⟩,⟨Z1352,Z7033,Z1352,Z1352⟩,⟨Z2217,Z7569,Z2217,Z2217⟩,Z3320⟩,⟨⟨(R u13 Z676 13),(R Z6473 u118 118),(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R Z1517 u77 77),(R Z7153 u118 118),(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u112 Z2387 112),Z7698,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3614⟩,⟨⟨Z993,Z6814,Z993,Z993⟩,⟨Z1800,(R Z7267 u118 118),Z1800,Z1800⟩,⟨(R u113 Z2724 113),(R Z7820 u116 116),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4318,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1203 32),Z6960,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2061 112),(R (R (R Z7384 u11 11) u75 75) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3094⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z4626,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨Z1395,(R (R (R Z7063 u11 11) u75 75) u118 118),Z1395,Z1395⟩,⟨(R u48 Z2249 48),Z7611,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3380⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6731,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1557 96),(R (R Z7176 u11 11) u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2432 112),Z7717,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3668⟩,⟨⟨Z1042,(R Z6851 u118 118),Z1042,Z1042⟩,⟨Z1871,Z7287,Z1871,Z1871⟩,(R (R (R Z2813 u51 51) u53 53) u63 63),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4114,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,Z6879,Z1103,Z1103⟩,⟨Z1959,(R (R Z7328 u11 11) u75 75),Z1959,Z1959⟩,(R u113 Z2924 113)⟩,⟨⟨Z283,Z4410,Z283,Z283⟩,⟨(R (R Z1279 u17 17) u57 57),Z6988,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R Z2135 u97 97),Z7505,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3181⟩,⟨⟨Z497,Z4743,Z497,Z497⟩,⟨(R u96 Z1444 96),Z7104,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u13 Z2315 13),Z7640,(R u13 Z2315 13),(R u13 Z2315 13)⟩,Z3454⟩,⟨⟨(R Z931 u114 114),Z6760,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u127 (R u96 Z1608 96) 127),Z7218,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u113 Z2512 113),(R Z7777 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4190,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,(R (R Z6901 u11 11) u75 75),Z1148,Z1148⟩,⟨Z2010,(R (R Z7346 u11 11) u75 75),Z2010,Z2010⟩,Z2985⟩,⟨⟨Z323,Z4482,Z323,Z323⟩,⟨Z1327,Z7020,Z1327,Z1327⟩,⟨(R u98 Z2177 98),Z7542,(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u13 Z621 13),Z5495,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u13 Z1486 13),Z7137,(R u13 Z1486 13),(R u13 Z1486 13)⟩,⟨(R u48 Z2359 48),Z7670,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3525⟩,⟨⟨Z979,Z6795,Z979,Z979⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z7245,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2616 113),Z7799,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3859⟩⟩,⟨⟨⟨Z194,Z4266,Z194,Z194⟩,⟨Z1188,(R (R Z6923 u11 11) u75 75),Z1188,Z1188⟩,⟨Z2028,(R (R (R Z7372 u11 11) u75 75) u118 118),Z2028,Z2028⟩,(R u127 Z3042 127)⟩,⟨⟨Z380,Z4558,Z380,Z380⟩,⟨Z1356,(R Z7048 u118 118),Z1356,Z1356⟩,⟨Z2227,Z7581,Z2227,Z2227⟩,Z3326⟩,⟨⟨(R Z718 u77 77),(R Z6662 u116 116),(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u32 Z1521 32),(R Z7159 u116 116),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2399,Z7702,Z2399,Z2399⟩,Z3618⟩,⟨⟨Z1015,(R Z6824 u118 118),Z1015,Z1015⟩,⟨(R Z1815 u97 97),(R Z7273 u118 118),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u50 Z2746 50),(R Z7825 u118 118),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4338,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1218 32),(R Z6966 u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2070 112),(R (R (R Z7388 u11 11) u75 75) u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z3104 u116 116) u128 128)⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z4642,(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨Z1404,(R (R Z7067 u11 11) u75 75),Z1404,Z1404⟩,⟨(R u48 Z2261 48),Z7617,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3393⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6737,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1561 96),(R (R Z7181 u11 11) u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2436 112),(R Z7721 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3680⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z6856,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z7308 u11 11) u75 75),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R u127 Z2827 127),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4066,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1077,(R Z6863 u116 116),Z1077,Z1077⟩,⟨(R Z1919 u97 97),(R (R (R Z7315 u11 11) u75 75) u118 118),(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z2841⟩,⟨⟨Z263,Z4362,Z263,Z263⟩,⟨(R u96 Z1235 96),Z6974,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2083,(R (R Z7394 u11 11) u75 75),Z2083,Z2083⟩,(R (R (R Z3131 u53 53) u57 57) u63 63)⟩,⟨⟨(R (R Z455 u75 75) u77 77),Z4678,(R (R Z455 u75 75) u77 77),(R (R Z455 u75 75) u77 77)⟩,⟨(R Z1411 u75 75),Z7087,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2279 112),(R Z7623 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3418⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6743 u118 118),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1578 32),(R (R Z7186 u11 11) u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2459 48),(R Z7726 u118 118),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4138,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1122,Z6888,Z1122,Z1122⟩,⟨Z1989,(R (R Z7334 u11 11) u75 75),Z1989,Z1989⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z294 u66 66),Z4434,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1301,(R Z7003 u116 116),Z1301,Z1301⟩,⟨(R Z2162 u34 34),Z7514,(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4991,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1452 96),(R Z7113 u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2333,Z7656,Z2333,Z2333⟩,Z3465⟩,⟨⟨Z941,(R (R Z6768 u11 11) u75 75),Z941,Z941⟩,⟨(R u96 Z1646 96),Z7227,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),(R Z7783 u116 116),(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,Z3825⟩⟩,⟨⟨⟨Z160,Z4210,Z160,Z160⟩,⟨Z1161,Z6908,Z1161,Z1161⟩,⟨Z2017,(R (R Z7351 u11 11) u75 75),Z2017,Z2017⟩,(R Z2997 u114 114)⟩,⟨⟨Z347,Z4502,Z347,Z347⟩,⟨Z1340,(R Z7025 u116 116),Z1340,Z1340⟩,⟨Z2185,(R (R Z7552 u116 116) u118 118),Z2185,Z2185⟩,(R (R u127 Z3261 127) u128 128)⟩,⟨⟨(R u13 Z631 13),(R Z6081 u118 118),(R u13 Z631 13),(R u13 Z631 13)⟩,⟨Z1505,Z7144,Z1505,Z1505⟩,⟨(R u48 Z2364 48),(R Z7677 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3557⟩,⟨⟨Z985,Z6803,Z985,Z985⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7260 u118 118),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2645,(R Z7807 u116 116),Z2645,Z2645⟩,Z3866⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z4286,(R u13 (R u1 Z205 1) 13),(R u13 (R u1 Z205 1) 13)⟩,⟨Z1193,(R (R Z6928 u11 11) u75 75),Z1193,Z1193⟩,⟨(R u48 Z2038 48),(R (R (R Z7377 u11 11) u75 75) u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3054⟩,⟨⟨Z392,Z4582,Z392,Z392⟩,⟨Z1369,(R (R Z7055 u11 11) u75 75),Z1369,Z1369⟩,⟨(R Z2238 u75 75),(R Z7599 u116 116),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3337⟩,⟨⟨Z724,Z6722,Z724,Z724⟩,⟨(R u32 Z1532 32),(R Z7164 u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2406 48),Z7708,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3647⟩,⟨⟨Z1029,(R Z6833 u116 116),Z1029,Z1029⟩,⟨(R u98 Z1846 98),(R Z7279 u116 116),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u50 Z2752 50),(R Z7837 u116 116),(R u50 Z2752 50),(R u50 Z2752 50)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4082,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1093,(R (R Z6869 u116 116) u118 118),Z1093,Z1093⟩,⟨Z1924,(R (R Z7320 u11 11) u75 75),Z1924,Z1924⟩,Z2866⟩,⟨⟨Z269,Z4382,Z269,Z269⟩,⟨(R u96 Z1242 96),Z6979,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2109 u33 33) u57 57),Z7490,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3141⟩,⟨⟨Z475,Z4698,Z475,Z475⟩,⟨(R u32 Z1418 32),Z7092,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2286 112),Z7629,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3436⟩,⟨⟨Z894,Z6750,Z894,Z894⟩,⟨(R u96 Z1601 96),Z7207,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2473 112),Z7769,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4154,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1138,Z6894,Z1138,Z1138⟩,⟨Z1996,(R (R (R Z7338 u11 11) u75 75) u118 118),Z1996,Z1996⟩,Z2946⟩,⟨⟨(R Z299 u66 66),Z4450,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1306,Z7008,Z1306,Z1306⟩,⟨(R u98 Z2167 98),Z7521,(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z588 u11 11),Z5174,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1466,Z7119,Z1466,Z1466⟩,⟨(R Z2344 u77 77),Z7663,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3505⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R (R (R Z6773 u11 11) u75 75) u116 116),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1652 96),Z7236,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7787 u118 118),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3830⟩⟩,⟨⟨⟨Z184,Z4230,Z184,Z184⟩,⟨Z1177,(R Z6912 u118 118),Z1177,Z1177⟩,⟨Z2021,(R (R (R Z7364 u11 11) u75 75) u116 116),Z2021,Z2021⟩,(R (R (R Z3021 u51 51) u57 57) u63 63)⟩,⟨⟨Z351,Z4522,Z351,Z351⟩,⟨Z1348,(R Z7029 u118 118),Z1348,Z1348⟩,⟨Z2206,(R Z7558 u118 118),Z2206,Z2206⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u13 Z640 13),(R Z6381 u118 118),(R u13 Z640 13),(R u13 Z640 13)⟩,⟨Z1514,Z7148,Z1514,Z1514⟩,⟨(R u112 Z2378 112),(R Z7681 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3566⟩,⟨⟨Z990,Z6811,Z990,Z990⟩,⟨Z1796,Z7264,Z1796,Z1796⟩,⟨(R u113 Z2718 113),Z7812,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3871⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),Z4302,(R u13 (R u1 Z212 1) 13),(R u13 (R u1 Z212 1) 13)⟩,⟨Z1198,(R Z6954 u118 118),Z1198,Z1198⟩,⟨(R u48 Z2048 48),(R (R Z7381 u11 11) u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3081⟩,⟨⟨Z404,Z4606,Z404,Z404⟩,⟨(R Z1385 u11 11),(R (R Z7060 u11 11) u75 75),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2242,(R Z7606 u116 116),Z2242,Z2242⟩,Z3375⟩,⟨⟨(R (R Z772 u75 75) u77 77),(R Z6726 u118 118),(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u96 Z1547 96),Z7169,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2429 112),(R Z7712 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3663⟩,⟨⟨(R Z1039 u116 116),Z6848,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u98 Z1857 98),(R Z7284 u118 118),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2797,(R Z7847 u118 118),Z2797,Z2797⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4098,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1100,(R Z6874 u118 118),Z1100,Z1100⟩,⟨Z1954,(R (R Z7325 u11 11) u75 75),Z1954,Z1954⟩,(R (R Z2890 u118 118) u128 128)⟩,⟨⟨Z277,Z4398,Z277,Z277⟩,⟨Z1254,Z6985,Z1254,Z1254⟩,⟨(R Z2131 u97 97),Z7501,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3156⟩,⟨⟨Z480,Z4722,Z480,Z480⟩,⟨(R u32 Z1431 32),(R Z7101 u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2312,(R Z7637 u116 116),Z2312,Z2312⟩,Z3447⟩,⟨⟨(R u50 Z901 50),Z6757,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u127 (R u96 Z1605 96) 127),Z7213,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u112 Z2481 112),Z7774,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4170,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1145 u118 118),Z6898,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2006,(R (R Z7342 u11 11) u75 75),Z2006,Z2006⟩,(R u50 Z2964 50)⟩,⟨⟨Z309,Z4470,Z309,Z309⟩,⟨Z1315,(R Z7016 u116 116),Z1315,Z1315⟩,⟨(R u98 Z2171 98),Z7539,(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z614 u75 75),Z5393,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u13 Z1483 13),(R Z7123 u118 118),(R u13 Z1483 13),(R u13 Z1483 13)⟩,⟨Z2348,(R Z7667 u116 116),Z2348,Z2348⟩,Z3521⟩,⟨⟨Z969,(R (R Z6777 u11 11) u75 75),Z969,Z969⟩,⟨(R u98 Z1749 98),(R Z7242 u116 116),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2613 113),Z7792,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3854⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4254,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1185,Z6916,Z1185,Z1185⟩,⟨Z2025,(R (R Z7369 u11 11) u75 75),Z2025,Z2025⟩,(R u127 Z3031 127)⟩,⟨⟨Z377,Z4538,Z377,Z377⟩,⟨Z1353,(R (R Z7037 u11 11) u75 75),Z1353,Z1353⟩,⟨Z2218,Z7570,Z2218,Z2218⟩,Z3321⟩,⟨⟨Z697,Z6529,Z697,Z697⟩,⟨(R Z1518 u77 77),Z7154,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u112 Z2388 112),(R Z7699 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3615⟩,⟨⟨Z999,Z6815,Z999,Z999⟩,⟨(R Z1812 u97 97),Z7268,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2725 113),(R Z7821 u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4322,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1206 32),Z6962,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2064 112),(R (R (R Z7385 u11 11) u75 75) u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R Z3099 u116 116) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4630,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,(R (R Z7064 u11 11) u75 75),Z1397,Z1397⟩,⟨(R u48 Z2254 48),(R Z7612 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3384⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6732 u11 11) u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1558 96),(R (R Z7177 u11 11) u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R (R Z7718 u116 116) u118 118),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3670⟩,⟨⟨Z1044,Z6852,Z1044,Z1044⟩,⟨Z1873,Z7289,Z1873,Z1873⟩,(R u127 Z2821 127),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4122,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,Z6880,Z1105,Z1105⟩,⟨(R u98 Z1963 98),(R (R Z7329 u11 11) u75 75),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u113 Z2927 113)⟩,⟨⟨Z287,Z4414,Z287,Z287⟩,⟨(R (R Z1280 u17 17) u57 57),Z6990,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2136,Z7508,Z2136,Z2136⟩,Z3182⟩,⟨⟨Z498,Z4923,Z498,Z498⟩,⟨(R u96 Z1445 96),Z7107,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2326,Z7641,Z2326,Z2326⟩,Z3456⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z6761,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u32 Z1642 32),(R Z7221 u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2514 113),Z7778,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3820⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4194,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1149,Z6903,Z1149,Z1149⟩,⟨Z2013,(R (R (R Z7347 u11 11) u75 75) u116 116),Z2013,Z2013⟩,Z2988⟩,⟨⟨Z326,Z4486,Z326,Z326⟩,⟨Z1333,Z7021,Z1333,Z1333⟩,⟨(R u98 Z2179 98),Z7543,(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u13 Z622 13),Z5582,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨Z1497,Z7138,Z1497,Z1497⟩,⟨(R u48 Z2360 48),Z7672,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3531⟩,⟨⟨Z980,Z6797,Z980,Z980⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z7246,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2617 113),Z7801,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4270,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1189,(R (R Z6924 u11 11) u75 75),Z1189,Z1189⟩,⟨Z2029,(R (R Z7373 u11 11) u75 75),Z2029,Z2029⟩,(R u127 Z3043 127)⟩,⟨⟨Z382,Z4566,Z382,Z382⟩,⟨Z1357,Z7049,Z1357,Z1357⟩,⟨Z2229,(R Z7582 u116 116),Z2229,Z2229⟩,Z3327⟩,⟨⟨(R Z719 u77 77),Z6713,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u32 Z1522 32),(R Z7160 u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2401,Z7704,Z2401,Z2401⟩,Z3619⟩,⟨⟨Z1016,Z6828,Z1016,Z1016⟩,⟨(R Z1817 u97 97),Z7274,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u50 Z2747 50),(R Z7826 u118 118),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3974⟩⟩,⟨⟨⟨(R Z244 u77 77),Z4342,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u32 Z1219 32),Z6967,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),(R (R (R Z7389 u11 11) u75 75) u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3105⟩,⟨⟨(R u1 Z426 1),Z4650,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1407 u75 75),Z7082,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u112 Z2269 112),(R (R Z7618 u116 116) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3394⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6739,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1570,(R (R (R Z7182 u11 11) u75 75) u116 116),Z1570,Z1570⟩,⟨(R u127 (R u112 Z2437 112) 127),(R Z7722 u116 116),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3684⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R Z6857 u116 116),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1899,(R (R Z7309 u11 11) u75 75),Z1899,Z1899⟩,(R u127 Z2831 127),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4070,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1089,(R Z6864 u118 118),Z1089,Z1089⟩,⟨(R Z1920 u97 97),(R (R Z7316 u11 11) u75 75),(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2862⟩,⟨⟨Z265,Z4370,Z265,Z265⟩,⟨(R u96 Z1236 96),(R Z6976 u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2084,(R (R Z7395 u11 11) u75 75),Z2084,Z2084⟩,(R u127 Z3134 127)⟩,⟨⟨Z459,Z4682,Z459,Z459⟩,⟨(R Z1412 u75 75),(R Z7089 u116 116),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u112 Z2280 112),(R Z7624 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6745,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 Z1580 32),(R (R Z7187 u11 11) u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2460 48),Z7728,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4142,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1126,Z6889,Z1126,Z1126⟩,⟨Z1990,(R (R Z7335 u11 11) u75 75),Z1990,Z1990⟩,(R u113 Z2936 113)⟩,⟨⟨(R Z295 u66 66),Z4438,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1302,(R Z7004 u118 118),Z1302,Z1302⟩,⟨(R u98 Z2164 98),(R Z7516 u116 116),(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R Z510 u66 66),Z5062,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1456 96),Z7114,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2335,Z7659,Z2335,Z2335⟩,Z3500⟩,⟨⟨Z953,(R (R Z6770 u11 11) u75 75),Z953,Z953⟩,⟨(R u96 Z1648 96),(R Z7232 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u50 (R u49 Z2523 49) 50),(R Z7784 u116 116),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,Z3826⟩⟩,⟨⟨⟨Z161,Z4214,Z161,Z161⟩,⟨Z1164,Z6909,Z1164,Z1164⟩,⟨Z2018,(R (R Z7352 u11 11) u75 75),Z2018,Z2018⟩,(R Z2998 u114 114)⟩,⟨⟨Z348,Z4506,Z348,Z348⟩,⟨Z1341,(R Z7026 u116 116),Z1341,Z1341⟩,⟨Z2189,(R Z7553 u116 116),Z2189,Z2189⟩,(R (R u127 Z3262 127) u128 128)⟩,⟨⟨(R u13 Z634 13),(R (R Z6243 u11 11) u75 75),(R u13 Z634 13),(R u13 Z634 13)⟩,⟨Z1507,Z7145,Z1507,Z1507⟩,⟨(R u112 Z2375 112),(R Z7678 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3559⟩,⟨⟨Z986,Z6804,Z986,Z986⟩,⟨(R (R Z1788 u33 33) u51 51),Z7261,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨Z2646,(R Z7808 u118 118),Z2646,Z2646⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4290,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1195,(R (R Z6931 u11 11) u75 75),Z1195,Z1195⟩,⟨(R u48 Z2039 48),(R (R (R Z7378 u11 11) u75 75) u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3075⟩,⟨⟨Z398,Z4590,Z398,Z398⟩,⟨Z1371,(R (R Z7056 u11 11) u75 75),Z1371,Z1371⟩,⟨(R Z2239 u75 75),(R Z7600 u118 118),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3339⟩,⟨⟨(R Z749 u11 11),Z6723,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1534 32),(R Z7165 u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2408 48),Z7709,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3649⟩,⟨⟨Z1036,(R Z6834 u118 118),Z1036,Z1036⟩,⟨(R u98 Z1848 98),(R Z7280 u116 116),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u50 Z2753 50),(R Z7839 u116 116),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4086,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1094,(R Z6870 u116 116),Z1094,Z1094⟩,⟨Z1934,(R (R Z7321 u11 11) u75 75),Z1934,Z1934⟩,Z2876⟩,⟨⟨Z270,Z4386,Z270,Z270⟩,⟨(R u96 Z1244 96),Z6981,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2110,(R Z7495 u116 116),Z2110,Z2110⟩,(R u127 Z3143 127)⟩,⟨⟨Z477,Z4702,Z477,Z477⟩,⟨(R u32 Z1419 32),Z7096,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2287 112),Z7634,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3437⟩,⟨⟨(R u50 Z896 50),Z6751,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u127 (R u96 Z1602 96) 127),Z7208,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u112 Z2474 112),(R Z7770 u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4158,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1142,(R Z6895 u116 116),Z1142,Z1142⟩,⟨Z2001,(R (R Z7339 u11 11) u75 75),Z2001,Z2001⟩,Z2958⟩,⟨⟨Z300,Z4454,Z300,Z300⟩,⟨Z1307,(R Z7010 u116 116),Z1307,Z1307⟩,⟨Z2168,(R Z7533 u116 116),Z2168,Z2168⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z590 u11 11),Z5179,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1477,Z7120,Z1477,Z1477⟩,⟨(R Z2345 u77 77),Z7664,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3506⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R (R (R Z6774 u11 11) u75 75) u118 118),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1653 96),Z7239,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7788 u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3831⟩⟩,⟨⟨⟨Z186,Z4234,Z186,Z186⟩,⟨Z1178,Z6913,Z1178,Z1178⟩,⟨Z2022,(R (R (R Z7365 u11 11) u75 75) u118 118),Z2022,Z2022⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z352,Z4526,Z352,Z352⟩,⟨Z1350,(R Z7030 u118 118),Z1350,Z1350⟩,⟨(R Z2211 u11 11),(R Z7560 u118 118),(R Z2211 u11 11),(R Z2211 u11 11)⟩,Z3317⟩,⟨⟨(R u13 Z643 13),(R Z6469 u116 116),(R u13 Z643 13),(R u13 Z643 13)⟩,⟨(R Z1515 u77 77),Z7151,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2385 112),Z7687,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3572⟩,⟨⟨Z991,(R Z6812 u116 116),Z991,Z991⟩,⟨Z1797,Z7265,Z1797,Z1797⟩,⟨(R u113 Z2719 113),Z7815,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3872⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4306,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1200,Z6955,Z1200,Z1200⟩,⟨(R u48 Z2050 48),(R (R Z7382 u11 11) u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3082⟩,⟨⟨Z405,Z4610,Z405,Z405⟩,⟨Z1388,(R (R Z7061 u11 11) u75 75),Z1388,Z1388⟩,⟨(R u48 Z2247 48),(R Z7607 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3376⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z6727,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1548 96),(R (R Z7174 u11 11) u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z7713 u118 118),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3665⟩,⟨⟨(R Z1040 u116 116),Z6849,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u98 Z1859 98),(R Z7285 u118 118),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R (R (R Z2809 u51 51) u53 53) u63 63),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4102,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1101,(R Z6876 u118 118),Z1101,Z1101⟩,⟨(R u98 Z1955 98),(R (R (R Z7326 u11 11) u75 75) u116 116),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R (R (R Z2892 u116 116) u118 118) u128 128)⟩,⟨⟨Z281,Z4402,Z281,Z281⟩,⟨Z1255,(R Z6986 u116 116),Z1255,Z1255⟩,⟨(R Z2133 u97 97),Z7503,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3158⟩,⟨⟨Z484,Z4734,Z484,Z484⟩,⟨(R u32 Z1432 32),(R Z7102 u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u13 Z2313 13),(R Z7638 u118 118),(R u13 Z2313 13),(R u13 Z2313 13)⟩,Z3449⟩,⟨⟨(R u50 Z903 50),(R Z6758 u116 116),(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u96 Z1606 96),Z7214,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R u112 Z2487 112) u128 128),Z7775,(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4174,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1146 u118 118),Z6899,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2007,(R (R Z7344 u11 11) u75 75),Z2007,Z2007⟩,Z2965⟩,⟨⟨Z310,Z4474,Z310,Z310⟩,⟨Z1316,(R Z7017 u118 118),Z1316,Z1316⟩,⟨Z2172,(R Z7540 u116 116),Z2172,Z2172⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z616 u75 75),Z5450,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1484,Z7124,Z1484,Z1484⟩,⟨(R u48 Z2350 48),(R Z7668 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3522⟩,⟨⟨Z970,(R (R Z6778 u11 11) u75 75),Z970,Z970⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z7243 u118 118),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u113 Z2614 113),(R Z7797 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3856⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4258,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1186,(R (R Z6920 u11 11) u75 75),Z1186,Z1186⟩,⟨Z2026,(R (R Z7370 u11 11) u75 75),Z2026,Z2026⟩,(R u127 Z3032 127)⟩,⟨⟨Z378,Z4542,Z378,Z378⟩,⟨Z1354,Z7039,Z1354,Z1354⟩,⟨Z2223,(R Z7572 u116 116),Z2223,Z2223⟩,Z3323⟩,⟨⟨Z714,Z6595,Z714,Z714⟩,⟨Z1519,Z7157,Z1519,Z1519⟩,⟨(R u112 Z2389 112),(R Z7700 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3616⟩,⟨⟨Z1001,Z6816,Z1001,Z1001⟩,⟨(R Z1813 u97 97),Z7270,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2726 113),(R Z7822 u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4326,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1210 32),Z6964,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2065 112),(R (R (R Z7386 u11 11) u75 75) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u1 Z415 1),Z4634,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1399,(R (R Z7065 u11 11) u75 75),Z1399,Z1399⟩,⟨(R u48 Z2255 48),(R Z7613 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3385⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6734,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1559 96),(R (R Z7179 u11 11) u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2434 112),(R Z7719 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3675⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6853,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1894 u33 33) u53 53),Z7292,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R u127 Z2822 127),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4126,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,Z6884,Z1114,Z1114⟩,⟨(R u98 Z1968 98),(R (R Z7330 u11 11) u75 75),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u113 Z2928 113)⟩,⟨⟨Z288,Z4422,Z288,Z288⟩,⟨Z1281,Z6991,Z1281,Z1281⟩,⟨Z2140,Z7509,Z2140,Z2140⟩,Z3184⟩,⟨⟨Z504,Z4929,Z504,Z504⟩,⟨(R u96 Z1446 96),Z7109,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2327,Z7642,Z2327,Z2327⟩,Z3460⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z6762,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u96 Z1643 96),(R Z7222 u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2515 113),Z7780,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3821⟩⟩,⟨⟨⟨Z141,Z4198,Z141,Z141⟩,⟨Z1152,Z6904,Z1152,Z1152⟩,⟨Z2014,(R (R (R Z7348 u11 11) u75 75) u118 118),Z2014,Z2014⟩,(R Z2993 u114 114)⟩,⟨⟨Z334,Z4490,Z334,Z334⟩,⟨Z1335,(R (R Z7022 u116 116) u118 118),Z1335,Z1335⟩,⟨(R u98 Z2180 98),Z7544,(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R (R u127 Z3258 127) u128 128)⟩,⟨⟨(R u13 Z625 13),Z5656,(R u13 Z625 13),(R u13 Z625 13)⟩,⟨Z1499,(R Z7139 u116 116),Z1499,Z1499⟩,⟨(R u48 Z2361 48),(R Z7674 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3533⟩,⟨⟨Z982,Z6798,Z982,Z982⟩,⟨Z1765,Z7247,Z1765,Z1765⟩,⟨(R Z2626 u116 116),(R (R Z7803 u116 116) u118 118),(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z4274,(R u13 (R u1 Z199 1) 13),(R u13 (R u1 Z199 1) 13)⟩,⟨Z1190,(R (R Z6925 u11 11) u75 75),Z1190,Z1190⟩,⟨Z2030,(R (R Z7374 u11 11) u75 75),Z2030,Z2030⟩,(R u127 Z3044 127)⟩,⟨⟨Z383,Z4570,Z383,Z383⟩,⟨Z1358,Z7050,Z1358,Z1358⟩,⟨Z2232,(R Z7583 u118 118),Z2232,Z2232⟩,Z3328⟩,⟨⟨(R Z720 u77 77),(R (R Z6715 u11 11) u75 75),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u32 Z1523 32),(R Z7161 u116 116),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2402 48),Z7705,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3620⟩,⟨⟨Z1017,Z6830,Z1017,Z1017⟩,⟨Z1818,Z7276,Z1818,Z1818⟩,⟨Z2748,Z7828,Z2748,Z2748⟩,Z3978⟩⟩,⟨⟨⟨Z247,Z4346,Z247,Z247⟩,⟨(R u32 Z1221 32),Z6968,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),(R (R (R Z7390 u11 11) u75 75) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3115⟩,⟨⟨(R u65 Z440 65),Z4654,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,Z7083,Z1408,Z1408⟩,⟨(R u112 Z2273 112),(R Z7619 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3395⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6740,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1573 32),(R (R (R Z7183 u11 11) u75 75) u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2456 48),(R Z7723 u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3688⟩,⟨⟨Z1070,(R Z6858 u118 118),Z1070,Z1070⟩,⟨Z1905,(R (R Z7311 u11 11) u75 75),Z1905,Z1905⟩,(R u127 Z2833 127),Z4050⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28567 ok28567)
