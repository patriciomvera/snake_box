import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s33220 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 918826693899681832) (lf 1138821) (lf 1138821)) (node (lf 33538124898317) (lf 909811792090505242) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893165199) (lf 1071934784022036494) (lf 13893165199) (lf 13893165199)) (node (lf 140204578889919) (lf 8781541976481743814682) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 112709673787531) (lf 963870386754863158) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702591025317) (lf 738665108095533064) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401625) (lf 90162772344852) (lf 5973401625) (lf 5973401625)) (node (lf 3227955) (lf 9224281854147646013476) (lf 3227955) (lf 3227955))) (node (node (lf 47832447000599) (lf 1080981571400237142) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124061) (lf 1071931485487185928) (lf 4094124061) (lf 4094124061)) (node (lf 16712081609) (lf 8781343815899115896854) (lf 16712081609) (lf 16712081609)) (node (lf 3482023) (lf 1126030756914511910) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 9371657643955939688476) (lf 1302559) (lf 1302559)) (node (lf 954875284611965122) (lf 1071933684510408716) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1135041812513849524) (lf 9224281846451064619030) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 878304192119652376) (lf 1108000964973576242) (lf 878304192119652376) (lf 878304192119652376)))) (node (node (node (lf 882795696314450053) (lf 963864889196724268) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 25841409253391) (lf 7248068641) (lf 25841409253391) (lf 25841409253391)) (node (lf 185823237144659) (lf 78072573739022) (lf 185823237144659) (lf 185823237144659)) (node (lf 3547567) (lf 90163309232164) (lf 3547567) (lf 3547567))) (node (node (lf 1171471) (lf 1080966176089964602) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 675614714251886600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696388745191309338) (lf 7248068628) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3522881) (lf 107756703268902) (lf 3522881) (lf 3522881))) (node (node (lf 963870386419859607) (lf 6198790635077291409424) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091053) (lf 9002893888271801679880) (lf 16980091053) (lf 16980091053)) (node (lf 68727060930605) (lf 82466190966806) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375485) (lf 1071964470836232234) (lf 3375485) (lf 3375485))) (node (node (lf 270367) (lf 7379508364282998194206) (lf 270367) (lf 270367)) (node (lf 44535120453641) (lf 8781596011980690964492) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144050661371592886) (lf 738675003834531866) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 1144003925751349272) (lf 7748542345840383574084) (lf 1144003925751349272) (lf 1144003925751349272)))) (node (node (node (lf 40134926082057) (lf 963877534318641198) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703087) (lf 111057922768929) (lf 7583703087) (lf 7583703087)) (node (lf 64327135043605) (lf 7748542316153569624078) (lf 64327135043605) (lf 64327135043605)) (node (lf 3244315) (lf 1098968476816850980) (lf 3244315) (lf 3244315))) (node (node (lf 927837190414786698) (lf 954875282128011340) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825541145) (lf 7748326140072920563720) (lf 3825541145) (lf 3825541145)) (node (lf 8389369941) (lf 7248166932) (lf 8389369941) (lf 8389369941)) (node (lf 3359055) (lf 891820483057057830) (lf 3359055) (lf 3359055))) (node (node (lf 50031738740763) (lf 9297870661063897497616) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292335) (lf 8781596009781667708936) (lf 12819292335) (lf 12819292335)) (node (lf 140203773255855) (lf 82470620184598) (lf 140203773255855) (lf 140203773255855)) (node (lf 734172510832263184) (lf 115455969345578) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 810742502000967812) (lf 7822338321638029361206) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8634058124478226456770) (lf 7453160223793056235534) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1702428837122097210) (lf 945840589646381082) (lf 1702428837122097210) (lf 1702428837122097210)) (node (lf 1116982328255512604) (lf 9224281872839343685702) (lf 1116982328255512604) (lf 1116982328255512604)))) (node (node (node (lf 10403029131) (lf 981883685752750132) (lf 10403029131) (lf 10403029131)) (node (lf 16174686353) (lf 5682236760618164142088) (lf 16174686353) (lf 16174686353)) (node (lf 12618104419557713788950) (lf 82466727706644) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3260711) (lf 8781532974780047196196) (lf 3260711) (lf 3260711))) (node (node (lf 10403111059) (lf 1144027565989544014) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 74770146443272) (lf 34638576115739) (lf 34638576115739)) (node (lf 761889) (lf 1098993765584617492) (lf 761889) (lf 761889)) (node (lf 3539291) (lf 111057922768934) (lf 3539291) (lf 3539291))) (node (node (lf 6862900449933387776138) (lf 6862900447727854010392) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564857) (lf 76968364245004) (lf 1564857) (lf 1564857)) (node (lf 16577880275) (lf 882787997585014806) (lf 16577880275) (lf 16577880275)) (node (lf 981874338628845584) (lf 1126007667169984562) (lf 981874338628845584) (lf 981874338628845584))) (node (node (lf 12416524453) (lf 78073982926862) (lf 12416524453) (lf 12416524453)) (node (lf 13758922892) (lf 738668406764765198) (lf 13758922892) (lf 13758922892)) (node (lf 114852675792889672121417788) (lf 891797393312727066) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (node (lf 927848736225869854) (lf 1107996566927278154) (lf 927848736225869854) (lf 927848736225869854))))) (node (node (node (node (lf 1204363) (lf 981877088682983464) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307602444) (lf 882795691481792545) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465229) (lf 78068681359374) (lf 5436465229) (lf 5436465229)) (node (lf 17114783983) (lf 9076707896060143026202) (lf 17114783983) (lf 17114783983))) (node (node (lf 86321394720901) (lf 1080963977066709046) (lf 86321394720901) (lf 86321394720901)) (node (lf 134153036562613) (lf 882780298318872584) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120901657) (lf 909817289648668692) (lf 8120901657) (lf 8120901657)) (node (lf 3424565) (lf 9076743930354720194596) (lf 3424565) (lf 3424565))) (node (node (lf 87421443301523) (lf 1144031964036055126) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389107765) (lf 891787497708077064) (lf 8389107765) (lf 8389107765)) (node (lf 16644964552) (lf 738672804811276310) (lf 16644964552) (lf 16644964552)) (node (lf 3252619) (lf 107756703334442) (lf 3252619) (lf 3252619))) (node (node (lf 10551816850933027127310) (lf 9298077833243826683932) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1630279) (lf 945832893065019404) (lf 1630279) (lf 1630279)) (node (lf 66528440148023) (lf 9076743922658138800150) (lf 66528440148023) (lf 66528440148023)) (node (lf 927831143637172248) (lf 137447141638194) (lf 927831143637172248) (lf 927831143637172248)))) (node (node (node (lf 581641) (lf 1135001675037114412) (lf 581641) (lf 581641)) (node (lf 91277957943850287122137102) (lf 107756703268897) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206034056162730178) (lf 7305793436785970806798) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 3326221) (lf 945846087204519972) (lf 3326221) (lf 3326221))) (node (node (lf 3154370575) (lf 918844286085726280) (lf 3154370575) (lf 3154370575)) (node (lf 135252682408119) (lf 675614718144200712) (lf 135252682408119) (lf 135252682408119)) (node (lf 16846119115) (lf 137447141064724) (lf 16846119115) (lf 16846119115)) (node (lf 3211591) (lf 7248101414) (lf 3211591) (lf 3211591))) (node (node (lf 84628054252200188107210772) (lf 6862873421732043227152) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228341791) (lf 7748524298456525225992) (lf 4228341791) (lf 4228341791)) (node (lf 68726792233005) (lf 909809593067290646) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473789) (lf 909835981346619434) (lf 3473789) (lf 3473789))) (node (node (lf 1351843) (lf 7822338313941447966760) (lf 1351843) (lf 1351843)) (node (lf 110514274869385) (lf 78068681179150) (lf 110514274869385) (lf 110514274869385)) (node (lf 13872528070710259286072) (lf 7305649328194964455450) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 774708756574732316) (lf 945863681135755332) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 92919001325701) (lf 1116988376039227438) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288670225) (lf 5682227753418909384712) (lf 3288670225) (lf 3288670225)) (node (lf 14295908548) (lf 9224281842053018107918) (lf 14295908548) (lf 14295908548)) (node (lf 3375389) (lf 891802890870865956) (lf 3375389) (lf 3375389))) (node (node (lf 82208726765350394861289480) (lf 1080976071694614604) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416639145) (lf 9076491713382424199176) (lf 12416639145) (lf 12416639145)) (node (lf 8389369885) (lf 945863679390810132) (lf 8389369885) (lf 8389369885)) (node (lf 3195219) (lf 1071964470836232230) (lf 3195219) (lf 3195219))) (node (node (lf 87421711769747) (lf 6862891440528599253016) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325167) (lf 1098953083654602760) (lf 17114325167) (lf 17114325167)) (node (lf 1144046262788145326) (lf 1125982378402332694) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 774708755769425936) (lf 1126015363751493674) (lf 774708755769425936) (lf 774708755769425936))) (node (node (lf 3691372583) (lf 8043735291414593568844) (lf 3691372583) (lf 3691372583)) (node (lf 8634058124478159274122) (lf 9076473702282449567758) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139105067163835) (lf 1107970178647638042) (lf 139105067163835) (lf 139105067163835)) (node (lf 774708756708950046) (lf 9224317901636362715206) (lf 774708756708950046) (lf 774708756708950046)))) (node (node (node (lf 13624369291) (lf 1116999922052169780) (lf 13624369291) (lf 13624369291)) (node (lf 168229171789875) (lf 639585917232857096) (lf 168229171789875) (lf 168229171789875)) (node (lf 14430134423) (lf 82470620020756) (lf 14430134423) (lf 14430134423)) (node (lf 3162411) (lf 7453376408669798318116) (lf 3162411) (lf 3162411))) (node (node (lf 29139004497941) (lf 981901280086278228) (lf 29139004497941) (lf 29139004497941)) (node (lf 67623924883483) (lf 945830694041731080) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990891) (lf 1099009158747635732) (lf 1990891) (lf 1990891)) (node (lf 3440993) (lf 1126010965704917030) (lf 3440993) (lf 3440993))) (node (node (lf 1286173) (lf 7600842268271616311320) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 738667307253137420) (lf 1515697) (lf 1515697)) (node (lf 68727597867061) (lf 9224254824853300346902) (lf 68727597867061) (lf 68727597867061)) (node (lf 734172511369134104) (lf 1071965570347876402) (lf 734172511369134104) (lf 734172511369134104))) (node (node (lf 828759099802157192) (lf 1071934784021995534) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 43435743043599) (lf 7305649321597894688782) (lf 43435743043599) (lf 43435743043599)) (node (lf 139105000128700) (lf 1098962979258777626) (lf 139105000128700) (lf 139105000128700)) (node (lf 963877533244899358) (lf 1098993765584830546) (lf 963877533244899358) (lf 963877533244899358))))) (node (node (node (node (lf 1597587) (lf 810742501865848876) (lf 1597587) (lf 1597587)) (node (lf 103365905588388) (lf 90167201529889) (lf 103365905588388) (lf 103365905588388)) (node (lf 5436448841) (lf 945833992576647182) (lf 5436448841) (lf 5436448841)) (node (lf 1148555360443678910) (lf 9224317877447106904090) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 112711552868493) (lf 900822190994817082) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339772796967) (lf 1071931485487005704) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626206978123) (lf 1098968476816801812) (lf 67626206978123) (lf 67626206978123)) (node (lf 3391803) (lf 1107975676206350372) (lf 3391803) (lf 3391803))) (node (node (lf 118208171548823) (lf 1144034165206794330) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107381) (lf 1098953083654127624) (lf 12685107381) (lf 12685107381)) (node (lf 136355549610152) (lf 7305649325995941199894) (lf 136355549610152) (lf 136355549610152)) (node (lf 3473785) (lf 7248166954) (lf 3473785) (lf 3473785))) (node (node (lf 105014032031887) (lf 7379454321087469649950) (lf 105014032031887) (lf 105014032031887)) (node (lf 1468220762757857351) (lf 7305793435686459179020) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1684415537855774774) (lf 1107967979624955926) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 963859940656201752) (lf 1126035154961088562) (lf 963859940656201752) (lf 963859940656201752)))) (node (node (node (lf 319511) (lf 837765199141748782) (lf 319511) (lf 319511)) (node (lf 130854635831471) (lf 7248101409) (lf 130854635831471) (lf 130854635831471)) (node (lf 8929206034056095482002) (lf 9002893891570336563214) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 3490065) (lf 1107975676205776932) (lf 3490065) (lf 3490065))) (node (node (lf 113809185431691) (lf 954873083104755784) (lf 113809185431691) (lf 113809185431691)) (node (lf 1515577) (lf 9224047651573859532808) (lf 1515577) (lf 1515577)) (node (lf 138003407855771) (lf 115454224187412) (lf 138003407855771) (lf 138003407855771)) (node (lf 3539273) (lf 108856349179942) (lf 3539273) (lf 3539273))) (node (node (lf 10268885128) (lf 6198817656675055681552) (lf 10268885128) (lf 10268885128)) (node (lf 8523341879) (lf 9076689871766028861448) (lf 8523341879) (lf 8523341879)) (node (lf 62129856700463) (lf 1098960780235423766) (lf 62129856700463) (lf 62129856700463)) (node (lf 3383707) (lf 1098987168514752554) (lf 3383707) (lf 3383707))) (node (node (lf 3557105701) (lf 8043618181331607306286) (lf 3557105701) (lf 3557105701)) (node (lf 1663051) (lf 1098956382188765198) (lf 1663051) (lf 1663051)) (node (lf 16712114361) (lf 9002749782979330211866) (lf 16712114361) (lf 16712114361)) (node (lf 837759151358033948) (lf 9224317900536851087428) (lf 837759151358033948) (lf 837759151358033948)))) (node (node (node (lf 110512261177481) (lf 837768497676632116) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702697) (lf 7305541231908302716936) (lf 11879702697) (lf 11879702697)) (node (lf 16376307908) (lf 1071934784022609934) (lf 16376307908) (lf 16376307908)) (node (lf 3408159) (lf 1071946878650040356) (lf 3408159) (lf 3408159))) (node (node (lf 82209907429036952849055752) (lf 954876383787122766) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622745) (lf 738665109035188232) (lf 12416622745) (lf 12416622745)) (node (lf 1794207) (lf 945864778902454292) (lf 1794207) (lf 1794207)) (node (lf 3342675) (lf 909835981346619430) (lf 3342675) (lf 3342675))) (node (node (lf 102814874558611) (lf 7895909108658213191704) (lf 102814874558611) (lf 102814874558611)) (node (lf 516129) (lf 9224443968341068857352) (lf 516129) (lf 516129)) (node (lf 13577380161132323012656) (lf 945838390623223830) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 837759150552727568) (lf 1108019656671526954) (lf 837759150552727568) (lf 837759150552727568))) (node (node (lf 22542605918217) (lf 76968632786956) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 693632410759413774) (lf 59928551710733) (lf 59928551710733)) (node (lf 9372081034555501134010) (lf 891797393312661530) (lf 9372081034555501134010) (lf 9372081034555501134010)) (node (lf 810737553727979550) (lf 1126008766681940038) (lf 810737553727979550) (lf 810737553727979550)))) (node (node (node (lf 42334217707533) (lf 1144021519816441908) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538661834789) (lf 7748272096877392019464) (lf 33538661834789) (lf 33538661834789)) (node (lf 16577650887) (lf 84664945688596) (lf 16577650887) (lf 16577650887)) (node (lf 3309867) (lf 9002902910864219226148) (lf 3309867) (lf 3309867))) (node (node (lf 1243022086335823893) (lf 1117009268907638868) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 138001528610971) (lf 1107960283042988040) (lf 138001528610971) (lf 138001528610971)) (node (lf 1990819) (lf 693636808537489430) (lf 1990819) (lf 1990819)) (node (lf 3211631) (lf 1108000964973576230) (lf 3211631) (lf 3211631))) (node (node (lf 85837127663781805736280084) (lf 6198817663272125448220) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 738667311950757900) (lf 1663171) (lf 1663171)) (node (lf 68727329169461) (lf 9002902903167637831702) (lf 68727329169461) (lf 68727329169461)) (node (lf 756694357796782104) (lf 945866977925742642) (lf 756694357796782104) (lf 756694357796782104))) (node (node (lf 163831125229611) (lf 82466190925846) (lf 163831125229611) (lf 163831125229611)) (node (lf 12322920481182758518798) (lf 9002749776382260445198) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2089087) (lf 7453367395972985421850) (lf 2089087) (lf 2089087)) (node (lf 1116982328389730334) (lf 1126034055449444460) (lf 1116982328389730334) (lf 1116982328389730334))))) (node (node (node (node (lf 13221568645) (lf 900814494413422636) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1125990074983677985) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 1125977980355821582) (lf 7583965201) (lf 7583965201)) (node (lf 1056881) (lf 9076870025646728658970) (lf 1056881) (lf 1056881))) (node (node (lf 6346382602072256233604) (lf 963872585778118714) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65424633258023) (lf 5682272789415183171592) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626072694811) (lf 107756703236116) (lf 67626072694811) (lf 67626072694811)) (node (lf 3408193) (lf 9224443983734231646244) (lf 3408193) (lf 3408193))) (node (node (lf 118209782210711) (lf 1144050655733727352) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 7453367386077380771848) (lf 12685058221) (lf 12685058221)) (node (lf 137454927306954) (lf 8781388851895389683734) (lf 137454927306954) (lf 137454927306954)) (node (lf 3244411) (lf 891820483057057834) (lf 3244411) (lf 3244411))) (node (node (lf 10671546511) (lf 6420241643651337650206) (lf 10671546511) (lf 10671546511)) (node (lf 117661167575234) (lf 891789699281633292) (lf 117661167575234) (lf 117661167575234)) (node (lf 140204310192311) (lf 9224443976037650251798) (lf 140204310192311) (lf 140204310192311)) (node (lf 1080953530968047640) (lf 8781541999571487998020) (lf 1080953530968047640) (lf 1080953530968047640)))) (node (node (node (lf 4899086345) (lf 927848737299611694) (lf 4899086345) (lf 4899086345)) (node (lf 1450033) (lf 135247849472033) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 8781541969884674048014) (lf 46734814781461) (lf 46734814781461)) (node (lf 3375385) (lf 891802890870800420) (lf 3375385) (lf 3375385))) (node (node (lf 96217938911371) (lf 1080973872671359048) (lf 96217938911371) (lf 96217938911371)) (node (lf 8120639543) (lf 693629112761401352) (lf 8120639543) (lf 8120639543)) (node (lf 6241869901) (lf 137447141097492) (lf 6241869901) (lf 6241869901)) (node (lf 3260747) (lf 130849266090022) (lf 3260747) (lf 3260747))) (node (node (lf 1269787) (lf 6862900443329807499280) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 9002920909869565952008) (lf 12819325111) (lf 12819325111)) (node (lf 140203907735759) (lf 882787994900447254) (lf 140203907735759) (lf 140203907735759)) (node (lf 3506559) (lf 111057922768938) (lf 3506559) (lf 3506559))) (node (node (lf 6641602578041397330052) (lf 8043618185729653817398) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 181425459019851) (lf 675618012249899022) (lf 181425459019851) (lf 181425459019851)) (node (lf 69827377979451) (lf 84665751093274) (lf 69827377979451) (lf 69827377979451)) (node (lf 954852741669879836) (lf 7748542346939895201862) (lf 954852741669879836) (lf 954852741669879836)))) (node (node (node (lf 900812294115631236) (lf 954862087988478004) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11879686289) (lf 8781280757807751200776) (lf 11879686289) (lf 11879686289)) (node (lf 65426781003847) (lf 9076870019049658892302) (lf 65426781003847) (lf 65426781003847)) (node (lf 3522847) (lf 7305793448880598712356) (lf 3522847) (lf 3522847))) (node (node (lf 97316510998665) (lf 981897981551394894) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622809) (lf 738665112927502344) (lf 16711622809) (lf 16711622809)) (node (lf 2089167) (lf 111057922768916) (lf 2089167) (lf 2089167)) (node (lf 3473751) (lf 1098987168514752550) (lf 3473751) (lf 3473751))) (node (node (lf 120409073885339) (lf 6198817661073102192664) (lf 120409073885339) (lf 120409073885339)) (node (lf 466977) (lf 639588115450806284) (lf 466977) (lf 466977)) (node (lf 16577896691) (lf 1107967979624480790) (lf 16577896691) (lf 16577896691)) (node (lf 927848735286345744) (lf 107759387836466) (lf 927848735286345744) (lf 927848735286345744))) (node (node (lf 10920724719606218129416) (lf 1071933684510367756) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13758972100) (lf 693632415188598798) (lf 13758972100) (lf 13758972100)) (node (lf 68727732084845) (lf 1071941381091835930) (lf 68727732084845) (lf 68727732084845)) (node (lf 900809546275553310) (lf 9224480031222948347974) (lf 900809546275553310) (lf 900809546275553310)))) (node (node (node (lf 1207006484530069517) (lf 927841589735833654) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 64324987412517) (lf 9076437670186895654920) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108003719927611542) (lf 1071941381091704852) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3506477) (lf 909817291930681380) (lf 3506477) (lf 3506477))) (node (node (lf 1243039680132513813) (lf 1144030866671910996) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 137451705688218) (lf 891787497708011528) (lf 137451705688218) (lf 137451705688218)) (node (lf 892965) (lf 7305604289999667413014) (lf 892965) (lf 892965)) (node (lf 3342703) (lf 135247849947174) (lf 3342703) (lf 3342703))) (node (node (lf 10537353356) (lf 7600770212876601507868) (lf 10537353356) (lf 10537353356)) (node (lf 5704884293) (lf 76969169698828) (lf 5704884293) (lf 5704884293)) (node (lf 139104664330421) (lf 909809595349286934) (lf 139104664330421) (lf 139104664330421)) (node (lf 878297595049787416) (lf 1107996566926999602) (lf 878297595049787416) (lf 878297595049787416))) (node (node (lf 59926672416811) (lf 1107967980363235350) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714443) (lf 891790796242862094) (lf 16040714443) (lf 16040714443)) (node (lf 14093889002893577404478) (lf 9224254827052323602458) (lf 14093889002893577404478) (lf 14093889002893577404478)) (lf 810740302842593320))))) (node (node (node (node (node (lf 1204357) (lf 927833893154439208) (lf 1204357) (lf 1204357)) (node (lf 59927477723179) (lf 90162503909409) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532684431) (lf 1098956382188912654) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114816751) (lf 9002902905366661087258) (lf 17114816751) (lf 17114816751))) (node (node (lf 95118293049483) (lf 963877534855512118) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702859460773) (lf 74769340989448) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973385289) (lf 90163309215764) (lf 5973385289) (lf 5973385289)) (node (lf 3277107) (lf 945846088949710884) (lf 3277107) (lf 3277107))) (node (node (lf 3691241495) (lf 1117010366271782998) (lf 3691241495) (lf 3691241495)) (node (lf 8389107771) (lf 1107960283043020808) (lf 8389107771) (lf 8389107771)) (node (lf 16712081577) (lf 9002704744784033169430) (lf 16712081577) (lf 16712081577)) (node (lf 3506545) (lf 1108019656671526950) (lf 3506545) (lf 3506545))) (node (node (lf 17044242358287) (lf 6863008536317934354460) (lf 17044242358287) (lf 17044242358287)) (node (lf 918844288368394372) (lf 1107962482066243596) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2023543) (lf 945838392368316438) (lf 2023543) (lf 2023543)) (node (lf 900809545872900120) (lf 1126015363751493682) (lf 900809545872900120) (lf 900809545872900120)))) (node (node (node (lf 122889) (lf 981879287706239020) (lf 122889) (lf 122889)) (node (lf 61026049810471) (lf 8657928230) (lf 61026049810471) (lf 61026049810471)) (node (lf 185823505580115) (lf 1071934784022134798) (lf 185823505580115) (lf 185823505580115)) (node (lf 3178765) (lf 882795691481808932) (lf 3178765) (lf 3178765))) (node (node (lf 25840603766799) (lf 1116994973108994106) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669463) (lf 7231799291609604079624) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569931) (lf 130849265991700) (lf 14698569931) (lf 14698569931)) (node (lf 3547567) (lf 108856349114406) (lf 3547567) (lf 3547567))) (node (node (lf 963870386419851410) (lf 6346364587667236257808) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091037) (lf 9076680864566774104072) (lf 16980091037) (lf 16980091037)) (node (lf 62129722466349) (lf 82466727837718) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391869) (lf 1098986069003108394) (lf 3391869) (lf 3391869))) (node (node (lf 270365) (lf 7600869293167915466782) (lf 270365) (lf 270365)) (node (lf 12101460473106039095304) (lf 1071933684510982156) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1144050111280234678) (lf 738675004102967322) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 734173611149213724) (lf 909834884116725828) (lf 734173611149213724) (lf 734173611149213724)))) (node (node (node (lf 84122371432581) (lf 981880387217866798) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288703017) (lf 5239505895649074839560) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726248130400632852) (lf 909805197302775822) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3277083) (lf 1107975676205809700) (lf 3277083) (lf 3277083))) (node (node (lf 927837191354318991) (lf 954875284275494988) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639529) (lf 693629116653715464) (lf 8120639529) (lf 8120639529)) (node (lf 6241820701) (lf 130849266090004) (lf 6241820701) (lf 6241820701)) (node (lf 3408207) (lf 909834881834975270) (lf 3408207) (lf 3408207))) (node (node (lf 1270046982769180699) (lf 5829873772398985314328) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819292319) (lf 9002956938666584981512) (lf 12819292319) (lf 12819292319)) (node (lf 1144046262788374734) (lf 1071939182068580374) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 734173610343907344) (lf 1071972167417741354) (lf 734173610343907344) (lf 734173610343907344))) (node (node (lf 30239724216359) (lf 8855355991966666555450) (lf 30239724216359) (lf 30239724216359)) (node (lf 8043708269824413548682) (lf 7748308128972945932302) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1702429936633724986) (lf 84669643407386) (lf 1702429936633724986) (lf 1702429936633724986)) (node (lf 1134996726765027356) (lf 8781596043866528170054) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 13624254603) (lf 981891933230809140) (lf 13624254603) (lf 13624254603)) (node (lf 8855234388183685070992) (lf 6051171642093026263048) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12618104419557713690646) (lf 882787994900283412) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3424553) (lf 9002893903664964468772) (lf 3424553) (lf 3424553))) (node (node (lf 14161207443) (lf 963886879429279828) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 882780298319020040) (lf 32439015923739) (lf 32439015923739)) (node (lf 729121) (lf 130849266565140) (lf 729121) (lf 729121)) (node (lf 3318163) (lf 1071967769371164710) (lf 3318163) (lf 3318163))) (node (node (lf 8043492070650799079562) (lf 7379409281792660979736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564849) (lf 675616912469835788) (lf 1564849) (lf 1564849)) (node (lf 16846315731) (lf 8781532967083465801750) (lf 16846315731) (lf 16846315731)) (node (lf 981891930814890000) (lf 909835981346619442) (lf 981891930814890000) (lf 981891930814890000))) (node (node (lf 11342749833) (lf 78068144414734) (lf 11342749833) (lf 11342749833)) (node (lf 1695823) (lf 738668407033200654) (lf 1695823) (lf 1695823)) (node (lf 114852675792886373586534460) (lf 909811792090644506) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (node (lf 954852741804097566) (lf 9076870052035007725642) (lf 954852741804097566) (lf 954852741804097566))))) (node (node (node (node (lf 1335435) (lf 1080956280485314600) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 891802890870751265) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465225) (lf 882783596853936142) (lf 5436465225) (lf 5436465225)) (node (lf 140204310388927) (lf 9224281848650087874586) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 112709673787525) (lf 1116992774085738550) (lf 112709673787525) (lf 112709673787525)) (node (lf 134152768102564) (lf 891787497707831304) (lf 134152768102564) (lf 134152768102564)) (node (lf 1794139) (lf 945846087204503572) (lf 1794139) (lf 1794139)) (node (lf 3359031) (lf 9224317882944665042980) (lf 3359031) (lf 3359031))) (node (node (lf 100615582834835) (lf 1144031966183538774) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094009373) (lf 909801896485994504) (lf 4094009373) (lf 4094009373)) (node (lf 16644964520) (lf 738672805079711766) (lf 16644964520) (lf 16644964520)) (node (lf 3408249) (lf 108856349179946) (lf 3408249) (lf 3408249))) (node (node (lf 10551816850933027094542) (lf 9298113862040845713436) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 47834058006599) (lf 1071933684510441484) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826975031351) (lf 9224317875248083648534) (lf 69826975031351) (lf 69826975031351)) (node (lf 927848735823216664) (lf 1099009158747635762) (lf 927848735823216664) (lf 927848735823216664)))) (node (node (node (lf 188431) (lf 1144008874291871788) (lf 188431) (lf 188431)) (node (lf 131403519221903) (lf 108856349114401) (lf 131403519221903) (lf 131403519221903)) (node (lf 8043744303020015894674) (lf 7748515294555805351950) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3375377) (lf 90167201546276) (lf 3375377) (lf 3375377))) (node (node (lf 43433863667727) (lf 918844288233209928) (lf 43433863667727) (lf 43433863667727)) (node (lf 135252279746710) (lf 8781325793804024987656) (lf 135252279746710) (lf 135252279746710)) (node (lf 14698504347) (lf 3355787284) (lf 14698504347) (lf 14698504347)) (node (lf 3424585) (lf 130849266024486) (lf 3424585) (lf 3424585))) (node (node (lf 84628054252200188107210760) (lf 7600743184681767469072) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341883) (lf 891787500258377736) (lf 8523341883) (lf 8523341883)) (node (lf 1957999) (lf 945838390623125526) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 945864778902454314) (lf 3506557) (lf 3506557))) (node (node (lf 1351717) (lf 6862999537914772619308) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 891790796242714638) (lf 13490512009) (lf 13490512009)) (node (lf 13872528070710125068344) (lf 7453223280784909303834) (lf 13872528070710125068344) (lf 13872528070710125068344)) (node (lf 783715955829489692) (lf 8781596042767016542276) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 110512261111941) (lf 1135002774548742190) (lf 110512261111941) (lf 110512261111941)) (node (lf 7583703081) (lf 630578717172793352) (lf 7583703081) (lf 7583703081)) (node (lf 16376307922) (lf 945833994321805326) (lf 16376307922) (lf 16376307922)) (node (lf 3391773) (lf 909817289648783396) (lf 3391773) (lf 3391773))) (node (node (lf 82209907356971112272592904) (lf 1135019267223158860) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416639129) (lf 9224065665972369047560) (lf 12416639129) (lf 12416639129)) (node (lf 1794263) (lf 107759387836436) (lf 1794263) (lf 1794263)) (node (lf 3227987) (lf 1098986069003108390) (lf 3227987) (lf 3227987))) (node (node (lf 87421711769739) (lf 7379400274593406222360) (lf 87421711769739) (lf 87421711769739)) (node (lf 17114325151) (lf 1107960283043561480) (lf 17114325151) (lf 17114325151)) (node (lf 1144045712696787118) (lf 882787994900512790) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 783715955024183312) (lf 130849266565162) (lf 783715955024183312) (lf 783715955024183312))) (node (node (lf 1324087980348211239) (lf 9298113888429124780108) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1679437) (lf 9224047654872394416142) (lf 1679437) (lf 1679437)) (node (lf 139105067032763) (lf 1125984577425555482) (lf 139105067032763) (lf 139105067032763)) (node (lf 878296495940796446) (lf 1071965570348187718) (lf 878296495940796446) (lf 878296495940796446)))) (node (node (node (lf 1155085) (lf 1135006073083625524) (lf 1155085) (lf 1155085)) (node (lf 168229171806259) (lf 7231763262812585050120) (lf 168229171806259) (lf 168229171806259)) (node (lf 135804116164807) (lf 1071939182068416532) (lf 135804116164807) (lf 135804116164807)) (node (lf 3195179) (lf 7748524313849688014884) (lf 3195179) (lf 3195179))) (node (node (lf 46731190542357) (lf 1080980469741125716) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 74774038757384) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 1108016358136594452) (lf 1925315) (lf 1925315)) (node (lf 3473761) (lf 115455969345574) (lf 3473761) (lf 3473761))) (node (node (lf 15944730714125) (lf 6715425574329711493144) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466222612656) (lf 7231862344203410636812) (lf 104466222612656) (lf 104466222612656)) (node (lf 66528305913909) (lf 7748524306153106620438) (lf 66528305913909) (lf 66528305913909)) (node (lf 878287699444989976) (lf 1098987168514752562) (lf 878287699444989976) (lf 878287699444989976))) (node (node (lf 32438747504683) (lf 90162369667092) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028197556239) (lf 7453223274187839537166) (lf 61028197556239) (lf 61028197556239)) (node (lf 139105000128700) (lf 1107970178647736346) (lf 139105000128700) (lf 139105000128700)) (node (lf 981874339568369694) (lf 9076870056433054236754) (lf 981874339568369694) (lf 981874339568369694))))) (node (node (node (node (lf 873787397950750852) (lf 819749701120606252) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 96768634421388) (lf 1071946878649925665) (lf 96768634421388) (lf 96768634421388)) (node (lf 7583965261) (lf 78072573673486) (lf 7583965261) (lf 7583965261)) (node (lf 1056895) (lf 1098962979259252762) (lf 1056895) (lf 1056895))) (node (node (lf 112710479093893) (lf 927843788759089210) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508531) (lf 1098953083653881864) (lf 65424767508531) (lf 65424767508531)) (node (lf 51133398212635) (lf 1125990074983677972) (lf 51133398212635) (lf 51133398212635)) (node (lf 3506491) (lf 1125990074984267812) (lf 3506491) (lf 3506491))) (node (node (lf 118209782161559) (lf 1135039058432458864) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107373) (lf 1107960283043086344) (lf 12685107373) (lf 12685107373)) (node (lf 16846282987) (lf 7453223278585886048278) (lf 16846282987) (lf 16846282987)) (node (lf 3539321) (lf 130849266090026) (lf 3539321) (lf 3539321))) (node (node (lf 10671579279) (lf 7600815249972386922526) (lf 10671579279) (lf 10671579279)) (node (lf 118211393167559) (lf 882782500026875916) (lf 118211393167559) (lf 118211393167559)) (node (lf 140204444672215) (lf 1125982378402873366) (lf 140204444672215) (lf 140204444672215)) (node (lf 963877532842246168) (lf 7453376426261984362564) (lf 963877532842246168) (lf 963877532842246168)))) (node (node (node (lf 581655) (lf 900815593925050414) (lf 581655) (lf 581655)) (node (lf 130853696299150) (lf 134148203560993) (lf 130853696299150) (lf 130853696299150)) (node (lf 1744981) (lf 9224254820455253835790) (lf 1744981) (lf 1744981)) (node (lf 3178773) (lf 1125990074983694372) (lf 3178773) (lf 3178773))) (node (node (lf 96217938927759) (lf 963880282359513160) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655861) (lf 6051225685288554807304) (lf 3825655861) (lf 3825655861)) (node (lf 138003407790235) (lf 7248101396) (lf 138003407790235) (lf 138003407790235)) (node (lf 3162443) (lf 111055640870950) (lf 3162443) (lf 3162443))) (node (node (lf 12349284502) (lf 6346391609265000529936) (lf 12349284502) (lf 12349284502)) (node (lf 4228243487) (lf 9224263824355973709832) (lf 4228243487) (lf 4228243487)) (node (lf 69826438094895) (lf 1107967979624382486) (lf 69826438094895) (lf 69826438094895)) (node (lf 3408255) (lf 1107994367903711274) (lf 3408255) (lf 3408255))) (node (node (lf 3557138469) (lf 7896026217641687826484) (lf 3557138469) (lf 3557138469)) (node (lf 50033081294923) (lf 5682272792713718054926) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905708437688) (lf 9076536759274302636058) (lf 136905708437688) (lf 136905708437688)) (node (lf 900809546141335580) (lf 1071964470836559940) (lf 900809546141335580) (lf 900809546141335580)))) (node (node (node (lf 110512261243017) (lf 900818892459933748) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702673) (lf 7453115184498247565320) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 1098956382189486094) (lf 1761367) (lf 1761367)) (node (lf 3440927) (lf 1098968476816916516) (lf 3440927) (lf 3440927))) (node (node (lf 79724190736521) (lf 963883580894396494) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622837) (lf 7231862342004387381256) (lf 16711622837) (lf 16711622837)) (node (lf 1761487) (lf 108858899480596) (lf 1761487) (lf 1761487)) (node (lf 3375445) (lf 945864778902454310) (lf 3375445) (lf 3375445))) (node (node (lf 120407060603027) (lf 8043483061248158040088) (lf 120407060603027) (lf 120407060603027)) (node (lf 1056831) (lf 9224470989938833129480) (lf 1056831) (lf 1056831)) (node (lf 13577380161132188794928) (lf 82470620250134) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 900809545336029200) (lf 891820483057057842) (lf 900809545336029200) (lf 900809545336029200))) (node (node (lf 89462576903014139050622984) (lf 882782497342234636) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 59929625468997) (lf 7305604285601620901902) (lf 59929625468997) (lf 59929625468997)) (node (lf 9298289549712696230074) (lf 909811792090578970) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 819744752982736926) (lf 9003083073541012045894) (lf 819744752982736926) (lf 819744752982736926)))) (node (node (node (lf 42334217805837) (lf 837769597188259894) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538661834773) (lf 639585921125171208) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430036119) (lf 84665214124052) (lf 14430036119) (lf 14430036119)) (node (lf 3326251) (lf 9076689887159191650340) (lf 3326251) (lf 3326251))) (node (node (lf 1243039678521868309) (lf 1135023665269669972) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 104466222637210) (lf 1125974681820905480) (lf 104466222637210) (lf 104466222637210)) (node (lf 133056612024482) (lf 693636808805924886) (lf 133056612024482) (lf 133056612024482)) (node (lf 3260783) (lf 1126015363751493670) (lf 3260783) (lf 3260783))) (node (node (lf 85837127663781805736280076) (lf 6346391615862070296604) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 8781388846397831544844) (lf 1728707) (lf 1728707)) (node (lf 139104933028053) (lf 9076689879462610255894) (lf 139104933028053) (lf 139104933028053)) (node (lf 774708756306296856) (lf 111057922768946) (lf 774708756306296856) (lf 774708756306296856))) (node (node (lf 1417261) (lf 891795194289332246) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 9224110705267177717774) (lf 13893198023) (lf 13893198023)) (node (lf 69827243729007) (lf 7748515301152875118618) (lf 69827243729007) (lf 69827243729007)) (node (lf 1134996726899245086) (lf 9224480056511715786868) (lf 1134996726899245086) (lf 1134996726899245086))))) (node (node (node (node (lf 11074117765) (lf 918828892922937388) (lf 11074117765) (lf 11074117765)) (node (lf 26941189349415) (lf 2818883617) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 882783596854001678) (lf 1728595) (lf 1728595)) (node (lf 3350935) (lf 9224443978236673507354) (lf 3350935) (lf 3350935))) (node (node (lf 7526974222789667537028) (lf 963877535123947578) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65424633258007) (lf 6051207670890045292552) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626072629275) (lf 108856349081620) (lf 67626072629275) (lf 67626072629275)) (node (lf 3440961) (lf 9224471005331995918372) (lf 3440961) (lf 3440961))) (node (node (lf 819742003801809042) (lf 1144052854756982908) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12685058205) (lf 7748515291257270468616) (lf 12685058205) (lf 12685058205)) (node (lf 7584194637) (lf 9002749780780306956310) (lf 7584194637) (lf 7584194637)) (node (lf 3277179) (lf 909834881834975274) (lf 3277179) (lf 3277179))) (node (node (lf 12819095703) (lf 6641611579735509680158) (lf 12819095703) (lf 12819095703)) (node (lf 117661570228418) (lf 9002902897670079692812) (lf 117661570228418) (lf 117661570228418)) (node (lf 1144050661371822294) (lf 9076897045045469675542) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 1116982327987077144) (lf 9002902928456405270596) (lf 1116982327987077144) (lf 1116982327987077144)))) (node (node (node (lf 22541666230281) (lf 954858789453594670) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719405) (lf 909835981346619425) (lf 3288719405) (lf 3288719405)) (node (lf 64327135158293) (lf 9002902898769591320590) (lf 64327135158293) (lf 64327135158293)) (node (lf 3424537) (lf 945846087204552740) (lf 3424537) (lf 3424537))) (node (node (lf 113811198828687) (lf 1135017068199903304) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639465) (lf 7231817306008113594376) (lf 3825639465) (lf 3825639465)) (node (lf 8389369947) (lf 108856349179924) (lf 8389369947) (lf 8389369947)) (node (lf 3293515) (lf 134148203626534) (lf 3293515) (lf 3293515))) (node (node (lf 32437673631771) (lf 7822131135164449013776) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 9076707886164538376200) (lf 12819325103) (lf 12819325103)) (node (lf 140203907735727) (lf 891795194289405974) (lf 140203907735727) (lf 140203907735727)) (node (lf 3539327) (lf 1071967769371164714) (lf 3539327) (lf 3539327))) (node (node (lf 810742502202319010) (lf 8855274924974350483510) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 129206509478091) (lf 675618012786769934) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727731871803) (lf 882790193923670042) (lf 68727731871803) (lf 68727731871803)) (node (lf 963859940924637212) (lf 909835983628353606) (lf 963859940924637212) (lf 963859940924637212)))) (node (node (node (lf 900812294652502148) (lf 954870335466537012) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16174686381) (lf 9224002615577585745928) (lf 16174686381) (lf 16174686381)) (node (lf 47834326425623) (lf 9224443971639603740686) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178789) (lf 7453367401470543560740) (lf 3178789) (lf 3178789))) (node (node (lf 96766755192972) (lf 1080977171206242382) (lf 96766755192972) (lf 96766755192972)) (node (lf 1531963) (lf 9002749773083725561864) (lf 1531963) (lf 1531963)) (node (lf 1695903) (lf 1107996566926999572) (lf 1695903) (lf 1695903)) (node (lf 3359067) (lf 1107994367903711270) (lf 3359067) (lf 3359067))) (node (node (lf 102815008776339) (lf 6346391613663047041048) (lf 102815008776339) (lf 102815008776339)) (node (lf 401441) (lf 639588115719241740) (lf 401441) (lf 401441)) (node (lf 16846332147) (lf 7305793441184017317910) (lf 16846332147) (lf 16846332147)) (node (lf 954852740864573456) (lf 1071964470836232242) (lf 954852740864573456) (lf 954852740864573456))) (node (node (lf 97318121808009) (lf 738668406630522894) (lf 97318121808009) (lf 97318121808009)) (node (lf 112713499443340) (lf 8781343811501069385742) (lf 112713499443340) (lf 112713499443340)) (node (lf 114852675792889672658419804) (lf 1107970178647670810) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (node (lf 900827138461597726) (lf 8781596046065551425610) (lf 900827138461597726) (lf 900827138461597726)))) (node (node (node (lf 1207006484530167821) (lf 927848737836482614) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 64324987412501) (lf 9224011622776840503304) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973401685) (lf 1098962979258581012) (lf 5973401685) (lf 5973401685)) (node (lf 3359023) (lf 8781559996377811468324) (lf 3359023) (lf 3359023))) (node (node (lf 1237015) (lf 981902377450422358) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 909801896485928968) (lf 1548349) (lf 1548349)) (node (lf 958533) (lf 7453178242589612261398) (lf 958533) (lf 958533)) (node (lf 3375473) (lf 137447141638182) (lf 3375473) (lf 3375473))) (node (node (lf 12617752730) (lf 7895918118056491204636) (lf 12617752730) (lf 12617752730)) (node (lf 1459212463857270853) (lf 882782497342275596) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1135043461982863572) (lf 8781559988681230073878) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 810737553325326360) (lf 1126010965704917042) (lf 810737553325326360) (lf 810737553325326360))) (node (node (lf 33538124898341) (lf 738675003700289562) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893197967) (lf 909805195020779534) (lf 13893197967) (lf 13893197967)) (node (lf 14093889002893308969022) (lf 7453376403172240179226) (lf 14093889002893308969022) (lf 14093889002893308969022)) (lf 819747502097350696))))) (node (node (node (node (node (lf 1335429) (lf 954870334661230632) (lf 1335429) (lf 1335429)) (node (lf 59926403964941) (lf 90162772344865) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040714383) (lf 1107963581577871374) (lf 16040714383) (lf 16040714383)) (node (lf 140204578824383) (lf 9076689881661633511450) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 112710479093899) (lf 981884785264377910) (lf 112710479093899) (lf 112710479093899)) (node (lf 103366442524836) (lf 74769609424904) (lf 103366442524836) (lf 103366442524836)) (node (lf 8120901717) (lf 882795691481792532) (lf 8120901717) (lf 8120901717)) (node (lf 3309875) (lf 8781596025174830497828) (lf 3309875) (lf 3309875))) (node (node (lf 5838725143) (lf 1117010368419266646) (lf 5838725143) (lf 5838725143)) (node (lf 4094074925) (lf 1125974681820938248) (lf 4094074925) (lf 4094074925)) (node (lf 16174882985) (lf 9076491721079005593622) (lf 16174882985) (lf 16174882985)) (node (lf 3539313) (lf 1126034055449444390) (lf 3539313) (lf 3539313))) (node (node (lf 10551681742394114621454) (lf 8043618171436002656284) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 954873085387358340) (lf 1125976880844161036) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 69827109511255) (lf 8781596017478249103382) (lf 69827109511255) (lf 69827109511255)) (node (lf 918823944382414872) (lf 134148204101682) (lf 918823944382414872) (lf 918823944382414872)))) (node (node (node (lf 188425) (lf 1080958479508570156) (lf 188425) (lf 188425)) (node (lf 61026049810447) (lf 130849265991713) (lf 61026049810447) (lf 61026049810447)) (node (lf 185823505596499) (lf 1098956382189010958) (lf 185823505596499) (lf 185823505596499)) (node (lf 3244301) (lf 891802890870767652) (lf 3244301) (lf 3244301))) (node (node (lf 43432789811215) (lf 1135009371618508858) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802505322647) (lf 7305586267904576503816) (lf 135802505322647) (lf 135802505322647)) (node (lf 16846119123) (lf 134148203528212) (lf 16846119123) (lf 16846119123)) (node (lf 3293509) (lf 111055640805414) (lf 3293509) (lf 3293509))) (node (node (lf 1253401) (lf 6420151563962208682000) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 9224254817156718952456) (lf 1564735) (lf 1564735)) (node (lf 8389500973) (lf 882787994900414486) (lf 8389500973) (lf 8389500973)) (node (lf 3416479) (lf 1107993268392067114) (lf 3416479) (lf 3416479))) (node (node (lf 270361) (lf 7896017198347805163550) (lf 270361) (lf 270361)) (node (lf 12101460473106039078920) (lf 9003083041655174840332) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2039929) (lf 738675004639838234) (lf 2039929) (lf 2039929)) (node (lf 878288799225069596) (lf 9076707919149887209540) (lf 878288799225069596) (lf 878288799225069596)))) (node (node (node (lf 92918464454789) (lf 981891932828155950) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288702993) (lf 630578715964833800) (lf 3288702993) (lf 3288702993)) (node (lf 134704470319301) (lf 8781559984283183562766) (lf 134704470319301) (lf 134704470319301)) (node (lf 3293467) (lf 1125990074983727140) (lf 3293467) (lf 3293467))) (node (node (lf 927837191354310794) (lf 963882481382768716) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639513) (lf 8781343808202534502408) (lf 8120639513) (lf 8120639513)) (node (lf 8389369933) (lf 134148203626516) (lf 8389369933) (lf 8389369933)) (node (lf 3440975) (lf 945863679390810150) (lf 3440975) (lf 3440975))) (node (node (lf 1270064576834273307) (lf 6346382606463792283672) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 17114325175) (lf 9076743914961557405704) (lf 17114325175) (lf 17114325175)) (node (lf 1144046262788374702) (lf 1098960780235456534) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 878288798419763216) (lf 1098993765584617514) (lf 878288798419763216) (lf 878288798419763216))) (node (node (lf 3154452519) (lf 9298077849736501100602) (lf 3154452519) (lf 3154452519)) (node (lf 8634004080183119200394) (lf 675618016679084046) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140204713140443) (lf 1071941381091803162) (lf 140204713140443) (lf 140204713140443)) (node (lf 1144003926019784732) (lf 9002956972751445442630) (lf 1144003926019784732) (lf 1144003926019784732)))) (node (node (node (lf 10403045515) (lf 1080962877555081268) (lf 10403045515) (lf 10403045515)) (node (lf 32439284441139) (lf 639585916427550728) (lf 32439284441139) (lf 32439284441139)) (node (lf 14430134471) (lf 891795194289242132) (lf 14430134471) (lf 14430134471)) (node (lf 3506473) (lf 9076680879959936892964) (lf 3506473) (lf 3506473))) (node (node (lf 14161240211) (lf 963886881576763476) (lf 14161240211) (lf 14161240211)) (node (lf 67623924949035) (lf 891787497707978760) (lf 67623924949035) (lf 67623924949035)) (node (lf 663585) (lf 134148204101652) (lf 663585) (lf 663585)) (node (lf 3375457) (lf 1098989367538040870) (lf 3375457) (lf 3375457))) (node (node (lf 8043618171440365453450) (lf 7600770210677578252312) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548473) (lf 7305586270103599759372) (lf 1548473) (lf 1548473)) (node (lf 2007157) (lf 9002893895968383074326) (lf 2007157) (lf 2007157)) (node (lf 1080953530431176720) (lf 945864778902454322) (lf 1080953530431176720) (lf 1080953530431176720))) (node (node (lf 11879653513) (lf 891790796242821134) (lf 11879653513) (lf 11879653513)) (node (lf 61028331806795) (lf 738668407570071566) (lf 61028331806795) (lf 61028331806795)) (node (lf 139105067245757) (lf 945840589646479386) (lf 139105067245757) (lf 139105067245757)) (node (lf 954870333990141982) (lf 9224444004624952574026) (lf 954870333990141982) (lf 954870333990141982))))) (node (node (node (node (lf 1597579) (lf 1144006675268616232) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 891802894830452772) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583965263) (lf 891790796242894862) (lf 7583965263) (lf 7583965263)) (node (lf 17114783935) (lf 945840591391571994) (lf 17114783935) (lf 17114783935))) (node (node (lf 95118293082253) (lf 1135007172595253302) (lf 95118293082253) (lf 95118293082253)) (node (lf 134153036538020) (lf 909801896485748744) (lf 134153036538020) (lf 134153036538020)) (node (lf 51133398278219) (lf 90167201529876) (lf 51133398278219) (lf 51133398278219)) (node (lf 3424567) (lf 1071946878650515492) (lf 3424567) (lf 3424567))) (node (node (lf 118207768879251) (lf 1135026963804553306) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107757) (lf 945830694041829384) (lf 8389107757) (lf 8389107757)) (node (lf 16107765928) (lf 738672805616582678) (lf 16107765928) (lf 16107765928)) (node (lf 3424633) (lf 111055640870954) (lf 3424633) (lf 3424633))) (node (node (lf 87421577519247) (lf 6420223629252828135454) (lf 87421577519247) (lf 87421577519247)) (node (lf 5839069255) (lf 882782497342373900) (lf 5839069255) (lf 5839069255)) (node (lf 1684415537923153974) (lf 1071939182069121046) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 954852741401444376) (lf 1108016358136594482) (lf 954852741401444376) (lf 954852741401444376)))) (node (node (node (lf 319503) (lf 810743601377476654) (lf 319503) (lf 319503)) (node (lf 131404458745999) (lf 111055640805409) (lf 131404458745999) (lf 131404458745999)) (node (lf 8929188018558074372242) (lf 882783599538503694) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3440913) (lf 1071946878649942052) (lf 3440913) (lf 3440913))) (node (node (lf 87420906365067) (lf 927851485340483656) (lf 87420906365067) (lf 87420906365067)) (node (lf 1107989974287310998) (lf 9002686722688942260232) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16846119067) (lf 107756703268884) (lf 16846119067) (lf 16846119067)) (node (lf 3457353) (lf 137447141097510) (lf 3457353) (lf 3457353))) (node (node (lf 84628054252200188107194376) (lf 8043465042451602014224) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228309039) (lf 8781541966586139164680) (lf 4228309039) (lf 4228309039)) (node (lf 69826572574799) (lf 82470620151830) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539325) (lf 108858899480618) (lf 3539325) (lf 3539325))) (node (node (lf 29140078370853) (lf 7527109346167288709164) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490495625) (lf 78072573493262) (lf 13490495625) (lf 13490495625)) (node (lf 16712130805) (lf 7748371185964799000602) (lf 16712130805) (lf 16712130805)) (node (lf 810737553593761820) (lf 9002956971651933814852) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 92919001391241) (lf 1144009973803499566) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703057) (lf 630578717441228808) (lf 7583703057) (lf 7583703057)) (node (lf 134154714497220) (lf 8781596013080202592270) (lf 134154714497220) (lf 134154714497220)) (node (lf 3490077) (lf 945846087204618276) (lf 3490077) (lf 3490077))) (node (node (lf 82209907429036952849072140) (lf 1144026466477916236) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622839) (lf 738665108229881864) (lf 16711622839) (lf 16711622839)) (node (lf 1794255) (lf 1071964470836232212) (lf 1794255) (lf 1794255)) (node (lf 3277139) (lf 1107993268392067110) (lf 3277139) (lf 3277139))) (node (node (lf 102815008792731) (lf 7526974227183351070744) (lf 102815008792731) (lf 102815008792731)) (node (lf 9371806279240076607646) (lf 1125974681821478920) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1974385) (lf 891795194289471510) (lf 1974385) (lf 1974385)) (node (lf 810737552788455440) (lf 137447141638186) (lf 810737552788455440) (lf 810737552788455440))) (node (node (lf 1384489) (lf 639588115115261964) (lf 1384489) (lf 1384489)) (node (lf 59928551710789) (lf 6051225688587089690638) (lf 59928551710789) (lf 59928551710789)) (node (lf 140204578660539) (lf 84665751126042) (lf 140204578660539) (lf 140204578660539)) (node (lf 783715955963707422) (lf 1098987168515063878) (lf 783715955963707422) (lf 783715955963707422)))) (node (node (node (lf 24740957921293) (lf 1135014320561684532) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482805) (lf 7305550239107557474312) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1098960780235292692) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244331) (lf 891802893421166628) (lf 3244331) (lf 3244331))) (node (node (lf 46732801155093) (lf 1080980471888609364) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124558541550600218) (lf 1071931485487153160) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925283) (lf 1108019656671526932) (lf 1925283) (lf 1925283)) (node (lf 3514795) (lf 1071972167417741350) (lf 3514795) (lf 3514795))) (node (node (lf 33537051025429) (lf 7896017195049270280216) (lf 33537051025429) (lf 33537051025429)) (node (lf 1614019) (lf 7305649320498383061004) (lf 1614019) (lf 1614019)) (node (lf 8389566549) (lf 891795196839772182) (lf 8389566549) (lf 8389566549)) (node (lf 734173610880778264) (lf 1107994367903711282) (lf 734173610880778264) (lf 734173610880778264))) (node (node (lf 163830319906859) (lf 2818842644) (lf 163830319906859) (lf 163830319906859)) (node (lf 61028197523471) (lf 738668411462385678) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980590780) (lf 1125984577425653786) (lf 16980590780) (lf 16980590780)) (node (lf 981891931754414110) (lf 9224480037820018114642) (lf 981891931754414110) (lf 981891931754414110))))) (node (node (node (node (lf 9463472261) (lf 878301994438541356) (lf 9463472261) (lf 9463472261)) (node (lf 103365905588364) (lf 1098968476816801825) (lf 103365905588364) (lf 103365905588364)) (node (lf 7583965257) (lf 1071934784022069262) (lf 7583965257) (lf 7583965257)) (node (lf 1056893) (lf 1125984577426128922) (lf 1056893) (lf 1056893))) (node (node (lf 112711552835717) (lf 954865386523361338) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307680295) (lf 1107960283042840584) (lf 34638307680295) (lf 34638307680295)) (node (lf 67626072694859) (lf 2818883604) (lf 67626072694859) (lf 67626072694859)) (node (lf 3350935) (lf 9003083054849314373668) (lf 3350935) (lf 3350935))) (node (node (lf 100615985488019) (lf 1144046257687216240) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107357) (lf 1125974681821003784) (lf 12685107357) (lf 12685107357)) (node (lf 16040943819) (lf 7748371183765775745046) (lf 16040943819) (lf 16040943819)) (node (lf 3187075) (lf 134148203626538) (lf 3187075) (lf 3187075))) (node (node (lf 12819095707) (lf 7895963155152276619294) (lf 12819095707) (lf 12819095707)) (node (lf 963883583378350274) (lf 7453376395475658784780) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 140204444672183) (lf 9003083047152732979222) (lf 140204444672183) (lf 140204444672183)) (node (lf 981874339165716504) (lf 7748524331441874059332) (lf 981874339165716504) (lf 981874339165716504)))) (node (node (node (lf 581671) (lf 918829992434565166) (lf 581671) (lf 581671)) (node (lf 1071961176731410574) (lf 108856349179937) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 51132995624981) (lf 7748524301755060109326) (lf 51132995624981) (lf 51132995624981)) (node (lf 3227925) (lf 90163309264932) (lf 3227925) (lf 3227925))) (node (node (lf 113810124972175) (lf 981894680869027912) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825655849) (lf 693629111956094984) (lf 3825655849) (lf 3825655849)) (node (lf 1126020317460381850) (lf 130849266024468) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195211) (lf 115454224252966) (lf 3195211) (lf 3195211))) (node (node (lf 101165338640520) (lf 6420178585559972954128) (lf 101165338640520) (lf 101165338640520)) (node (lf 8523341871) (lf 909801898767892488) (lf 8523341871) (lf 8523341871)) (node (lf 1648379043718479918) (lf 1125982378402299926) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3441023) (lf 1126008766681628714) (lf 3441023) (lf 3441023))) (node (node (lf 1315079681447624741) (lf 9371765743541136310324) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 181424653697099) (lf 6051207674188580175886) (lf 181424653697099) (lf 181424653697099)) (node (lf 2056315) (lf 9224110711864247484442) (lf 2056315) (lf 2056315)) (node (lf 918823944650850332) (lf 1098986069003436100) (lf 918823944650850332) (lf 918823944650850332)))) (node (node (node (lf 756688309946753156) (lf 918833290969448500) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16174686383) (lf 7748263089678137262088) (lf 16174686383) (lf 16174686383)) (node (lf 48934106587207) (lf 1125977980356362254) (lf 48934106587207) (lf 48934106587207)) (node (lf 3473695) (lf 1107975676205875236) (lf 3473695) (lf 3473695))) (node (node (lf 97316511015053) (lf 963883583041880142) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416524441) (lf 7305649318299359805448) (lf 12416524441) (lf 12416524441)) (node (lf 2089175) (lf 1098987168514752532) (lf 2089175) (lf 2089175)) (node (lf 3359063) (lf 108858899480614) (lf 3359063) (lf 3359063))) (node (node (lf 102814874558603) (lf 8855139800492854706200) (lf 102814874558603) (lf 102814874558603)) (node (lf 499769) (lf 9224479997138087886856) (lf 499769) (lf 499769)) (node (lf 16175194289) (lf 1071939182068645910) (lf 16175194289) (lf 16175194289)) (node (lf 918823943845543952) (lf 909834881834975282) (lf 918823943845543952) (lf 918823943845543952))) (node (node (lf 10920724719606218145828) (lf 891789696731193356) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 100344827939109294114897932) (lf 7453178238191565750286) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9372076526007534436538) (lf 945840589646413850) (lf 9372076526007534436538) (lf 9372076526007534436538)) (node (lf 837759151492251678) (lf 9076870049835984470086) (lf 837759151492251678) (lf 837759151492251678)))) (node (node (node (lf 1206988891270283277) (lf 900819991971561526) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 64325524299827) (lf 8781289765007005958152) (lf 64325524299827) (lf 64325524299827)) (node (lf 16577650839) (lf 84665750994964) (lf 16577650839) (lf 16577650839)) (node (lf 3375405) (lf 9224263839749136498724) (lf 3375405) (lf 3375405))) (node (node (lf 10182981059645553180693) (lf 1135023667417153620) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 137451705696443) (lf 74770146476040) (lf 137451705696443) (lf 137451705696443)) (node (lf 958573) (lf 693636809342795798) (lf 958573) (lf 958573)) (node (lf 3285391) (lf 130849266565158) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736230924) (lf 6420178592157042720796) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 9002749775282748817420) (lf 1613893) (lf 1613893)) (node (lf 139104933028021) (lf 9224263832052555104278) (lf 139104933028021) (lf 139104933028021)) (node (lf 878296495538143256) (lf 1071967769371164722) (lf 878296495538143256) (lf 878296495538143256))) (node (node (lf 26941055131685) (lf 909809593067249686) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405532717255) (lf 78068681326606) (lf 131405532717255) (lf 131405532717255)) (node (lf 115457138711704186634747966) (lf 882790196608270362) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 1144003926154002462)))) (node (node (node (node (lf 13221601413) (lf 927836092177694764) (lf 13221601413) (lf 13221601413)) (node (lf 26941189349391) (lf 108856349081633) (lf 26941189349391) (lf 26941189349391)) (node (lf 50033618231379) (lf 891790796242960398) (lf 50033618231379) (lf 50033618231379)) (node (lf 3449251) (lf 9224480007033692536858) (lf 3449251) (lf 3449251))) (node (node (lf 7527046280383705464964) (lf 981886984287633466) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424633159703) (lf 675614713446580232) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696388745191374922) (lf 111055640772628) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3473729) (lf 9224480012531250675748) (lf 3473729) (lf 3473729))) (node (node (lf 963857191877664914) (lf 5756068777307456864272) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16980091061) (lf 882780301003620360) (lf 16980091061) (lf 16980091061)) (node (lf 7584194605) (lf 9076536757075279380502) (lf 7584194605) (lf 7584194605)) (node (lf 3309947) (lf 945863679390810154) (lf 3309947) (lf 3309947))) (node (node (lf 12819095695) (lf 6715425577628246376478) (lf 12819095695) (lf 12819095695)) (node (lf 1646665) (lf 9224263826554996965388) (lf 1646665) (lf 1646665)) (node (lf 1144050661371822262) (lf 9224470997635414523926) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 1134996726496591896) (lf 9076689904751377694788) (lf 1134996726496591896) (lf 1134996726496591896)))) (node (node (node (lf 40133852274697) (lf 954870335063883822) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719401) (lf 1071965570347876385) (lf 3288719401) (lf 3288719401)) (node (lf 64327403610133) (lf 9076689875064563744782) (lf 64327403610133) (lf 64327403610133)) (node (lf 3490073) (lf 90167201579044) (lf 3490073) (lf 3490073))) (node (node (lf 783713206245908618) (lf 1144024267454660680) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825639449) (lf 7305604282303086018568) (lf 3825639449) (lf 3825639449)) (node (lf 6241869853) (lf 111055640870932) (lf 6241869853) (lf 6241869853)) (node (lf 3342667) (lf 135247849472038) (lf 3342667) (lf 3342667))) (node (node (lf 50029859676187) (lf 7895918111459421437968) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 9224281838754483224584) (lf 12819325087) (lf 12819325087)) (node (lf 132507191861423) (lf 909809593067323414) (lf 132507191861423) (lf 132507191861423)) (node (lf 734170311808974864) (lf 1107996566926999594) (lf 734170311808974864) (lf 734170311808974864))) (node (node (lf 774711505958748292) (lf 9297996782744185028662) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 129207314784459) (lf 7231799294908138962958) (lf 129207314784459) (lf 129207314784459)) (node (lf 69827243499579) (lf 891797393312628762) (lf 69827243499579) (lf 69827243499579)) (node (lf 981874339434151964) (lf 9002920943954426413126) (lf 981874339434151964) (lf 981874339434151964)))) (node (node (node (lf 900812294652559497) (lf 963869287243235380) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879653521) (lf 639585915219591176) (lf 11879653521) (lf 11879653521)) (node (lf 65426781003799) (lf 82465922400276) (lf 65426781003799) (lf 65426781003799)) (node (lf 3211559) (lf 7748515306650433257508) (lf 3211559) (lf 3211559))) (node (node (lf 96766755192968) (lf 1117005968225271886) (lf 96766755192968) (lf 96766755192968)) (node (lf 33539064487979) (lf 9224110701968642834440) (lf 33539064487979) (lf 33539064487979)) (node (lf 2089119) (lf 115455969345556) (lf 2089119) (lf 2089119)) (node (lf 3391835) (lf 1126008766681628710) (lf 3391835) (lf 3391835))) (node (node (lf 102815008776331) (lf 6420178589958019465240) (lf 102815008776331) (lf 102815008776331)) (node (lf 96718788214909369626001440) (lf 639588120148426764) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16443662547) (lf 7453367393773962166294) (lf 16443662547) (lf 16443662547)) (node (lf 963859940119330832) (lf 1098986069003108402) (lf 963859940119330832) (lf 963859940119330832))) (node (node (lf 11879653541) (lf 738668412871671822) (lf 11879653541) (lf 11879653541)) (node (lf 13758972044) (lf 9076491716680959082510) (lf 13758972044) (lf 13758972044)) (node (lf 114852675792889672658419772) (lf 1125984577425588250) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (node (lf 918823944785068062) (lf 9076743951245441122378) (lf 918823944785068062) (lf 918823944785068062)))) (node (node (node (lf 86321394720907) (lf 954863187500105782) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987297813) (lf 675614712372822024) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401673) (lf 1125984577425457172) (lf 5973401673) (lf 5973401673)) (node (lf 3162419) (lf 9002920925262728740900) (lf 3162419) (lf 3162419))) (node (node (lf 30238650343447) (lf 981902379597906006) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124085) (lf 945830694041763848) (lf 4094124085) (lf 4094124085)) (node (lf 958501) (lf 7748326147769501958166) (lf 958501) (lf 958501)) (node (lf 3441009) (lf 1099009158747635750) (lf 3441009) (lf 3441009))) (node (node (lf 103364630364300) (lf 8855148809891132719132) (lf 103364630364300) (lf 103364630364300)) (node (lf 117111747322053) (lf 891789696731234316) (lf 117111747322053) (lf 117111747322053)) (node (lf 1135043461982863540) (lf 9002920917566147346454) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 819744752580083736) (lf 115455969345586) (lf 819744752580083736) (lf 819744752580083736))) (node (node (lf 24741897609229) (lf 84665214181402) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717199) (lf 945833992576614414) (lf 131405532717199) (lf 131405532717199)) (node (lf 140204578889967) (lf 7748524308352129875994) (lf 140204578889967) (lf 140204578889967)) (lf 837761900606865448))))) (node (node (node (node (node (lf 1597573) (lf 963862690173468712) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 90163309215777) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071970524325265550) (lf 1125977980355788814) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114816703) (lf 9224263834251578359834) (lf 17114816703) (lf 17114816703))) (node (node (lf 112711552835723) (lf 981891933365026870) (lf 112711552835723) (lf 112711552835723)) (node (lf 1098981675520925860) (lf 74770146295816) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973286937) (lf 891802890870751252) (lf 5973286937) (lf 5973286937)) (node (lf 3326259) (lf 9002956954059747770404) (lf 3326259) (lf 3326259))) (node (node (lf 47832447049751) (lf 1135024764781297750) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 882780298319118344) (lf 4094074909) (lf 4094074909)) (node (lf 16711753897) (lf 9224065673668950442006) (lf 16711753897) (lf 16711753897)) (node (lf 3211639) (lf 1126035154961088550) (lf 3211639) (lf 3211639))) (node (node (lf 10551816850933027127318) (lf 7822338307344378200092) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 954875284410613892) (lf 891789696731267084) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69827109511223) (lf 9002956946363166375958) (lf 69827109511223) (lf 69827109511223)) (node (lf 918841536568459288) (lf 135247849947186) (lf 918841536568459288) (lf 918841536568459288)))) (node (node (node (lf 319497) (lf 1116987276527599660) (lf 319497) (lf 319497)) (node (lf 61026049777679) (lf 3355787297) (lf 61026049777679) (lf 61026049777679)) (node (lf 120410953392339) (lf 1107963581577969678) (lf 120410953392339) (lf 120410953392339)) (node (lf 3293453) (lf 909817289648685092) (lf 3293453) (lf 3293453))) (node (node (lf 43433863553039) (lf 1144016570873266234) (lf 43433863553039) (lf 43433863553039)) (node (lf 104465954168982) (lf 7453160220494521352200) (lf 104465954168982) (lf 104465954168982)) (node (lf 14698569883) (lf 135247849373716) (lf 14698569883) (lf 14698569883)) (node (lf 3342661) (lf 115454224187430) (lf 3342661) (lf 3342661))) (node (node (lf 13745439023113) (lf 6641512492847125954576) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341815) (lf 7453376393276635529224) (lf 4228341815) (lf 4228341815)) (node (lf 7315497005) (lf 891795194289373206) (lf 7315497005) (lf 7315497005)) (node (lf 3441021) (lf 1126007667169984554) (lf 3441021) (lf 3441021))) (node (node (lf 270353) (lf 6863008537417445982238) (lf 270353) (lf 270353)) (node (lf 13490512069) (lf 78067875872782) (lf 13490512069) (lf 13490512069)) (node (lf 113643749955258445950812216) (lf 7231862351899992031258) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 756694358065217564) (lf 9224281871739832057924) (lf 756694358065217564) (lf 756694358065217564)))) (node (node (node (lf 110510650499205) (lf 1080959579020197934) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703085) (lf 5534653800828964536328) (lf 7583703085) (lf 7583703085)) (node (lf 134154714497220) (lf 9076707889463073259534) (lf 134154714497220) (lf 134154714497220)) (node (lf 3326235) (lf 882795691481907236) (lf 3326235) (lf 3326235))) (node (node (lf 1187857) (lf 981896882039767116) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 9002704737087451774984) (lf 12416639157) (lf 12416639157)) (node (lf 6241755165) (lf 891820483057057812) (lf 6241755165) (lf 6241755165)) (node (lf 3457359) (lf 107759387836454) (lf 3457359) (lf 3457359))) (node (node (lf 1270064576834289691) (lf 6420169582758764707864) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819226783) (lf 1071931485487726600) (lf 12819226783) (lf 12819226783)) (node (lf 1080995317913600174) (lf 1107967979624415254) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 756694357259911184) (lf 1108000964973576234) (lf 756694357259911184) (lf 756694357259911184))) (node (node (lf 3691323431) (lf 8043735281518988918842) (lf 3691323431) (lf 3691323431)) (node (lf 8634058123378647646346) (lf 8781325797102559870990) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140204713140411) (lf 1098962979258679322) (lf 140204713140411) (lf 140204713140411)) (node (lf 756694358199435294) (lf 9076743949046417866822) (lf 756694358199435294) (lf 756694358199435294)))) (node (node (node (lf 13624270987) (lf 1116991674574110772) (lf 13624270987) (lf 13624270987)) (node (lf 168228903354419) (lf 639585916695986184) (lf 168228903354419) (lf 168228903354419)) (node (lf 16577650899) (lf 945838390622994452) (lf 16577650899) (lf 16577650899)) (node (lf 3522857) (lf 9224254832549881741348) (lf 3522857) (lf 3522857))) (node (node (lf 115459056910483) (lf 981901277938794580) (lf 115459056910483) (lf 115459056910483)) (node (lf 67623924949019) (lf 909801896485896200) (lf 67623924949019) (lf 67623924949019)) (node (lf 12987084339227268874272) (lf 137447141638164) (lf 12987084339227268874272) (lf 12987084339227268874272)) (node (lf 3408225) (lf 1107996566926999590) (lf 3408225) (lf 3408225))) (node (node (lf 8043618172539877081226) (lf 7895918115857467949080) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548465) (lf 9076473701182937939980) (lf 1548465) (lf 1548465)) (node (lf 68727597867093) (lf 9076680872263355498518) (lf 68727597867093) (lf 68727597867093)) (node (lf 1144003925214478352) (lf 108858899480626) (lf 1144003925214478352) (lf 1144003925214478352))) (node (node (lf 12416524425) (lf 909805195020738574) (lf 12416524425) (lf 12416524425)) (node (lf 61028197556295) (lf 7231862345302922264590) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980590836) (lf 84669643505690) (lf 16980590836) (lf 16980590836)) (node (lf 963859941058854942) (lf 9224480033421971603530) (lf 963859941058854942) (lf 963859941058854942))))) (node (node (node (node (lf 1335443) (lf 783720904101576748) (lf 1335443) (lf 1335443)) (node (lf 846773498580074636) (lf 945846087204503585) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465169) (lf 909805195020812302) (lf 5436465169) (lf 5436465169)) (node (lf 17114718399) (lf 9076743924857162055706) (lf 17114718399) (lf 17114718399))) (node (node (lf 112710479126669) (lf 1144014371850010678) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499191) (lf 74774038609928) (lf 1499191) (lf 1499191)) (node (lf 67626206978131) (lf 1071946878649925652) (lf 67626206978131) (lf 67626206978131)) (node (lf 3359035) (lf 1098968476817391652) (lf 3359035) (lf 3359035))) (node (node (lf 100615985504407) (lf 1144034163059310682) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107741) (lf 74774038855688) (lf 8389107741) (lf 8389107741)) (node (lf 16644636840) (lf 7231862349700968775702) (lf 16644636840) (lf 16644636840)) (node (lf 3449251) (lf 115454224252970) (lf 3449251) (lf 3449251))) (node (node (lf 10671579287) (lf 6862945487022662680606) (lf 10671579287) (lf 10671579287)) (node (lf 5839118407) (lf 891789696731332620) (lf 5839118407) (lf 5839118407)) (node (lf 1684412239320891446) (lf 1098960780235997206) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 954870333587488792) (lf 1108019656671526962) (lf 954870333587488792) (lf 954870333587488792)))) (node (node (node (lf 581647) (lf 819750800632234030) (lf 581647) (lf 581647)) (node (lf 104465417232526) (lf 115454224187425) (lf 104465417232526) (lf 104465417232526)) (node (lf 8929206032956583854226) (lf 8781532962685419290638) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 3457297) (lf 1098968476816818212) (lf 3457297) (lf 3457297))) (node (node (lf 96216999387275) (lf 927851487487967304) (lf 96216999387275) (lf 96216999387275)) (node (lf 135252682399894) (lf 9076473698983914684424) (lf 135252682399894) (lf 135252682399894)) (node (lf 138003407855819) (lf 108856349114388) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490121) (lf 107756703334438) (lf 3490121) (lf 3490121))) (node (node (lf 101715094462601) (lf 5829873768000938803216) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309023) (lf 9002902895471056437256) (lf 4228309023) (lf 4228309023)) (node (lf 69826572574767) (lf 1071939182068547606) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359103) (lf 1071965570347876394) (lf 3359103) (lf 3359103))) (node (node (lf 3020234789) (lf 7822338316140471222316) (lf 3020234789) (lf 3020234789)) (node (lf 110514207752328) (lf 1071934784021889038) (lf 110514207752328) (lf 110514207752328)) (node (lf 16712130745) (lf 738675008532152346) (lf 16712130745) (lf 16712130745)) (node (lf 819744752848519196) (lf 9076743947946906239044) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 110511187435657) (lf 819754099167117364) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702701) (lf 7231754255613330292744) (lf 11879702701) (lf 11879702701)) (node (lf 134154714497220) (lf 9224317870850037137422) (lf 134154714497220) (lf 134154714497220)) (node (lf 3359007) (lf 90167201644580) (lf 3359007) (lf 3359007))) (node (node (lf 82209907429036952849072136) (lf 954876381639639118) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622761) (lf 738665108498317320) (lf 12416622761) (lf 12416622761)) (node (lf 2089179) (lf 909835981346619412) (lf 2089179) (lf 2089179)) (node (lf 3293523) (lf 1126007667169984550) (lf 3293523) (lf 3293523))) (node (node (lf 120407194837147) (lf 7600761203478323494936) (lf 120407194837147) (lf 120407194837147)) (node (lf 516145) (lf 9003083039456151584776) (lf 516145) (lf 516145)) (node (lf 111225898279995991998988336) (lf 909809593067388950) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 819744752043212816) (lf 1126030756914511914) (lf 819744752043212816) (lf 819744752043212816))) (node (node (lf 26940786663461) (lf 738667307118895116) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 693632410490978318) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372081034555501134042) (lf 882790193923702810) (lf 9372081034555501134042) (lf 9372081034555501134042)) (node (lf 878297595452440606) (lf 1107994367904022598) (lf 878297595452440606) (lf 878297595452440606)))) (node (node (node (lf 42333143965709) (lf 1144013272338382900) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579237) (lf 7453124191697502322696) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164759) (lf 1107967979624251412) (lf 135804116164759) (lf 135804116164759)) (node (lf 3260715) (lf 8781541981979301953572) (lf 3260715) (lf 3260715))) (node (node (lf 46732801187861) (lf 1117009266760155220) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001394393243) (lf 1098953083654029320) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990851) (lf 6051225692985136201750) (lf 1990851) (lf 1990851)) (node (lf 3539297) (lf 1098993765584617510) (lf 3539297) (lf 3539297))) (node (node (lf 51129237069845) (lf 7896026202248525037592) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630403) (lf 7748371178268217606156) (lf 1630403) (lf 1630403)) (node (lf 8389566517) (lf 8781541974282720559126) (lf 8389566517) (lf 8389566517)) (node (lf 878288798956634136) (lf 1126008766681628722) (lf 878288798956634136) (lf 878288798956634136))) (node (node (lf 163831125213227) (lf 738672804677034006) (lf 163831125213227) (lf 163831125213227)) (node (lf 12322920481182758551566) (lf 8781388847497343172622) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980541628) (lf 7305793443383040573466) (lf 16980541628) (lf 16980541628)) (node (lf 1080953531370700830) (lf 1126030756914511980) (lf 1080953531370700830) (lf 1080953531370700830))))) (node (node (node (node (lf 11074084997) (lf 837764099630121004) (lf 11074084997) (lf 11074084997)) (node (lf 103365704188044) (lf 1107975676205760545) (lf 103365704188044) (lf 103365704188044)) (node (lf 5436416017) (lf 1107963581577904142) (lf 5436416017) (lf 5436416017)) (node (lf 1056889) (lf 9003083049351756234778) (lf 1056889) (lf 1056889))) (node (node (lf 112711552966797) (lf 954870335869190202) (lf 112711552966797) (lf 112711552966797)) (node (lf 30239992635415) (lf 1125974681820758024) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033349713947) (lf 3355754516) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375425) (lf 9076870031144286797860) (lf 3375425) (lf 3375425))) (node (node (lf 118208171532435) (lf 1135043456478969976) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091067) (lf 7305793433487435923464) (lf 16980091067) (lf 16980091067)) (node (lf 16846250187) (lf 738672809508896790) (lf 16846250187) (lf 16846250187)) (node (lf 3219847) (lf 135247849472042) (lf 3219847) (lf 3219847))) (node (node (lf 105014031999119) (lf 9297915704756752678942) (lf 105014031999119) (lf 105014031999119)) (node (lf 113263121064130) (lf 7748524300655548481548) (lf 113263121064130) (lf 113263121064130)) (node (lf 136905775308983) (lf 9076870023447705403414) (lf 136905775308983) (lf 136905775308983)) (node (lf 981891931351760920) (lf 891820485607211076) (lf 981891931351760920) (lf 981891931351760920)))) (node (node (node (lf 1122313) (lf 927837191689322542) (lf 1122313) (lf 1122313)) (node (lf 130854635823246) (lf 111055640870945) (lf 130854635823246) (lf 130854635823246)) (node (lf 64327135158341) (lf 891790798793261070) (lf 64327135158341) (lf 64327135158341)) (node (lf 3293461) (lf 882795691481841700) (lf 3293461) (lf 3293461))) (node (node (lf 113811198713999) (lf 981894683016511560) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655833) (lf 693629112224530440) (lf 3825655833) (lf 3825655833)) (node (lf 6241869909) (lf 134148203560980) (lf 6241869909) (lf 6241869909)) (node (lf 3244363) (lf 7248166950) (lf 3244363) (lf 3244363))) (node (node (lf 12349284488) (lf 6641539514444890226704) (lf 12349284488) (lf 12349284488)) (node (lf 8523341855) (lf 8781559980984648679432) (lf 8523341855) (lf 8523341855)) (node (lf 1648386740299874350) (lf 82466727870486) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3473791) (lf 945866977925742634) (lf 3473791) (lf 3473791))) (node (node (lf 99517413531813) (lf 7600896327959819272246) (lf 99517413531813) (lf 99517413531813)) (node (lf 181425459003467) (lf 675618011981463566) (lf 181425459003467) (lf 181425459003467)) (node (lf 69827377979483) (lf 84665214222362) (lf 69827377979483) (lf 69827377979483)) (node (lf 927831143905607708) (lf 9003083072441500418116) (lf 927831143905607708) (lf 927831143905607708)))) (node (node (node (lf 900803498022609028) (lf 927840490224205876) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879686313) (lf 630578721870413832) (lf 11879686313) (lf 11879686313)) (node (lf 65426915254355) (lf 9003083042754686468110) (lf 65426915254355) (lf 65426915254355)) (node (lf 3490079) (lf 1125990074983792676) (lf 3490079) (lf 3490079))) (node (node (lf 97316511015049) (lf 981897979403911246) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622825) (lf 7453223270889304653832) (lf 16711622825) (lf 16711622825)) (node (lf 1761439) (lf 1126008766681628692) (lf 1761439) (lf 1761439)) (node (lf 3424599) (lf 1071965570347876390) (lf 3424599) (lf 3424599))) (node (node (lf 120407060603019) (lf 9371648634557661675544) (lf 120407060603019) (lf 120407060603019)) (node (lf 499745) (lf 6051171644292049518604) (lf 499745) (lf 499745)) (node (lf 16175186096) (lf 1098960780235522070) (lf 16175186096) (lf 16175186096)) (node (lf 927831143100301328) (lf 945863679390810162) (lf 927831143100301328) (lf 927831143100301328))) (node (node (lf 10920724719606218145800) (lf 76973061971980) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 112713566560397) (lf 7748326143371455447054) (lf 112713566560397) (lf 112713566560397)) (node (lf 2072701) (lf 84669643440154) (lf 2072701) (lf 2072701)) (node (lf 878304192522305566) (lf 9224471024023693590598) (lf 878304192522305566) (lf 878304192522305566)))) (node (node (node (lf 1207006483456327693) (lf 918834390481076278) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 29140480991253) (lf 9002650693891923230728) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116066455) (lf 891797393312530452) (lf 135804116066455) (lf 135804116066455)) (node (lf 3457325) (lf 7748542328248197529636) (lf 3457325) (lf 3457325))) (node (node (lf 1243039680132481045) (lf 1144030864524427348) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 137451571470490) (lf 882780298319052808) (lf 137451571470490) (lf 137451571470490)) (node (lf 892997) (lf 7231817313704694988822) (lf 892997) (lf 892997)) (node (lf 3309935) (lf 134148204101670) (lf 3309935) (lf 3309935))) (node (node (lf 103914386186381) (lf 7379409283991684235292) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734412161093) (lf 76968632827916) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905641074869) (lf 7748542320551616135190) (lf 136905641074869) (lf 136905641074869)) (node (lf 783715955561054232) (lf 1098989367538040882) (lf 783715955561054232) (lf 783715955561054232))) (node (node (lf 26941055131661) (lf 1107967979624341526) (lf 26941055131661) (lf 26941055131661)) (node (lf 113813078204559) (lf 882783596853903374) (lf 113813078204559) (lf 113813078204559)) (node (lf 14093889002893577470014) (lf 8781532969282489057306) (lf 14093889002893577470014) (lf 14093889002893577470014)) (lf 783718705078321192)))) (node (node (node (node (lf 13221798021) (lf 954870334929666092) (lf 13221798021) (lf 13221798021)) (node (lf 34637770743847) (lf 111055640772641) (lf 34637770743847) (lf 34637770743847)) (node (lf 1522266157846528083) (lf 909805195020877838) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 3482023) (lf 90162772361252) (lf 3482023) (lf 3482023))) (node (node (lf 7527046286980775231620) (lf 981891933633462330) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730989123407855638) (lf 675614713715015688) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765696388745191374874) (lf 115454224154644) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3506497) (lf 3355787302) (lf 3506497) (lf 3506497))) (node (node (lf 963870386017198226) (lf 5829855753602429288464) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12684992669) (lf 8781532959386884407304) (lf 12684992669) (lf 12684992669)) (node (lf 68727060930637) (lf 9224110709665224228886) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342715) (lf 107759387836458) (lf 3342715) (lf 3342715))) (node (node (lf 855771350710796430) (lf 6862999530218191224862) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 48933166964805) (lf 9076707888363561631756) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117028513516011702) (lf 9224480004834669281302) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 1135014318682636312) (lf 9224263857341322543172) (lf 1135014318682636312) (lf 1135014318682636312)))) (node (node (node (lf 40134926016521) (lf 963865988708352046) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719377) (lf 945866977925742625) (lf 3288719377) (lf 3288719377)) (node (lf 64327672045589) (lf 9224263827654508593166) (lf 64327672045589) (lf 64327672045589)) (node (lf 3522841) (lf 1071946878649974820) (lf 3522841) (lf 3522841))) (node (node (lf 927828394321764490) (lf 927853686511222860) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8120639541) (lf 7453178234893030866952) (lf 8120639541) (lf 8120639541)) (node (lf 6241820749) (lf 115454224252948) (lf 6241820749) (lf 6241820749)) (node (lf 3457357) (lf 137447141163046) (lf 3457357) (lf 3457357))) (node (node (lf 50031738724379) (lf 8043492064049366286352) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 945830695786921992) (lf 17114325179) (lf 17114325179)) (node (lf 140203773485263) (lf 945838390623158294) (lf 140203773485263) (lf 140203773485263)) (node (lf 878285499884830736) (lf 1126010965704917034) (lf 878285499884830736) (lf 878285499884830736))) (node (node (lf 810740302977712260) (lf 9371783759039157452854) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 129207314800843) (lf 7305586271203111387150) (lf 129207314800843) (lf 129207314800843)) (node (lf 13946306041455445753914) (lf 909811792090546202) (lf 13946306041455445753914) (lf 13946306041455445753914)) (node (lf 981891931620196380) (lf 9076707920249398837318) (lf 981891931620196380) (lf 981891931620196380)))) (node (node (node (lf 9597722763) (lf 963877534721294388) (lf 9597722763) (lf 9597722763)) (node (lf 16174686377) (lf 5534662808028219293704) (lf 16174686377) (lf 16174686377)) (node (lf 65426780905495) (lf 82466190835732) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227943) (lf 882795694166409252) (lf 3227943) (lf 3227943))) (node (node (lf 96766755176584) (lf 1135020366734786638) (lf 96766755176584) (lf 96766755176584)) (node (lf 34638576115755) (lf 74769609572360) (lf 34638576115755) (lf 34638576115755)) (node (lf 1144034166482518174) (lf 1071972167417741332) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3490139) (lf 945866977925742630) (lf 3490139) (lf 3490139))) (node (node (lf 120409073901723) (lf 6641539518842936737816) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564861) (lf 8781289767206029213708) (lf 1564861) (lf 1564861)) (node (lf 16846348531) (lf 7748515298953851863062) (lf 16846348531) (lf 16846348531)) (node (lf 963877532305375248) (lf 1107993268392067122) (lf 963877532305375248) (lf 963877532305375248))) (node (node (lf 101716168319113) (lf 78067875979278) (lf 101716168319113) (lf 101716168319113)) (node (lf 112713499443340) (lf 9224065669270903930894) (lf 112713499443340) (lf 112713499443340)) (node (lf 114852675792889672658288700) (lf 882790193923768346) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 927831144039825438) (lf 1098989367538319434) (lf 927831144039825438) (lf 927831144039825438)))) (node (node (node (lf 95117487743115) (lf 954870335600754742) (lf 95117487743115) (lf 95117487743115)) (node (lf 93091568025198314593222676) (lf 693629111150739464) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8120901719) (lf 90162503909396) (lf 8120901719) (lf 8120901719)) (node (lf 3195187) (lf 9076707901557701165092) (lf 3195187) (lf 3195187))) (node (node (lf 47830836387863) (lf 1080981569252753494) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124077) (lf 74774038790152) (lf 4094124077) (lf 4094124077)) (node (lf 565285) (lf 693636813235109910) (lf 565285) (lf 565285)) (node (lf 3457393) (lf 1108016358136594470) (lf 3457393) (lf 3457393))) (node (node (lf 12617752716) (lf 9150296715071022415900) (lf 12617752716) (lf 12617752716)) (node (lf 117111747289221) (lf 76973062012940) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117027414004367540) (lf 9076707893861119770646) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 837759151089598488) (lf 1071972167417741362) (lf 837759151089598488) (lf 837759151089598488))) (node (node (lf 59926403964965) (lf 891797393312587802) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714439) (lf 78072573640718) (lf 16040714439) (lf 16040714439)) (node (lf 17114816759) (lf 891797395863027738) (lf 17114816759) (lf 17114816759)) (lf 900812295390167080))))))
set_option maxRecDepth 524288 in
private def p33220 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1752380c33120ad19660d086588deb068c850464b897a192a377c2c920dd1bb683489688dd7068c81946e3803242c236fc1a5217d0f5625f83d48b57185c2d545a98c2e16a20b9c1a302e505c60d1817082eb068c0ba45f78c2617da2fcc6130bf117d630985f48193069c06440cb834e032a2d3c6170b4d177630a85dc81a3069c06840cd834e03322a9c6190aa504a60d281288257069409545df8c2a177a2f1c6150bc5176e30a85da8bc318542f0454f8c32153a357c6ed0dbd1a5637686ae8caf1bb432b46878d2a1a1a323c6950c8d18a634a86288c8b1b8c32246378dc618da313c6e30c4d1b1e38086c68d7f1c0435f46d78e1e1b5a355c70f0d551a36387868c8dbb1c9436e46918e4a1a4236dc7310db5190e37a86428c4b1c2431244e78dde139a374c6eb09cd1b9637484e68d3f1b94273435d8d3e0d72809c36d202506160d08184830f06840c3418983420622067c1a7019d062e0d0818a870b007c1c250b986e242ea849c30921793fd600b90b887070db41c143c586e20f12216c373085910ae1b9842a88530dcc21447178c323fd21c0c36d07010e661b78398872f0dbc1cb442f86e610ba218c37308610f061b883c087930dc41e443c386e20f0a1e3c371078d06f60d481bc837306a40dc41bb835206ea0e0c1a903811c1e1b690928d37075c1ae869b0cc71c3c33146cf84d61a0c0f746978d2e0d72351c4250d921b3c38b86e30e0e1a142c8858f04ce17e415f8e8a8d430d7435186a0a20309ac823c1f10d07411c34150ff831a02fa87ec05f01a602721cdc36f073543ee6888da921f303840c690888737100c1cd438786da0edc21183cb08660e1a87bc40321b143d606980bca1b3019486c50f3892a0ee411bd03d084908ce1198363046d19ee398867aa1e30db4833503b8ac613ca35dc5c320761aea877c015215143b624c8422a1d7126421246d98d8e1c0436c471b8dea1c6a874c48b0849439e2f985c2a1cb126c1dc50e383fa07ba870c5c3205e109286fc0e1031a048a339c6730b861a5438f50dd8dc61b3c21250db8be614da86cc18d01891bc638b86f0a1af0f8c1dc50d587a20814816d02d03dd434e12c80da8def14d41da90050ded434613080dca19f0c8c2f650cd802a05e22a8c6190aa117ae2bc85eaa197096410a50c989c203fc85f8187218f193c31c50c58c9e1c82849c0192125430e08990c1859604ca84fc5010a0601621eac37708220f52317c4e70c5e062a32cc187093e427c32c50bf890203fc09450bd8c2a13042b885e2997709e413e8cbaa177018c1e150b981ae076c02c50a781ca429a318c7030dda18c2850c4c9214242d42f150b786de00641d48382a16b1cac326c6ed0c9942ce2ac84f2a1630ea402d50af86de13ca7fcc36f01c615747fc46218c42196234ec69d0aa542b617481eea1570afc0d1848901d204a2854c0e1214f0184009463b8e1e18ea852c69b06b941ee83d835c825b069409680d10c5b18ec387862c8d171cc4345464b834604f432581728c7b1bb431e50a380ce004a850c30f02e918be32786e48c3f187c317509f8c421b8237dc6fb0c9f1cc4327509d8b2219fc84dc7170e0d4266210901504cd425e03f8012a12b125484541bf835206fa849c3ad07051bfe30f86fe8d5b1c0435646678c42199a848c0690025021e0438012a11f13fc0ec47238e4a1c8a352c6e30d4942362ae84f28c7f188431f404b8096004a845c2e5202d42260328166a10f0bd40b35085831a058a841c66d0d9542062368154a0ff03940328012a0fb1254211507b8c3a1a6a0aac36f073505460aa8151002541e618d817aa0eb139c83a85f6a0ef139c2fd90758e5e1b92373c35d0dce1a6a839c31520e30ce41b5506f86820a9a836c36920d70d841175069814e02944ae50678ab613ca832c24f0429418e1be83da92d3259405189688d331a641ae506186da0e12745ce8b06b9417e0d481e8a0bb0db41c3505b86de004a82cc297194d3a262af859a8e1b0b9413546e78b52187630e870c8c97139c32587250dcd1ca6739845b1d1119de33b87010e51415e159858b06ba17ec745c6970e5f1cc43974e819d16125c7405055828e414e36586418e121902828c2e71e111a263878688a09f157c279504d9d5e0b8c750504b86720bca74dce9b09ea3a4a824c643208f1bd4337504587960ed2821c3b5200e07ba820c36d09e540fe1db903d8d6e1b2a81dc6e30e3940ce18790328d1f1cc434750398a2613ca81bc5ad0b3d40d62fe85a2872b0dbc1ca45fb8c2617ea819c61509920d740ba86990e4a192a818c6190aa21a761ae86ff0e021a72817c6cb0e331c2438c46d58e621b52360c6fb0e621b02816d007076d40ae11081f0a027017c809461b8c3619ca814c3b9204f401c0f846b78e121ada812c29904d51c561b8801d07ae0e1a319c7150c65408e0b58144a0430a6422c9016a03f09a480a8422a03b1b8c36746cd8dea1b3280dc3a70a11406611181eca02f109413590158d9e1b8c3425013803a004a808c16b01f1403e33e865b8e2a196a806c27904d1188e38a8622a0171bd43415009a00a0ee2803c671200b1b8c35d500380be034c0605001840e0f447ffc16b00f53ff600a8ffb80be004a354c7170d5119b6384866c9ff311b4218465d8e2e19727fbc22303e13fd620a824b0aa1) (ReplayFast.packedGroup 6 0x46048bd82af806a39aa155c2af06c20aaa8c2c2e32049460e27a8d1aa30313e4716913f03f238a4289856306e613d4717844509e645fe007917ca2f713dc27c917b0ac613d48bf8e611d2a11141d39061000645f28bfc56306de144c279800f094a119488f517d894a10ba8bdc1f922a239728bcc3a7070545de222905ca2970e9c8a5517585322a828b9c50d0a1245ae16b85b2a24f449c2175167801e13ca822c3e3208a0e0a8aed04d1b75452621691278006417288fc5630861441e1d5802515a5441603280e1220a06340b1867102d2189c03d458f8d6a1ae484d900b0d9a449c2c750fb877243a681e8422a057144c87846f1892e447a335d03d077114762d9850a883f006402c41f983f2107c28e84f90bca088c33584f722de0f8c1f38e5920560e5a335c51d03f2107c27c85e5044643a4293851b03da19ac33886f1203a452429a50e9879a114c22c8e59073240ae1d586f7804e2b4a2f2c4f71cc114768a0841f83f2457427c9167220e43ec20f911d0a3a19c480283b5076e0f8c1f383eb1b522fa401880651a2240ac0c690d905e202fc12982308a3b447411181ed03e20b6c28e86f707ce0fac5f485e5076e00c481545e58d721b3401890e8883f088c1e583d10a4e146c0f6866b0ce21bc480e853507ce0ecc5b685e5083d43ee883845908ba45ac8b986710cde401480583b5076e0fac245849717d243ec16d90251c9145ce111845908ba45ac0f681f1040a147416d8b6d0dee00741f58be920560edc35c86cd004e108c56a8433075a41828b5c45907961c1c8a751078446441c8b59171a22a45be1da86f70d7a14748b6c61b03d944561d39114a2d70f2c293851b03da19ac33886f1203a14d41d9841f08660e9c1c05169874e0e5a8b3c4f922a2459601a8e6ea2c712b487c515d83f213e471691511c4a0f9c22c915d076a1ae4366914d00521084566843322c30064830515da29a4572897c6cd225d45761e583d1070600745b4510788a61c22387c02914951796219801d20b90e460148a9c84070f9c1c841f98bca07e401882030e1e13e488384f70a4e343c0168be722ba0b6c723915f853244028aed11d1b4e43e42458237846e0eda883c4f908a6116427b8e5907fe0552815c48b092e43ea101c03104051a8e32b835c840700d427c870f0406088410c84f70a4e343c5f38e59223a40aa101c22108a6116410186a28e1f00c438750f787c6060406250bf8c06152a387c0350e1d283624590f88e1f13e42898a0d217e07b433586712136407427b84f51cc6156c72382990e1e1b3a85fc6a30442086427b8d0f17ce100c86c8da71c8e0a64889502ba1ee369a506c4530d4600b410146a389ee3962101c155080613dc5f341f98bca441c0189151205613e401a820303f2144c29585b5141a282c6888e49053213d42938e710ab642fc88082db05be1a8c24591558c06175285fc2991416283410c8221043e07ac5f486a3204a125c3428da9200a42fc86c51078a2617948a8902b09f214ac27a9155053a00d42da8a0d1416392473891070d9e43c40f682db05c60b7416f800f0442086c6d486a317d2122c0c99088a2ab144c8aa8035220f19bc8058671203a19ac84d8e491ce20a6488351558a5616d40f781ed0442087c10d803522a9455e30e8734a2ab0b6c5068a0b17d2392414c82dd05c61a8c24590faa1d32fa487490faa2a30e9c38484d3072d1a4e32b8692a05713e4289845308b21174384915122aa13d4738855b1c92180c8ab902b03e22fa48adc21922b310142a5515785b60b8c2ea84ad1b514556338866f203a402c27a8e7121e200147249061053209ac21982db05c6108c24590fb22a700b45f4515188a61c2422c84f9075a453e0138ad4a2930ecc21251438d8e1ba2384c3a70731179627c913f2292450c27c8e250a2617941028b69003a4534830838308660f2c0178be109ea38bc2ad84050c0610842a586cb043219b435b81f1076e0b6c38451278b4a449a2f2d149228613e47128513229a13d4717855b21e2002c002800f1c4241841c184330796108401786c90d962f84354866d0d6e42c40f781ed076e0f8c16d82e30432122c6d080c10ba605942f2808f02fd45361d680291599452627c914922970ffc1cb5149874e44fa8a3c02315c5450e22c9143228b13e4712514388a60e641d3914189f244fe27b8e22a27b125c6dd513b842220aa89cc2a90596047289bc0d300b144d600f901d200a0e1e24b8386a2670f2c219905ca2630bbc89651178536445a897c433084144ae0c680bc85df0bbc895512d8ab6144c2ea85d30c0a17941b5512b85e20daa894c32302fd1c2e38587230bbd449e2108267086609b42bf51258772448e22983e302a9448624b839707320f8c229911f877240f44b4511d892e40fc4b4511b8c4e19c288cc3210bdd445e21d827b213144561f18396a2270b8c367511180c200741b68012a21f0b8c886c26903de442e13681f303814426289836f2141441e2ad826b0e1f0b6c3875105a1b243e410c82db03e1440e00f905ca0670dbc0d49032a17f0f8c1da50bd803e070285dc06501c2004a858c391076a0e741e58382a14306a4833506f86de42a2834c49705c60ee413590578d0e1af2819c01b215125a624b84248e63153c37f86e88e4b013c06e470f8b2210942f887098916)) (q (ReplayFast.packedGroup 6 0xedc1f1848b070a3f4c1f48c57006636540719013174a33a4102816b03de446c03d438586e60ec48bb8445070a10bc21483ad22960024136828304d20f7426b868102f619b40f781f103e608640de8099018a077406e4b4f89ea0f2c3839177169e00a47e94ac5a2a213d40d48ac51c2d37de27a84f703520b8c8ce8ec91bee197c0168c2ea33b0b8c0d49151233a385e7e98e170cbe00bc62b519d85c62b162b18373088a0e141d684a5085e039407191a91589452e0df85070afd445e19e82f2a17f001c2b1837303f206a481c50a78962039488f507f853609aa826c29d17753fd65bd805f17ed3dfe1b990a68cbf0dcc83f400783f23fd4003865f23723bb400f8f7f03c6009c5a04f7fa25e3dfa32fc00703f2197c82684f72366442401a8f94a09b452c01a90be8cbf001c8e28513000e47040fc40079fea07e4003865f209a445c00b84f72361445e0fc84f7222e078c8d85117a25e3d6a826c65f03f2411401680352099197e27b8ec903f2411476b802f2339098e2ab850a800f197c01a865f1fea07e488b84f709ea001c13191d183c644c60148ae2800f144c0d4800720ce3b2a131d11709ea13dc0fc8459005e098c76581bd049e3abc0df8281037a07cc0f6866f201619c480e826d04d2109416d848b2259445e0fc8513035243c427a802f2261197e2898ff503f206a488b91d10cbe13dc27a8f9b20ce001c8ea81e3237d47568978f528cbf07e488484f709ea3d7414c91d5234e073432f51d5802e474e0138b20a3a307e428981a9003e43c482284f51ed60a6433091cf839a469a8e6c2990395442e14c82668cc3007c14c865f8396197c330866d201607b48858266a25f0a648d35117a22e44bc27b8ec0a22f144c0fc9045222d472e1e883cd1719472621b8ca4a37b0f441e68b7aa34f06fc0de826d03e6468e133868303d9445e8d191169feb3fd48d391bd1dda00d47e151c785a204ca8e1c25b0aad46f68de80352386471627b8ec4a38707e428991c1835243c427a8eeea37b42fc27b8f94a17f144c0fc81a921e213d47e24ff583f2469c7fa90bf005e00d48ce51a9804a34028cecc01235211648ce8dc5223a0f2c383802915d9467600f836d035242ec0198d2ea17f3b5c110904d09ee3e62826cc3903f241340188d6ea09b007c1b681a9217638048cb8f689feb07e427a8ff5043211648ce802f006a098e27a84f703f22fdc76582631b7625a488e86cb0a4e19b482681ee84c7144c2ad8eaf237a163c85f81a90a26419c00383b507720f44245826316f546f68dd840521b1467628981a921e200bc01a9131803e0db40d48c031d76465c6e390bb006634c27fac4f509ee07e410c8513234e06a47fa8f9b1d82419c1108007185244c46f78497237a46741db83e307a22e4480191bf804e2c5a8ded16f1ea544c661485130ab63b047a98299237a163c89890bf87c642fa898c1a90a26419c00383b507720f442458b9104c744c40ee855501aa082c13151bd985206a428990670022001c2c1845308ba356c86c818d21be047416582a906c613348984ff583f206a41b6801f21e23b647b58221232e30ec70190bb1ae2009459781e30e0e0eb47fa81bd037e016418c8091042946ee757829b1a4946d601784f700662dec5fb8d25005201840c690f515c5467627b83b9092e37ba88bc1f91b7a467488b8bf8a34f469c8da8eed044231348db91b989ee3eaa8dbc40122d146d60fc9109229646ce27b84f51f59469e0fc91a7208a46a411084f7185e46bc8d8c027163d46be1d591651fea155a8d6c4d7018946ae0128d62a35313dc76451a783f208648849045225e088427b84f5234e30c2897c1f9221213dc27a8ecaa08b0dbc00f8709208a0e9c22986b9225e0e12745ce8b0bf1469e2898403217d46962a382610181468e8cb8eb0a22f06a41b6801f21e242ec75891171db144c689891a183c2467e14081bea33b07e40d4836d003e43c47588ed9232e36f48ce90a9222f349c88b8c9aa33b007c050802315ca078c1d6805921a606f28cdc36d07960f443838b7d15ca42a48ccc0251a4d465e00f9195a26a464e3388685221d45f60d483d1079a2dec5fb917180363fea88bc45d222d45be35e861b0d72402c887516583c60eac286512788a60e625b7c6bd0c361ae4805801f221d14d61e5905c83f313e427b853503f239648b283e70a36088c71141f989ea14d40fc84f922ca449c28d83e71ce211148be80e501c636a46888b6f1c9145b68b686bca29b00cc6845127a2ca13e40fc8535044613d47128e2f088a4534014906100322b32883c445224d2dbe171829b220114d60fc84f922ca13dc29a8e230446146c1f19081072e441c687453589ea07e427c91650a6a2dba88ac2e322012dbe71783a7088a4184001917c8a6b088c88a851a83f313e48b281f916de39ac1f3851b044638a228dd16f0a36149c29a81ed0df3186c37c4b6f89f207e471484f922ca07e41118b6f03da13dc29391711cb92dbe338900509ee39741d39045072e00741f18b6f07a245ba8b0c3ad22c14646236918ca31f005406d518d894a447a8bec56322f9462e2ea85cf23130c5c2f75187802a016a8c0c2cd0b6541161d39045072d45fe0f7917b8d0609a28b2c4f922f646048c3916509ee13d401a85130ac63964738844522fe41028c3c1f909f2) (ReplayFast.packedGroup 6 0xeac1cb4217a1a60152109c21306ce085a914c24d08321542316c2c5091204ac31680cea44f028c199818aa44b0b142d35223805a008c572522188ca0552106c20b041a0daa2f5c31d0bd53dd628a83fd0789307e60f8f7507d60fb47b14f759eea0fa47b4521f8ad2355a60fcc23183a0f9c60f521d84a602dc06d521b899a0f1a90cc4cb02a943ee24a90faa42f005c0ef81bca42b005c0ef81be8c8f191c35e5213837a0c640df521186220702907c495084948360268136a41713342698430a41312bc88f520784c2155a902c31502b205ea901c4db09ba152a900c25706260daa8ffc029006a2b9a8fec5fd0b3547ee25783c6a3f3017c069801521fa026c8fbc31f02f547d62a180b70a8947ce03391818a2e0f1a2cbc597230147c62899066a3df038c2378561085947b633386a1052a075285ac0e9090204a20b9c4c900e614a40b990b50bc147ae19085eca3d30b6409b51e784c2037a8f2c01502fd478e09b870708a1478623b8154a3bf0d242a142f9813e026c12c80dc85ef0b941748c74851b0bdc1af82f885170a341b2828aa3bb024402c51dba2c615428ecc3d70e0d41d619b9074a3af0cdc2fc49c58e5e17e24e1c9c5138547560698056a38b0b6c88051c1843244028ddc2c5091216a4388c5510dfe1c428dcc01f037946d638c866d03de14a42e051b385d207c287fc06521fd46be1729100a1fb005487e51ad892e108a8d5c181043203128d4c5f321c1467603183d70789271629185211389409e0bf8160876b409c1da516da2da0ed2339c67303e1466e426852d108d465e80283b6a323011c06f5009a01219c2881c3cb0866440a8bec495046d458e37f8736a2bf1b1c39b514b85ca1b3a88ec31f0429441612a85569857014c16a81368b1f009c5b745278ac612c4072842e8407080c003852b03f213dc5d285271d8a30ac111851b07ce3e548d7912e8a4f001c27b81f90406163c28d83e70a4e3b048df801703c647527fac3410de30b2c1544527800e163c28d83e309ee080c0aa839708a60eac3788527223a3fd40138aba9feb07e400382030b1e146c1f1815508a60e5c1d586f1174a13dc88280651fea01ac26b913d818a02fc89ac25301bd44160138a6a9feb009c527903316df00c455146f186de001c28d83e3174a13dc0fc8bf715c6149c88e8dbb046e122c378820516f6006c89a46f1804a3494819910516f5149e29383b303da4374338458f800e2e9427a84f7040608641118bf71d96156c5b78ec108b20f9c3788dbb1d5e3fd41da858f237646d48b1820505b6410a7fac4f71d820f9c22c86f11b760f448da4b6f800e2e9410184f704462fdc10c852b03f244f45b783e302aa114c7fa911d1b7601940c980c49feb2fdc1e88ff5235944f6003822309ee080c0fc8ba517ee14ac8d78ae306de086435986b90c461b3489e914b1b7625a4229915d880205528a5c065004a3494819818d16f602f410280c700f144f635e861b09ee001c5d28bf703f2149c8be81ef0006457489ac1a9217635aa897c0271635385e013803115492dbe1da91bd00362dbc562903315c635ae0128d2496df13dc89e83b889cf0f9c1da4203800e07e4101915109ce385c6b58b6ea17f009c5944d6b9ad6078c85f911184463f4a85fced3208b00a45744e179b8227846fe4d6b85c642fa273c1f9000e080c8a884e716df3ad47b289e184460f9c28d44e7a2a2007c5d2836d0352139c0f189e10446146c1f38c35165242ec0128d6a93c306a45fe8ae92176009469544e7803e0db429581a9037a139c70b8bfd1da642ec0198d2a89cf0e9c8e1850c8407080c0fc8007174a139c8228b6f03c62784111851b07ce37de0138b0893c327840034b6f803e06f40f989e10446146c0f683e70ce244d46f049e19d6211641f386f11b71139e822919709ce07340f18661169d139e00f9197208a06f40df8e1706322f3c5a783ad00b2034c865420383f2001c822801f06da06a410184e721761ad4111851b07ce277e0188d4c8d6b3ac40198d2289cf2e9460e83e70a36088c5fa4203800e2e9427a81f90406038482284e7039a078c33086a98d5200cc0128ae48d530e4469344e78b0603841559045174a13d400f81bd037e385c85f831905b60b74273829b1a4e0f9c28d82190d521ad4698828106d51ad60048259032602f2354c0090322031426c834c89cf007c0df826d1c2e41140d491a704ce19fc342909b200a139c8cd8d27076a11746fb44e78d0a401433f86a916dd0b765db803317f1080e0fc8007208a007c1b681a90026444403281f9040607340f18661052729940148bf8840707e400f81bd037e385c85f81f306322fe45ac8c0313be278416e82df042a11641f383d10ab608e411b83b5091a1ad435986b90b1e1aa431186cd0526080c03c84210d42120c20b84e6a17f007c858c1bd037e07cc136917e9fa70b8c8af46618446198270bc01f044644ba314c6290d7937de2998590974b0fac112851a96df11641f390b0969f36f434cc02915690e163918698800f07e400390bf070a000c00b801f09ee2c7c0148b1f1f3246448d54385a17e0e1427b8eb91eb6454401a8f68958b078c8b291c303790e160fc90bf000e13dc6fb83851d9200b401a8027185e3e648d78b1e870b13d485f80070ac607e40d49151158a04e45b78b4f076a))) (q (q (ReplayFast.packedGroup 6 0x3362562d1e107c60044007932724e22b149ab4ce389f6384a562c4f7158a3ce497a8cb2958b13dc00182e319c64bd473c8ac5004e2cd2671ccd919c6125c9acc22320514d5e07084f7000636bc5629355804e2b0a9a9c4f709f6363a6cec4fb1b394c8e99189b0a693009c553532389ee345c982d31725a7009c55449b189ee4c8c9a793491dd64a048f080e109ee004400792d307ee26c42798559260a10e49a9927d04f63bda9a9cc070756008c579530589f632924d8c3f507ee0efc7548efb1dea2ffc146823305c6089424c89b0a5a70f8c008800f260a13cc2ac92d2a60b0f8c27492d3194210e497a8ee905ce126493e85ad205e09b4982535189ee370a9a7c4f71a594d3624b8ee8a5a74b4c21c92f51dd23b949a5c27b24f94b4e6548c9d194a12641dc903d25a54c8e27b8011001e4c9c9a48eeb1dc23284696932325e94d2627b93479a5a4d160708dc2a6130a6c9845343852e0a6c778534188924c9299fd33f21654bf680e92fca1bb122c86e533f89d24cec2d68393267b13642cd533b8b5a493499cc50f266f097c2ab533580462a72999ca7d01c229fa998cd2101c236da94fc45d253e41fa997c55926494cb62fd932b83164ca6310873aa64f145c82753258b5a15fa991c3e323c14c86876930d8d964c343684fe59fca100c624531f8b5a166a98bc1e307564c5c951531d89360eda929c29924a54c6e229839aa63316b40e091eb0af94c5e937850ea62b100c915531385ca372a988c3f724554c3e14181c0a5131454944530d8cda4c2e343910ea613341414b8dc8a60f175c9834e4585c60b9c722503b8a2e40ea983c26d0b014c162eb857ca60731940718cd0a60309ec73852ff88ee0e6a97ec45321d54bee75380e31a414be62208cb0a5ef0d94099515d88e24572963d2c704d525a61b182108d7b125c36886bd224a25a297ac497077240f491d52f389660f1a978c00924314bbe20d82028d370aec34d52ed875644827fbc2e31fed4bae1f983c8a5d30b9c79a521987ee4862973cd4b01c63d5a972cd5301c63df2800c3d1200218a631483b6a5c7352c0708dde99df4b8c07280e319dd4b8e6d680e11a294b861e590fca5bf03940708d5e98e331c462e52dd9a8a038c7a250f7843243da33dc1ff0cf54b6e2f785d08cf70b8c95d8683201908a633d8228a5b30b940f840f18346069407852d7871e25a2968d2d101ca038c67f52d59d06038c68b525b8c3a496a969c437235901ee102807aa5a3360c0708e0c9f0b17f42ea467d84fa3e12319c6330cf94b3e12e80daa59b036c02a4cb7887232da965c439086e3392395c27b20211abe357872a98e30384638463f8c7e1cb2964cea9040e2dda65bc437196d4b1e0a386450d0926ce13d89b2a58b12cc1e45045806a4112961c2c705094b0613b8cb2a57f00bc01a8bf69e4f3c9c6fc82e31ec1405680a8424a57b034c04c52bb85c607ba95cc12501ed4ade21c8a80a13b0a6c84e52b58d0e1c7a7f4c4411fd14ace10892aaa56349b402c52af82660152956c25306d54aae0bd8098a55311b41cc52a784b6098404e52a581ba0262951c0030756016a950c311050d4a7e80a8420a53b0d242ce529b87b2027a910c3f324414a668fb809ca52f0c540bd49b385c609a24cec4d3079125ae4d9899d01fe25aa94acbd517b60f9c5e9496da52a269407e896c97772eec5dc82e317654a56083810112bd4a4e228842ca523308c13c8c56984b094c06e4ba997522ec413b8c24a51f17c42ce4ba984f209f45d4528d892e0b8c80f528b892e0eda944c3f5243348641e44c1184463042943c299202d4a162678542a23f12bc88f83c8a5070eac1cc528188ee0e6293fc2e70932405a93ec2e70932407a93dc4cb079149e612a822ea4ef05a40f9809ea3db0ad48f65245834a4912380c6130e011a760d3869c8e63069c39846e7834a1b9a83ac1a120e91a2e15a868aa4eb018c9205273a4360f1237ac30f0de9498e1209262a47b06a491e52718a26413a85ac2bd216905ce1868172a3ab00548ea525b8912496a2a7c4190a9d48b6264922ca44700bc91152358a2648d2912c48924490f0e03183c2a3f7145c8fd50358abe40d28fec55f23f9025e18f8096a4df0b64099526d85aa04ca935c00320c149a61b18369054d499e127822ea4cb09042a852638a621542930c25124bf0d04117525d86d20d9c142468b866a1204080858b03860a8609582a10d1618e292dc2c50b51496626485e28d3b093420c869ca4af0a6443951078aba441a92ac56108d610c237cc3fd247114de37c85368a9f09342a74731849a106439852538be61642928c4bb0b761282927c1e3037949362d68508a49716b428546e7858a1224373470ba3b617e22d5c70b0b5549262b285aaa48f1b9436b8460a48b03f415b86a30315490e1d39120a4830f5c90d919c9923490464884391cc5490621b843b190925de0d181a7034224bc0278976942f28e413c8a16a30f036c8c380dc812f025c0bf5055a1d6126482a523f87520e6291ec21310354216001800121090f0e1eb83c2a317145c8c5511f89a6447a91dc439084548e628a83c8a05f108c81785c0a46f0e9c28652358bfa150a919c45d202d48c622d8297202d19262d6857c82e305c40c3864f0c9148be19b8188a45b0c3c2ef502780ca06340709026a457) (ReplayFast.packedGroup 6 0x13dc07c816f0a2e413c951843900060024104930d2476108424583c70796464c352838d06f5082607c80351d5103e60b792f10022003c27b937b264e3f3c76a92a30872000c827930d0842115c17181ab26e605bc2da8299230a44447e980270d9e19fc342823b043e07cc84d8637038209b480880f901ee05b410486750cf21cbc31e85f902560b142c652f585024852827d2f109fe13dc736803525e205bc95184ff209e13dc27d8e6d0022003c7138e2f25ea47c41f38e2ca09f13fc27b8e2b006a413a9c7c0351c3d413e27f92f11c4a13fc9788e3902de145c008800f09f639c48f8904f1cde4444739535da5ea47c41f38ef4a5474a8c01a935ca5e7145c97952c58a2e4b12982c4f726094d76978935ca71b13dc796538b80623b6a347c68f05d94e0e69a80e11b954d1e6f080e11a9905be9b9816f270613dc01a9346a713068c0d280f2a70f36a40708d10a70b00d46965383a6e605bc978938189ee4df29bfcbbf01c22f4a9becd6d01c237fa9bdc4f726f34bc47965373806613dc978930482df05bc01a937282df05bc9bbc4f71df54dce0b792f109ee3f42817c515216505be27b816f205e4dbe01a8eb6a21f11648d4416fa05e4dbc2b2937326ee13fc887843909ee05ba887c2e70932000c63f930d084643ac2198459194e1564983866f221e1a0438c85c10bae4d9a9bbd37326eb13dc7545373806a40ba324c5590c914dc6327818aa6df40bc27d803526db13dc77b536b833202fa9b4c433260d4d9e2ac85ad0af54d966b8936380623b629b0c4f71ecd4d7e2ac9307a0161c6c9838268a05f4bc4817935d89ee334a983d3070b814d2627b8d6c9887402c6215233853648ca817c43925e213fc27b84fb02de3cb233bc5150aad05be24c90ed05d21b2c81786410cda408c0a291b303de05bc0b6823b0bc619dc1045333804e2be298bc4971e7d4c160188ed49f8312647e052f1883631c2969c4ff1c9549fe0138ad09ca713ec27f8e52a39b125c1dc5017806238aa79cc25d01b92f960168be49d2700b40138a689d232f940118ad08ce7126417485f30ce539e60138b0a98e3073427f84f71d6e009c27b8e4f021a2c3a0e6c4ff18e213dc0e68eea98e3073427b8e83021a009c59f4bd989ee3baa226c3cb19b107365ec8f39039a113401884ff1d2231c427b90171cf21a148c28e3c9cf313dc7498e78a02f0a6480b92ed004e2b3a748c4f71d21457e16482a8a1cb00ac5f0505389ee2fb27f7c011001e47c27f2c22523653ce60e690e49d2710e427b80090d4a407491d90ed0842122c2298399073a0dec1e583c70a2e3a4a638c4f718e1323668480e11b4131c668b80e11b5d2f660e684f709fe32322c8d053204507362c8803103991a9e0168c16839b16440e6844d09ee4a8c21c8e1308ba1084368868720fe3aa427b802b05ca2ffc77d851725e116460e68f390b223f945ec84f70d4e04340138afe8d4f10e427b9111230a1a14343901d0d4e43b428a85171fdd2f6621c84f718e204348af92d301c22f62850c5172141457e97883f70a2e055422984210da21a1c81282e51c2a03846c94fe59e7213dc0868027151d164679c844d004e164279cc1cd1e7213dc7548d2d021a03845758dc305c63f940118bfe9fcb00249448ef525e20fdc28b81551df6114c24c91a88d4f10e400486d10d4e48ec210848b08a60f1c1cc83cb073a0dea79cc44d1c2713dc77c4c719a8203846eb41cd9c260732581c3cf16fd164627b810d169507360e684fb18e2113427b82e10b223ce421c8b03230a3f4c88880270d0a088480e842121da114c0aa92831fca2cdc8848b38960704340138b3a8b2304342c880e1157f009c55f4591821a4d22170c4f71dc107366388439089a13dc1c48003260a4bd424b8cd907c6102491d81550d921b2c36884530cba426c3368687221e3aa4016802716060a64885902524fe164413682e1037e07348e685330bf2457c1f84b03821a2c0a982c4f7268e4c1407084f7021a4d52982c4f72609448e6e480e11a6531c62268c71193a04340138a8c98e331c4890935d25460a640139017021a2a1280bc49705c641a48919016a54713dc6504c7198e2009c999810da62e4a0c0f1810d25454d76653802707562a529a0c5592681338e27b8ce2a6b713dc73c533f806238ca991c4fb180543a60188af29e9b00b453b46338c66099a226c44d1e9a00c4872c4f71fbf13fc7154f4d889a384e01280fb09ee4c5c0188aea968713f45a14ce789fe39da671c4ff1d05336624b90e9251532ce0188c55804a2baa629c2e71e99310e1358103028d2ec616a8134975b08940f849c78a66170a4d8c49505ca40a2226c4ff08991b5636a84628a7f09dc21c927c889b11349919281136213dc01383ab167d113699191e107c626c427b8011001e1134279855f0ab214fc97889c6958b00b45d849c7805a1ade27d8c528a7f038427b92cb19c614fc876927d0d961adc67390e504f63f7a29fc4fb1fe1113699191e101c226c427b83750022003c562853f0a2a0fdc1df828d17b22eb421c8c4305ce12644e3933f0899310e0168c54975b00b45d64bd9805a2f6229fc9b126462b1494091e108ee038470984f709d20f8c28c853f0806168c1478cb325ea00b46214cb399b241a46595357804e2b2a709c4f707564d52673cce721ca)) (q (ReplayFast.packedGroup 6 0x7ac3ea87d7131e276c4cf4a27859606843e487cb0026042c153499993f605e406c91f7034205ec1af831b144e08bc4cc4a2782f647dc4e889fb009a010c0dc817901b201f40d0835f045e1f3c4c687cd1336276e00981ad0216276c01589ee93f705e40d381a113f645ec49c4a05862a0bca4fdd1f7002a012c0d081a7126607ac49a9261126205ec18d8937037227ea4e8c1a5034e068448f89d1063e02340be49d1834e06840d2891f0096256c8bd896103d627444ae49fd84a608ba4fdc1ad13f60b8c50349f1811a434a4f6c1eb12b9278e047817c93a3094c92f463381a60364319492d802a011c02293af0a1918d602a82c9146518ce1a1819f022a463c00942a392b203d60d68a1081e3023c1ee4085858e4852041c1ad1b5501d618d82848097069c0d08083145e03c44f88075086603d402590c3021e27b421c8a2906da0064830905d073a013c4bb8743127a004c20e8085127e055c0bc404b810628bc07889f100ea10cc07a81a5034627b421c8a290032418482e82a30232012c4a8841d09a2254a025c1a5034e063c0bc808f0e7a012c02a42a3834a068c0d381a11286247c047809700a241c40de895b12b2257c0d68a0481eb06940d181a70342000c07c80e1022a042c5148943123e4174047817880eb0a3c5138633034a068c1478a2700ea09b413380f513d901d651882a313a2068c0d381c103e627b49c480750c4b189431a42a38546289a025c1a5034e068402b891f0e7e012c877806313fa28b42688497125918ce502863313d90a8e51880f113e20a3c50d82a3021627b43198a05035200d45158ffb13c50a8e1518a1b1462447406989e2a23b06940d381a1123e015486dc34322bd0a8e51880f113e20a3c15182a5144e286c86d89ec94670c7c1b582571465436e3198a05271206940d181a70c6e1a14133826d006a06fc0e08a2b03b60834940911d00a2436a319c2770c664e229a5c259037947260a6917b862a412a07ac6850c6e03d2519c25900a928c600c8017145213fc5024083810627c4078c0311435020e0788a2713da09dc50281a9002e286c041865f13c700b44f1408381e2289c4f68277140a005c1b980e30352004c8bd827b146607040df81a50346069c0d08a31010624bc026894281070c7c041817c9463038c08c93a7146213dc51440f1944e0a3c078517b944e0a3c13680f181e227b286dc053123903c631980f0a0e30c6c0bf4fa7834a068c0d381a11286010c4974ef3858e41c2740c2e322f64aea6f9c2e30ce21a1495d81b304d125b621d934a8de7436c2f986f292d725b44b54bd797ae310424d8c4e9b5b36b46f8cdf1092e12647d34df19f62126c7d04dad9bf237cc24a8df09b573a046da8dad092a36aa740ce810936126473b4eef9e02371424d8ee28e371c6c7798dc109363b7a38dc71b093212546df471ba69a372a379c5c30e361bca64fcc9f1d8a3b2c21d8c98993f3bbc8e48c9e9ddf110421c8eeea76702f426d80c0a7630bf415d8696a75f098406d53ad8aba10ba9d5c34104aa0daa9d4c13702354e9e2ae844508594e869d0857aa74b232c91e852111914e8e1e783b6a7430c74142539f86860aa29cec4f91d514e6e26c83c8a58715f42cf831b25854e6675481a909f2387a9cbc28d05ea0cf40b1539586220a129c9c5770a1d4e4626a85d4a717132c217537b85ce3ab29bcc4cf08614dce4298857071621729b7c16109a205929b2c3d707053c8679082271d414d8e11082251dd94d76423880f0a42212a97cc43725f13c4e11082271e254d1627b8a72a67f13dc57f40f78c6e03da993c4f71f95431e8638188a48b0cbc92247318c321cc234ec6190d3941d63099074a0770dc481d511f8a2e447a37ac6150de9498e2069262a5e701a497952c580d24b1289bc015226d4c9627b8ad8a60b12ac1e452b589fe38e294fc4ff1c493fee1b78ffaa513018c944511389ee30da874c4f71655439627b8e6ca09f19148c94ee786e24c9a772c31305e532ce00b8ae48cef0fd40aa45bf806619dc27b85bf260a3b9c0188ea905c648cc94f8497087232722dfccb3260a16fc27b84ff004a00c495a45bf8b7e16b427f8025267e43a40f183ab0a1d32ce33b84fb1dca4d8a33bc0330cee13dc65945bf893216fa33bc67709f643940f18017037a07cc00b81e3006e03ec018904f233e444c1d593118266016a889d38b1d460a6c88950e589fe4c4491583f70062439233bc4ff09ee13ec33b53118062389233bc03706e2405c0d481e3002e06f482790b32496096c33b504f81f64d94015904ea5e3125c7f34ee780624bc4773802525da2bc2978c02b004a30149888af0a09f00c4577931118053b96018904f1dc94ad65758e2b22124a3a827c031004a4bb457745bf8b7e10cc173904ea547078c00b81bea51f0eac99d521989a6168a2dfc5ad0ab20b9c24c90ed24fa1b2c368826d0e321a1c324826b0bae0a3c94785bea147060c3f6504f8ab24c949b3826d0bae3f3e13492b50b8119e61b890a28ceb0fdc0aa458d87ee0e5a22bc067243103e627b80f908ae4d1422b84f726e634b222bc03525e24dcc9c080f989ee4bc407c936f1ecd082627e8f1482df13fc72440f989ee003c008816f09f6082407c92a3006a3b849ae8ef6841313dc07c904f25464bc40019379261a48ec24b8fba81f3) (q (ReplayFast.packedGroup 6 0x2444a690b9076627d40568155147502b60d281a30ed2116c7bf8a3e810b069400081a30342250c021834300fe067c025804709ba136c0408061034e247406c8085045e251a042c047034a068c3b481a112861dac0f5894902b6004a040c1a3034a253c4ab81a7123a4ebc06d90d312aa097412989450a5a15244ec81fd037a284a03fc0010086068c0d281a11286011c3b481a7123a1dac08a80130102251412c807f01b502060d281a300021da43b581a1128604540258043008e004c0d3891d0102036c1b38253128e07ac4a4815d209502060d181a5034e000448e87690ed606844a181150096010c0238013051e43bc0408063129a134426d8953129e0ecc4f38a01010a445451b40858442287a023c1a3034a069c496891c8087068c0d280010ed2069c48e81a112861dac02580d3016a02b44a78043022a04640098951002e011c4a583950716275450581fd04262512021c1a3034a00040d0894306860a9c0d181a50002069c48e81a1128602cc4a3804b008625140f58949015a034c3b4876b06ca412c0ad8013002e0a8a021c1a3034a069c000891d01a6010c1b280848087068c0d280010342250c1a182a68003000402180b9029205e205cc0010686010c05c831b058e0dac270817d0296012412c804b23920d5c0d2815103711386270835700020c6c0d281a7009647241a182c706d61abc519863289c30c6c1638151802e0a1205cc04300020d0c31a8151017205f40c682a68173054431a84e106ae010c0008343009606940d38315054e0634344873f0e7a18cc05c8013002e1bba344c4e106ae000402581a5016602b486681b882a313841ab8043009606940d3815106ce0c5492f80db0c650546000863509c20d5c021834300960694344817d06d6052c8f281508ddf06940d382a31245054607a815104a61abe12880548c6b13841ab80430002012c1b48365059218d48f292cc8c6b05f4344818d0c691a260a6817c8c6b18d405980ad034a47940dcc0f502a305440dc80128c6b06940d389271242248c02a81ad002e280c01889ee8c67249449181eb125113861ab804300020d0c18f80851466010c00b8212810b0da4042820e86af01f400042a38d1228440fe89d6808700041a180430596055e08782a680fb043c8604043802a00040d281a70086034c02f873f00aa1cf4009811509b61bbc8014043802a00041a1804b034a010c046807d01b2023c8e482a306d605dc191819f022a134426d80f521720d5c319877324be055a1abc1a50f0e1e5c3ba879f0f1614a41d98a408547012c000804301b2472403e808d002a0d0c0d282a3029203d41ab8013045e05421abd06d03710a8e06c80150686012c0d2819f022a497c07a81510c6606e63b9815783d61dda0a8c77503d61de207ac77f0f02004a021c01500020d0c02581a5034e18d402a892324c224940f591c9125100060d280430342069c48f8001011a256c06c80d3133200543b7876d009605444b081eb24be2572000c1a703420694021891f0002256c18f90ca8003000400b81a1034a010c3b7876d1332012c07a815112c2055c4f640f583e60004022c017037900060d081a500861dbc3b68999009603d4022895b0d1200040bf8315063625844af81eb12ba0a8c0abd26121761bba022c31f041d00060d081a5034e247c0228959008e258c001800123ca0c5418d896102ce257c0f581ad12ba48744b284cb12ce0e541c58a0a81eb069c0d081a50086247c025836704b2094c4ad895d03d625848f2899903420694021876f0eda0542024c3412559010e3e591290092010c3e5899901ea0b2c0d0813302fe042c1b3831f144e019406d415384b2083a07ac049009a010c16581f301ea0c6c0de828481eb07cc024804f009a010c3e590c30096068401b81b902ae0c5407a89a1134a267c0f5899b243a268c1ca815282af1f2c0bf40f583e606e434481a102ae03d44cb4157862a07cc0dc868909c20d6c1ac835703420a3c0ab898f035a27ac503827b0bc61c9c33181d3038a44020abc1f303721a240f580f5034226444c68995243a0e544c98153871627540fe8a0a80931f2c86182cb1332012c0d381a1127a1f3c49a817f06ce0c7c18a8323063624cc49c893702a604cc0ab8019002e01242248931214e06b450c82e5140d055e0d081a706821d143a190bb045d054e0d081a7126e25043a28743027213841ab893b0ae2273c0a9893f0b761f5c35785de82a7055c0a98012939f06840d38937128224ec2b88019002e01244e78931035a27ac50a8439141e15742c047d789c216ec20e849e8f9f1f2c02581a7034205fc18f8315126607ac49c47cb93320b2c00a81a703421f2c3a18745215204ca3e5c9990596274c3e581770096068406c907306d60d044e887d703d61f3a4e8c1a10096018400a82cb0266042c87787d503d61f323e5c1a10f921f2c4e849d393320b2c0d381a1011a1d0c3a289d1a1de04ca4ccc9d1133206940d381a102f20054069891f13a60b2c4edc10b0265274e0d381a10e861d1400947e58fca1f8c00947db8fb21f6c00949cf93a607f4504468983fe08144e7427f8e4e1a2413f49d19332017c0bc499993a227ec026804323ee012c0bc807d01b226644ed835f02f5289e3e487cb00251f563ea87d70025276e165907303420dac18d81b9144e) (ReplayFast.packedGroup 6 0x17543538297110a223c43991150b7a38724eac9c309aa00d435384ed0a96275c61e8c2718b20e5c239822313a9275e27689c309aa152c01a86a7044220dc1f58fd51f1a0e5c23989d593020aac4e9c297105d270e01a86a709e2003c2768155187a08844e1883707d63f542a58603099e3f642188843092a3f1a4e1c6a7006a055461e82211eda08cc83689c3055635cc14b888113a613443e980ff02661df24e9cf6d0d4e13c400784ed086222147e3849522023f6416d9154939f25fc68e49c3846613b44e684dd0336267e93c85428d4f4e6435389c31e4a1c244d646a79e2e273c7a3939909961a9c24b80351e6611cc4cf46a7a7321a9c007800b09ae132c6ed816709aa134c78b9399014202fc0628253067608c429580351e6611cc1558d47052e1f4c447922f066e274699485fa939f4e644c889ac8f9f1f3c0d480af0461273600784ed023a266c091854b05960d1415449c3835213fc72149ad806a3cca4d2c881071621d24d1c03527312686128822e933f0aac6a382971109266e007811d1fea048a4c0cd331302266601a8d72932f00d4699499589fa366a4c9c4f1001e1a524c8c4f1001e263e232898d8ef205524c0c1a91a3a13fc1d38d6692ff13fc6b3497d8302351c6ac81a91a3a13c400784d1032610c46828d89092e0b8c0a386451be525ee01e803b10a6141c3fc497981de03b43b44977922e23cc2b5886a92eb13c40d4828b05a24e824b9c00f000a002c44e813d0fa925c612b905e92cf229c299883092cb003c00581a912c925860d4896092cb36ac4a3816492c3042c4b04963992239747438441191525860d48e571c8a36d24afc20707a248f24aec49b05d222724adcf1504fa32aa4acd2c11e21255e97c8f1d087632b24aaccb71e45254e63d82771bd12546338894f8c8a05124a5c94f12964b2c7f4494f9f523ed421d8cca929b0c840d4825b0421252e66592cb19b919f64a582770cf9252e660827919c92526002800b03520c4c493809b04b208424a3c00f00164e5a4a2c40907660fba4a1c24f046125061898164927f07f45bf493d89fe3aba49dd25f108524be4978e3c927344fc7154937a62e3d2249acdd3092a3752499c00f00160c449cb49319eb20f3c7b9492f89ee38da496c1a900e91be637c8dd49253014c82f406f80da01bc40d49278352084a491c4ff1be124860d4828a923b0bd407a48ab89fe3e8a43dc4f716d51f5e5c984ff16e11f3e0d4925c8f9731b4652829719890b0e16185a88f4b0934067479f89aa152a3cbc4cd02a9175e08e85d702451e2e0b1831505e91e1e191817a8f031e045688adb04f62a023c0c781162209f4543478184f209dc549455f8abe144c7c24537844a17cc29b81f08ef31334218477585ca377a3b7c55d0ed7111434a474586de00540d4837f03c6043484b873f87560162393c4f91b4d1b163628da28e2f13dc74146f99c220b946f246ef938626b2362c4ff1b9d1ac643c887b00251abe28b84568d2b4e2c21644f3915222ac279468980ce1be2324c6130662429231ac065032644f2319c18d21be04742ebc2cb026d1666145885089cb006433c44e384da42f2270c3f522d10e8e24a83b6871b1d3c0e1874a846b000c11a437f802e493a1adc0671ee90d66827902286af175c32443518442203a156c1fd03d90a8e0fe9042846b0dfc21741b9874e4a020aec3cb2059025680481ec810f0254043415b82c60bca0abd01d200a4494212415183ba4d2a0a5c0670189052612e80de82332fec60083e717f1042e17482e51b4902be1b0835f050902b61c184488097012c6fd8fc11f71012e0258fc9093637f2025c497092a381a023c3712121010e36e84a08003010c16580010686055a000c047008600040d181a7034224bc7d387a50f46012c05780ad002502e61c583a2815b042c1a082cb054d01f61c583f0809706840d180010086011c7d381a7125e1e8c3d282cb009625e405889db0025012e05c86c50002068c0d089750086069c497804d12e2011c4bb80a100961394271835b06b200dc05686b10cce075c111807d07e102e60d081a3000200dc02180471f4e25dc27284e30d5602e405689788173068c0d087a30f4a069c49780b10026042c05c8583055502e630e81a30342138c1ac85a924de25fa056c3a300fb0b2c1c5897b022604ca023c0430002012c272835b0346069c0d0803700fa011c4978977009a4ebc4b8897d015a25e406d921d04b225d44b980b90cc61bf438b8553044a08144e640b986b60d640eb81d9044207f44e640ad834e06840d1892f09ca138c0568981068a02e4931871712ea14ac129823481730d1416587030d2a0e8c1c5897b0226166415640ad89ca138c1ad83590a5a154438187050d2a199c84783a4810313941ad83510a5a1c2a03fd1630bf101f603f84db034600040d08043034e24bc026897101b225dc03e80370102497c0e28974810b018c0094081834606844b884e509c60d6c1ac81d70cca1a541c683a280ff01fc03ec1a303420004021807d218625ea03fc45302aa010c00081a30342011c4bb89790716279402580010342068c03f87a30f4a0a3c01589f321de27fc88a8a3480ff088450e404780fa010e000804b034a068c0d381a1128624741a1804309ae2544023807f09ba067c26884db12a6253c0408085128a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f6c51f887911021f4c4428083081a12043254a3f834a18640078005001649143ef87d5081a0c9c81847db85fa0c2445246498e72195c91741d586d200dc06e80a112f60fbc2d8800b03520b5c16682d905620d941b087db0efa1e6451f87a10c260cc44fd80c50eda08c40d0852b0bde08443ce8773061206b412186490d2e198c397864f03aa17ec14e818a93f713c4007800b09da135c0c984d101660bcc1e484310f2a26ac2ea871a8fb716bc1b4803701ba25ec1f785b105ae0b3416c81a5008227ec28089ff0fb6040407e88b309ae1f623edca3f117a0cc4309839709e2003c00587db018a20cc26b819909a2070c459843113e51f6e050800f000a002c0d482b106ca0da405987db0bde08440c588bb1032193c18482430d2d28fe005836906c213740628a2f8a7608c24fdc4f1001e06a4444880b02aa047c47f81011456162c48a84cf086227cc0e882991a1925ee01b83ef05a60b3416c83690ef625ec020874d10a603744fd850110c927ee42b877b109e003c276836906c21534125840d1016047c42e810113f620b42a381c30a6234ba4fdc0a1046202cc29587d10aa20cbc37dc6fb0315202e00584ed06d20d8426a84d70a8608c406246e58e9a215c005882d0182070c0538a648c731ddc01d874a89272b84577827915990fbe16b8a2f100616bc2d883ef05b21dc40d282d30ff20b343fd800f001613b40d482b1147e14044058619081a290408f880713f61204515812b0b1618e431d880d0c9e1b9426784dd079220243e38a3b09260cbc0c34a419016200c3b887fb001e13b40d484d509ae20342a1811b0f8e14b407e8d551a5e0a645154a3f800a06a402d8780945f0b4c16b87f90b620b3416c8a2e947735f468982791a9d28de54d8aa104f22ab251ac80b0e8e200c00584ed035220342a1852d04621fdc06080a725222fba1f7c2d305ae1fe416c8771059a1fec2d884f1001e06a451785af07de055408f880713f628ac2c5880d099e10c44f98a33853228c66a684591aa10fbe2d885af05ae0b6416682d30ff228bc40187710ff6003c276836906c2135c26a84cb02361f1c406880901fa0cbc1f787ff0a02202c2a1852d1b2e3554248c2991a5d0fbe30987c7100600dc0d2800b073a121c01e840b0a1a1d1c86880a1018a062c11886550c9e195c29586c70d3e1ce48eb849107dd28be27884d924321dc43fd800f0352136426d84d3101a046c3c28807145b162c515cd591a3a09e46cd4a29807a1ffa513c29b052e2bc250fc03f0f0528761e58005001606a40f981ad00e214a404e8b709433221443082651139285617382e31609284e01d80410ea528465588aa7153e257454c4a0f89aa173a505d39905ca2bca504c13b19e9281e3fb81ad101d280e1c5804a94030a5c14c8c6e93ff1fec020887493f71fec08088068f7320741c588208f0b1e1444080fd0fcd1e1607f81010fa51da63d987bb07161eda180c0ed01d21ee20b8c00f000a002c3be877b0f0a1e343c8876d01ea1da425f8979065e041c180813b02e112f6446886b0f3a24343f988a50f8612f419780fd060204ec074817093eb02dc836408383521fec4b28083110927ce6938d3308b234aa4d5c77103861dda4b2c813011a1eba3d3c7a90f5a1e9c3de81ad12c90c2e180830b060e26aa4f7c4d7023611e24f6c2df05c60b944f5c187265217da4f3c61904961a5a4ecc56b057e169a4cbc1a9050925f6007897d09b6134c018899708022764091899893b325f44cb8405099a136426d84d300622764278800f08620f8c353800b051e0aac4f3811d04460b2c7f582a920d20ce40b38e18932f00d44be84cd09b2136c269803113b21a9c007899713ce048c4c083991ae5279e278800f001613b4155811d13360b2c15483391062059c2ea82e305ca38724ecc00f13b235644f2c12313b704744eac3390de1265e1108223187a0ffc62c497d89e2003c4e189d502aa276c4cb84d109ba06640c98431055625f414b888110f222144f28e05092e3f1a4f2c2970d4e13b422d83e71c1e3fac17191c10a9525f64e18997033227544be499793aa05544e1800b018a266c4cb89d50016270c062899b0556086405f825313b60284353800f052e1f4c880832905b60b8c17281890cae1ce42fb888f099e0d240b382310c0638724edc9d502aa279a4eac9c3001606a426584d709aa031410c89d513b6395427c8f8693b313c4007800b09da17540b389d893b703ec15586a709e2003c00584ed052e22143e9888f22020b6c2de81410baa059c70e49d58016270c26b80c5043202fc12984d509961a9c27884ed13aa17542e782db06760c5c0f8836b0ce219bc80e900b13ca11cc4ed828f006a09ac7b649e593020e5c4cbc9971ae5276e26b8453001e11cc234811b025e0b4416c89e513b6279e01a8f6c93cb00d47e349db89e206a42108269086615fc013878093ab135c26586a7001e002c4eb816713aa27646cf8e1d08d20b8c7f684971139275e007800b051a0cec3c549d589ae132c353800f0016059c4ae89d91a0a0b94234889d092a383a4e1c6a709e2003c00584ed006a270c26584d709aa275410c82330a86095492f822f067617540b389d713b6257470284731a09276e7ec84731b3d275e27884ed0baa003c005816713ae27663538f9112ba37aa4ebc4f109da) (ReplayFast.packedGroup 6 0x233e86288ce889b10cc2264a878a2e43c2520c51706fa12a41e34a3f83f22c7251dc35f06ce08ba51bc55f0e3528b60c1845b20a9287e18a817e9427094483581e894231b5c39a4a0389b205524fdc25f05920daa4fac5fd0a2615124f7c04f026901f6205807c93b302ac299932c8df70b540f446c1a4c602ac19986fa87e3103429892630d820fc22d4c3310b0e17dc8ab85a8938f0cbc0c541d79402075c62e49ab806a37fa4bdcda912d713e46ff463189fa3daa243c027164d0af60138b32825b406c8b59236807b105c243803d057a03a40964419a45218c420c49658022247626d84d3023921a6434885b0ad223c2434c5710ace21a2467c30f24b1202e7cf82e51e311e9e3d384508fb711243d3c37d0e0d1e9619481888ecf16142fb47658ae616ca39ec48513b11c1626981228e070b6409a46fda10a42ea375c38300b24d94078468b85b216ca333c58b0bed164e2c985b28c331864195852d0b723a2a20cc4190f49198e33386631e5a081c5c346679cda2db41028e388cc707fc0fe8b988c9b03fc095464b8ac2119c218463997fa4d8c7534551844e088c60c454d86220cec1b544bd89960f0a1f7c3e726b10e3684e907e8617125417290fb08461b2c3368719138e07c201fc2d705a60b3416c800f09e216c41f7803f099a136c26c84d30dca10c418584bd0efa27fc280838c897b13c42d184bd0f0a1db40838790897b06a425e854d00761dec3d08a2d0f2115360d487670eba28b43a644bd806e06a41b489f501ba100425e81d103863474426858b107d12f60d489f31a12348c698849384f221721c6c03709e2168c27681a906d21df4447888111121e1401d874f13ea03748fa882f080214bc4f981d11a310c2e2d882cd007e136427884d30b46003c266843105b21b9426d83ef000a13b416b82d30616015402d83ad13ea14042238545071a1df4442888f110220bc444887d0f0a14bc20e8d84871b13c42d181a90d16070c041882d109a20fc3c28a2c861706a418581d9092625ac54e430b83521df44278785146d0c1e5098a1f0e79075e14d905882eb3bf413c8eb882e313b43048542807f00fc2d8800503520b5c16982cd05b216bc37281d702e2140402d81d90f02213a0b8c1d705b20b34372838d0b5e00fc1f785b105ae0b4c0b8817503b315348ba8aae82eb0da41c682d9059a0b4c16b85b107de00fc2d781d702e2037406f82b106ca1df44278879111205d4059864a82e345cc37284f1001e002c27681a905620d941b48361075a076429585470a8641b426a84cf09ba180c05080d308620f242f482f5041e111c1ed816702f61e9c0b884bd06161e1430a8327060e213c442887714760ecc43c43278496090c4124307947e49143f741d9835208c4041832702ea070c423824b081a0c1c0ec86630dfa154c2f7821126b90c1e0e1882d0352084450341758352213c444882f0496498c38187050c9a199c0ec81ad1026083c048806b12ca21dc18380e9098e05d20ebc03f07de16c400281a905ae0b4c16682d905620da41b08639109e21e4249805b0a022224125840d03ae198c37e855124c614ac118882e8c730e342d7803f07de16c4007800505ae0b3416c836506d20d8431c805b075a0eac28086eb13de11444c94701906e236c29788e08dd71bac278800f001613b438082310a86133c30183c908620bd422381670e36327c47347018dd613c400784ed0a8e1c0426792930d151c0600580c509e2003c00284ed079210c42238c9f119e20ec3f280ab02311bae278800f09da135c26e84d10a8610c4118868b888e327c3c688f710761a2c47146e5801e046c26b811e8c73003c06e8ae1144e2a740cc811a871b16bc01f83ef0b62001400581a905ae0b4c16682d900aa0e345708493109e1b94513906d26d62a721c6c2d9000a0b5c02a85af007e13c4007800b09da0b341b28361071a02fc31c84d709ba06640c984d10a02055417983c908621754508854d10f221d44408a0311091536513829d16250e361f782cd20da0e3416683ef20da0c9c16c82d7000a015401f85b103520b4c2a6884f105e029c53b8a6304f229a22a6c1a90f021b92193c879038620da041c9ab0ef900fe1f782d7059a0b6404183270efa1e2439e803f0f0614043cc863920da26ac2a64639801613b41b48361018202fc11884dd0a851536276906d0a8e18e429880a718010c9e041897b07de16c400784ed059a0b6401d8a130e9e1d5c2d785010eca0c9c26a84d71016150c3b3811b0e8641b429680fd0c72070c697432780761d3c278800f001606a40aa811f0eba0404515858b0ece133c26e8431017e27cc83681c30c710756238815481070da401b80dd12f60fbc0078005001613b416b82cd05b20ac41b2836103aa1534041877d0f12103437580c50eda08c40d0852b0a860c9c301891c864f092c19382fd20611bae26e89fa81070da401b80dd03aa153440583ef0496037c4bd85b109e2003c00584ed03520b5c16682b106ca0d840d2864b09ba064c26880b305e60f2421885d50bd21f6c04186eb11ae23ec421890f0a621c02375c71b03a236aa041c06b111e20bc4468083066a03a4375464b8a9a202c1f7824b0c32028403585b109e2003c00584ed05ae0b34158836506d20d8406282310a56150c30184cf0bd20bd41e4843102ce)) (q (ReplayFast.packedGroup 6 0x168c19c800f007e0a9c08e8173099a05a41ce84c9061e068c13f861301f6160c2da838307aa0cdc7c287330e721c8c32b85e10316028466e813905e63b941b380a10352497c2ab935d0a1a276405181e9009a1d5a1c1c7e70fbe0e0c3ec439d899a12b425482f31dca0d9c002800b0a0248d411883dd07b203141be9161254909fe27684f10b9e3a2400785a3007e174419c82a7023a05cc26680fb0b0624243fa891b11c2068430a84ad05e63b941b382fb06220c54415886f0f8a13241c188bd1252129440682bb035a0e7413f88f706fa4c7c223439d8a42140448a438388fa0e2c20586d50d3d05ce27885a31d1200fc27685d106720a9c07d85cf0b0616d4400838306ce0bcc09c815909060e741ea882b0f8a05cc48d44838fba23341eac33713d50e0e1c1852b09da13c42e885cf0b460ce41188557099a0e921e9c5230a52244a1cfc39f10690e96380919b0a6614c448a438389da3a2401f84f10ba2168c19c800f054e04741c191ef10aa478a1cfc7f7105a203c3a58a1d10950e0e2da8e8909da13c42e885a3067200fc15380fb0b9e20041c1839f07a64c7c01f84ed09e217442e78801089610441d288b90a0222c440c88bb10a6133418a87b301de01cc294857107a910460d492a087a700141e9905d10aa112a1e9c4f1263e16d474484ed09e217442d18339007e0a9c07d85cf10020e0c1cf800f023a160c2238411074a0d9c17d8311062a08c48f484830a1a013c26683d31f821f243f987c7143a1d0a241c03f0a0e483426143d3834247a422385830b6a1434460804f066e13347e08a3505760c9c35f439f807e13c427681a909e61f7440d88cb061a131c2b2850725421d6a1c1c4f1263e0e0a1cec7c90fe605cc3d14383873a00141c184511d12003c27885a3007e13b42e88339054e04741cf8005073a0e0c2e785830b6a10442868c67090641cc82f84bf009a13141e988c9082a1cc2262c1a91cc213f47db43d386ee0f4c47b83351075120e0f291e88823155c1b383a5895a0bca1cfc005073a0e0c2768e89007e13c42e885cf0b460ce44008583001616d41d285ad11520dac8398af111720bec04f8503073e1d6c252841106ee131422387e320ea23da1d2c005073a0e0c744803f09da13c42e885cf0b460ce4400800f054e04742da885511520dac57882fb1172140c3ad84a5088e120c8398447082213148f4803700020e9435688c10c261ba2460c1a9101a23dc415896310dd120e241847d11c522e6266923491531554286825113e92156278931e90033b940ac8948898f2334465833723ae1ccc39c87230cae48b40c387b5027228121cfc39d073206a41cf847d0cc62082262c4c5098e1f0a3adc7dd119a200442a881b03420cdc15d82430d7d1cc646087dd20b2233209fc973027e04ec3f543d388220ddc471875b0fc623ac47b847d034e3e147ec873707a61bfc2a744c39152206445887530f6622cc45c84c308f6148c39846f5801613b490d840687ab068c37a88f31176237c46583d512350fc61c583f0a0d70ce415450559776415282cc48320e924ae0c084530f0a041c3be49258f8a1eac4ec87b68beb4cac2fa491f88ba0a7444046ed8dda24ac48f80ab124941565e08bc7176e2efc1f78bb8a09f13fc6ad504b9de2270c7ee4d5f9a2a13fc6af5043a4de134409150399ae635fc1f48bc89423162c508898a8aa7091c20a8552a063341c2fe8d00a05b00547fd4b5796ae08145f6501b844a4b62804c5610861164624c859121d93fd685682e912a13fae9a78d2500bb1c1c1d6837f2546078c04891c700b93e9e0f9837e9d0f34b41b684f71a49361e27f8d0898df017c06993b298cf09441a0823098c712ac1e149b180121dba4c4ce8704f63932220cc65131231ba21bc43718da359421c8d86886f10dc63384411abd178e39a86d708c510de21d843718c5130626085e29317162c7d3498988b2319a4c3c3e9136112fe25f89870982130c4c44987897e261c26489ca897f12fc26284c713153fa613b827d1aad3f6630990769f0f0c747c34fc190de215c3e88f4593b220b2745ca07035a1f24415881d13b30ccc4ec4ce181d203ac42c4a019402318265fc2ab117a22c442988750f0622cc07681010b1631ba1eac40b0c260f5235fc6131d150f5625f84830dd21afc1ea49578446089c5dc495592ae25547a24c8b9916338413c8cbe9f4f0cc42fd4a11942211824b1c1ad12c52716309832b138a4ec27d1c6130b1641da7c3c2d30aea0a1a7c2c3370bed3dd67ce80351d9929069b28a410e293dce0168a669e4b133426880c484bf16b4926850f04be07a2791c44527593bce2cf84d50b393a0e033911e98871ae43218c429c3b13fc57b4e11874e0eac57b4381803a4d9211ac4450aba0e0411a9060943700d450d4a1f8dfa287c87c4df1894e192a6edc3f722d136d622c84209afb114c9414ce5a426085266ec513246a152c12a925e998b13dc27d8b4895b72b6427a8ada94d313dc59f4a6194e2297c53485bf14c13306172917e996f2cac27a8b2e9923158c1b9903898f7126424d8f3698bb13dc67f4c27897a0552612c24f04212e1e0c0845302450d76121830506b92dae15b810102512c4e19d92009623013c6124af186223bca13fc571212603bc13f4a99a506134c91543938b5a156499e83932675) (q (ReplayFast.packedGroup 6 0x471c0eb885c839f3e1439c8657065e06a46998d471a3a0f540c581390142088409481a303ae20b20d1c33b14760bca094c1a906220bcc1b08284819f02040d485b50fce1fd409482ab0fa60cc42c586670e6a18ec06781a3039e1db43c28481056e2dac0958d331a3a074413b87c70fa20b3c9ca41cf81021fd409480cf03461f9c2da82ab0fa60cc4333873b0b16184c8e387d106560aac3e982b3035227dc6998d1d04e21a846a3821b03ea073c3e687c90f8e0b54589432b8fce0aac3e9858b03520a5c71881d784ee075a0d1c7e705561f4c2c5800f1ab209347b6845b231a068a126cebd02aa25f41f98f78819f1f9c2da87f5010204a415587d30662199c39d858b019e1f8c30984f1001e001400584ed035217443ea832b0f0a1db48e387d105fa0acc1328a391d7a3c5c72a86a1047207d40e787c90f8e253437d804d0fde09343a1432b801e002c00287d505561f4c0d48d5904ca1f44187c579051504a606787e30fea184c3f3808109e2003c002800b09da16d407d899b024604743e6828f05960cd483585d10baa1f543b2848b0fe2161423f87670e6a1cec30e86d708c204a475e8f17044607ac7c687c9034f25342a241298352108c368868704ce0afc17e85a7142e09e43508e310436390a067c7f50fce0204278800f09da10cc2168129019e17543f5841d0346276c15541a38fce003c09187d30b163e0477882971b1104a63fa87e7010213c400784ed0ba21fcc094803f20d6048c3e9858b034615942b884110fa1068e21984f10352068c9ca858082531fcc21987e709e2003c2bd87f10ace161409481a313aa048a0d1cf8f1e060aac6cd82970fa504a6007811d0eda0aac3c28d9a819f003c2788433085a1f9c23d87f50102001400585b50b961f5419580cf0fe216143b387350c3a18ec39e87d1034604743b682ab0f0a48941628d89087604a20d1c43312e9033e3fa800f001600142e587d509e210cc21687e7010206a401f8f870fa2033c2c587d305560aa44cd811d06be0d8c3e682110f9207ac8f481a31e1e38ec13b8cb083471164219928322c23c6421c8cae819f06a47c387d1001e002c00285cb0faa13c4219842d0fce020406781230fa609946ac8f810f0a116c3b68f6d02e74a0c38140cf8b6a1fd4007800b000a172c3ea832b0bee1cdc37f81a91f0e1f4401f808105560aa407d899b06be0d8c3e684cd042227343ef87c9019e14cc0f587c71d1638fa040c08102e613c427681a3062e13342ea41a39d12069c0b940818102137a05cc1d1180102060aa81a91d1205cc7c384f10b46160c0078005001613b42da85cb01020c941b183410a96031405c87d50fea1f7c3e887cd0bee14cc39b86ff019e1f1c11e89c5147a286c4f482211449033e28192630fdd02e6276854b007e033c82f80370a0e140c1d2830f1f0a1cd439b87390d561bfc32b80b9106e22b446d841524c902e60d1883f106611f420580b88347068c93188a0861f2424470884d117a245405583f0819f0684276854b03523e1c06788a711c221bc406884d047a02ac18793b10c9e1e9409c813b07071e1c3e2430f835206c44ee40cf834206a43098f850e721cbc32b80cf04fe02ac29981a317de300461188510ffa09c40e7826f0d2d09fe41687f7061e092c1218847129a203a0d1c0ab0a661e9460a82e31845033e4498857100620dc11e93b0810305cc2e581a91d123e1c01f84f10b46160c2da82a701f6033c04081a1034609fc30983371f0a1ce439786570316028466e8233124a3f04191836b04720c3c4ec88932762200a187c83127621fda13fc583001606a445388e110de1f14406832905fa0c8c15d827f129a4eac415884d018a3a2c05581eb17c509fe47081a1246a24544f3864f0316028405582331099068e04081731d1200fc27885a3001616d413f88a711c21f14191836b13f6095c1289235074a20ac42680c50156068a13fc4f10b4600fc15380fb0b060cdc7c287390cae062c0509261124a0c8c0d3c5ad0bdd02060d48e8902e63e1c01f84f10b46160c0078005001616d43ea87f50f461f7c3e8832b064617dc1b5872f01021f1c4fd825704a2097491a87c9018a0e943e68743014e068e0f58c14810308e4309832b2762069c040874304c21fba067c00f09e2168c744803f054e047407d81730b96160c002800b0b6a068c13f830f019e160c2da83371f0a04ec39c88930cae27640c5883101423374119430f8b6a160c07d81a3001e047474484f10b46001400583d5019f1f5419585f70e6e187c3ef800b23d230ac01b804f0f8e1d0c05f840f0492337411980cf014e1f3213fc58302e6172c27885a31d1200fc15380fb0b6a068c007811d12121fd4470827f08f623dc2b987a723d109fe2e588a702760ca427885a31d1200fc15380fb1212061c32986d70b060e3c23141a3834624243fa88a711c222f4194813b071611f40c384630dae194a0d1c30f0346224413f87d8861f1f9c44c827f82760f520d1c00f000a002c23e81a30faa1f7c195838b0bc617da0d1c47d07aa3e1409d873511261b5c1c5846282e73a2401f84f10b46160c27685b50ba2173c19c82a701f605cc266827f061e0e741c181a31176241c3f988df08fa0e2c2f18f8487071e8c3dd87690f663e1423e85e2861f056450241a39d1213b427885d10b9e) (ReplayFast.packedGroup 6 0x162c1ce8383007e06a49ca884e882b0aac1ce8383007e13c400784ed0352223c14c829b082a21bc2088f870aee173c216879713e510560d481d783ae3422205c10501020344155839d0706069c27884ed035217447c3840b111e229c132886e8817041404080d105560e741c184ed09e217543cb81a90ba23e1c067800f0b1609fc2b9842d24de0aac43e884f12561df4076844084ff00fc2d940d1834e0414067808109e2003c27681a90b6a03ec4cd8123023a0b2c83582a90ba20c941af83630422102c20a827f1f0e0344428427f882a068413680d11062205c11d830504fe475c35f87390576195c3fe922720be01343a8427f906214ac29782458aae2282068c61303420b8c0c386550c9e195c30f86ff0e7217e4230827f101e417c494804d0a0600dc419874b108e154c1228417040a0342230c52b03d614bc2ab8824882b229c42681eb1055102e20584150b0a229c0f5884c882b228c0f5884887ab0f5413b827919a90f569808c86865721bc2c2886685d7047416582a906be13b4278906b25b5069e0408105034e0bac195800f023a048c165906b05520d7c1b183d509da13c42ea84590352084420584151c6a13e47884415882a12947be4415835207fc2528e4c881720ac2c2882687ab13b427885d108b2003c0d48765085a3df427c8e4c8657117c12642eb834e0414067808109e2003c17582ab065605541ce83830f2e05cc21883f31256354c6a78d3725de35421cec5850b12223a1c1c9190b16222a195c2ab1a9a0cac495888f0b0a49bc44542eb810213c400784ed0352266c091811d059641ac15485d506be0d8c3cb8f0b1c920bac7b3821103fe203a175ceb11e1613b411182211ed2456460e41a7820a033c04084f1001e13b417583831336048c08e883f059641ac2e885d511321e5c7858eb103d6088c41081a71ed10e0e48484f109da06a415588810b0e0cac481839902aa1e5c01f85010b9e1d9420088ff25060ffc7c388e3046604d442e883f0f2214bc07e80ed18d50cae6a6829d1d610bae06781050102003c0d482eb1336048c08e883f059641ac154889906be0d8c195821110410cae0f589a285d7242415588810b0e240c01f812901fa093601a8d22839f352c27f8d0c82b341345fa412982661e42082c0cf0102003c08281290246356408181050102003c09481231ab222040ac8deb214e3e0422d824d1ed9056604080cf020a04a400781231ab205644408139252e1ebc09e88850f2e3db422d84a51f01056644084f109da17442ea88730f2e3db422d8f81214e37ac09d87870f5d04a604081051e2e3af406784f1001e13b42da82ab01f6266c08e82cb20d60aa42e88325025204e41ce813b133603ec78b8ebd07063e1439c8657031608843c387aa8253003c155811d05960aa41af832520d603ec1ea8187114e19444cb869110de0bf41754105819e020400781cf025227942da82ab110204140ac4129819e0204094800f051e048c081832a87e300b45e4438592fa35fa19ac107052e22641719398839f02040078129019e073c1478123066a2264083832a866b099419580fd020e1e4442e926f12e90cae00281a913023474830897e839f02040e7832b1fc206a427c8e7e865702044be8081035238c427c8ef8839f13b427885d50966073c06780810b6a0cac6e48335006208841ea8d051336213219ac4ed09e217542598081001e04a42168e0f1b92073c24580cf001616d45ee86af1c0a0cd43d286570e723e1444782ab1336031442683fd0446386219ac8a724620f52195c2e310e6229c15583371f0a03ec4cd87391062195c054818a839f02043538f3d2732073c60b86af1359073e01693988253033c04084f1001e13b42da81290656174419a8123111e220443983371f0a1ccc39c873b0e5e1a4432b83851256471c42782fd07e2073c0c182ec87e321cc1c2892b238e213c17e83370c260684171922f014204cc15882d520da1a8410e827e870b27b46a3433589da13c419585d5091617440948433019e020400785b5055603ec4cd811d05960aa43b28797064a0d7c1b18335070a26b4171839d914e20c411182210be90e160d493991c620b8c77c821103fe205a19ac1a103520f540c38909109a229c48c86510ca6193c30b847f0d22187436b846108461b44343826705fa0afc34b82ed0b4e086c13c8e308657020400789e50252033c04085b502b204a404082ab019e220449591c7109e06a4018830f9c6209dc65341cf801e1a9c60b8f3d24121abc7a3845b1e65068e13782710d7d0566155888f1f0a1ce432b83371a66351c1ea818b0272028411081a3105d04a606781a10102003c0d4828f065e048c0e78909020e34cc148830f02b204e419a882b065628ac094886e8657351c0d48d1d03fe07d44fc85b50aca0cac48d830d070a177219acd471a66002c0d483131dca0d841b1833b041e21340e18221101a2f2487a905e865706a468e8d47062e0bcc6c8836303fe44ea0acc9091a0a061c32886530e461874195856502b215cc19a891882b313c427685b50b9e246c0ac922d0f890cae0d489951a390c3e27884ed035217444538265061e21ba0e7c4f109da06a42da8f850e6a18741958d331a8e34740e7829113da174444c84fd1b3615cc451833588fe169a195c1a901fa041c14b87911c62)))) (q (q (ReplayFast.packedGroup 6 0x1f9c155888101fa471c3c841a78252033c44c87e70102003c005823b0b8a092c0d3892d02c228243dd41a7920e169427881a710b9092e155888111321f9c007800b04ca217449681610f7604ec10e423b8556220444c87e7001e002c47d816701a2050410eccf105323412094c7e7019e226419481a101020d841b482b1007e240c0948791043a21741678807049608ec17f83031042105c483424b847a092c41f8a2f11fd08ee244861703521a843899249051508760948791007e240c30b836906c21f9c06788990652020417e821d05560b242c185fd100e08c441f823d0dcd087613681290f2200fc48180cf1132020427888810f0a167c13280d10b8a241c0d3c57d243d04a601f8903019e226404084f105960b44440859f10ba099406885c5120e15f42b48d57020b3aec14e8f8e81a322643f3800f001623ec0b381411bd633d414e8db8819f02042e38907019e069c08287850f2204a401f82d101a104a606780810b8e241c0d381050f0a04a20d3c23b0fce020419f85cd11f609c42e38907097616d410e8903007e0a9c440832f053e217418482b3034d0a7e1888996843b08ec06787e701020cfc2e688fb04e2171c48384bb0b6a0a7c4408785065e0ae43c882bf034e0bec184899710b9069e30a81a10bbe1c84396864f0d42062411c80a1043a069a15fc61503420b4416a885d100e0c242ef87210e5a193c3508189047a090c050883f24ce208214fc5c7120e185419f81a1055649a415382c90b0617f4578823105620b2c403885d107e1e441848333047a41ec912423b819e020419f85cd11f6171c48384bb0b6a08ec14f8903057e220493482a715e20ac4165885d0f220c2424485aa857f4e64278828f052e0a742cf8f16853f00fc153827f8f0a09be937879084774e6406780810b8e241c0828881052e0a742ff8f16820b0aac934859515e20346481856910b9033e3f38081067e173447d82710b8e241c00784f108620b6c00581a9019e34fc69b8d0b19e6058c082856501a1041627881a91a8a041444082ab0b2a4b0a082cd451a6e4e64278828f053240dc6a340cf8fce020419f85cd11f609c42e38907097616d4082823b1102159419780cf04de1962138c139027a0bcc18a87ba84df0cbc25d85b5030e194432987230dba1a342ef85db09420d54977829e847702043f381051102033c0d48d0d09fa355a082c5cd11f6171c48384bb067e068427885b5055649a415385950bfa2bc411882b1120621742be883f0ad20c24199826f1a61033e197828f0b9a23ec2e3890709760cfc0d081a90b6a033c08282910476248442e8a2b061217f42b7826f8c2a177c6ca872d04461a8441f8239046108ee48384bb05b6159411d885d06220bcc09c818704d2194434087230cda177c18681ee847715944838615034213c413683090afa177c01f87210e5a193c350818b0472086c05081a786d628ec41f410589e234cc2cf803f0b5a06a46848d310822124a067c299019d034613c900d10ba1a14208901d007e10842b38902819f06a40d18d08810313c400784ed0352020408281a701a2242406782ab11020a6414d8587120600fc11d885d1f0e17442e782db0822122c2bb842d1a564054134423b8556220414d81a903af0a640eb41a389f234b2067c1a3019e03444848337034e0204278800f09da16d407d899b0246047441f82cb20d6174444c82e303d6061c4108657129a1ce447f852f0bf1068e06780d112120cdc08281a70102003c2da93990532220415580fb023a0b2c83582a911320d7c0d1885d05fa0bb409c813b02f61eea0d1c2cb05520d7c4cb40d1820a069c067808109e2003c27681a90b6a034413f82ab01f6266c08e82cb20d60aa42e885d5064a0d7c1b18797057e0bac7c38211065611040d18831105a0bf41768139027605ec3d541a381f6068c428881105fe0bb409c813b02f61eb20d1c0fb2732068c138881705da04e409d817b0f51068e137861303420c1411d81a30d2e089c9b84441835238e422c8e3a865703ec453882b10de0c141768139027605ec3e242eb8f2e03ec20582eb132e0cac17e82ed027205ea20bc94d0a151056426858510910bb60c3869305d90bae205800f00160584175813b0f8a16143e0440b914e161445142eb9ba211646ea42bf810209fc00782ab023a0b2c154836306be0c9427684f120d617444cd80d1020a033c0d081a90b6a429c21687650816185c2c288a7109a0bac2bc832b042205ec17e82bf10561f1411d813b0d1e1a5a175c08104fe0aac00782ea8817020400784f1085a09fc155811d059613b483585d10eca0aa41af80d1019e228c2f7800f214e06a49d3817b0f8204ec362427f834e041406893990532033c04084f1001e13b4091839d070600fc20585b30eca15dc2e885cf109e1e5c20a827f214e04cc94b892b0efa1ebc0748c5e882b116422e8d3a881713c4007842d10fa09fc22c845d083a34ec3cb888484ff34fc22f892b02e63caa068c1a7020a033c04084f1001e0344155839d0706102c20a83370b16105c13f85650882172c2b98431110a21f423d841d096e1184369844301da49bc3be44618b6a1cbc36d85f9093a127c88882031dd51106155839d070610542c5841704fe159401f84f109da16d42e7888d02664814495877d0f5e48b431f90b4882f) (ReplayFast.packedGroup 6 0xbfc3fd44c989aa00f2263c405017d131601e84f109da132c50744c398f2333466185bf18d50ad615a87df0eae028c41b40b9801e046c00580bd03520a7c26180b917dd130e15a86ed0fbe03f443c44bf84c620da249cc2f09fe2fba05cc0b914e90d465fb84ff17c10b3e0d49399159a07f452540718352084c5af8b8b00e20d445c0414f859e053c3d6432989ae00f2184c3d51ed632ec724430590f220bc299888e85db0a5c1764301801613b411591a484c7089c1129398829f0b3c670877a810315fc131403d829e0204278800f000a002c27681a909b6134426e830102aa0f2421885cf067a0c5c179814d06d6064c0c78239054e168c24983830b663e1c2b984b724de0b3c25d850104c225348308cbf01320f641948309060a01bc01e44bb89da150c11983a5194600b45d7449389da124c2a18233074a1272249c005001609844a6809909260f7403744939706270c5cf414f810213c4276836106d200fc0a782cb0b3e124c26d84dd03264b141c1822f24061274250c5570749127677f89c31fc5124e1b2849301010c1e183874714521dc2221c1a919d23e2c13b8e9484c7003c08f84f10b3e098c221879b0ef61e343be856b059e1f2a221c4431116213c43e856b01da33b2221c1a9020234cc5008a2b19c21eb2131c00f023e240c44088e310ba15ac4bc87ca829f098c1b280810886053c249d1170601110e26e8080882f1e643b985210f390c0627884ed09a213742ea42cf92f20c043c6406d8016001404c88110f5a1fe4432886b0e9a01b4290841684c70b3c01f836506d20d8404084f109da134426e85d505e6064c117920304c50b3e04084db000a06a41b283690422002c04082cf093a128404f82c9007e0d8427884ed09a213741e485d509260f6417985ef032615fc117837d2406155c22144b790ba213c254c26f019d12861b481e701bd110e2768547073213c42cf8383074a110a24ec00f0592047c04084db001600140d4836506d2084404c84ed093a0f7424fc4a907911276005800503520d941b48211013213c401f859f010201bc26e8383170600c45b3449386ca0d8427884ed0ba2173c0af82f2860b0c143c444838bca3a3223dc367046111860d4835f12d101c60d48b73171607fc5d1406f80e201bc40d414f89e213b40a7814d0ba90e761a186f087070e741c18902888706a47c68e971faa33ac13b9372873b0e74484858711010c160d487910f060c143b944418f7220621e9c03b0c5901be038806f0f5101c6038806d07a501c63a080710f6910961b3817a87a701bc3aa430d87a60c3220bc1a916fe2dc40e88a5686ab0ecc411406f80de01cc3a4432b8352097402681e8865306a43d487690cc50c36412851f10510c260d4875d0e921d5c3a983058716198a17fc1d108310bf64a284b922850bb67b6845b1f010bae41781070f990afe5dc8bb704462f1a15ac2b50f9a029c3a142b5815602943a542b39a520fa45db429f835234bc68c81d1155509fe002909e84771fec08387c6823339ac082c4ff1f29033e4f9829f1db6116c778408182320e6400781050246033c04084f1001613b426c85ff099e181c301843127360934062823b13e609fc14fc45d08be3b4a13fc29f209508ee005808109b2181c301824d018a13b4267939b001e13c421885ff02320e640828123019e08ec1c2897d2096116c7df423b801e13c404084cf0862136408c8399020a048c067826f0fa608ec43c426f85320a74518423b8016020426c86070c06093406284ed099e4e6c00784f1086204641cc81050246033c60f829910ea20bc137838b0156247c61a4119801e041409180cf0102002c276823b140613642ff84cf0c0e180c9cd824d018a09fc3e98879105e02ac08c826f0566247c22f8c34856725f4623427f84fe041c3ef8c1f052e0a6c9a1829f88b63b6a13fc9f314662602137c4d904dd09c66c482991aa109be43c87d30016181c301824d105e03140558957178d093600582310466094c05f423b801e46320d3c92b0f0a1db2082c081001e0414165811d0bfe0aaa094c7cd01fe1dda082c081068a0412067c081001e033c091811d068a0b2c082c5ff055103460688129020a2fd2094c221044a3ae2068c23b2731033e3f3808109e204a40688601054e22042cf81a7019d08ee7898c08820b088c61140cf825202040688601054e22042fe87e7019e226419481a9020a34dc6868d231aaa088c41f82311286094412982551042201c3ae88ff03fe07ec15a869c820b034409480810c020a9c44080cf11321f9c132885d020a04ec49687ba820b034409480810c020a9c06788991102099442e800f00160414679892d02c104160678899035213c4068812901021804153859f1102099442e8f8709da174c3cb85fd001e002c2da8105125a058481882230f9e20fa082c48b19e2349c69790a7096634ac694842507ce19aa068c129019e2264007800b03520aac4408105120608ec068826510ba092c171821d00ea0582125d3990532351a068c0cf020a240c068823b0f2e09346a6423b855609fa0d3c0fd04dd0346155888111321f9c007800b11f6059c068824b047504161558881019e22643f38081001e002c0d381050b8a23ec0b380d10497050498441058b4a0aac440889909e2241c125885d0afa09942b481048497)) (q (ReplayFast.packedGroup 6 0x1574228470185ce0b8c79a40858036021237fd0271bdd1bee1d385088de33ffc6684235874e08d22e6c01d0b991bb63138ffe8a3b00f4833414981be05248f383690a39094e85d806521b202fc1299190894b158c252846908611b5e17486d68dd7137418046e989ee36ba373c4f71c9d1b7627b8d528db71c9c6fa46d78932438233bc2052575138679383f587ea0ba43ba43f5a0a2373a1e0c51507ea4a2433b84e107811b5627b84f509f2398a1e0c3e109960f02369c27d13111b4627e8d02840f2a7457485bf1569056e0ad8b5b040e2f8a363c47302a91b16141836a8d870e9c1d942c5858a04aa35fc44b20c11ab676784951d891aae01e92708d4f005404246a188fa3e8a34fc2d5009a04d234ec04d02351a4e04890d282bb0194062408586e2021204dc099013607cc0ae469187d6089481443d187a201ee0b5807a8d1f13742678166877f0f5c1df83f321710efe93a83bf184d1a36014803515991a1e1fd919c8d0700d46d4466b9c4a199e0188d108cb300d47144655806638922ecc2e70bb2126c7e7435b87ae0d6a31fc655006218fa32ac655176e009c52f4655805a00ac99a464d89ae136c0aa46498c923e0c24d8f708c93125c24c8f7a8c7f00ac0128a648c6737d40708d608c3f26cc171861f0d0118b67fb86831365187e3368bac8c3303e49684509a6721422279c61909e62fda30ccf21044208947644607899e13122a7c5550a1501fe03f854e8beb093c12992aa8bcb00649884303860618622e3c01d0dd50a8615b82a08af3101c2bc421d8b8e08722e7c3370be917360318a4086bb0aec1ae45cb81c218ca2e3c0fb2611159e21985668aff1204326457386e240ba2b5c337031513162ac931e88e300448b343b388060e5a1aac5ad0ab215ec18e932e86a7038408e405180a23ce2194c36b041a07748dc43279d8e13e4711430189ae168a12bc009227908e613b8bee83f713e4616408b87ba0f64045906081e30d1c1a0811a819b07ec350407185c625440f840438f9220740528748807b010c2b580cd01420ca401e84ed0b960bf40f385cc808715ac06680a100e2010c12b8329007a13b42da84d50bfe08cc3fb87cd106e211c1d2884d064e10348ed91d6819b00f4269807104ae0ca401e800b01e2033426a85cb0472031419d824c847306a4119880f074a2fbc62881ff18290336078807104ae0ca401e800b09da06a426584d50b9617944ce91050aae203c3e680c5106e21341b1823904c20cdc179874b0272103c0c486550c3e033403583dd02b611c2078c329007a002c276830106a6132c26a85cb0766079c4ce833b01e20954263822e86a700f427685fe860300f427685ff00160ca41aa80c5045a0c04295803d0b6a14ec26585cb0bca0bcc1b58139007e0d4a1aac03d09da172c2ff81e705fb0cec93c415b96ae07f40ff8b5c80e300f4276821903ce002c19482190ad60314038804304ae00f427682ff0996135426285e5133a0bf40ad83a5188a314460a81ff103a0d5440d415b8bca0014005855706c64a9c0bf815a85fb171c00583290432031427881a907b215cc1be82fd074a155c1b48501050a15fa2b9c00520c215cc287456b89a600f2238c1a917c6303c609895f16b501c610c803d09da01c40f3c4d30f3d01c613180a104ae00f400584ed00e2088426984cb133a3b8c2e98ef508e2119424e92ef26c501c602193990992098c10c8257065200f426985cb0ad6070c0e885a7160201c43e480ab103901c615a80a10b9e01c40d685c501b22bc2021c257065200f400584ed0086079c10c84d309961354062899d266e0e9417e82b504ba037402883970ba600bc79745d38992088477a8ee31dae07fc1f4881c8993098c0d485d2840f07f41038c1285fb0bfc123c4f918a1079e19481e70f9a095c4078043007a16d426984d5106e213419b9337108e0e94123840d0e15079e021825104620cec2e54043807a134c264852b065200f400584ed0b6a152c2a182510a06132c2e585e50766102419d82f306d60284263813903ce010c0a4808f05f917be0d081a50ed9159e30389770ace219a204c33b13410ece01e84ed09a617942f7815a86a7010c17ec7dd119a19248eb404380860bf40c486550cae1b1c39c85f911c2251448740438fbe1fac25c89450766010c36142fd83420d4c19b832f11c22464487888f08120bf416584890f41181e2b889768bff134c26a85428bef204c0d6884e82b70ca401e800f0016132c0ad45ef8676152a2f2c4c5062e172a2f1c03517c1178642b85331059056e0ad85ca8bbf13f453b44c38986337a2eec00f02361f4442788590ef603f421b45d39c7e088471645cf840e07f47a544f389e630ba17fc1a905fe2fba2e6d2070569171e2e385cb807a13c427684cb2721171e8c484c48b8b20b442b80ab0fa116ae14c829b1a5d169e3e98879015620ba12bc92704ae0244046803d09e213b426584d5129217522bccc1f01a220da2b5c80301561f1a2a9c00b09a60312298cccd044632b2279c22318150c86533822314c9095e0d484c5129a0c8412b8c2509e514a627e8f308a4713f47de44f389da151c230c4d90a890bfe5f1822317c1095e01e84d3098a0c844a68329001606a405f8233056a13241d28bef1802308c230821122320da412b924b0552316414c874f1112) (q (ReplayFast.packedGroup 6 0x110453640438352084c0aa84f1056a010c51d93ab0cc60b3c2d181d905ed081e0aa80eb007a0a342788a61040e0ad451d93ab0b46076443982f706311056075803d09c22c5c5718aa324622c6a1fac4ed0016128c1e442f7934a21e2075c4ed07ea03ac10c82f701a21924267854a85ef03ac10c83f5059b002c79240ed912a03b442840eb87ea132c1fa84cd007a0a34166889911260e3c07583f50f2e0b343a4803d051a06a46f08f0b1c9246cc338901d09fe10547a9871505ed105621990ed09463d9217bc6630426205a166c3f50e9213c42c285990c92134420a82cd0b36266c15583830b750b363a4803d007e148428082cd0bce17b486785ad06be0aa417b42cd82aa00f41468209007a0c643a385b9059a241a3a3c909071622f2290c3f5001603ac27683c509a2128c0aa8749007a13c40d485430466093405f835f0682278c61285a305ee1d1c3a685b9122a1484415474d801e048c483888d0f861fcc067826f027637aa17bc03f07ea1d2400781a91f0e1d94821814f05ee32aa20ac03d0b0a1d9c3a481a9109a10542dc884b23d63e1c40781b31059192626683f4882b166441f85850e9213c42cd84150b7737ac1748f168b33132c1fa4585899e0fd2262c837107e0e2c41943f581d61d2401e828d07ea166432484c50b0a227447d87670b760ba478784591e2e1d3401e84f10352243c2cd85b9121a47ac7c38823036621823a6c0eb09da002c9cd45bb807a0a342c2889d0ece03ac276800b0e9237343a9882323d624342dc939b121d161601e828d0e9203ac32484c507ea13b400583c903521d342dd84d9114e16dc45291eb102e16146d281ff1bcd16ee07583f50e9a13b400587490ece16f42dd8753273600f448d91eb10551d4e01e81ff0e8d1d363a48dcd09323c3a324c4ed00164baa2ccc4ed001626740754585893200d475a44c581d60fd43a4803d051a378418c8f65093222721fac4f1001e002c276899d086105be42688430b7a20c2075c0eb099a0fd40b78749007a0a34278800f09a610c43b6889d063210041ff80d10466210a1fac16f1ec626441fa416f81d613c4007920b02dd102e27f8f5482df00f425a83f5006a102a075c03d01d605bc25a84c487eb00f425a828d1bc60fd4324889c898b13fc3a9440b8e9200f41468db912ba4e621fac7491bc60ba4786416f82de1d4c27f80ea84fb00a4570416f81d606a426784d1099626444c992d301d600f4146816f113213fc3b3416f84fa05ba166c03d051a229445d838b063109f607581a9098a394a104c89311c216e446f416f8e9200f4146820902de224c47085b90b16161446f887911ba0b343b2416f81d606a40b784ed03520f9c22f84ff1a1a39444cd854a841325f475e40eb81d61d2401e828d09e213b41fa8ddf1eaa3c24757889312ba12d426784cb132222647a983e707163d6c44885430a02102c2cd897c81d700f400781a9041203ac7258757096a132c9d3875481d708242cc8749007a0a3413e84b50eda1d4c44e80eb02aa00a418c40eb8e921db43a680eb10c21d6c3de817b06ce0d9418f905f104606b4404475b807a0a3407487950262044409b813f05aa36e40e8880881d700f4146889d0e9206a43ad88e709aa243c2dc890d0f0e3e1c3de897501d61e523adc03d0bd624342dc84d5121d09f61048749007a13c400781a90d2a111414587550ea609f43a6475583520a2c3a4803d051a003c26884cb0bae04c43aa875b0fa221743bd80ff19ea0ba469b475b8ece1d244ad82e90eb60bda3b3c03d0352258471a475583520a2c0078005001621443ea889901ea03fc6308fe91a1916663a4803d051a003c0d48ab915ea2c2c4ae82e9096a132c9d387810b3108263a4803d051a1d5410487570ece1db43b4889c8edb125424d8de48ed31d5410487570ece1d2401e828d0ed2235c3b6895d1e1e3a7c3b9845322fa0f2c01a90b706311dce01e88fb247e1dcc18c476d91ae1d9c3a48de51b721db4229923f1bc21dce1c583ad11691db68be83cb006a42dc6f04769807a125424d86f88ecf1d2401e800f03523c8c3a6828b04fb1d9c13e88610b76179c435427d8e9a1d2401e828d04fa3c544ae89528ecf1d2401e828d113a214424d875b84fa37a23abc749007a0a3400781a91bc63c34174889d0c923c8c65e828b0eb63dda104c755007a003c25a84cb13224e9c10487568eb709f4428475783520a2c01e828d06320c24428420984121d2401e828d0eae0ba427e8de88eaf224c1c788988eab00f414681a91c6a25843a98893096a132c4c88899071e39223a9c749007a0a340d48da51c6a2574725474d8e9200f41468c7512ba32aa3a5c4ed0a9615e23a4c03d0e923d8475f9151006a3dba3a4c03d035213fc72b47478e8e1d246298dd68e930b941718e148e8f3c447c482e91bcd1d0e1e58433076e1d0681e907c8bb309e42ec473d8e1245a422983e321e51cde19d82308e67007404f473185ce09a2393c727044e0894752472797f6088c60746398a5618e41138c1084c3038c23481990bad030e06280c300be098491580de8e4300f46484713a6c631321cac4650ef20e52380c0190cbd0c768f585ed063a42f218cc3191e164ba46e8431986321c041748f6e863337841728e06842b0c6410a470b82d63fd2228c4450aba10a2215c4310856) (ReplayFast.packedGroup 6 0xb2c005803d051a00143ea899b05520d1410340af807a0a3444980eb09e210541e280af0c9a135c0cf8899068621cc375829704de40e2057c03d051a134444e8043082a130c26e88a7112613c4088810f02aa22642d188730096162c07880af25e23fb2078cbdd07d23822057c95d09323f72021c03d051a003c002800b09da010c057875b0eae03c42a5874911261f54418896709a2227477787611e9e3cec24d8dd88ec300f4146822117b631144ae8c5a81e3003c276823301e2267a3a4c0af0eae010c27687490a9616ea3abc00f09ba1d3626a811c8e9303ac01e874d27321d5c1738f3f183215443a4475b815e010c075800f09da060408e811b09961354324854b040e16ec3a6875505ce1d5e6e98bd104c61d223aad399007a37742a8814110851d36075803d05c60b947058dcb17be088c3a4c3eb106d16ee075803d0b760b8c1728e1a8c9313b41198a3b20da4eac2a14207807a0a3444984ed1062152c4b380ab17b6311462d895d182902be021803d051a003c002800b09da081c20d8415015e03d444987d50c9222742658991099e226445380ff09021d24418854b015641523a4c2330b0a14ac50888728d632ee469d83e91a791926007800b007a0a3420a80050faa224c324883101561ac460c8bd10936303a358c03d051a224c007800b082a00143ea8649106202ac278848b08621d243a6887301fa1ac44ae8bc08e9b00f41468893001e002c20a80050faa20c405584f1086213b415584d524aa152c4b3929512ba31123a4c893106202ac01e84ed180e088c3cf8c5a8c93122c007800b007a0a3420a80050faa28ec2c2887301fa1924358c0eb001e33ec10e8bb307d2495467c4649827e14860bd87b0897f00f469e8cf309363522057c207082a010c075803d015e0acc25f85850c924e6414b88790fa605046e9852117a11926075803d05c60b947058bdf1b960a5c43c852187d2264418c44bf8566122c20a80eb007a003c29082e305ca382c5ef8dcb052e08842d38837097e0aaa290c00f09e2122c21880eb09da148417385bd17a213542a5884d04c63762290c2b301d64e6414b848b082a00f40078f3f183237742d3814105561f7c25fd25507d20c62159c0eb007a0acc17182e71a910ace075803d19e60b9468340af840e10542908bbb0566132c46b87eb014a1d8405780ab108502be2768233015e477c4fe40afa0da28ec075803d051a06a412a93ab045e02bc50c42b39776081c20d804301d600f4278800f09da10c40aa8319099e12fc1198a3b20da14ac2a193ab0c9200b41594649801e001400588d30d6223843c48481142112fe276854b0b320fb425f4599807a36641728d428a43081c20a80eb007a13b42908991099e132c18c859927320b3c934925f0a9604a42dd8551044e179e1738bd08b7703ac01e8dd905ce3d3a094c129107d16661038415008603ac01e82e305ca382c5ef8dcb04420fa416788370b0b49a492f4521840e105402180eb09e2003c276843111ae1e543f580fd110a0aac93484d524aa497c487854b108602ac299929505c6305220ac4f1001e134426b8430840f010c01e84ed096a0f141f8864d09ae13740cf8343068e152c20a83f509861e5444288fb0202081a20ac3c5007a12d4146800f000a002c44e80f5113221cc41884c30202088415f43f1878a00f425a828d001e00140058415113a1f541f88521093612640188d768a43148424b8c4f0306362a290cc49030636021f8c03d051a12d444e83c507e214840188cfc8a4312540188cfa898700f422389351bb9111e63d803d126d105601e84b501d60fd420a82e71e7e3d246a48c19092e060c3f5441587ea0f1401e84b501d61be46ee8cf31ba62f4424a829711ae1fac44280ab24d224ea1fac3c501d600f417182e507e300c468343c5807a12d4075828d0e364e6444e828785c64c4a021c0eb007a0a34278800f001613b41e483f524f6133c2688155023a0a1c2d180432732033c44c888105c60872021c2870086002c27683f524f6003c1e484d1023a03ac16783f0850f010c00584ed07ea49ec00783c909a204740aa84cf09160f1407584f103520aac934859b24be00fc280854b054e0e941af815b056a278c06d83d70c0e0a1a1f8c00b09da49ec0aa83c9099e122c2788207046628ec8368543275614042d1838307e1081e01e828d09da152c1038957106e20c418c83ed1775081e075803d051a056c6cc8d4305ca08844184043801613b41fa927b001e0f24268811d02aa133c24583c501d613c40028043040e015c12e80db07ae023c20a854304660e940ad8441088e168c2d382cf0532365a223c00f09a204740d482ab05920a9c303835f050f111c143814f09851106075803d1e024e646e28ed71dda34bc1728a2c882b002c27683c5000a081c02b83c907ea010c12e80db07ae49ec00784d1023a055426780eb09e2140c2cd82ab070610547668ef11a6616fc6e44415801e047415580eb13320b3e3c28297034e25ba103c043001613b41fa927b001e0f24268811d02aa133c24580eb0352284c2a58f39056a056c99b83a482b700f461c8c5b189a2f1c60a8c0105ca48c2021c00500b6010c868850c8087001402d800b09da0fd493d800f0792134408e8155099e122c0d483070a1e143401f8207082a0e04109804302b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c00584ed02de0f2426882cd048b0d04126416f87f6010a09fc0fb007a0a340888899008604fc276845709e2002c1fd83c90946134426782cd019e09341a085a2827f00f414681111132010c278800f000a002c1e287790862134416687d5049a041c1a08872822300f414684d5114e135c2698111106209341b18893027e14b4122413f807a0a34088883109a6135c126834110e60d8426a88a7001e002c00287d5066e132c44e84ed133a010c05080eb0a423bbc39c82970cae15aa088c2190086135c2a940f19e7a088c7f1407f89e2003c3b540438086134c0b780f100fe010c26d83f904660b7c159824b025204fc0888bd085bf010c07883f904660fcc05784db02de01fc01e828d03ea20c415f8263088208846a1413f81d600f4171813e83eb003c002800b03ea03d2167c785034e1e42125c23302de01fc15985bb04c604a20b7c07f0086003c12584d3008503c602184d301e20f1401e804302de136403f80eb051a13c400784db023a161416785a30566495c1c2416f80fe010c00780f1078a24740b7424b89b604720b7c04309a600f4146804300fe05bc12584cd09e2003c3bc83f509861e5447d80ff09b61faa125c00f000a002c07a84d309b607d644c80ff0fa905be02184cd007a0a341598831113a12fc1108bc11766126c5e5413f866a0502088d39901d600f40fa407f8086136c09f804300fe092c0888bd1007a37749cc828d001613b4266939b07f23764113816e849701fc02183f90465044603f813f008603ac01e81110496050419a87cd01d60b7c01e896102820ec426687531086203c8f5884b24a21b843108031030d092e01e828d1062088413183f91b89044609f804301d600f41468bdf179e0b94418822307f22f6a03fc13f008600f414684cd0222227403f8bd517be12540578bd680ff092c03f803d051a04444188043044202bc1e2424b807a0a3402184cd0222227405784c2822301fc09f81410086133401e80af04960c641ff85bb02222f4426182271085044601e8141022203aa19ac2e504422f7a03fc13f008600f4119807f07fe0c64125c035028303ac01e9313273101fe119852b008614f401e84d914761334146800f000a002c3ea889d114e22840d08337076a12e4209824b066a1d4403f85b702810ed601e828d0086133444e8219027e0f8c05783c509860ed40168bd4866b136445382330a5641b451d8b110092224443984d30d422262125c03d0a3e05062f688a4827f03ac0a082e3008600f4146800b09da134c26684db015e226444e813f0f62092c1fc83c7046620c4148841d112a11241eb8178852318e4389424b807a0a3407582e30086133444e80af078a092c4ae8499005a3102125c043015e0f1401e828d01d60b8c266889d005a312424b8bd6828303ac021803d051a4e640788141099a111c44e81f585ce00b460c414181d6010c266814105ce07d2103c4ff09c107d601e8c190086136c1fc82330b76098c3aa87cc8283010c07884cd273200f4146889d07f208cc4188141093215447a741418c723d0a078c0af0085033601a8318815f13c4007920a808703ac01e81a9015e05040218e4505c60b9c07884d10fbe04ec3db907910ae09dc65c404382820334021803d03ea081c25a84c311ad081e01e8ddd0352368c075828d09e2003c4c9820710ae17ac8e3820908d24de2103c27718e507d60a080af007a03ac172896117be372c1108837147641b4075803d03520a1463e827710ad0506057803d02820c6406680eb03ea081c1728bdf07d2382a103cbd107d2374a0fac03d05c60b9c79f83e918310506066899102aa135c23983f082230b940168bde81e3235c06680af01d60b8c0a084c3082a1f7a066c0f109da002c1e480af01d600f425184cf09a2132c47087df02aa234c18c80cd0c92152c41b85bb0c72098c22d845913da179c60c40f189da002c1e480af008600f427884cb02aa128c26784d10632033416586490a9616ec1d280f10a02166c15483630aad03c63a3853309890336075803d051a13c400785a302460acc0668881043a0cd43f340cd81d600f422d845f0df20b8c7a340af807a0a3444980af001613b41e480cd1062132c44c8155091603ac00780050946133c26888a70a96259c3ea80ab1872056c62680fb08b22762066c4ed001602bc1e484cf099600f41468899001e002c00284ed015e0f2426887d5034206a451d8c25102e08cc29580eb09e2229c3248613066e21cc2d18123020e162c4c5824b1a66347439d81f505220332057c03d051a224c278800f000a002c05787d501e2132c3cb84cf1132229c088864910e6168c09181070b1640e2088c0f1007a133c26584b5001e002c1468005015e1f5444984ed1062152c4b380ab05fe13f427f8c57274e30ba078c0f109aa010c01e828d113a003c0058005015e1f544538207066e08cc83686490a5621cc29087390cae04440994521807a0a3444e80eb09e2003c2fc85fb0b6e160c14c8587114a1c6c4518765085d044607d8a3b066e00f41468187027a1482078c00f001600f41468005015e1f54278843107e2048c0788649040d03c6078800f09e210c405783f102461654088823324be49842a7411181e200f4146800f09e210c444e84c3078a20c411186090ec103c6021800f015e13c421883f10246) (ReplayFast.packedGroup 6 0x168c440803d001606b40c381d909b603d44eb87e713de20fc3ae80bd0386028c60241ad91f600ec01e800f001606a40b28933128e217418983171042241c0d685b71d3902de266808309a617c405b85070706061c0298bb0830f23ec27885f10b46220401e8187113216f47c88f07052e367a0c3c4f10be2168c4408331007604e401e814d059e275c3f38d471a66061c41f822313a102de01d800f0016136c0b14083810649b405b40f1855649bc2cd40b78a1e49bc04140b592fa3de407889d2810713640ec81a9010602d405b825d03d200ec007800b099a136c0b18315041e47540bf420f83b202ec26984db059e00f426689d7001600ec007816309e2168c05b8083073213b4967808f078e1bd42a2850303eb0e0c0e8c3851a6504466c884f71acd02de05a8083007a001402b81f520bd02d607a81d881674e146b640838492134c10780b3016a0b3c2f780b70142001402d8399007604e401e81a904e6092c0a080af0082033c041827104de0adc24089f91ae6351c6ac8d9f1a3a0a5417281d10ffe1fdc3e383a1043618bc08890c9091e10d480f4041900e1e4402088b284970b3c54e824b010509ce27882a284972a7454f803b0272049c3fd882f11021f4c160821f218e15fa059c20f000a016c26983e3007a13c400583070a1a092c05e82cf04321364059853d15422a7c55885a309162aac17286f3155d092e0c9803a841f001402d820f060e134c12484db059e2a740168a5e849302ec0ec421d8176168a107c03d01ba07d61b1836705ea076601d800f0016133426d816682fb0c349d2414193fe1df2093c1d915c207645138a9c8227044c9cc803d14160b9469a81271951044e6918ae1024e325a05dc0f506720a9a059c0bb0076003c0599088820f1ab476140f5807a0d841b282f4816700f405d89d68087392427f8f528077010c07a80b3007600f420080cc82070b5449440f5816600ec01e80f505661b1c06640f5806202ca075c5e110dd02ce01d80eb27320b8c0a040738656143a01dc0730076182407a803b09e2168c26b803d051a229c059883101ea13c401d85a310e60cc42c180730a56010c05080eb001e001400584ed0faa131c05b85fb08ce1ce493d8657078a0a5c4e340f58076160c039852b0086028401e828d001e00140058107069e040c451811309aa135c45387d5016620c42fd822d0e6a1ce432b856b01f60a9c165925b01e9040e01d803d051a165408188a6822700ec03984f10b4a18242cd4107807a0a3408388a709ba044a03ec38b00fa1b642314113807a0a3401d8107114e165445184d5113211fc02180730c16003c0058113054e04740be80c5017a14e4195850a82fb00ec2c180730a56010c01e828d0016150429d8893017e2284195840d0ffa1c441614113801e002c01e828d000a1f5401d8107114e1654451861709aa22642c180730a56010c05080eb05620b2c16380f503ea214408883331062150429d8893114210348dd41118342062c329864f0c761a5c13986de820f00ec2c180730a56010c05080eb007a0a34278800f000a002c2f88613016620c411681031146166c26b87d503420cdc2fd87350e721cbc30e86570ad603ec15382b105960b1c34b80f510a209d4912410380e6010c01e828d016620c4116803b0b0614ac050800f000a002c01f82a701f606643ea8337265902ce2f88073008613b48ad403b80e613b401d9203007601cc02180eb007a0a34278800f016603ec155887309ae134414b8899073610c406740b3807a0a3401d80430176224c0598751081e028400780050016040c1ce939f21b603d401f87fd114609241e94103807a0a3401d8043017621cc01e828d007613744538073008613c4007800b09ae13440cc8899073610c491c858b070a033a01dc07301d600f414684f1001e001400587d50076229c0818541069213542678a03113204fc4cd8431247221cc067810705320e12081c00b00e6040c021403b801601cc021803b02071014062403b801e002c01e828d000a1f5402180a10206044443982ab01f615ac329863b0cae0cdc30981a100e606a41a0899b04560aa48af811306ca00fc16387fd01ea228c4288489058a0d74855803b102e1ec43a8808d041d0446007800b007a0a3400287d5066e01cc2958043014203ac14d858b0b0e15ac44c88a30cae00fc39c8553098e02dc26592390a41040e007800b007a0a3400287d5066e01cc2958043014217ec39c86570ad603ec155810310e501ce166817d00e600f414681111132010c07584f1001e092c43982df114e162c19a84d1033210c444e821d1b3e12646c44335807a0a34088889902fa092c4398043059a0b7c453858b02aa224c039800f02460e3c6b942df807a002c26e861106920312166c17d0222010c278800b0496168c26e860d049a0312125c043048a066412542a389b2168a0bec03d051a044402184f1001e0fec20084cd0ef20f1444e816f806a012a09fc00f22720aaa039c03d051a044444c804301d613c4007800b035203ec09f829710e60aac934816f049607d412282cb07c613343bc933d054e2274381835f068236ac2618401106202f4025822301a6116c107817d17423f6c40b87b100e60a8a125c2ab09e213741a1859b007e0a9a122c00b048a03120b7c03d051a03ac09f829710e6)) (q (ReplayFast.packedGroup 6 0x49c447888510e60bdc2de8b328227014c276854304661d2c1d2849d0b5621e43be888d111e21cc3fd8889105e06941608241060501d62688081099600fc029803b001e001400584ed02c20d4c08982a700ea133c2a585430a060954280805b06d607d40bb863480eb002c0898081099600ec1a9803f054e0b3c007816104e213c40d48295099e129c2d185b303a205fc03a858083af014c43c882f10e6204c0f586b082ff00ec1a98081007e0a9c27885a300a609340aa800b018a1d2c167857702fe12da0c4d34f1a4905fe0d481d70565044e01d808109960d4c005800f02c2014c0aa803f04e213c41af8363031202fc0ae822d02a60d041a485a3059e0a5425385b303a208242198577096e05fc04780d30aae089c20b830d0dde231443b826f0225089e01e81a91b26345c4ac8d8d1af2354c1858d828413020401f827109e206a414285808313133c1b1803b09960d4c029815509da06241a082330a8607d6040850309e200142d182cf0a02461c02d8307052106261b1835f00760344040803f00a613b40d4854b069a062414285c50aae0e9422184cb06a616b4155418980a600ec0c484ab0e95062601d84ab069a014c276854b06c60c94245803b027200f40078005001607d460a8c0118b630e417287d5114e062432b87390bf6160c81082ab189a0d4c213899283eb014c0408271007a00141d285030a02016c8c3830714f629b453783e70411076602981a917de0bfc5f58be907ce20da068c0810aca03b4068414d807613c40a641598076003c6f8414d831e065407fc2a70dd5034606880fe820306a4145803b007a053418a82270bb903fe0d48565051609c443581a90aca0a2c2b6885881a302044c9803f0aca06a400280d100a600f464584fb09fa32046428c7f1926320c83082e50b66075414a8501061232240b8849507de323a068c565010209c40d4828b01da0344479856f10b10346040856501da264c13881a90516034407f843f087610f43698081132600fc2d9827110d618543bd808109e21b9408081298996133c2d141018b06014c42b803f007600f4007800b0202135c2c981670fa221bc4eb80fd1e890406029885709da002c1e48583034a13c442e85a30202491c3048d7707ca3612068c565010200ec2cb81d901a103fe427888d0ae221f2076c03f001e0564225864b0b6503460d485650516020401f8053007613c4007800b09da165c05d82ab054e05542ca835f06860d040b08167018a152c0bf815901da10b407f874b01a21c540948437107503fe02984ed0a9606a42b2828b04f61f4442e80eb0ef603fc2cc41598076129c225408182b202040fa82ab09e20a8e26b84dd0b3507d601d818f02b102060ac803b031e02020bacac5194902060ac84d10101020e42e8569010502060ac8081007613c40ca84dd1de602dc161408182b209c4278800f0afa137426b8ef308620e0c161844b0101054e0d4831f011a054a0acc27100a600ec01e84f1001e002c27681f502c6059c4eb80f5062a031449682f50afa0cfc19c859d0a96046c05a805309da152c00580c505460344159815905321714264826302e907d626581f481db03b43bf41f5899e07d2161c2ab001e00ec005816709da014c1e484d707060b0c0e842c58076003c005936e858713c400784d1086200c40298155007a4e640678ebd1e0e0b9444c42bf9ae63b6c14b8f6c82b30a8c0ac829b057d07d601d84f106a6166c15581f4856f00ec007800b099e0cfc0b342b380a6002c06281a9109e0c142d38238854721344248587105d02d614a8053035212740e880eb016a0c3c75e41f589e23bcc3728295059e07d214fc3a50925088602985c5053e09dc5038cb50442328a14fc03d035239ec2648e6f1d323a144c38e3e847308e45d7429580a600ec00584ed260909c601e82710bd90a460298397024e0bdc552427580a600ec0058273832602fa138c03b001e002c191831726dd092652b8b1d079e2cd20ecc18f06a5014e26981d904920c5402942138352084c0be87d680a7014c01d800f0016063c125c4cd02c50926029803b007a003c0c781d90246089e19c82f484374e6460982271e9502be2b380af10b1083e01a8308834f2164428882d102207ac4aa41738f16059a081c36306ce0bd205bc03d06220bd2057c56712ee15a44774083807a3e3c7f982e51ea1014e12484d309e20a8c08180b70106134c01e800b09da13641c184cd09b602bc0ec803f0a02275c2a2805308be11740d382eb026a013c0b980bd05223caa029c08309b213b42698103070614040ec84db007a13344eb8545015e014c05b820f1112223c417852f053e361494184591add083e0ec84db007a13344eb80af0b16213448781c3019e34d46958d2f07e6100424a872682070764081818781ea04ca040c03b007a13c40af814d12660202081c4d309b60b3c0c340538106134c08187fb0a0e13641c1818709b6076416780f500a604d2081c4db020506b617680ce820702dc04184d3007600f4007800b099a13640ec8163062a0bd41b18103030e0e0c2c585071019040e16781030475061e4c08082816f134c05b84d9121102de04184d3110200f427685f1099a02dc40381870706140426d81d911fe275c41f8545038614bc697829b1d71061e04184d3016e201c26684f10be2) (ReplayFast.packedGroup 6 0x14c01f807d0c9201cc020810f09da152c0d48501009e0e9415a824717dd01f602082cb0076003c0058345054e043c267816702c6016c839407380da010401d800f0262063c2eb406d807e014c036839709da135426584d7007a003c01d800b02ce275c2a5829500e60ad40ec805b0aae01d61d2824680e7010414a803f0996135c01e800f0076002c0b389d700a613b426a854b00da0e5c2bc80f502c60c544cb805b0352037406d81530656171c099847508d2155c22483a5044201d45f7406d8082132c26b803d001e00ec005816713ae016c01f805300da1c9415a406d8082132c26b800f0076002c0b380f5026e00fc039847300a613b426a84cb09ae00f4007803b0016059c4eb854b052a0764234806d0fb601d6007803b0082135c00584cb02ce03d40b18315132e014c27684d5007a275c2a5803f04e213c42c0868b175202bc0758c5680e70104007803b09ae002c265818702cd01b6007803b0082135c00584cb02ce03d40b1805309da135401e89d70a96016c839803f09e206a423a8ef3026a27bc15a83ad0a020a7a01fc053007600f4007800b007e135c265815d13ae059a01fc0410076003c01f819304ea013c2eb8130807f010413880530076003c005806d00e600fc162819304ea059c0ae832b099e01d44cd926e80eb014c01d815d02a6028427885830b4609141a080490a560a9c17d831b01f601f430a808b014e01d43ec88bd112216e42e7407380da010401d84f100e6167c2cd82cb068a0a9c26790f880e7014c01d800b00fe01cc0c880c480e701fc1a0834900e501fe036804100fe01cc165939f027d01ce1c1807280ff00ec007800b0d1d01ce138803b21be01cc036804100fe22648e3890309e215f4041407f8076437c036805302aa0104007800b03520a54162819304ea07440a991c702ce1a7c253823b035a17dc394407380a6055446f89071176223448b838b0b120afa036c03b0326014c03680f50082002c03980be80db016c07a80a104e2014c01d8139007a01fc0c9850302ba0cec4eb824d0a76153417a852b05f60c4c03680bb20d603ec2c1807d0c2a022c053807510a61f6445e87ff01022062053c053007604e447087df10ae200c040881c811700ec09c87e7121221744108807010306840c283370576090c351407d80a6237c45d890700eb11f403e406d8082003c8214041810201d4020850300fe06a4040803f008201d402d81e9000a141c02b80532456140c068803b001e002c27684090a8e01b426580db0792135c26a857902c60e9418a808f20e60a1438386e5056616ac24e81590b5a02b4221810080db0104040850700da014c0aa80810082140c03a833902b501b603a805b000a06a4040803f008207a402b80db00a6055428184ed0812151c01d803d09e2003c00582f5016e480418a809f00da057c1e484310af2022c07685ad031e137486d83a5016a16ac25d84b70efa03a43d7406d80a613b42a3803b001e002c1a981630176133c16783a51a5e00b45e3405b807a040a020c00500da016c029839700ea020401f84ed017241ac372850d00820bf48688307024e21e43a7882f014e0c845368a7503ce0bda020c075010200fc05c906b0dca0a54002806d00b6014c1cb803b007a064c0ae89d70996129c167829103a201042548140817301d4040803f00a600ec01e84f1029a02e40ae807f0676275c126853b09960d4c10e40b9810200fc0a6800500da016c03a80d100a602e417e90d1060e0ad42d68a7681731434036c07501a2020401f8053007a035c280807f00da16b40a68171046602e418a82f506c60cfc06e83a5056a315a05cc081007e01d420880d102ea03b40a7407f80a600ec01e800b09da064c05f815d0676275c12684cf23e901b605c808100ea00fc83586e501ae0ebc2d9807f08f2140414a827100a600f42788005001613b40d4815b05ea02dc0898a3b062a0c4c2c085470132418c2bc861100da0e7c0be83a50472174c10d415b80ea014c276833f067a0cec2a583a502b6137a05cc08101ae140403a8053007600f4007800b09da05540ea847309ae132c26a85ff0556275c0b183a5018a0c5417a836301ba0ad405c8bc70f8e1fec07e877081af001406b8054822700f4278800b05ea02dc1b383150626160406d837d0e65035e040807500a600ec01e84ed245614041d681130326057406b833b13ae4a1411841138102140414a807501a200fc029803d09da06a408982f5067e0cf419c833b0a860e943728579050a0acc2d5849d0b5a056407684430bb9056e14a85790dca014c01d84f10916132c253815b0b460b3c2d384910939044e002800b06ce0c54189929b01b501d6040803f04e2014c01d800f000a002c27680750792059c0bf81a5032a064c26e84d7029a0a9c0aa81d700b6140408941d7810201d40bf803f001e00ec0058167032606540b280050a0e079402b836b02ee036a0d2c00f0076002c03a818f02cd05fe007803b001601d40b38053010200fc0bf85070a06417c4b8825104ba03040c7805309da151c00583c9072e15e4007803b02ce00f4278926909ba0e9426b814d093a10c42d5888f110a21cc44082f703ae16f422e8fc882ff003c01d800b00ea059c27680530792020401f8271007a063c0ca819309ba135c0a682a702aa044c28090d1060e))) (q (q (ReplayFast.packedGroup 6 0x1c1c226916085db13f47ae42eb89f23eec54c8b3485bf3ca454c8afa835b00d40d642cf8a2603c2166c28f170d07ee27f81fa858b13fc7c941ad835a091c01681d501d62a641d38027224229ba161ca99004e18fc1228a7314de06e49778a78856713f461d423b89fa3ed2113c2271d05002e2b184af0a2e00248fd83c90016134c21442278ac6145c2384159806a3d92075c03502b2089c07592f309664b141b882b307ee024c3334159806a089c07592f307ae4b1411d83f703a1024e076809302b1091e27f824684bf13fc12f429589fe3c62075c0eb052a1a0c35780eb052a0b0a113c035044e03ac1b882c50d5e36a4259815d0ccd0b16113802d0a2e0dc45f684f50a3a2fc2161c02d1799089e01a8295047612cc357837102ba089a160c4f91e590a5601a823b0d5e03ac4b5423b806a03ac11d8295258a0fcc0eb42bb805a00c45df42b581c202b214ad151005a2f4a13fc031177908ee27f851706e200b427e851d186103ae15a827f006a0a5411d82b505761abc28b86631d0203ac1ea42bf9cb216fc688423b856a08ec3578e3885770ad428b845704760ade8728e58856b00d4159c23b004e00b45318a9917d10a7e0168be2852b00d414a823b0a2e115c724429584762f92148c02d14c509fe031851707f6127a13ac4f91f5106b601681ac84e313fc137c4f91ac1098e27f84f91eb1037617c842501b9094e27c8f40847700d411d400b8ac612bc12980090015097e27c8f1e84a712bc791920909aa462a126c027005a29aa123c02d03f508ee11d86af0a2e0dc41238027005a14742ef4247953208ea122c0271ee5090e0138a6c848300b461e423b86e2145c28e823989fa13e47e6423589f22e62113c4f9044300c46b6421d89f2009c595421b84ee3a02109c02709fa2cba104c02d186d07d657c9111166107a60168c1c83cb13e47e541d189fe07420ecc4f91ecd075e01681d589f230da0e8c4f91f2d06b627c8c4a83533ebc7d591111e39069e27f81a5805a30a20d0d38d1e3106560188d5a832713fc5c8418f805a30320c3d1131851061607180b8816f038c25240af806a1a62056c0190025022e27b8dfe81071aec1dc40758106022c03a80ad015e02da056c075011606140568db0830b01fc34140af80fe02ba05bc0b7037200c43684081875a020203fca99074e01fa042c5ad0ab2478423b933c800b0014042417f800a1c020bec00504a505d6002908c82e30014543415f800a40b20aec005143d056e002902a82b3001437e4153800a15ca043c005010d053e00284e4808f0014023414d800a45c20a0c0051ff504fe0028678826b001481d4131800a3b9a093c0051ff9044e00291f0820700148774101800a3dfa07ac0050cbd03c6002904081db001485d40eb800a43c2074c00520dd035e00290b281a3001482d40b9800a404a009c005002502d63748da680eb01d4041c0a71b4101d603a802715922a6401a8e0480eb020c04580b9016a01040688075004e00d46f08c77157a09dc88591610d0a10cc80e907c80eb37b4703829908b2009c5659161086601d463e40d195320e9c9ab8027157229fc13b910b0d0a4074893920e817745843a18706816b02e404580b501a202da05aca99017602d2068c0d1006a37f2068c44522c2009c01a8abc81772a6402980271581014e02982348173009c5598a990d0502b627a8dae8107020c0578a99015902de27e80351c0502d627e8027158d02c627c8e0c815f13e44d540ad89f24d52041cdb301060102053c4f91b850266236806c8107020c6d1408b8db613fc374408383f236ba040c0190d7d01fe2ac85ad04be143c1648ef280eb09dc84c404180ea36fc54c804080fb005c0f1922b0e8a459439f80b1275d01d655f8dbe80e70014857406f8c0e1142036c7971ff1016e200839680a713348b44041806a37ea01dc0050d4d003e95880568017158c1f083dd088a145c9cd918a800b00ec007806d000a002c01fc18f0245002e020803f09ba4bdc005403f80b601b42788005008249bc2cf803f00a613b42a5838302660b4405a405b808200fc8368132807b0a6414b8d7e801700ec01e800f00160adc2679086800b01b402084f100fa03c402984ed00fa00fc324854b000a0d8c250800b001e0104087803b000a0ce40b082cb03520d7c1428053007e01f4324806d02aa0a543a584df094e13b42a58081056a054c1958220800b014c01f807d0c9201b40aa807300820a543a5803b021e137c25384ed0a960b2c13884f1001e002c0d482a90b3600140b0805b00ea24b42c0916100fe069c03783d5056a131419582630441020601f805300da0554276807d0c92152c6008035187101d6005800f0082043c01d800502c201b4278807d05960aa42cd8053007e19240aa8073052a13b42a589f1056a09fc03a81d880b70104087803b00da13c403e82cb0552166c02984df094e0202002c06d09e201f402082cb0552166c029803b021e137c253803d00b641cc57882f506260014040c5ad0895001603684f100fa166c029803f0c9205540398041052a1d2c01d810f09be129c276854b059609c40d4858122c201fc002832b00de171411083d504c61312037c29500a613b403e803f0c92152c036815503b22ea49b980eb18710016039829504e20014005909f01320f6c037821280ff) (ReplayFast.packedGroup 6 0x9403e8ae2879b13545014353a2a20d4a0edc3cd263901160ed804487ab119433a42ed81ca0bb21e9cc4327450f2627d84ff1c810f1e12f892e871b17cc1c643c589ba067c1a185a28773008c56b43b58dce391a1d2c28f22950e8613b8c9c873f4d6c72d439d9a26016c694438b9aba13dc6bc438589ea3b1a12ed0d72455036e06d836904ba04cc371430d84f638ba13ccc7f04f2329204cccc5163a13d4590406d871601b41c2805301320c321c2c06d070a0e661cc8c2d09ea30c21ccc4f70d6d0e5e9a98d6509ea35821cac03117690e3e36e8d4a80db00b4036438b806201b21c2c4650e1108ee36a83850476397a1c2c4fb09fe3a3a1c1c4fd1b1d0df600d810086cf1a1433882e503de09a40f984e280db01b41b3807d22a2451c5fb436789ee01b403e863f01320d9c011932286cf01f4575410d89f63c1203ec10d06de005c03e801286bb13e468443539d5213dc75043519c263b321a7c4f717ed0cf62ac9318866f0cec17a433586ce17d215cc2b90b510cae30c863282eb0dcc0ba405b8356016a176c55d131d04b609686fb0aae0da42d9406d80da2a641d392a90c7d01b6176846d00da0c9427e8938864b4db476542ed85da0d42191c4ff1c650bb6176802b1b0d0c8649e8e20863f008c569431797c6008c5674315804a2b7a182c4f717fd0bf627c8ec681e3146407842ed9a4a00ac5fb42eb804a2b8a16fc4fb1b290ace73085371cc90ab60118acc84e311b4840870901c6133421542678056342208fc46f23de047c21992b884272e2405c8f1c82bb12c40ae41f5892e0b8c88a906921ee4b1a0eac1fd1d0106a603280ac820b33440e68cc8812b009c545405b806a016c04a81a90062454427c937c812b016c07581a900ea039404a81d5020a073401892de83ab016c0d480f9006213e431941a980b606a407181d522a213f40138031154a35c40f2c44522c10756071803104e106a602d81d5012a07940d491511e56004427e8fc502263f0c16f9111048e3f1a0d4c1e509fa04140e68fad1fde13f40e68fad004e06a49478b1a83cb07948a8802709f20bdc59541e581f2004401381e5022613f47cd92ed1641079618a8f191c2244820e4c3ad226d025602d8095006200d40f292e722a207220f2c4f725c907267b280e31a99025601a809500b607248a88630839303e41764095806a016c0ea81c900620044089809522a23db41238df6812b004408980f925c63c247ad84970446009c7a98f5903fe02541f1922b02aa2c8c23b8aa2839300c401a805b03ca45440ea8f0b268e07e417b81c883cb016c07c81d51e1207e47ac41d5806a03ac1599151062506b68e1924a80e700d40ec405b80e600d401381ad00b613e403280ad22a22caa0e4c027161d05f60c6817c80e701cc27f80350392016c01381ad15ee2c5c0188aa30b9611dc17e41c981d606d60138b1880e700d4039415f85b62832039c073035a03ac0da84ff09f22e4c0af8f96836b097c0fe84ff03ca07d413b81d5055a07140e481b5201e099a0eac6690cde196c80581d5036907d60fe806b1ea64c549158f5b07c6088c8b691cb1261079666393152456333429883e30a36332a0eac1c704cd01ce0758035006e0baa02dc03500b601cc39080eb060a01d418b81d503ca084c9d38031004e2a94584846f03e90756075807500b60c141b681ad0e0e458409383cb0866111418481d5063e07f480886251ffd0c7e27e8b9a862f4ccc8b084450a510c4e27c8fba83ab13f466a4073806a03ac03a81ad00e6016c0ea82df004e2ca43618b4085bf009c5948b43161a2bf403f9111168907561b68a990e0e049c79583cb172e07f47b292bb0ce2189c378405b806a075416f8563131a11ac02d82b309fe009c57b82fd947e2c8a16fc05b00e613fc89741d580b613fc8df405b835a07441d5805a80e703ac03a81d500e613e401a82f7004e490c59541d580e607540758075006a06b407582df02b61b0c29142df81d60b7c2918a99004e0bf216fc0eb05be13e47dd8a9900fe0c4c8888fe085bf03ac01382de80e700d4039429589f213fc7d94073856607540758075035a0a5418a807309fe13f47cd931523a501ce28984f90ab601cc27f8f96862b13e427f8f970d7a186c7fb8fb2852b0acc0758075052a4bb40138e1c8627009c59b42b381d609fe27c88aa83ab00d40ea80eb035a01d4159831304fe056c921863084ff09fc0139151161109fe1b68a990e0e049c7b483cb171e4a2c0fe827e86273d8c54c8e788567102c15984ff1ea60dbc08982ec8587156c03942b3856613fc0138b068567125c27f8f531eb648ac0af822307c60c4c5c6427fa00e4062123c3ad267507560ea80351e15075654c802715e906b601680eb035a01d40ea80e101ca0b0c0ea80f9005a03ac0d6807501c209fc8a8803500624dfa0eac035048e00b407581ad00ea075415942c380622f0a159c2b3060a2a6418a42b3986a12c479182b283ab091c01680eb0586075218ac02714e10c4e0fe8094856b0db415a40ad86da02b2188cd4109ee34e2183c4f919a506b618381ad005a00c407184f917890c3e60d84f718410c1e01a8027005a06b41838a6d060a4d14535430d977a13dc5e24307805a06b4123830522c2111415943058ac60e9c1ca430386e61aaa17fd3611ea50bf627e8b3885ef)) (q (ReplayFast.packedGroup 6 0x9c63f422580ea0b9c4b687092486114c73e91a900fe39fa01dc02101aa321c7248e751cd636a4044803b17d238e4038c4991fca0894338866f00e24074805842301de1cc201dcda905ce39ac6438e390566396407c843906161644734803b16d90ace6d48e6b05660bdc73442b39cd636a424c8c87081638e414fcb6d0cc61c2a148c0271271036e06d8023004e2f82096cad7004e389a06dc2911599008606a802101b62a646438e491cea39ac71c849505ca0c2c3488433087210ec5f48e591ce2019400c82b520ba34441e59233076e0bac73940db8042022406d8e9104ba034418b849505ca1a441e6802714c5036e044802101b6109412e80d1092a099c6408acf1c3e38dc91d86c921360f2409680850b96390c229925284cf0c2c1338027256e2b4a133cc7f0872388a06dc08900420e34068ce33004e2b72044c0d5084d008606a802101a20c7c04480db0772099c14f8e1e84cf035418f842904ce48ac1d582b284cf0e54016826685670f8c17292810566414c01685371c61036e03482b5077e036a212cad1004e3882044c425011110a65f9802d1c65109606a9151063d0ee65f28e20872f0f5c8bc4395872a2f8218fd1531c4903467348beb15320ee2044c0d109ee0222068c31f17cd02265f6802315b1008606a8429085a10c41fb922b076a10c401080e1039a0e5a010c43107ee01940688021011210941cb443181aa0ada214c0d5085210b67348e271532009c56b44298272035421491511c4a10ae0189386885303540d48ddb084d0df61be90d8884f453c712442589ee405c68b441786e6038c20b441d89320b9c88742b39cce0acc5f34397872e343a20bc067002505761b9815c872f00c471142cd859a051a06ac39701aa13dc01a8e2a81ab00d4711408986e203b40c68069029643fc04480d50e6e0582049c37125e612cc04943d5a64a2b4a1cbc39707a91056245840082f305e44c2440188de40221e6cbe11c6612543484397879a0e5c346803501c602b44d88400882700bc2f1408385ca17cc04143978cb20e5c9c7441185ee01d21cbc68d08260f3400c839706da0bdc03a80ed005e1042209c397006a389a208cbe113c22fb2204c16b00e10ffe17383a98932408a1cbc3d508124e3c01a839702e238ca1cbc02900662b346848397048e0ffc07183a8881b0f5c87e440b87ae47e2204c035080338bc27a8e2a87ff01a415a43f9a6d243b21fad1831a2d0fce27a8e40872f00bc1cb43a99b4238a41d48e3087e30fec63143ef80320eb412386be87cf13d45ba43d5806a38b21cbc029072d0f3601a914c875311642f986d6872f2f840a78acc86fb44d487f41db86fa009c12e837d03b6016c54c870922d2114c1f190f301850e3e29a83b6871b1cf412e438b83fa45fa1bec37d03b613e401191b717fd0df627c8a9915d5076e27f83511532087c1a8805b04ba009c14c8a99164a2bdc24a802d03b6422c535931b163d0d4627f82fc86470b9413b917e862b13e4775425da2a20972188c7171cb90c361118299239e198206dc0190752036c00742ed84ee442a175d35f0d710b7e21c828785ce164213ac4f91dc109c630d930a84bb001c12e800719c5097613a8e5c800f09c4003421f804e2c8a0edc223235d01b68de8b02800f001c8ae806c8317126c17490d48293126c17490228223009c088412d804a342a088c0311535043627c8eb6818713e45a64007800e030c8a8838e818700c48a880071d5e0094570807d018313fc710405389ee3aba003c06d000e1b0c02980c30221014e03680070d864884061838b00da001c361805301861c8418882ab071a0a64146810d025a13dc6c980c119fd04b617282e31a0d043614686c309c233dc6b480c189360302061c03100a701b400386c306a201b400386c300a60622060c403220226dc96382190d82060406189ba80a701b400393152442014c39080c1004a2b9a060c29b00da4c543618403021a019417682eb025a0df40a480c1043244041729376825b009456684f915d50436143907f0d0a1a04802810d004a2bcc55a81db15d504366dd8ecf1d8e126c8da931c80a701b498a8314800f001c12e80530221001e086829904ba0c34003818b05da04b410f822305be358a10fd1af1b3a35a20c5c06d021a09741868007079a488414c82ab01420a340298323072e34046cc82e3230a3f4c27b84fb0d0a1a0410f86450e32062c24d8d7a83174b1c0c58145119e17021cbc2992222341c17285f3137d001e8a88007071b0bb41cb4007a442001c6bd91110081001e8a88323071a001c6c6438da2223172191cd63222233da186c25d22a20c4212ec031021b043412e405380a604b212ed15106a104360868135a2a20622086c2ab06a604d41e6825d05da04b41c682ed0536043418684fb004a2bba186c2ed00fa0a2c4da827984f209dc186410d85da0c8c086802515d904362f9810c86470bb403e83231dfa13f471643238be60c8a1c6cec91d9e0bac1728d7d071909761a98135079a0a6c91082ab050e0a344df83d507de097409683e687ab01b402983e704ba0f541f7cee30be63ba212ec28720fe1a14802802504ba17cc27f8af300fa38ca12ec3b115da3bbc12e43e79d9217cc76743e589ee2baa09ac13522a20f9c1f28ec287cf13dc62a807d1fbd0f9676381f907b7) (q (ReplayFast.packedGroup 6 0xc45518035162e0dbc0bc8b19078204c4110849082f300c45518a89005a29ac0768abb05c6464c0b58497129d042e0018035162e042c58c83c102622c7c5918223006200b48888aa314d605f455d410b9512293c01a8b17000605e458f8223006200b45518a6b02fa042c55d417d831a0554591829922020b6c813835f06ca0aa49d4417995124424590827b087600b4018928d14d62a8c0be8aba8077009c1ca803b000e0e6a01dc027010609ac1ca839b003e00c454f824515fa29345428b0506da03b401d8ab7051a12d450a849902d605e21cdc03515f10e56041802704d60e54003839b000e00c41d4803516650ea6003801f05ca0d9c322803504862a2c55280f5082e2af421e8b26872b009c041826b22a20e5201dc13f0076045c33a4395872a0e6e01a8a50872b09ac0188035003e0db45458b3316522a94172802d06ce29b432280ed07522af2135caf704d60d660038035162d09ae5278b2505ca00c45518a89005a29ac58d8035162e0dbc13580ed157612641ac426b96362c940168a6b05ca00c45518003072a2c7c111910103e20a643378b2304d611dc2e58aba872b2c6c1e092ff02fa0e6c5918dad08a64a1a124c49d1c010886070804682bf0e9c99d400b8ede45dc00583dc82ab11dc2e54083804e05540418027006a43a499f822102bd08de0168a748443145c22b82c309f63d320afc15f09ee2a3a0afc403087213dc0e68375166a09246628cd922122b0c5a38223005a00c45398aa9031a175c2298477046e2d2c2458299238a43e2041c0270106055627b8b0e8107009c99f8035004e43a4041803109ee13ec5a682e5169205540af822322020a645a5415f87822d1a0aac0851551020e01a802721d2001c1ba808314aa291452d8a53044213dc1244083880613ec0af8a97151a2a4c0168395092a00c452e845314fa05541cd808507c62a440418a9482bf13ec26184bf02be2cf459d82e505be00b414c8031220201045378aa7044605f459b415f887207341e7822119b22d545658299005a00c453d8ab1031a05f42eb8b5108a6088c11b815f2201130e59c84bb16a512fe04284b900622a9c25dc3cf044112e60188ab08807001c534422188721d041d1417d86de0ecc201817c81b7036c11044b7837a484c8658054895f0d0409044a9805a009c53d44a787d20fac7cc434d8c1a0d32252c03513bd12862d184cb02cd121e01a848688ff10cc990437988fe464c24b8379232d10d621a8f52893f122c06d449d987203b46b74493892e055c8c94491963e2c8c8888aba891f08340de4483804e2c9c59592ef165112061168197017911fe98691ac873300b41cc447d805a009c53944738a2e4902238d31d20ae1cc215dc0350575090e016824288df03b4523446d8d7211ae173930688cb078c1d685e488c7401480e83b7220641f2121c035048501b61ba806c85f30be456d4425884a3a6a14ac2950905076e0d581da88b706ac12e444d800e31c20e6c0070399047e071811e88270ab4226841317d111361568be1004e2a6453142ad805a00bc7128a990559112e1bc907c8177125405d43c589ae0f12223cd15000e3442221c0891a3110fe2b182ce85f313f421f40dd81ba4a6417c44418a2a05d221fc4f9169110f624d9022886b13ec7b5426b8c86402c13541b38ce21a1413481b303dd10c62228714820b041407c8cc6859b1cf4585426b8d9a0b9c24c90eb059a09aa216c4f718510f861f092f2885700249204429986a03e4614429189360a42212c4fd09f23fc220ad005203a0e1e001838688170c4c734440989ea39040ad83c68803022473043d581123a621e6c1d11cb10f2697083b6871f000c134901f0d0a10cc802838e8773000c00482e9215a49dc0a243b5a1da420c85643ab85ca438a1cac3cf22f90e3627f80d480430354010431f84ee0e2a18bc4f91fa10c2e6f982eba00a407496b91cc856b034c00a92ae8567034c00a8054852307f4385428384ee1cc2010c0211cdd099e019822589fa13e46c7417f8506160205ac16720e6058a044c52b004100ee1fb8a99077e095a010c0b5000e035418f80b5000e03540108e25190e3924044817f1cb238e400380eb1cd20dcc0188d1101c6049c5b6815d1b5244441718e73082a00ea0bfc0b5000e035471280891c92321c0bf8da91c72001c018862d1a2239c4096c0e30edd036e0718400811302d4003808881a33a0c28b8687001502d605a8a9901aa0adc06a831f01aa03447348e6b01b602d2085c4970811036e17b8da91c4a10ac0d440d181aa00840758e24816b036c09691b70111008606a80210216035401080071c9239d40688da9016a38e41738007190e0dcc712803122223fdc6888e730ce2038c2008645024e122c8118b6c81a3035401080d10217001c18f40d1804203540038e751c9238e400382e51c4a088c01891011a220a3c14c90df08de39ca05ac0d50042001c213403ba746191c811402180762a6406d803b0042034405a8e4d0216392c39e83b4821739346d2849915a20fdc71a810b02aa114c8d48e55004a4784686412d85220f5205ac03b04ba034405a8225025a099c56780271c3d02d61128311007608940688021016a0b9c24c83f700ce19d422990eb078e1b2c320866d028e46ac0f842258076097401080d10076376c6d582251502) (ReplayFast.packedGroup 6 0x27e073800480a3021c01d824106be022c00d837102a6035c0c38517067a06dc0f0809f00a10786045808702a607820f4c1ad0076022c1b88087086211040f480351f3a3e648888def005a03940a68c2883d3021c0458441007610c40f0c21504b506b625f81ad006a07a20d6c087007609041af801b011600d47a98f650b9a1c5404f8f6f086607cc1da83f11bc1014603183d70702014404e409f80c60f5c04f83fb18c605ea0c7c01b093a0834987804481d300c4016808b0782001c7af8f5b1eae3c247b08c1b1a96088c09f82210ce603a2041c2e709321b341fc403b810600ec0c740e99bca03e46ef408b811603a40d68a99004e10f20d6d151011503a610581e101162a6413980270036001c01884f7035a03a45544273a2a2009c003801b15ee2c6c5b7903309262aea105c03b011507860458a99004e0e2458784f722a212420d6caff167e2b0c1bc91951639022e04580351f7606b40458087090e078c9519161075a4e4a0d6c4f71f250686048841e82fb0d0494e406f88ce01ba045c08b02fa06820c3c1ad037905f6043820b011605fc135408b810e0a04120801b2342061c01a81e102fa0dfc95181f304da00b4139805f042e034c0cb80bf011602f2139c42d041105f60f08035010e0a04120820b030e05f400d825b04e612dc99380270486444424180f5157909ce139808683c3082c0be8281010e05fc16781e1010e1dbc0718394859f021c120817f04e7156c2d686010b3a0a941ca424180364684106845703820774362420b810e05f42ad82cf0416068601a81a08417021c0be855b0a261c84140801b2342061c01a824106fe4a8c24081f30416083413686051d0245fc16d912d0ba215d426591fd095a08241018e04848300d40be84b9010e156c167825a830f05f401a82ff010e156c1678df702ff0dfc0f192a322c20eb48e184b082fb00d40be81870502006c139817e83930e8c899907c82ff090c0bec28100be00d4261801b010e05f48d0817f06fe078c06992a303e6083415a826d032e02fc05e81a10117133419d8e8121f2022a0bfc03508ee05f601a84c30502006c043817f0a3205d40be81e3039105fe043801b234212040bf817d86da0284018802707ba05f4135417f803646842ae8445063a41842bd817f0a020904194417da32a05f2261c4c3006e00d47b784bf1eca02ec9b08490897f00d42618281010e07a400d849d03c612fa261c0351bed12fe04c82b489030dfc106805f042e034c24042738e0e0dfc0f183ad23b9018603080d3080a09ca25cc02721d1063e01a818f05fd12de0138b308503063c01a808305fd06ee14081ba896315dc288449d83be467a248cf53089b2a645834435875a078c1bf87070d26107a1ccc44d0281037638380dc81330dcc04c42899bf203a46b4409981c60532043c4350036026404392a303c6484c14482d105660e62045c08b1bdd021e04380810133026401a802722a232da1acc05f2579021e1ac843500ba0e641ac8373086a049c07192a303c6085c16882b280bb0dcc02e837f0e0e038c0434359886a0d6404cc02701310d66013800706b200bc65b4359892213d41ac8a76892329cc1acc031030a0d6221ac43500772a6401d44358076020c02c80350869123e01a820888ef009c874825a88df00d479444578036123a21ecb3509ee2c6210bc1e3056a085a0f0c02703c110ee01a8fb883c300d42418b30837707840dd4095806a025220bc03505790ff628a83fd045a183c2a54403806a3f221f1c02715ed0f7601a90be875300d40ca439b804e12e21cac0351c2d0d6655484f51559061e0168186861b009c528426b806a4cca12dc035237d092619d8044848308b4202860f0a9101161b5820d008908de00b81e319ca0dfa041c03b00fa020a10bc01703c64a8c8e384b6842b078c0d6837e810700ec02c8035010606820e1c43919b1063e02c803a82f3019405e818d255d049601a818e823f201443f81c31079042e01a8f1881ef00c469f40838076020c02cc01703c60dfc1d692132196016206dcfa70d9d020e01d807d006a00ec951826d06fe07cc00b81e32426020c0188d5b005a45fc7408c2905b61bfa041c035010600ec07b801703c60dfc95181f304da1c841b98031005a3a0412484f7044640648d38671051e0a6431b810b01ea12c406d8240821731dc67c811f1c0903de041803b002e00c40f1837f254607cc136802d021645fc74082db01ee05e404540f783e630d45d58c39042e10e480c812501ee19c20bcd213204e4d22085d2a306fe005c0f192130a260854832825b0c061512041c03b006a4a8c136837f03e6005c0f19213006200b4740917f05b60b946ba8e07204e30fa01dc027010600ec5839151004e00ec01a8b088077009c041803b15ee45441cd403b8076009c041810b06b200c4003801f00160dcc0168179006a1c845964179806a2a2c597862d02f9042e01d80270106042c0bc8a55006a2944135823714a509ae00f836d232a00b40188a4908de290a0bcd15102f108de00f83c102621abc11b802d061a29e20bcc179006a2a2a0bcc03502f209ac0188b270a2e0e5455e8243003e019c9398b2b079608143769192872b007c1b68139005a05f2135c031003e0db48ca802d006a05f65528abd01da29b20bcc0351651042e5278b1b0216))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac007808f0825003e11580f709de0034007808f81a6400c05e8191054e1364180400f84560044277800d001e0a9c1a283390686059c265859b06da16b411d400f80b608ac00884ef001a1bac007817309de04a2007c37309de1bac11580f700220db4006801506be0d3419f859d0b46132c0b18449001e023c4f88293023e16b414b4293850a016c1b9836d0a0616b42f48293052f252c21b895503fe049414b88148527216c46188f511da147c33e400f801e141c957422b81ee31bc209830306e20dcc25a8075051a081e103822b113d081e1b6820684570dcc1b68371124503de1b8822b060628ec19b825100ea03dc09282e3052509461198015057e08bc06c8251255d0afe00884ef001a0d043058347094108ae008800d01a60afc164822b05960b540c880bf099a422216ac20904610b2e19d847b05e908ae1b98011001a0dc400a822b045a01841b5817712820d62164c2bf002213bc006805b059203542fe822b045a0dac17782a702ee0c040b042c986de199a15fc37306da0dbc1b88075024a03dc171829300b600d415f8e6a85270dc41b9836f096a0a340b7c16f113d03de1b8807506e60db414082d501ee0336146837106e612d41b78497019a227a143d2b51e31088616582c9056506de18d8358830f00341a08343017905fe0158031010f05fc182808717ed05fe182915117ed021e1498187036e0ca418e8bff02fe021a0c3c221180e061c5fa422195320b720dbc36d022606da0c3c18717fa00648b080bb08662fec11091d9179e2e9c1438b58867b19ec039431d98060c746018a99004e29da18ec03518750a26951837f04da07cc6604187800e2fe414480e3030d0a2618e8288865313d45ff430f86060ca41878bf686530c0c0038bf900662edc071831d8ede06de0db8bfe861f0c14181c03b00b6104a17fc2e305ce3cfa16acd3d1e1a3c6c2df8f3684b30b8c9bd42459dbe00ec02d8e768483090475140df80520912032c06501be096489542d185a20b540df40df81be44aa075c03b01d50b3e0448e2c856b113c15a42cd91061e4c07e87e8856b11e464f80cf11c9017e069805f031a131a144c34f17fd0a0601d805b1c7a0a042048e3e850300ec044410b86063992061c03b004e030c54c8adc8187042c140802d018630ca140c03b09fe104a085c02707822a6459e839b162a4bfc0ed40c3804e2a641d380c30076042c1d9841284e700ec81292330d0a10549c3426786ce1254231424d953a03b455a424580462fe2121c03b1cb2016c7cf4241807638e402d8f34843f349c01480591539085e1c48216826b04d469341c9a00a40740e44217822a2eda05bc0b7042e06e41a84217816e2a6427c8aeb0417009469641e9877e0d420b4d22314c902de0ce80b701e313e40be40b786a205a41f791d90ac202dc078416986a206741238266822f36dc69085bf1d41045601781688207017c0698103022a04240cc80bc8213045c084411581a6017c08a900303c3136c05e41158412045208bc24f022b08c41af821102130f6487e410381a6017c00a8371027e07a408181e1017a045c08481150566475428384dd0b4107a600a813f03d2039c10583fb2005082e069805f041208c40c883fb017d08261b48251056907a6069805f002a03d463781e1866a08c41af92b2836f13d460141ad89fa13e477b419d89f23b520cac2771941061e0198bb682fb00a457541698056349a09bc3f7078248ac8b48b1e8263293c3618a58824b049427f81308137034c00a805f09360ba404d4131826201cc013844c826301cc54c8e9300e62a640398ddb00e60494098805b004e0b3458a413180e6001c0138a991619049601d8073153249fa085c03b07a9021e27c841280e701cc04340e981762c2204dc09b02d205147fa864303e61ae41e4406180c212d2049c03b055d022e2518688810f00ec01a8e4880a300ec01a8031088d00ee028807d010e09140438051007601f400d915107320f8a043c0e900a2022c01d8087039a0012043c08b0076006c0288087072e01f4126408781d2022c01d8051003645441cc86af010e0a640498223222246bc01d8051003600c4144409380a2022c01d801b22a20e641e0807d2361021e028808b0076006c1cc9151010e024c03e821e81d3022c028803b003603a41cb802d061d03a6043808b00760144049801b22a20e6435780e8812701f41e0800704820d8c031801b0ab216b40c3817d0262057c1c9833d010a06dc04992a5219e11249b34093800e0504062819101cd01460288093024902660168c1281270144043808b00760dc404c809f012600d409b8f2a8127042c028c09300a200d427b8208812702640498051010e00ec120808b06e20ff40d68035032a067407d814d01f24e048888fc6833b00ec043801b234206720d6c08b007602640288371006a04dc7b24099810e00ec00d91a10132067610b83948127021c0458153042a01441ba8092832b00ec04583711f8604de07c814c812716b40a983af0a110146028809301af00d40d240938076022c8ec824280a301440f481ad010e00ec0458371013e035c08980351f3a3e648888def0126065206bc1e900a2021c045803b013e06b412083fd006a3e747cc880b0532088c880409f80364684120806323b204dc1fd83f1033a12f404f84af0189) (ReplayFast.packedGroup 6 0x17540b3871a80c323643f680a50ec5017e0698197030e047a02bc001002a083402281b7038101560f184568097000400a820d24220112015c00114760922007c1190fc202a441c400189de13ac08180010056012c05080550a96150c12a925f0b4611d400084ef00aa00ac1b9804b014213ac081854b0a86095492f85a3045e0d1c19d8361001e0dc47438251099601d42af81830e361fb202ac02b0c12040a025c02b0002040c007800d010e034c05f804b21fe015c02581030002003406980bf09d600542a1805f021e015202fc4eb020600042a180d3005613bc00a909f0b39015e1b8807506e60db42fe828d09a20302025c1030002400c116800d01a602fc01584ef01ee03fa015c001020614ac007837306da0dbc035803700560284069900300963a1c23c82ab019e2354441875f081e032c315872f00ae242c29d84191201015e19885fb05360c82025c00100560034069936a807f0d1426a81228057012c01580010206004400684eb002a015c1b183690aaa0aa42a3833509aa00fa02bc02b0002040c27580570a8e0d241174057809600ac08180110a76015c09784d500be0d2c1a2812280bf135400884eb0552480c0914057820600ac29d84eb24060044015874d0095015602b850500a9012e015800f06e6021c000836f08f2033c26e88d50fd202ac05288410ebe0d2406c822e8057003c000810309d6152c2a18a3b04aa497c117833b06c20dcc043841306de0dc4142802b08f2033c46a88831136217c13280cd07d23ac2015c34706760dcc00884ef001a13ac1b881230996059c2ea807502f61c6c06440018206003c1b9801109de0dbc27583710056017c02580610002042404384d32406133426c812305520ce42ea871b113e00bc18c4109880a040a060c71b113e138412c80c080030184025802b0206003c1b9801106da13bc00684eb002a00dc23a920309b2259409185450b3600041528449213e0364026836b05f60d5464f828b107a1f9442d88f9100a0ccc309823d0d35032644f87ed02761efa030c04b06e2017c03a802b0206003c2758e87019231bc04381830212079c030410989de0f141b98371054e0ce42668a370fd901861b984ef06e240d42d184b50e36182c03040c986e2017c03a802b020614ac007837306de01ac01b84790556033c42080c90142034c04e40c986de0dcc06784791d0e13ac043818324061fa2025c37100be01d40158103001e0dcc1b7836106ca0bcc0bb8e8718de021c0cf8183019211e402540c9899a0dcc1b88a3700c1017e0158103001e0dcc008836d001a13ac02f80d909b6079c26684d9089202d41b08173021203240bbc12f12c9042627785af0b3503262da837306de023c15580cf0b62220c48588e5120a121415c40b586e60044277836f001a02d409185a31d0e04cc06782cc813b0dcc1b78479019e1d7c441823f01920cb4114862a80bf00ac00a810302120034275818d02ee017c04e8461001a4a9c108418d80220034125410989d6480a02fc36d06e20f62015c4db001e040c02f80d90055017e081801106da00341b8801500be101426681670676499c1ec809c80bf040c00a800d001e0cd4015c53d002213ac20285ff010e497c015805e82070dbc1b88103080e05bc1b6810882df0dbc1b8840701a600340f04103801e0b3c0818129801a00540699003017e0d1c118833521fe082208cc1191da20fac76b411987da0fa4771410389fe035e119836f06e2101c043836d1d8613cc2538838819b0e84759408f86e60db41b782b480c3021c743819f2145017e0918e868097033c3f4400f824a023c1b6804b0206035c047800f06e60dbc1b8806100be01d41468119019a0bfc0b74119801e023c06b805f06e201d408c84ff06e600441b6837100d63e84109809b1f6104661b683730621035e06b805b011e003c1b7805f0041035e06b828f06e201d4047828105c6440410c8c6e81af016c025800f06de11d481a80208097023c069800f06e60dbc1b880d7025e046408f818d09ae04a4025805b048a39a473f84590532220a025c19106e60dc4673819106e201d40258cdb1fce14fc73f404b86e20dcc25a836f0532220c4438459009506461b9836d06de0dc472d8f931f423e9402d8459096a36b447e412986e606341b8807506da0dbc094819109ba12d46d688fd1222221c2c58f7483230dcc1b6836f0b6a016c14082431cca39741718497204104a61b8807506e60dbc094805b05020abc1b7800d006a07d414c8e7282530dc41b9836f096a13fc6d58887053200d4739411f8022003438280be81af034c06b4119830e0aa206bc00d0332259405f408f882613fc1b6836f01ad003e277800f06c20d9404780f70b5e047c08c859b099e0c0c2098011001a0dc40b982f5040e01d208cc00f011e03dc09485af058e0c0c1b28035023104a62d784ef1de5047e27782a282331354265837306da0dbc22493410bd20c24436886310e221a42db8fd681ef13bc07b82211de503de16b82d90565023e1b9836f08f20aac08f808f023e0dcc155836d1abe0dcc1b7847906da0462007c00f01ee047e018836d139d03de1b9800f05560dbc23c836d011e03dc08cc119209e344208cc36d08b2220c14c81ce81ef0dcc1b68d5e811f0dcc1b6836f053a220c22f845d0231003e277800d01ee)) (q (ReplayFast.packedGroup 6 0x1ac06780d9011213e468540898166022c14c80e7027200ec03584f919de347c689808908b2425206cc4f91a39033e01d828100b60e740fc8d1c816701ac0158d2d1a42033c05982031a65033e0458d2b00d634a40678d2c816701ac0598d291a5a34ac69180cf9a6a3484133835c81670044355813507120fbc051408b824a348a044cd1115320442035c06b01120f04059406b89ea036404483c100d6022c01d8d23026a012c005815b1a5634840678d35042e0d9c86e86888117022427c84130d12022c25580e68113022401d81351a5a0e2427a804b01460364001849d08c902260448d2d004e00d45548a991ad9022627c844280d701ac04480f71a1203648a88d2716c63fac051406b811203dc68480d900d6454410f40f78346022606c808901ee08948a88247072903de04481530449022601d80891a32054c1fa40d981ae036407c8135007603c627f844681b3349401d826f1a1d035e01a818881a70b8c85840d1806a35b2064c2e901920512066c16b040a3fd2065cd2500663b02064c6410c861b2c35c8386818b454476240839d5e126427c8e23019200ac1e084f51d92012c04182e70c821914340871d0e62439c2e0826d06ae3b32041c49905ce051c0c08ea101064bf4062408389ea012c1e08ec91d42032c7668559010619d4337901b010d032e75083c11d9219cc10c84f307ee052a064c4f91c463abc24c81571d42031633886772326006c5bd40c18d7a00aa05fc00b035902b6025809d89ea3b52048ce29000e3892037ceb501f23aba020c00b00ad00f6071836d029a0164130400b801601042ae8445000e132c21780e3015a1ad2005c44522c202fc1e58091001615742228007007a00ec3b780e5005603045a7403d817e0f2c0488041001616d42ae8445013a0074080876f09960a3403a80e300de0b9c26a84d705560304015803d1372269c4df813d0b6e260c3c389bc8183126c064409d800e0274096839501463a8a04ec04108d2001c00582e5013a028e1ca80a2813b001c3358007013a2a2c18f8a50813b027413b838b004a2d9205fc0410996441a048c0910946441a048c175086201042ae8445077a0eec21780e309ae458412b863e80831574222845122920244222855d08a2122c00593a7099a039407189b1000e134405f802b008216d409282ff08d619bc23781f10432031415d40bfa74e039400584450aba452422883cb091602fc0648075007603046db40c988da4c72060c3b7200a0d9a05fd3a701c602b400386b4815b001c25240ab824a00aa04ec02518c9002e005809d1362001c76e80ab01c602b405ac02915e502ae04e800b000e3b740198d34801702740f2800b061e001c911400b8016061400386a88153326c13b8eb0814b466457240a380660e42005c0070016000c791848b01a21114293801f00ea00ac0518ed516fa326c8008e248147002c00f80f10d190276003803b013a016c3908020813b001c01a844522c20af2048c3bd02e9023e01d8a9716aa0bb456e408d80663b4a030c1251d61017e025805d89f60e1202bc4f5009501568a28ed4809b06b41a881ab00fd012e025804d0649013e0038202809b01340148aef010200a4577805d00520164577404da2a23b62025cef709f238ba024d2c903fe24fa015c02b05c23b0a015d151005601241d687071dc213e4713837f03c60682024c27500b2389a015d1ff1da100560f190b0801f008c04340018002049a006c0150026000600a803706da0dcc00081ab007600341b082b103be0b4490b849d242a0acc2278c9f05a6499c41e878f100a23c411e848903a6199431e817f02550036000803b06e60dbc007802b009211e4067804b010e003426e834709b60dbc275837111aa152c08c400d800200ec1b9804b010e0dbc0078049019e11e40158feb002a1fa400688d501560294420875f0682220c07e8793009a471c0df400d86de0dc41b9800f009211e4000803b019e1fa40158feb002213bc00684eb099a136447e80a90672220c07e81330f25012e1b7800f06e6000401d8049019e11e4015801109de00342758371009608b41a48347067604a426680a911f9012e069802b030e02841b7800f06e6000401d8049019e11e403580372006210404e852b02dd01260248c6f0092034c015818709de08b41a4921902510126000803b001e05fc7f5404589ee3b5201fc02f010d00ae007800100760dcc008836d09de003400a818f041a01140258057038228ec18d808f089e327c153883d112e207c37581eb02c23a7c08b8ea6801f000402a819b002200fc0518061000200ec1b9805f010e13ac008836d06de00341b88015001e048c34e811b037a013c048808d0996058c22480490056152c06b8119115e22fc1bb88d080930dcc008836d09de003427583710baa02a444f88e9118e22dc1bb84e0801f0dc4043835f06de13ac024854b001d028e030836309d6000401d837300220db4277800d06e2134c091811d099a136419c804f089202d42ea80a9116e227c47483d909c20ddc4634061800200ec1b9805f010e0044277800d09d60dc4030812306820d1419c80bf099a02a442287ed01461d8a05fc36f09d60dc42a580be80c3134c000803b06e6021c00884ef06de0034275837109aa132c03080a90056079c05fc11910721d6405187e08153) (q (ReplayFast.packedGroup 6 0x240088049007601bc038825d1f2901c601a804880df012401d800900d6038c27f8e4d039a0aba024c06b01c600240088bd91d890046004806b01c6454400880491da601bc714904523b20162037c06b01c6002418a8049a2a201cc024803500dd0126024806b01c6002407080b080df0124008806b01c64544004930301ae3caa024c03b00d6038c8a88009055d00468a8800900d6038c00880930022002403580e31c5201ac071800922a23b4c82292fb001201ac0718eb501c23704171800300290046004806b01c60c54004806b01c645440ac800900d603840d5807522a2004402480352605012602d9151001201ac071840304ee11c41e5870707b90046004806b01c6454421d400980124544004806b00220494037803b153203e437b80e101f200ec03a80e300b636b4024406f81f2004401d80090782100403784f9065501be008803b00120f04038806f052901c601d83c680df01ac07c8011007600241e0840101d6038427084f91fee19bc805826904ee332a024ca9900b603e40da81570d0a009c54482831649004607c8ea101f20124711806b01c601bc64c80e11b760024044801107820302008c089018203e476480f9002201dc04380710c3e3b3c850804a80ef1abc76380831d9d012607c82fc8013012403b80092739012603b8049001202cc07c807b00563a8417b808080f701dc0048e1f00ee0024059807b010300a456f407b81f23a848ec80f900b23a8203bc03501650126059803526620026059806b01c200d400480a7001202cc01a804900560c2c0598035009200ac064806a80930024059803501f2012417e842b0e2a145c2198077192e02bc75f4077809203e4059803500120bf421585170a2a02dc27c8ef51df6107477c4049801202cc01a804909f23adc10d8ca0801302cc01a80f9013600246468e2118fe104c06a8e2305c60d6c3448b691c56122c33b904920450026059803501f201ac07080e30006002403b8dbb1b8601ec1eb84f51b8e027c06e407b80d60384059803501f236ec02c8b4e80ef020401a80f900f601dc004847301f2000c05ec2e323a242c203bc0cd00ee2dec05e81f31d0209ec063c171009502f61bf870e80ef000c8c986450c4e0b8c004816b204600bc0a1848b010e06048f983cb1ffe01dc0f980c7038202f41368219208e09a2066c009193211cc0148059150501ee04080032326191417190b1261a00d407c806b00f632646548499264243ac65081470866114c0c0926b0e2a30ac5b08121040a0e9203dc00301020b8c85891930c8a189c986803501f203347678efb019e122c03d8433084236d422984551e0e03445c2842b07020f0c274850726790346322863705c608140b586cf005203cc0a1832f054101ee001905d0e2a0f2c03d8b84819f108c81184330e2a2e12066c0890e3e000c8c9864505c61264990896d0b8617040a28147005e15ac0b680ef0ca23a0439185250981020601a806b01c2038c0378db9192e3adc0408ebf093202bc2198715019a2de2057c2e90932108c2c886cb16f2190433683d70771020601a806b01c601bc0148ae102e2020204dc0b3013602cc01a80af005601ac07080351b720326071806f00520bdc57040af816600d4015806b01c203e40648dbb04ce4e0c06780d100d6038401580af01c6370c10182151b9102be03580e1015d034603580e101c6020405740cf806a032407c806b01c236ec133938300221aac89192ef1b85032600182eb2325026e01a802b01f232347108c7f0826035471182e3092e0e3c13c815b1c6603240b5868d01362da2059c0f900d6038c067806101a20364073803b0166041472c82431f260a44016825b1722026c21440b381ce036406780d100c200ec0598e69092e00ec010841305c600441398e730d5639d4736802703162b5404d8b6c816702cc18940e781b2033c03080f901a20b8c0018ed11d82326c24b9195071e09dc71240d9819e018406882e30006002406c803b2326326c31386451daa039c5be820507fe408c7ff8edd09160f2c8c040e781f200ec760806100060024239871508fe3b7206cc055019e034403080d9060e321a06cc0f9079a03ac06b8413004239d41ad8499053d035e13b84f903aa3a042478027173207cc2068b2a81a301ac07080d0819f01ac07080cf01a336f401d897a819f03e40678ec101f200ec1e640cf811638e40ce8e3903b2033c06b849901a1035e075831681a3033c18382e704ee0a0c93e86850866191438a90230469033e045840b01163a8c71c80b380b6009c05980e91edd02ce0678497016609dc1c740cf80b6335c05d80948167016c17382f7082d022e01d8ea28113000c138406b811201ac06b4089811200ec09a4089811201ac045808901f203c2045cd5b15322a8c0138134811301ac04480351a49022601a8d8680d70224035800b009613d4696806b8112002c20d803b00d60e0c96a406b811201ac072803b00ea022c00580070166460c0ff833d1d0209dc63640b3811201ac072803b00ea022c005841b1a7a4b741408d0b0bb23522044c0cf011202cc0738139007601ac00884f919de344c22186ab1a3e009c05d8a9a819f02cc045803b00d635e46c18d411a2e31a402d82771b261254172838e811302cc045803b00d602246bc8d1703b60342044c0b30076) (ReplayFast.packedGroup 6 0x389400b837f03c642c416d82e505c600446de8069096601ac9794013802600ec2098019034d004e00c80370156004c0214037803200dc01580511d8100de00c803b050e00ec0008019006e03ac15b8041832613fc405831f198d00de01d80b4803300dc00c807300de010405180ab1e5201ec03a8e6903aa09dc6674073886a104c0eb819c80bb00ec27f90e480a7028c208405180de005c94f4041972a0004593403d803601cc007402186e24282005c2670091001e05e8ea08007000c003800b09fa02cc18e400b805a001c1a880bf000f008400184130076022400184130076017400184130076021c00384352445000e0208003007a00ec02984f71c6e002c1f9400380a613e401e81250006014c01d80210122024c1728051040a1b3c05384f701720a6486a849f1cc9014601e809100a600ec028887a8127024401e80530076008427b8e6701d6396c0fc810a812300f4092805300760144003800b01220b940498205041e45fa049c03b07cd024601e800b0076008421f842480a700f401d8007008200d47364041807a00d4057403d807a01047158351007a010405f8e2a808301048a0803d80a20084066804b09ea001c76a803d0042033402f405180a20dcc03f4051800209840018051024a06b4060403d80b205f2010c021007a0494010805301aa00f408640538076008401e8eb700a6008401e803b00823ada010c007012202dc01d80208123024401d8007004302bc0104091800e02b2044c0cd0095018e0009130807b00f4069803d00c63aac1c68081002e0dfc0f9809100560dcc00b8003005e021c03f80ed16ee36dc1e784e70d66188c7ff8c9480c700f403180d5005202240178087012601ba048c06f007d02261b9806301aa000c0178087005200f401580890122024e00b83e48123000c1b9808700fe03ec0768091149609341e7916f09cd02461bf92a303e609b427b8e811b850226576801706fe4a8c07681f304da3a046e2406389fe00f601e80d500c600d401480bf15c5018e0318035007d018e01a803d01aa033c01e80d5017e000401e80d500062dec64c8277071607541728dbb02ba012201ec00306e600ec01e801706fe4a8c0f9826d016201fc07680591b763a04750403d80c600ec01f803d0005018e01d91308007036404980330005004e00b806e8007026c04980070026018c012800315c9004e0038b7d000e3a8c04d83b101260dcc20d8089004a019c0648ae500260b9400b809101520e2a04dc093000e035c06880d90056037471280df013636f40448025196603d204dc025000e2b9400b8b7d0136158c8c980490c8a052464d409b800e2b9400b82e316fa0274760809b1db60a6c06d409d800e002c04e804b2326326c21986370e55026e0038ae505c62df41b9837507a6126c76e809b00bd037e06c80d7000e0374712800706e601fc04440dd81b201440d640d98062024a068c0d7000e3a8c003803b1c7213f40688f3081af00cc04940d380760e32064c02b044e0122058c02f0076021a049c0d70076348405880930192005c0f180d319e1035e06b84fb09fe014468d40d7816200d468480bf1a4902c620d81350076111c00380b081a313fc0058f18819f13fc05f8ea0819b0dcc089803b0016001c02480cd1d5e3a847608289226103361b981130076012427b803b000e3aa476a8eb7051205f2065ceaf1d4232645bd8ec71b760f4488d86768193001c0498089002e03d2062c1251d5d03060928e20817309fc1cf40b5858a39a2028c0b50066014401d800b031102de0058007008902d602880070076002c022408981120aec0434051816a13fc20d8051229a0242028c41b00a102d600580070196002c00383a88167002c0fd40b189fa13fc6b8800b1ab502be00382390016074204ac0190129015e0ad8056812f0db400f8012808b0114760406b812e01aa053c441047500360118aea8007000c00640a3800606a2002c0030009027e001814e813b000c34a40478006011a03fc003029901ce001814080df000c09f400180060002009c003002501ae0018164809301fc008800b009613d477d401180fe00448a88edc80230044719807f00e602d2008c07f00d600ac0088edd005e021c0388b851952012475681fd00dd0126024801180d6004403f406b80fe027c001809d06e200a40358012813f0274033803e813b3b748a8807fa6ee3b3a008c1ad035600ac03f80108137044c10a40938712028a046c02701bd0226016811481070c0c254407b807600aa039c07315323b72039c003005e021c000805880e3000c05c406f80060ec40d487071b961c6c1e586291ffd01ae00c8af2809302d476e401183b63afa001c06b0005002617b802a80070044001804b0092454404e400380120094037804922a20044004865500120044001804922a203ec8d0846500662b92037c04922a200440384049801200cc008804901f20c9c008804901f23b041ed800880930044004804900de00cc0038eb100e6001c71280e5000e36f41718009000642c401281e315c901ce0038ea280df13fc0374071801200cc0ce404980e201ac0248073039a39ac01d8ed280e700440628ed280e33ad401d8e4d009313fc024406f809201bc00880be80df00441a8406b80660022024c0111d8a00248a8808c802300c4004c06b01c6)))) (q (q (ReplayFast.packedGroup 5 0x3601d802f001601f40064039800600ec775806d0386370c01c801725ea078c03e823700160544127802f02f2021a01cc00300262dfc775843903e62bac0118087007219c40f6821900ca082a01cc6270d4a01e401c837a8037004c01d801b03e6011c1728eb68037000c01d8eeb06fe328457584bb00862dfc00d80451d6d011e00180131dd6010c0f7404580260b9424a910d00521a140ab800a806f00ec6504021803200840028003007613dc5bf8eeb1d6e328416f9351008e005c57580258052008c012800b010e00dc09a4021803200ec27d804b00424dda00cc0191271010e3389005203a112c1d140198032009c01a800b15324c9200cc027005a2b4a009c043001600649c7803b26ea004a021c04300760d4a021c0191c3e009c54c8ace802700640098ea1007638da009c04322a2004c0438013001601c400c8e1f00b20202021c01901420ab421a803b00462b7a00cc01904bd00de1fb837c8033004400c802d9532004a00cc02d0032004402d802704d62bec39e8b04805b004400983a70b1a13e404c80108033000c1294013806a002a008d39d09f23adc0088013005601340ed401389f23adc00982e5009213f40638350802713e400981950715004e00881e909f22dfa008c00b002200ac009801909fe00bc0438037009200a40168ae305c60004020c3e11b7500de017808705ca00b60148ae30002326418f8b7a8033098c009c00b002200ac27c802f0052021c04f8aea8023004400183148023002c27f81ab005200bc04384f907622bac0298ec68017002c02a80030016004400c83b11cd6104c0138ad500ba014c72c4011803200dc00981250022016c0204011800600dc008801303fa049402d802d1f920c8c668402d801600dc0088013004e00b402d83b1008630fc0298b32808704940fe8cc100c209dc04a401380063cac120801309fe3c6405d826a806f00dc1608050806f000c01b8051008a0074021812500ae00b40308c3500020f72030c2e5039206ca02bc03700a2016c022802d00e230fa028c045001601c42094045801601142098001084d011601b84ff034a000412d4043803200de005805480232df400c800300162df45b6805b173a2e5c00880bb06190046005819316d9002e005803b1da9002e00584f700763b02005c00b00760044015400b800600ec76980610016007c045803b232a36f401b801f06da00ec05180ed0149002e008803b00560184001808b0076002c7694037810e2e9402b8ed680230ec4008803b035600dc0468ae4806f019c712809700890066008803b043a453a009c26b00230064009802b1d8201840018ea309fe) (ReplayFast.packedGroup 4 0xe0d58001800a00048a8800a80030014001800700760024043800100b1002605084348007001c01a80030826001404f80a300ea002471440078d1a000c0068005208a001c009400d824a09f2003c01f00760db400380330052093403791950055001e1c4802902d10016009800d003200ec763800700f600145bd82050006004c01d8ec51d5e003c8bf826d25462b8c0128029004636ec0058077010d003e00982e505c601047674007801a031400c803b001a017c01d800f0016001c01f803b00c5001e95f8013007600a40198ae31a4a005c0f18015000e484c16d90271b75003e01d8ec7001e000c009803b15322b8c1d88ecf020e0b9486a803d16f5003e009803b15322b8c1b78ec722123b245d2804f010e3b3403f80cb02aa35aa006c019007613dc27d804b004200ac006837f15d6003c0018013003200ec27d804b09ee0084015801b26ee3bac006837f15d600a400582c306de328421c81bb00fe0f7c0368b7f0386370c017820103ee00dc01c848b207e48ea01cc00300763adc5108a231dd62724246803921f2082a01cc03b00960bc417785c903ba272c9b389a90bb60aa439691ed138100de0018448805f000c01d8eeb194210e422489ae801b00ec0068087005e002c0148aeb006e000401c402f80760dbc03f80391941)) (q (ReplayFast.packedGroup 3 0x6c48d1400d89fe0002001c0050002000c01a845b0015000e0068005006a002c54c80050002000c01a800b09fa009c0188011001e0f040af82f8801f2a9c0428b38801b0014006803500162a640078011800a000401a800b09fa009c27f80110b1d003e0008013000e001401a800b153200740388061010500360028001001a00d40188027001613fc54c8a470372293a006c0070002003413b800e80230214590400f800200240028027006a002c27f8a99152e1cf4544400d8002004c00380050012003401381fd09fe330401a800b1532030c5a9815f1649003627e80008013001402d8000800f0494002c0110001) (q (ReplayFast.packedGroup 2 0x4433f865d0396088c00483ab002e0064098813700e22c6200cc001000a005c27c847c802f00b40024009800a002401a800b004e030c54c8b508023002400180070026001401a800b004e004200ac013000e000c0028009006a002c013866f201600463868a99011d003e00280010026001c0e381c5035e) (ReplayFast.packedGroup 1 0x5006a002c54c8001000e00140018009053213e40138b4a8013000c002800700260004006800f006a002c0ed8027002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33220 : (runProg 6 (evenMask 217) (s33220,get4 s33220 0) p33220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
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
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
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
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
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
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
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
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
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
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h74 h83 h85 h89 h110 h111 h115 h116 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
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
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s33220 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4278,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,Z6317,Z1103,Z1103⟩,⟨(R u111 Z2021 111),(R Z7103 u83 83),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z3250,Z7457,Z3250,Z3250⟩⟩,⟨⟨Z277,Z4490,Z277,Z277⟩,⟨Z1348,(R Z6750 u74 74),Z1348,Z1348⟩,⟨(R u48 Z2249 48),(R (R Z7203 u74 74) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3557,Z7545,Z3557,Z3557⟩⟩,⟨⟨Z522,Z4680,Z522,Z522⟩,⟨(R u32 Z1522 32),(R Z6825 u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u116 Z2671 116),Z7303,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3830,(R Z7629 u83 83),Z3830,Z3830⟩⟩,⟨⟨Z724,Z5072,Z724,Z724⟩,⟨(R Z1759 u114 114),(R Z6967 u83 83),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2997 u114 114),Z7376,(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z4080,(R Z7716 u89 89),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4346,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1160,(R (R Z6429 u83 83) u118 118),Z1160,Z1160⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7123 u89 89) u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3339,(R (R Z7490 u83 83) u89 89),Z3339,Z3339⟩⟩,⟨⟨Z300,Z4538,Z300,Z300⟩,⟨Z1385,(R Z6768 u89 89),Z1385,Z1385⟩,⟨(R Z2319 u47 47),(R (R (R Z7222 u74 74) u83 83) u118 118),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3619,(R (R Z7568 u83 83) u85 85),Z3619,Z3619⟩⟩,⟨⟨(R Z563 u67 67),Z4735,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1560 96),Z6845,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2749,(R (R Z7320 u83 83) u85 85),Z2749,Z2749⟩,⟨Z3873,(R Z7648 u85 85),Z3873,Z3873⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5237,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1825,Z7018,Z1825,Z1825⟩,⟨(R Z3050 u115 115),(R Z7398 u83 83),(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z4118,Z7741,Z4118,Z4118⟩⟩⟩,⟨⟨⟨Z161,Z4400,Z161,Z161⟩,⟨(R u32 Z1210 32),(R Z6609 u118 118),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2156,Z7145,Z2156,Z2156⟩,⟨Z3445,(R Z7509 u85 85),Z3445,Z3445⟩⟩,⟨⟨(R Z349 u67 67),Z4594,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1430 32),Z6786,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2360 48),(R (R (R Z7243 u74 74) u89 89) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3680,(R Z7588 u83 83),Z3680,Z3680⟩⟩,⟨⟨Z634,Z4782,Z634,Z634⟩,⟨(R u96 Z1603 96),Z6865,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2833,(R (R Z7338 u85 85) u118 118),Z2833,Z2833⟩,⟨Z3978,(R (R Z7668 u85 85) u118 118),Z3978,Z3978⟩⟩,⟨⟨(R Z934 u114 114),Z5673,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1918,Z7060,Z1918,Z1918⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7416 u83 83),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,⟨Z4178,Z7775,Z4178,Z4178⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4450,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1247 96),Z6733,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2212 u47 47),(R (R Z7177 u74 74) u89 89),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3503,Z7527,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z443 65),Z4646,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1478,(R (R Z6807 u83 83) u89 89),Z1478,Z1478⟩,⟨(R u48 Z2464 48),(R Z7275 u74 74),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3741,(R (R Z7607 u83 83) u118 118),Z3741,Z3741⟩⟩,⟨⟨Z665,Z4926,Z665,Z665⟩,⟨(R u96 Z1644 96),(R (R Z6904 u74 74) u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2933 113),(R Z7357 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4030,(R Z7696 u89 89),Z4030,Z4030⟩⟩,⟨⟨(R u116 Z1030 116),(R Z6119 u83 83),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R Z7082 u83 83),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨Z3182,(R Z7435 u89 89),Z3182,Z3182⟩,⟨Z4224,(R Z7810 u118 118),Z4224,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4294,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1121,Z6361,Z1121,Z1121⟩,⟨(R u48 Z2032 48),(R (R Z7107 u85 85) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u111 Z3254 111),Z7466,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z284,Z4498,Z284,Z284⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6754 u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2261 48),(R Z7207 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3566,Z7550,Z3566,Z3566⟩⟩,⟨⟨Z539,Z4690,Z539,Z539⟩,⟨(R u32 Z1532 32),(R Z6830 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7307 u83 83),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3854,(R (R Z7633 u85 85) u89 89),Z3854,Z3854⟩⟩,⟨⟨(R Z748 u47 47),Z5163,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1765,(R Z6975 u85 85),Z1765,Z1765⟩,⟨Z3009,Z7381,Z3009,Z3009⟩,⟨Z4090,(R (R Z7726 u89 89) u118 118),Z4090,Z4090⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4362,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1173,(R Z6453 u85 85),Z1173,Z1173⟩,⟨Z2130,Z7128,Z2130,Z2130⟩,⟨Z3380,(R Z7494 u83 83),Z3380,Z3380⟩⟩,⟨⟨(R u3 Z317 3),Z4554,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z6774 u118 118),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u111 Z2335 111),(R (R Z7226 u74 74) u83 83),(R u111 Z2335 111),(R u111 Z2335 111)⟩,⟨Z3644,(R (R (R Z7573 u83 83) u85 85) u118 118),Z3644,Z3644⟩⟩,⟨⟨Z588,Z4740,Z588,Z588⟩,⟨(R u32 Z1575 32),Z6849,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2754,(R Z7324 u83 83),Z2754,Z2754⟩,⟨Z3877,(R Z7652 u85 85),Z3877,Z3877⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5383,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1848,(R (R Z7042 u74 74) u89 89),Z1848,Z1848⟩,⟨(R Z3077 u52 52),Z7402,(R Z3077 u52 52),(R Z3077 u52 52)⟩,⟨Z4130,(R Z7749 u118 118),Z4130,Z4130⟩⟩⟩,⟨⟨⟨Z181,Z4410,Z181,Z181⟩,⟨(R u32 Z1218 32),Z6716,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2184 u74 74) u108 108) u110 110),Z7151,(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z2184 u74 74) u108 108) u110 110)⟩,⟨Z3451,(R Z7513 u89 89),Z3451,Z3451⟩⟩,⟨⟨Z374,Z4606,Z374,Z374⟩,⟨(R u96 Z1444 96),Z6791,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2364 48),(R Z7250 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3699,(R Z7593 u83 83),Z3699,Z3699⟩⟩,⟨⟨Z645,Z4910,Z645,Z645⟩,⟨(R u96 Z1607 96),(R Z6875 u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2838 u115 115),(R Z7342 u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3990,(R Z7672 u85 85),Z3990,Z3990⟩⟩,⟨⟨(R u3 Z953 3),Z5797,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1923,Z7066,Z1923,Z1923⟩,⟨Z3140,(R Z7421 u83 83),Z3140,Z3140⟩,⟨Z4194,Z7781,Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4460,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6737 u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u111 Z2228 111),(R (R Z7183 u74 74) u118 118),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3517,Z7531,Z3517,Z3517⟩⟩,⟨⟨Z471,Z4656,Z471,Z471⟩,⟨Z1486,(R Z6811 u83 83),Z1486,Z1486⟩,⟨(R u113 Z2515 113),(R Z7287 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3760,(R Z7611 u83 83),Z3760,Z3760⟩⟩,⟨⟨Z671,Z4971,Z671,Z671⟩,⟨(R u96 Z1652 96),(R Z6946 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2959,Z7361,Z2959,Z2959⟩,⟨Z4050,(R Z7701 u89 89),Z4050,Z4050⟩⟩,⟨⟨(R Z1036 u83 83),Z6153,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1990,Z7086,Z1990,Z1990⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z7441 u89 89),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩,⟨Z4232,(R Z7824 u118 118),Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1143 u85 85) u118 118),(R Z6381 u118 118),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u48 Z2041 48),(R Z7111 u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3259 u128 128),Z7473,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z289,Z4514,Z289,Z289⟩,⟨Z1362,(R Z6760 u74 74),Z1362,Z1362⟩,⟨Z2303,(R Z7212 u74 74),Z2303,Z2303⟩,⟨Z3591,(R Z7559 u118 118),Z3591,Z3591⟩⟩,⟨⟨Z545,Z4708,Z545,Z545⟩,⟨(R u96 Z1546 96),(R Z6836 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7311,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3862,(R (R (R Z7638 u85 85) u89 89) u118 118),Z3862,Z3862⟩⟩,⟨⟨Z764,Z5198,Z764,Z764⟩,⟨(R (R Z1786 u33 33) u51 51),Z6992,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7390 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4098,(R Z7732 u89 89),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4378,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R (R Z1196 u83 83) u85 85),(R (R Z6473 u85 85) u118 118),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2135,Z7134,Z2135,Z2135⟩,⟨Z3397,(R Z7499 u83 83),Z3397,Z3397⟩⟩,⟨⟨Z330,Z4562,Z330,Z330⟩,⟨Z1413,Z6778,Z1413,Z1413⟩,⟨Z2340,(R (R Z7231 u74 74) u85 85),Z2340,Z2340⟩,⟨Z3660,(R (R Z7579 u83 83) u89 89),Z3660,Z3660⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4768,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1579 32),Z6854,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2797,(R Z7329 u83 83),Z2797,Z2797⟩,⟨Z3881,(R Z7657 u85 85),Z3881,Z3881⟩⟩,⟨⟨(R u50 Z898 50),Z5537,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1871,(R Z7050 u74 74),Z1871,Z1871⟩,⟨(R u116 Z3093 116),Z7408,(R u116 Z3093 116),(R u116 Z3093 116)⟩,⟨Z4146,Z7753,Z4146,Z4146⟩⟩⟩,⟨⟨⟨Z186,Z4426,Z186,Z186⟩,⟨(R u96 Z1232 96),Z6722,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R Z7163 u118 118),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,⟨Z3462,(R Z7518 u89 89),Z3462,Z3462⟩⟩,⟨⟨Z379,Z4624,Z379,Z379⟩,⟨(R u96 Z1451 96),(R Z6795 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z7258 u74 74),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨Z3706,(R Z7597 u83 83),Z3706,Z3706⟩⟩,⟨⟨Z650,Z4915,Z650,Z650⟩,⟨(R u32 Z1630 32),Z6880,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2865 u52 52),(R Z7346 u89 89),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z4006,(R Z7685 u85 85),Z4006,Z4006⟩⟩,⟨⟨Z992,(R Z6053 u85 85),Z992,Z992⟩,⟨Z1934,(R Z7070 u85 85),Z1934,Z1934⟩,⟨Z3153,(R Z7425 u85 85),Z3153,Z3153⟩,⟨Z4202,(R Z7790 u118 118),Z4202,Z4202⟩⟩⟩,⟨⟨⟨Z263,Z4468,Z263,Z263⟩,⟨Z1312,Z6741,Z1312,Z1312⟩,⟨(R u111 Z2232 111),(R (R Z7189 u74 74) u83 83),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3524,Z7536,Z3524,Z3524⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4664,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1508,(R Z6816 u83 83),Z1508,Z1508⟩,⟨(R u113 Z2519 113),(R Z7294 u83 83),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3820,(R Z7616 u83 83),Z3820,Z3820⟩⟩,⟨⟨Z694,Z5057,Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6954 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2965,Z7367,Z2965,Z2965⟩,⟨Z4058,(R Z7705 u89 89),Z4058,Z4058⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z6245 u85 85),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z2002 u47 47),Z7092,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z3211,Z7445,Z3211,Z3211⟩,⟨Z4242,(R Z7847 u118 118),Z4242,Z4242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4330,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,Z6397,Z1148,Z1148⟩,⟨(R u48 Z2050 48),(R Z7117 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7484,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z294,Z4530,Z294,Z294⟩,⟨Z1375,Z6764,Z1375,Z1375⟩,⟨Z2314,(R (R Z7217 u74 74) u83 83),Z2314,Z2314⟩,⟨Z3615,Z7563,Z3615,Z3615⟩⟩,⟨⟨Z557,Z4726,Z557,Z557⟩,⟨(R u96 Z1556 96),Z6840,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2731 u85 85) u118 118),Z7316,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3869,(R Z7643 u85 85),Z3869,Z3869⟩⟩,⟨⟨(R u111 Z768 111),Z5208,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7004 u118 118),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z3044,Z7394,Z3044,Z3044⟩,⟨Z4106,Z7737,Z4106,Z4106⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z4392,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨Z1201,(R Z6525 u89 89),Z1201,Z1201⟩,⟨Z2145,Z7141,Z2145,Z2145⟩,⟨Z3432,(R Z7503 u85 85),Z3432,Z3432⟩⟩,⟨⟨Z340,Z4574,Z340,Z340⟩,⟨(R u32 Z1420 32),(R Z6782 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2350 48),(R (R Z7237 u74 74) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3666,(R (R Z7584 u83 83) u89 89),Z3666,Z3666⟩⟩,⟨⟨Z618,Z4773,Z618,Z618⟩,⟨(R u96 Z1599 96),Z6860,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2821,(R Z7333 u85 85),Z2821,Z2821⟩,⟨Z3885,(R (R Z7662 u85 85) u118 118),Z3885,Z3885⟩⟩,⟨⟨Z930,Z5658,Z930,Z930⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7056 u85 85),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z3109,(R (R Z7412 u83 83) u89 89),Z3109,Z3109⟩,⟨Z4162,Z7769,Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4442,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1241 96),Z6727,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2203,Z7168,Z2203,Z2203⟩,⟨Z3467,Z7522,Z3467,Z3467⟩⟩,⟨⟨Z391,Z4632,Z391,Z391⟩,⟨(R u96 Z1458 96),(R Z6801 u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R (R Z7267 u74 74) u118 118),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3721,(R Z7602 u83 83),Z3721,Z3721⟩⟩,⟨⟨Z654,Z4921,Z654,Z654⟩,⟨(R u32 Z1637 32),(R Z6888 u83 83),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u113 Z2921 113),(R Z7351 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4020,(R (R Z7692 u89 89) u118 118),Z4020,Z4020⟩⟩,⟨⟨(R Z1015 u52 52),Z6085,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z7077 u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨Z3163,(R Z7430 u85 85),Z3163,Z3163⟩,⟨Z4214,Z7796,Z4214,Z4214⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4482,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1316,Z6746,Z1316,Z1316⟩,⟨(R Z2239 u108 108),(R Z7198 u74 74),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3533,(R Z7541 u118 118),Z3533,Z3533⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4672,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6820 u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7298,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3825,(R (R Z7625 u83 83) u118 118),Z3825,Z3825⟩⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z5065,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R u50 Z1729 50),(R (R Z6960 u83 83) u89 89),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2991,(R Z7372 u118 118),Z2991,Z2991⟩,⟨Z4068,(R Z7710 u89 89),Z4068,Z4068⟩⟩,⟨⟨Z1099,Z6287,Z1099,Z1099⟩,⟨(R u111 Z2017 111),(R Z7098 u83 83),(R u111 Z2017 111),(R u111 Z2017 111)⟩,⟨(R Z3235 u47 47),Z7452,(R Z3235 u47 47),(R Z3235 u47 47)⟩,Z4262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4282,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1104,(R Z6349 u83 83),Z1104,Z1104⟩,⟨Z2022,(R Z7104 u83 83),Z2022,Z2022⟩,⟨(R u111 Z3251 111),Z7458,(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩,⟨⟨Z281,Z4492,Z281,Z281⟩,⟨Z1351,(R (R Z6751 u74 74) u83 83),Z1351,Z1351⟩,⟨(R u48 Z2253 48),(R (R Z7204 u74 74) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3559,(R Z7547 u118 118),Z3559,Z3559⟩⟩,⟨⟨(R u3 Z529 3),Z4682,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u32 Z1523 32),(R Z6827 u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u116 Z2672 116),Z7304,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3831,(R Z7630 u83 83),Z3831,Z3831⟩⟩,⟨⟨Z735,Z5127,Z735,Z735⟩,⟨(R Z1761 u114 114),(R Z6969 u83 83),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2999,(R Z7378 u118 118),Z2999,Z2999⟩,⟨Z4082,(R Z7717 u89 89),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4350,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1161,(R (R Z6431 u83 83) u118 118),Z1161,Z1161⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7124 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3372,(R Z7491 u83 83),Z3372,Z3372⟩⟩,⟨⟨Z308,Z4542,Z308,Z308⟩,⟨Z1396,Z6769,Z1396,Z1396⟩,⟨(R u111 Z2332 111),(R (R Z7223 u74 74) u83 83),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3620,(R (R Z7569 u83 83) u85 85),Z3620,Z3620⟩⟩,⟨⟨(R Z564 u67 67),Z4736,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1561 96),Z6846,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2750,(R (R Z7321 u83 83) u89 89),Z2750,Z2750⟩,⟨Z3874,(R Z7649 u85 85),Z3874,Z3874⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5239,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1843 u52 52),(R Z7027 u118 118),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z3051 u115 115),(R Z7399 u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z4122,(R Z7743 u118 118),Z4122,Z4122⟩⟩⟩,⟨⟨⟨Z178,Z4402,Z178,Z178⟩,⟨(R u32 Z1212 32),Z6713,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2159,(R Z7147 u118 118),Z2159,Z2159⟩,⟨Z3446,(R Z7510 u85 85),Z3446,Z3446⟩⟩,⟨⟨(R Z351 u67 67),Z4596,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1431 32),(R Z6788 u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2361 48),(R (R Z7244 u74 74) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3682,(R Z7589 u83 83),Z3682,Z3682⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4904,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),Z6866,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2834 u115 115),(R Z7339 u85 85),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3982,(R Z7669 u85 85),Z3982,Z3982⟩⟩,⟨⟨Z941,Z5721,Z941,Z941⟩,⟨Z1919,Z7061,Z1919,Z1919⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7418 u83 83) u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,⟨Z4182,Z7778,Z4182,Z4182⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4452,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1250,Z6734,Z1250,Z1250⟩,⟨(R Z2214 u47 47),(R Z7178 u74 74),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3510,Z7528,Z3510,Z3510⟩⟩,⟨⟨(R u65 Z447 65),Z4650,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1483,(R Z6808 u83 83),Z1483,Z1483⟩,⟨(R u48 Z2467 48),(R (R Z7283 u74 74) u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3756,(R Z7608 u83 83),Z3756,Z3756⟩⟩,⟨⟨Z666,Z4927,Z666,Z666⟩,⟨(R u96 Z1645 96),(R Z6919 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2936 113),Z7358,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z4032,(R Z7697 u89 89),Z4032,Z4032⟩⟩,⟨⟨(R u116 Z1031 116),(R Z6121 u85 85),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1977,(R Z7083 u85 85),Z1977,Z1977⟩,⟨Z3184,(R Z7436 u89 89),Z3184,Z3184⟩,⟨Z4226,Z7813,Z4226,Z4226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4298,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1133,Z6365,Z1133,Z1133⟩,⟨(R u48 Z2035 48),(R Z7108 u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3255,Z7467,Z3255,Z3255⟩⟩,⟨⟨Z286,Z4502,Z286,Z286⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z6755 u74 74),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2295,(R Z7208 u74 74),Z2295,Z2295⟩,⟨Z3572,Z7551,Z3572,Z3572⟩⟩,⟨⟨Z541,Z4692,Z541,Z541⟩,⟨(R u32 Z1533 32),(R Z6831 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z7308 u85 85),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3859,(R (R Z7634 u85 85) u89 89),Z3859,Z3859⟩⟩,⟨⟨(R Z749 u47 47),Z5176,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1770,(R Z6978 u85 85),Z1770,Z1770⟩,⟨Z3018,Z7382,Z3018,Z3018⟩,⟨Z4092,(R Z7727 u89 89),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4366,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1184,(R Z6457 u85 85),Z1184,Z1184⟩,⟨Z2131,Z7130,Z2131,Z2131⟩,⟨Z3392,(R (R Z7496 u83 83) u118 118),Z3392,Z3392⟩⟩,⟨⟨Z320,Z4556,Z320,Z320⟩,⟨(R (R Z1410 u83 83) u89 89),Z6775,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u111 Z2336 111),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3654,(R (R Z7574 u83 83) u85 85),Z3654,Z3654⟩⟩,⟨⟨Z590,Z4743,Z590,Z590⟩,⟨(R u32 Z1576 32),(R Z6851 u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2787,(R Z7325 u83 83),Z2787,Z2787⟩,⟨Z3878,(R Z7653 u85 85),Z3878,Z3878⟩⟩,⟨⟨Z883,Z5432,Z883,Z883⟩,⟨(R u116 Z1854 116),(R Z7044 u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z3078 u52 52),Z7403,(R Z3078 u52 52),(R Z3078 u52 52)⟩,⟨Z4134,Z7750,Z4134,Z4134⟩⟩⟩,⟨⟨⟨Z183,Z4414,Z183,Z183⟩,⟨(R u32 Z1219 32),(R Z6718 u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R Z7153 u118 118),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨Z3452,(R Z7514 u89 89),Z3452,Z3452⟩⟩,⟨⟨Z375,Z4614,Z375,Z375⟩,⟨(R u96 Z1445 96),Z6792,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 (R u111 Z2428 111) 112),(R (R Z7252 u74 74) u118 118),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3701,(R Z7594 u83 83),Z3701,Z3701⟩⟩,⟨⟨Z646,Z4911,Z646,Z646⟩,⟨(R u96 Z1608 96),(R Z6876 u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2839 u115 115),(R Z7343 u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3994,(R (R Z7678 u85 85) u118 118),Z3994,Z3994⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5800,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1924,Z7067,Z1924,Z1924⟩,⟨Z3141,(R Z7422 u83 83),Z3141,Z3141⟩,⟨Z4196,(R Z7787 u118 118),Z4196,Z4196⟩⟩⟩,⟨⟨⟨Z247,Z4462,Z247,Z247⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6738,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2229,(R Z7184 u74 74),Z2229,Z2229⟩,⟨Z3519,Z7532,Z3519,Z3519⟩⟩,⟨⟨Z472,Z4658,Z472,Z472⟩,⟨Z1489,(R (R Z6813 u83 83) u118 118),Z1489,Z1489⟩,⟨(R u113 Z2516 113),(R Z7288 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3761,(R (R Z7613 u83 83) u118 118),Z3761,Z3761⟩⟩,⟨⟨Z676,Z4979,Z676,Z676⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6949,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2962,Z7363,Z2962,Z2962⟩,⟨Z4052,(R Z7702 u89 89),Z4052,Z4052⟩⟩,⟨⟨Z1044,(R Z6177 u74 74),Z1044,Z1044⟩,⟨Z1993,Z7087,Z1993,Z1993⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7442 u89 89),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,⟨Z4234,Z7828,Z4234,Z4234⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4322,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1144 u85 85) u118 118),Z6385,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u48 Z2044 48),(R (R Z7113 u85 85) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7480 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z291,Z4522,Z291,Z291⟩,⟨Z1364,(R Z6761 u74 74),Z1364,Z1364⟩,⟨Z2304,(R Z7214 u74 74),Z2304,Z2304⟩,⟨Z3595,(R Z7560 u118 118),Z3595,Z3595⟩⟩,⟨⟨Z548,Z4714,Z548,Z548⟩,⟨(R u96 Z1547 96),(R Z6837 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2718 113),Z7312,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3864,(R (R Z7639 u85 85) u89 89),Z3864,Z3864⟩⟩,⟨⟨(R u111 Z765 111),Z5200,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1796,(R Z6996 u118 118),Z1796,Z1796⟩,⟨Z3031,(R Z7391 u118 118),Z3031,Z3031⟩,⟨Z4100,Z7733,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4382,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R (R Z1197 u83 83) u85 85),(R Z6481 u85 85),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2136,Z7136,Z2136,Z2136⟩,⟨Z3412,(R Z7500 u83 83),Z3412,Z3412⟩⟩,⟨⟨Z334,Z4566,Z334,Z334⟩,⟨(R u32 Z1414 32),Z6779,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2341,(R (R (R Z7233 u74 74) u85 85) u118 118),Z2341,Z2341⟩,⟨Z3661,(R (R Z7580 u83 83) u89 89),Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4769,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1580 32),Z6855,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2807,(R Z7330 u83 83),Z2807,Z2807⟩,⟨Z3882,(R Z7658 u85 85),Z3882,Z3882⟩⟩,⟨⟨(R u50 Z901 50),Z5592,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1873,Z7053,Z1873,Z1873⟩,⟨(R (R Z3101 u108 108) u128 128),Z7409,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,⟨Z4150,(R Z7759 u118 118),Z4150,Z4150⟩⟩⟩,⟨⟨⟨Z187,Z4430,Z187,Z187⟩,⟨(R u96 Z1235 96),Z6723,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2189,(R Z7164 u118 118),Z2189,Z2189⟩,⟨Z3463,(R Z7519 u89 89),Z3463,Z3463⟩⟩,⟨⟨Z380,Z4626,Z380,Z380⟩,⟨(R u96 Z1452 96),Z6796,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 (R u111 Z2432 111) 112),(R (R Z7260 u74 74) u118 118),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3707,(R Z7598 u83 83),Z3707,Z3707⟩⟩,⟨⟨Z651,Z4916,Z651,Z651⟩,⟨(R u32 Z1631 32),Z6882,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R Z2866 u52 52),(R (R Z7348 u89 89) u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z4010,(R Z7688 u89 89),Z4010,Z4010⟩⟩,⟨⟨Z1010,Z6061,Z1010,Z1010⟩,⟨Z1941,Z7073,Z1941,Z1941⟩,⟨Z3156,(R Z7426 u85 85),Z3156,Z3156⟩,⟨Z4206,Z7791,Z4206,Z4206⟩⟩⟩,⟨⟨⟨Z267,Z4470,Z267,Z267⟩,⟨Z1313,(R Z6743 u118 118),Z1313,Z1313⟩,⟨(R u111 Z2233 111),(R (R Z7190 u74 74) u85 85),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3525,Z7537,Z3525,Z3525⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4666,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6817 u83 83),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7295 u85 85),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3822,(R Z7617 u83 83),Z3822,Z3822⟩⟩,⟨⟨Z695,Z5058,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6955,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2984,Z7368,Z2984,Z2984⟩,⟨Z4062,(R (R Z7707 u89 89) u118 118),Z4062,Z4062⟩⟩,⟨⟨Z1095,Z6257,Z1095,Z1095⟩,⟨(R u111 Z2014 111),Z7094,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z3222,Z7446,Z3222,Z3222⟩,⟨Z4246,Z7852,Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4334,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1149,(R (R Z6401 u83 83) u85 85),Z1149,Z1149⟩,⟨Z2083,(R Z7118 u89 89),Z2083,Z2083⟩,⟨Z3328,Z7485,Z3328,Z3328⟩⟩,⟨⟨Z295,Z4532,Z295,Z295⟩,⟨Z1376,Z6765,Z1376,Z1376⟩,⟨Z2315,(R (R Z7218 u74 74) u83 83),Z2315,Z2315⟩,⟨Z3616,Z7565,Z3616,Z3616⟩⟩,⟨⟨(R Z559 u67 67),Z4730,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1557 96),Z6841,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u50 Z2746 50),Z7317,(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3870,(R Z7644 u85 85),Z3870,Z3870⟩⟩,⟨⟨(R u111 Z769 111),Z5222,(R u111 Z769 111),(R u111 Z769 111)⟩,⟨(R (R Z1817 u67 67) u115 115),Z7006,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R Z3046 u115 115),Z7395,(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z4110,Z7738,Z4110,Z4110⟩⟩⟩,⟨⟨⟨Z158,Z4394,Z158,Z158⟩,⟨(R u32 Z1203 32),Z6569,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2146,Z7142,Z2146,Z2146⟩,⟨Z3434,(R Z7505 u85 85),Z3434,Z3434⟩⟩,⟨⟨Z346,Z4582,Z346,Z346⟩,⟨(R u32 Z1424 32),Z6783,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2351 48),(R (R Z7239 u74 74) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3668,(R (R Z7585 u83 83) u89 89),Z3668,Z3668⟩⟩,⟨⟨Z621,Z4777,Z621,Z621⟩,⟨(R u96 Z1600 96),Z6861,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2822,(R Z7334 u85 85),Z2822,Z2822⟩,⟨Z3886,(R Z7663 u85 85),Z3886,Z3886⟩⟩,⟨⟨(R Z931 u114 114),Z5659,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1900,(R Z7057 u89 89),Z1900,Z1900⟩,⟨Z3115,(R Z7413 u83 83),Z3115,Z3115⟩,⟨Z4166,(R Z7771 u118 118),Z4166,Z4166⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4444,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1242 96),Z6730,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2204,Z7169,Z2204,Z2204⟩,⟨Z3488,Z7523,Z3488,Z3488⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4634,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1466,Z6803,Z1466,Z1466⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z7270 u74 74),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3733,(R Z7603 u83 83),Z3733,Z3733⟩⟩,⟨⟨Z656,Z4922,Z656,Z656⟩,⟨(R u32 Z1639 32),(R Z6889 u85 85),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 Z2924 113),Z7353,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z4022,(R Z7693 u89 89),Z4022,Z4022⟩⟩,⟨⟨Z1027,Z6113,Z1027,Z1027⟩,⟨(R (R Z1972 u104 104) u110 110),Z7078,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3179,(R Z7432 u85 85),Z3179,Z3179⟩,⟨Z4216,Z7799,Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4484,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1317,Z6747,Z1317,Z1317⟩,⟨(R u48 Z2243 48),(R Z7199 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3536,Z7542,Z3536,Z3536⟩⟩,⟨⟨Z512,Z4674,Z512,Z512⟩,⟨Z1519,(R Z6821 u85 85),Z1519,Z1519⟩,⟨(R u50 (R u49 Z2530 49) 50),Z7299,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3826,(R (R Z7626 u83 83) u118 118),Z3826,Z3826⟩⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z5067,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6961 u83 83),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R Z2993 u114 114),Z7373,(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z4070,(R Z7711 u89 89),Z4070,Z4070⟩⟩,⟨⟨Z1100,Z6293,Z1100,Z1100⟩,⟨(R u111 Z2018 111),(R Z7099 u83 83),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R Z3236 u47 47),Z7453,(R Z3236 u47 47),(R Z3236 u47 47)⟩,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4288,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,(R Z6353 u85 85),Z1105,Z1105⟩,⟨(R u111 Z2023 111),(R Z7105 u83 83),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z3252,Z7459,Z3252,Z3252⟩⟩,⟨⟨Z282,Z4494,Z282,Z282⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z6752 u74 74) u85 85),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2254 48),(R Z7205 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3560,Z7548,Z3560,Z3560⟩⟩,⟨⟨(R u3 Z530 3),Z4684,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u32 Z1530 32),(R Z6828 u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u116 Z2673 116),Z7305,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3832,(R Z7631 u83 83),Z3832,Z3832⟩⟩,⟨⟨(R Z746 u47 47),Z5143,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R Z1762 u114 114),(R Z6970 u83 83),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z3005,Z7379,Z3005,Z3005⟩,⟨Z4086,(R (R Z7724 u89 89) u118 118),Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4354,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1164,(R Z6433 u83 83),Z1164,Z1164⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7125 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3375,(R Z7492 u83 83),Z3375,Z3375⟩⟩,⟨⟨Z309,Z4546,Z309,Z309⟩,⟨Z1405,Z6770,Z1405,Z1405⟩,⟨(R u111 Z2333 111),(R (R Z7224 u74 74) u83 83),(R u111 Z2333 111),(R u111 Z2333 111)⟩,⟨Z3639,(R (R Z7570 u83 83) u85 85),Z3639,Z3639⟩⟩,⟨⟨Z565,Z4737,Z565,Z565⟩,⟨Z1572,Z6847,Z1572,Z1572⟩,⟨(R u50 Z2752 50),(R Z7322 u83 83),(R u50 Z2752 50),(R u50 Z2752 50)⟩,⟨Z3875,(R Z7650 u85 85),Z3875,Z3875⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5241,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1844 u52 52),Z7031,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z3052,(R Z7400 u89 89),Z3052,Z3052⟩,⟨Z4124,Z7746,Z4124,Z4124⟩⟩⟩,⟨⟨⟨Z179,Z4404,Z179,Z179⟩,⟨(R u32 Z1215 32),(R Z6714 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2170,Z7148,Z2170,Z2170⟩,⟨Z3447,(R Z7511 u85 85),Z3447,Z3447⟩⟩,⟨⟨(R Z352 u67 67),Z4598,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1432 32),Z6789,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2362 48),(R (R Z7245 u74 74) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3683,(R Z7590 u83 83),Z3683,Z3683⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4906,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1605 96),Z6867,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2835 u115 115),(R Z7340 u85 85),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3984,(R Z7670 u85 85),Z3984,Z3984⟩⟩,⟨⟨(R u3 Z942 3),Z5723,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1920,(R Z7063 u118 118),Z1920,Z1920⟩,⟨Z3134,(R Z7419 u83 83),Z3134,Z3134⟩,⟨Z4186,Z7779,Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4454,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1255,(R Z6735 u83 83),Z1255,Z1255⟩,⟨(R u111 Z2226 111),(R Z7179 u74 74),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3514,Z7529,Z3514,Z3514⟩⟩,⟨⟨(R u65 Z450 65),Z4652,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1484,(R Z6809 u83 83),Z1484,Z1484⟩,⟨(R u48 Z2469 48),(R (R Z7284 u74 74) u118 118),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3758,(R Z7609 u83 83),Z3758,Z3758⟩⟩,⟨⟨Z669,Z4929,Z669,Z669⟩,⟨(R u96 Z1648 96),Z6923,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2946,Z7359,Z2946,Z2946⟩,⟨Z4034,(R Z7698 u89 89),Z4034,Z4034⟩⟩,⟨⟨(R u116 Z1034 116),Z6133,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1980,(R Z7084 u89 89),Z1980,Z1980⟩,⟨Z3191,(R Z7437 u89 89),Z3191,Z3191⟩,⟨Z4228,Z7814,Z4228,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4310,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1138,Z6367,Z1138,Z1138⟩,⟨(R u48 Z2038 48),(R Z7109 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u111 Z3256 111),(R Z7469 u118 118),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z287,Z4506,Z287,Z287⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z6756 u74 74),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2300,(R (R Z7210 u74 74) u118 118),Z2300,Z2300⟩,⟨Z3575,(R Z7557 u118 118),Z3575,Z3575⟩⟩,⟨⟨Z542,Z4702,Z542,Z542⟩,⟨(R u32 Z1534 32),(R Z6832 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7309 u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3860,(R (R Z7635 u85 85) u89 89),Z3860,Z3860⟩⟩,⟨⟨Z761,Z5194,Z761,Z761⟩,⟨(R u3 Z1774 3),(R Z6982 u89 89),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7388 u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z4094,(R Z7728 u89 89),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4370,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1194,(R Z6461 u85 85),Z1194,Z1194⟩,⟨Z2133,(R Z7132 u118 118),Z2133,Z2133⟩,⟨Z3394,(R Z7497 u83 83),Z3394,Z3394⟩⟩,⟨⟨Z328,Z4558,Z328,Z328⟩,⟨(R Z1411 u83 83),Z6776,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u111 Z2337 111),(R (R Z7228 u74 74) u85 85),(R u111 Z2337 111),(R u111 Z2337 111)⟩,⟨Z3656,(R (R Z7577 u83 83) u85 85),Z3656,Z3656⟩⟩,⟨⟨Z591,Z4746,Z591,Z591⟩,⟨(R u32 Z1577 32),Z6852,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2795,(R (R Z7327 u83 83) u118 118),Z2795,Z2795⟩,⟨Z3879,(R (R Z7655 u85 85) u118 118),Z3879,Z3879⟩⟩,⟨⟨Z894,Z5455,Z894,Z894⟩,⟨(R u116 Z1860 116),(R (R Z7048 u74 74) u118 118),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z3080 116),Z7404,(R u116 Z3080 116),(R u116 Z3080 116)⟩,⟨Z4138,Z7751,Z4138,Z4138⟩⟩⟩,⟨⟨⟨Z184,Z4418,Z184,Z184⟩,⟨(R u32 Z1221 32),(R Z6719 u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2186 u74 74) u108 108),Z7154,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3456,(R Z7515 u89 89),Z3456,Z3456⟩⟩,⟨⟨Z377,Z4618,Z377,Z377⟩,⟨(R u96 Z1446 96),(R Z6793 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z7253 u74 74),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3703,(R Z7595 u83 83),Z3703,Z3703⟩⟩,⟨⟨Z647,Z4912,Z647,Z647⟩,⟨Z1624,(R Z6877 u118 118),Z1624,Z1624⟩,⟨Z2840,(R Z7344 u89 89),Z2840,Z2840⟩,⟨Z3998,(R (R Z7681 u85 85) u118 118),Z3998,Z3998⟩⟩,⟨⟨Z989,Z6029,Z989,Z989⟩,⟨Z1930,Z7068,Z1930,Z1930⟩,⟨Z3147,(R (R Z7423 u85 85) u89 89),Z3147,Z3147⟩,⟨Z4198,(R Z7788 u118 118),Z4198,Z4198⟩⟩⟩,⟨⟨⟨Z261,Z4464,Z261,Z261⟩,⟨Z1307,Z6739,Z1307,Z1307⟩,⟨Z2230,(R Z7185 u74 74),Z2230,Z2230⟩,⟨Z3521,(R Z7534 u118 118),Z3521,Z3521⟩⟩,⟨⟨Z475,Z4660,Z475,Z475⟩,⟨Z1490,(R Z6814 u83 83),Z1490,Z1490⟩,⟨(R u113 Z2517 113),(R Z7290 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3763,(R Z7614 u83 83),Z3763,Z3763⟩⟩,⟨⟨Z677,Z4985,Z677,Z677⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6950,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u50 Z2963 50),(R Z7365 u118 118),(R u50 Z2963 50),(R u50 Z2963 50)⟩,⟨Z4054,(R Z7703 u89 89),Z4054,Z4054⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R Z6185 u74 74) u85 85),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1996,(R Z7090 u118 118),Z1996,Z1996⟩,⟨(R (R (R Z3208 u110 110) u118 118) u128 128),(R Z7443 u89 89),(R (R (R Z3208 u110 110) u118 118) u128 128),(R (R (R Z3208 u110 110) u118 118) u128 128)⟩,⟨Z4236,Z7832,Z4236,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4324,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z6389,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2047 48),(R Z7114 u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7482 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z292,Z4526,Z292,Z292⟩,⟨Z1371,(R Z6762 u74 74),Z1371,Z1371⟩,⟨Z2312,(R (R (R Z7215 u74 74) u83 83) u85 85),Z2312,Z2312⟩,⟨Z3613,Z7561,Z3613,Z3613⟩⟩,⟨⟨Z550,Z4718,Z550,Z550⟩,⟨(R u96 Z1548 96),(R Z6838 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u113 Z2719 113),Z7313,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3866,(R (R Z7640 u85 85) u89 89),Z3866,Z3866⟩⟩,⟨⟨(R u111 Z766 111),Z5202,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R Z1812 u115 115),Z7001,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z3032,Z7392,Z3032,Z3032⟩,⟨Z4102,Z7734,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4386,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R Z1198 u85 85),(R Z6497 u89 89),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2143,Z7138,Z2143,Z2143⟩,⟨Z3415,(R (R Z7501 u85 85) u89 89),Z3415,Z3415⟩⟩,⟨⟨Z335,Z4570,Z335,Z335⟩,⟨(R u32 Z1418 32),(R Z6780 u83 83),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2346 u110 110),(R (R Z7234 u74 74) u85 85),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3663,(R (R Z7581 u83 83) u89 89),Z3663,Z3663⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4770,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u32 Z1581 32),(R Z6858 u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7331 u83 83),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3883,(R Z7659 u85 85),Z3883,Z3883⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5597,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7054,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z3105,Z7410,Z3105,Z3105⟩,⟨Z4154,(R Z7760 u118 118),Z4154,Z4154⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4434,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1236 96),Z6724,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2191,(R Z7166 u118 118),Z2191,Z2191⟩,⟨Z3464,(R Z7520 u89 89),Z3464,Z3464⟩⟩,⟨⟨Z382,Z4628,Z382,Z382⟩,⟨(R u96 Z1456 96),Z6797,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z7262 u74 74),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3716,(R (R Z7600 u83 83) u118 118),Z3716,Z3716⟩⟩,⟨⟨Z652,Z4917,Z652,Z652⟩,⟨(R u32 Z1632 32),Z6883,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u116 Z2873 116),(R Z7349 u89 89),(R u116 Z2873 116),(R u116 Z2873 116)⟩,⟨Z4014,(R Z7689 u89 89),Z4014,Z4014⟩⟩,⟨⟨(R Z1011 u52 52),Z6065,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1950,Z7074,Z1950,Z1950⟩,⟨Z3157,(R Z7427 u85 85),Z3157,Z3157⟩,⟨Z4210,Z7792,Z4210,Z4210⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4474,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1314,Z6744,Z1314,Z1314⟩,⟨(R u111 Z2234 111),(R (R Z7191 u74 74) u89 89),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3527,Z7538,Z3527,Z3527⟩⟩,⟨⟨(R Z482 u9 9),Z4668,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z6818 u85 85) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7296 u89 89),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3823,(R (R Z7623 u83 83) u118 118),Z3823,Z3823⟩⟩,⟨⟨Z697,Z5059,Z697,Z697⟩,⟨Z1712,Z6956,Z1712,Z1712⟩,⟨Z2985,Z7369,Z2985,Z2985⟩,⟨Z4064,(R Z7708 u89 89),Z4064,Z4064⟩⟩,⟨⟨Z1096,Z6261,Z1096,Z1096⟩,⟨Z2015,(R (R Z7096 u83 83) u89 89),Z2015,Z2015⟩,⟨Z3233,(R Z7448 u118 118),Z3233,Z3233⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4338,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1151,(R Z6413 u83 83),Z1151,Z1151⟩,⟨Z2084,(R Z7119 u89 89),Z2084,Z2084⟩,⟨Z3333,Z7488,Z3333,Z3333⟩⟩,⟨⟨Z296,Z4534,Z296,Z296⟩,⟨Z1380,(R Z6766 u83 83),Z1380,Z1380⟩,⟨(R Z2316 u47 47),(R (R Z7219 u74 74) u83 83),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3617,Z7566,Z3617,Z3617⟩⟩,⟨⟨(R Z560 u67 67),Z4733,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1558 96),(R Z6843 u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u50 Z2747 50),Z7318,(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3871,(R Z7645 u85 85),Z3871,Z3871⟩⟩,⟨⟨(R u111 Z770 111),Z5235,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1818,Z7008,Z1818,Z1818⟩,⟨(R Z3047 u115 115),Z7396,(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z4114,Z7739,Z4114,Z4114⟩⟩⟩,⟨⟨⟨Z159,Z4396,Z159,Z159⟩,⟨(R u32 Z1206 32),Z6585,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2152,Z7143,Z2152,Z2152⟩,⟨Z3437,(R (R Z7507 u85 85) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R Z347 u67 67),Z4586,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1425 32),Z6784,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2352 48),(R (R Z7240 u74 74) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3670,(R (R Z7586 u83 83) u89 89),Z3670,Z3670⟩⟩,⟨⟨Z622,Z4778,Z622,Z622⟩,⟨(R u96 Z1601 96),Z6862,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2823,(R Z7335 u85 85),Z2823,Z2823⟩,⟨Z3974,(R Z7665 u85 85),Z3974,Z3974⟩⟩,⟨⟨(R Z932 u114 114),Z5661,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1905,Z7058,Z1905,Z1905⟩,⟨Z3121,(R Z7414 u83 83),Z3121,Z3121⟩,⟨Z4170,Z7773,Z4170,Z4170⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4446,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1244 96),(R Z6731 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2205,(R (R Z7175 u74 74) u83 83),Z2205,Z2205⟩,⟨Z3500,Z7524,Z3500,Z3500⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4638,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1471,Z6805,Z1471,Z1471⟩,⟨(R u112 (R u111 Z2437 111) 112),(R (R Z7273 u74 74) u118 118),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3735,(R Z7604 u83 83),Z3735,Z3735⟩⟩,⟨⟨Z658,Z4923,Z658,Z658⟩,⟨(R u32 Z1642 32),(R Z6896 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2927 113),Z7354,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4026,(R Z7694 u89 89),Z4026,Z4026⟩⟩,⟨⟨(R u116 Z1028 116),Z6115,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z7080,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z3180,(R Z7433 u85 85),Z3180,Z3180⟩,⟨Z4218,Z7801,Z4218,Z4218⟩⟩⟩,⟨⟨⟨Z275,Z4486,Z275,Z275⟩,⟨Z1327,(R Z6748 u74 74),Z1327,Z1327⟩,⟨(R u48 Z2247 48),(R Z7201 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3553,Z7543,Z3553,Z3553⟩⟩,⟨⟨Z518,Z4676,Z518,Z518⟩,⟨(R u32 Z1520 32),(R Z6822 u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7300,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3828,(R Z7627 u83 83),Z3828,Z3828⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z5069,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1749,(R Z6962 u83 83),Z1749,Z1749⟩,⟨(R Z2994 u114 114),Z7374,(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z4074,(R (R Z7713 u89 89) u118 118),Z4074,Z4074⟩⟩,⟨⟨Z1101,(R Z6301 u85 85),Z1101,Z1101⟩,⟨Z2019,(R Z7100 u83 83),Z2019,Z2019⟩,⟨Z3248,Z7454,Z3248,Z3248⟩,Z4270⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4290,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R Z6357 u89 89),Z1114,Z1114⟩,⟨(R Z2026 u104 104),(R Z7106 u83 83),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u111 Z3253 111),Z7460,(R u111 Z3253 111),(R u111 Z3253 111)⟩⟩,⟨⟨Z283,Z4496,Z283,Z283⟩,⟨(R Z1355 u89 89),(R (R Z6753 u74 74) u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2260 48),(R Z7206 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3561,Z7549,Z3561,Z3561⟩⟩,⟨⟨Z531,Z4686,Z531,Z531⟩,⟨(R u32 Z1531 32),(R Z6829 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u116 Z2674 116),Z7306,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3852,(R Z7632 u83 83),Z3852,Z3852⟩⟩,⟨⟨(R Z747 u47 47),Z5158,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R Z1763 u114 114),(R Z6973 u85 85),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z3006,Z7380,Z3006,Z3006⟩,⟨Z4088,(R (R Z7725 u89 89) u118 118),Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4358,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1167,(R (R Z6449 u85 85) u89 89),Z1167,Z1167⟩,⟨Z2110,(R Z7126 u89 89),Z2110,Z2110⟩,⟨Z3378,(R Z7493 u83 83),Z3378,Z3378⟩⟩,⟨⟨Z310,Z4550,Z310,Z310⟩,⟨(R (R Z1407 u83 83) u89 89),Z6771,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u111 Z2334 111),(R (R Z7225 u74 74) u83 83),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3641,(R (R Z7571 u83 83) u85 85),Z3641,Z3641⟩⟩,⟨⟨Z567,Z4738,Z567,Z567⟩,⟨(R u32 Z1573 32),Z6848,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u50 Z2753 50),(R Z7323 u83 83),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3876,(R Z7651 u85 85),Z3876,Z3876⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5247,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 Z1847 116),(R (R Z7040 u74 74) u83 83),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z3075,Z7401,Z3075,Z3075⟩,⟨Z4126,Z7747,Z4126,Z4126⟩⟩⟩,⟨⟨⟨Z180,Z4406,Z180,Z180⟩,⟨(R u32 Z1216 32),Z6715,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2183 u108 108) u110 110),Z7150,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3449,(R Z7512 u89 89),Z3449,Z3449⟩⟩,⟨⟨Z353,Z4604,Z353,Z353⟩,⟨(R u96 Z1440 96),Z6790,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2363 48),(R Z7248 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3684,(R (R Z7592 u83 83) u118 118),Z3684,Z3684⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4907,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1606 96),(R Z6874 u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2836 u115 115),(R Z7341 u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3986,(R Z7671 u85 85),Z3986,Z3986⟩⟩,⟨⟨(R u3 Z944 3),Z5733,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1922,Z7064,Z1922,Z1922⟩,⟨Z3135,(R Z7420 u83 83),Z3135,Z3135⟩,⟨Z4190,Z7780,Z4190,Z4190⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4458,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6736 u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u111 Z2227 111),(R Z7181 u74 74),(R u111 Z2227 111),(R u111 Z2227 111)⟩,⟨Z3515,Z7530,Z3515,Z3515⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4654,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1485,(R Z6810 u83 83),Z1485,Z1485⟩,⟨(R u48 (R Z2471 u47 47) 48),(R (R Z7286 u74 74) u118 118),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,⟨Z3759,(R Z7610 u83 83),Z3759,Z3759⟩⟩,⟨⟨Z670,Z4931,Z670,Z670⟩,⟨(R u96 Z1649 96),Z6930,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2958,Z7360,Z2958,Z2958⟩,⟨Z4046,(R (R Z7700 u89 89) u118 118),Z4046,Z4046⟩⟩,⟨⟨(R u116 Z1035 116),Z6137,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1989,Z7085,Z1989,Z1989⟩,⟨(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R Z7439 u89 89) u118 118),(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R (R Z3205 u110 110) u118 118) u128 128)⟩,⟨Z4230,Z7817,Z4230,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4314,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1142 u85 85),Z6373,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2039 48),(R Z7110 u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u111 Z3257 111),Z7472,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z288,Z4510,Z288,Z288⟩,⟨Z1360,(R (R Z6759 u74 74) u118 118),Z1360,Z1360⟩,⟨Z2301,(R Z7211 u74 74),Z2301,Z2301⟩,⟨Z3589,(R Z7558 u118 118),Z3589,Z3589⟩⟩,⟨⟨Z544,Z4706,Z544,Z544⟩,⟨(R u32 Z1535 32),(R (R Z6834 u89 89) u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z7310,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3861,(R (R Z7636 u85 85) u89 89),Z3861,Z3861⟩⟩,⟨⟨(R u111 Z763 111),Z5197,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R u3 Z1783 3),(R Z6983 u89 89),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7389 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z4096,(R Z7730 u89 89),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4374,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R Z1195 u83 83) u85 85),(R Z6465 u85 85),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2134,Z7133,Z2134,Z2134⟩,⟨Z3395,(R Z7498 u83 83),Z3395,Z3395⟩⟩,⟨⟨Z329,Z4560,Z329,Z329⟩,⟨(R (R Z1412 u83 83) u89 89),Z6777,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2338,(R (R Z7229 u74 74) u85 85),Z2338,Z2338⟩,⟨Z3658,(R (R Z7578 u83 83) u89 89),Z3658,Z3658⟩⟩,⟨⟨Z599,Z4751,Z599,Z599⟩,⟨(R u32 Z1578 32),Z6853,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2796,(R Z7328 u83 83),Z2796,Z2796⟩,⟨Z3880,(R Z7656 u85 85),Z3880,Z3880⟩⟩,⟨⟨(R u50 Z896 50),Z5474,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7049 u74 74),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u116 Z3087 116),(R Z7406 u118 118),(R u116 Z3087 116),(R u116 Z3087 116)⟩,⟨Z4142,Z7752,Z4142,Z4142⟩⟩⟩,⟨⟨⟨Z185,Z4422,Z185,Z185⟩,⟨(R u96 Z1229 96),Z6721,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2187 u74 74) u110 110),Z7157,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3460,(R (R Z7517 u89 89) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z378,Z4622,Z378,Z378⟩,⟨(R u96 Z1450 96),(R Z6794 u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z7257 u74 74),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨Z3704,(R Z7596 u83 83),Z3704,Z3704⟩⟩,⟨⟨Z648,Z4913,Z648,Z648⟩,⟨(R u32 Z1629 32),Z6878,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2864,(R Z7345 u89 89),Z2864,Z2864⟩,⟨Z4002,(R Z7684 u85 85),Z4002,Z4002⟩⟩,⟨⟨Z990,Z6045,Z990,Z990⟩,⟨Z1931,(R Z7069 u83 83),Z1931,Z1931⟩,⟨Z3152,(R Z7424 u85 85),Z3152,Z3152⟩,⟨Z4200,(R Z7789 u118 118),Z4200,Z4200⟩⟩⟩,⟨⟨⟨Z262,Z4466,Z262,Z262⟩,⟨Z1309,Z6740,Z1309,Z1309⟩,⟨Z2231,(R Z7186 u74 74),Z2231,Z2231⟩,⟨Z3522,Z7535,Z3522,Z3522⟩⟩,⟨⟨Z478,Z4662,Z478,Z478⟩,⟨Z1502,(R Z6815 u83 83),Z1502,Z1502⟩,⟨(R u113 Z2518 113),Z7293,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3764,(R Z7615 u83 83),Z3764,Z3764⟩⟩,⟨⟨Z678,Z4996,Z678,Z678⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6952,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u50 Z2964 50),Z7366,(R u50 Z2964 50),(R u50 Z2964 50)⟩,⟨Z4056,(R Z7704 u89 89),Z4056,Z4056⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z6237,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z2001 u47 47),Z7091,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R (R Z3210 u110 110) u118 118) u128 128),Z7444,(R (R (R Z3210 u110 110) u118 118) u128 128),(R (R (R Z3210 u110 110) u118 118) u128 128)⟩,⟨Z4238,(R Z7845 u118 118),Z4238,Z4238⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4326,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1146 u85 85) u118 118),Z6393,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u48 Z2048 48),(R Z7116 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7483,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z293,Z4528,Z293,Z293⟩,⟨Z1374,(R Z6763 u74 74),Z1374,Z1374⟩,⟨Z2313,(R (R (R Z7216 u74 74) u83 83) u89 89),Z2313,Z2313⟩,⟨Z3614,Z7562,Z3614,Z3614⟩⟩,⟨⟨Z551,Z4722,Z551,Z551⟩,⟨(R u96 Z1549 96),Z6839,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u113 Z2724 113),(R Z7315 u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3868,(R (R Z7641 u85 85) u89 89),Z3868,Z3868⟩⟩,⟨⟨Z767,Z5206,Z767,Z767⟩,⟨(R (R Z1814 u67 67) u115 115),Z7002,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z3035,Z7393,Z3035,Z3035⟩,⟨Z4104,(R Z7736 u118 118),Z4104,Z4104⟩⟩⟩,⟨⟨⟨Z141,Z4390,Z141,Z141⟩,⟨(R (R Z1200 u83 83) u85 85),(R Z6501 u89 89),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2144,(R Z7140 u118 118),Z2144,Z2144⟩,⟨Z3418,(R Z7502 u85 85),Z3418,Z3418⟩⟩,⟨⟨Z336,Z4572,Z336,Z336⟩,⟨(R u32 Z1419 32),(R Z6781 u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2349 48),(R (R Z7235 u74 74) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3665,(R (R (R Z7583 u83 83) u89 89) u118 118),Z3665,Z3665⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4771,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1582 32),Z6859,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7332 u85 85) u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3884,(R Z7660 u85 85),Z3884,Z3884⟩⟩,⟨⟨Z920,Z5655,Z920,Z920⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7055 u83 83),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z3108,(R (R Z7411 u83 83) u85 85),Z3108,Z3108⟩,⟨Z4158,Z7763,Z4158,Z4158⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4438,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1238 96),(R Z6726 u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2192,Z7167,Z2192,Z2192⟩,⟨Z3465,(R Z7521 u89 89),Z3465,Z3465⟩⟩,⟨⟨Z385,Z4630,Z385,Z385⟩,⟨(R u96 Z1457 96),Z6798,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z7264 u74 74),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3719,(R Z7601 u83 83),Z3719,Z3719⟩⟩,⟨⟨Z653,Z4920,Z653,Z653⟩,⟨(R u32 Z1634 32),Z6887,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R (R (R Z2890 u104 104) u118 118) u128 128),(R Z7350 u89 89),(R (R (R Z2890 u104 104) u118 118) u128 128),(R (R (R Z2890 u104 104) u118 118) u128 128)⟩,⟨Z4018,(R Z7690 u89 89),Z4018,Z4018⟩⟩,⟨⟨(R Z1014 u52 52),(R Z6081 u118 118),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1957,Z7075,Z1957,Z1957⟩,⟨Z3158,(R (R Z7429 u85 85) u118 118),Z3158,Z3158⟩,⟨Z4212,Z7795,Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4478,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1315,Z6745,Z1315,Z1315⟩,⟨Z2235,(R Z7193 u74 74),Z2235,Z2235⟩,⟨Z3531,Z7539,Z3531,Z3531⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4670,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6819 u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u50 (R u49 Z2528 49) 50),Z7297,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3824,(R (R Z7624 u83 83) u118 118),Z3824,Z3824⟩⟩,⟨⟨Z705,Z5063,Z705,Z705⟩,⟨Z1723,(R (R Z6959 u83 83) u85 85),Z1723,Z1723⟩,⟨Z2988,Z7370,Z2988,Z2988⟩,⟨Z4066,(R Z7709 u89 89),Z4066,Z4066⟩⟩,⟨⟨Z1098,Z6285,Z1098,Z1098⟩,⟨Z2016,(R Z7097 u83 83),Z2016,Z2016⟩,⟨(R Z3234 u47 47),Z7449,(R Z3234 u47 47),(R Z3234 u47 47)⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4344,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1159,(R Z6417 u83 83),Z1159,Z1159⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z7120 u89 89),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3335,(R (R Z7489 u83 83) u85 85),Z3335,Z3335⟩⟩,⟨⟨Z298,Z4536,Z298,Z298⟩,⟨Z1383,(R Z6767 u85 85),Z1383,Z1383⟩,⟨(R Z2318 u47 47),(R (R Z7220 u74 74) u83 83),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3618,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3618,Z3618⟩⟩,⟨⟨(R Z562 u67 67),Z4734,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1559 96),Z6844,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2748,Z7319,Z2748,Z2748⟩,⟨Z3872,(R (R Z7647 u85 85) u118 118),Z3872,Z3872⟩⟩,⟨⟨(R Z771 u80 80),Z5236,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1820,Z7014,Z1820,Z1820⟩,⟨(R Z3049 u115 115),Z7397,(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z4116,Z7740,Z4116,Z4116⟩⟩⟩,⟨⟨⟨Z160,Z4398,Z160,Z160⟩,⟨(R u32 Z1209 32),Z6601,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2155,Z7144,Z2155,Z2155⟩,⟨Z3439,(R Z7508 u85 85),Z3439,Z3439⟩⟩,⟨⟨(R Z348 u67 67),Z4592,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1426 32),Z6785,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2359 48),(R (R Z7241 u74 74) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3675,(R (R Z7587 u83 83) u89 89),Z3675,Z3675⟩⟩,⟨⟨Z628,Z4779,Z628,Z628⟩,⟨(R u96 Z1602 96),(R Z6864 u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2827,(R Z7336 u85 85),Z2827,Z2827⟩,⟨Z3976,(R Z7666 u85 85),Z3976,Z3976⟩⟩,⟨⟨(R Z933 u114 114),Z5662,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1911,Z7059,Z1911,Z1911⟩,⟨(R Z3128 u57 57),(R Z7415 u83 83),(R Z3128 u57 57),(R Z3128 u57 57)⟩,⟨Z4172,Z7774,Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4448,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1245 96),Z6732,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2209,(R (R Z7176 u74 74) u85 85),Z2209,Z2209⟩,⟨Z3501,(R Z7526 u118 118),Z3501,Z3501⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4642,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1477,(R (R Z6806 u83 83) u85 85),Z1477,Z1477⟩,⟨(R u111 Z2453 111),(R Z7274 u74 74),(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3739,(R Z7605 u83 83),Z3739,Z3739⟩⟩,⟨⟨Z660,Z4924,Z660,Z660⟩,⟨(R u96 Z1643 96),Z6897,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2930 113),Z7355,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z4028,(R Z7695 u89 89),Z4028,Z4028⟩⟩,⟨⟨Z1029,(R Z6117 u83 83),Z1029,Z1029⟩,⟨(R (R Z1975 u110 110) u118 118),Z7081,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3181,(R Z7434 u89 89),Z3181,Z3181⟩,⟨Z4222,(R Z7809 u118 118),Z4222,Z4222⟩⟩⟩,⟨⟨⟨Z276,Z4488,Z276,Z276⟩,⟨Z1333,(R Z6749 u74 74),Z1333,Z1333⟩,⟨(R u48 Z2248 48),(R (R Z7202 u74 74) u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3555,Z7544,Z3555,Z3555⟩⟩,⟨⟨Z519,Z4678,Z519,Z519⟩,⟨(R u32 Z1521 32),(R (R Z6824 u85 85) u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7302 u118 118),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3829,(R Z7628 u83 83),Z3829,Z3829⟩⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z5070,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨Z1756,(R (R Z6966 u83 83) u118 118),Z1756,Z1756⟩,⟨(R Z2996 u114 114),Z7375,(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z4078,(R Z7714 u89 89),Z4078,Z4078⟩⟩,⟨⟨Z1102,Z6313,Z1102,Z1102⟩,⟨(R u111 Z2020 111),(R (R Z7102 u83 83) u118 118),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u111 Z3249 111),(R Z7456 u118 118),(R u111 Z3249 111),(R u111 Z3249 111)⟩,Z4274⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33220 ok33220)
