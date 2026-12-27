import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s26360 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 6715425574329711493144) (lf 1171593) (lf 1171593)) (node (lf 11611234445) (lf 801734202965245994) (lf 11611234445) (lf 11611234445)) (node (lf 128657491853515) (lf 9076545764274534137878) (lf 128657491853515) (lf 128657491853515)) (lf 16980467885)) (node (node (lf 82209907429036952849072136) (lf 7379481342685233922078) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101716973740181) (lf 6272532570977943535624) (lf 101716973740181) (lf 101716973740181)) (node (lf 120410953392339) (lf 747687702794911780) (lf 120410953392339) (lf 120410953392339)) (lf 1144050661371592886)) (node (node (lf 7969822190145161560200) (lf 8043708259921224646714) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 67624193450035) (lf 91268860657676) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901657) (lf 9002920928561263624234) (lf 8120901657) (lf 8120901657)) (lf 3440913)) (node (node (lf 3489988645) (lf 945844441963970574) (lf 3489988645) (lf 3489988645)) (node (lf 12819226783) (lf 9076743918260092289038) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 134153975529546) (lf 6376087639) (lf 6376087639)) (lf 3449251))) (node (node (node (lf 11342585993) (lf 7895918118056491204636) (lf 11342585993) (lf 11342585993)) (node (lf 105015105904807) (lf 945853789087875122) (lf 105015105904807) (lf 105015105904807)) (node (lf 14832738507) (lf 9002893895968383074326) (lf 14832738507) (lf 14832738507)) (lf 16577896691)) (node (node (lf 28589181566997) (lf 9297996769550045495326) (lf 28589181566997) (lf 28589181566997)) (node (lf 9002857885867424645268) (lf 693629114103578632) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530389) (lf 137449960325156) (lf 119311307530389) (lf 119311307530389)) (lf 69827243499579)) (node (node (lf 119859250954395) (lf 134151224172660) (lf 119859250954395) (lf 119859250954395)) (node (lf 105015911211163) (lf 111060070252556) (lf 105015911211163) (lf 105015911211163)) (node (lf 67626206978075) (lf 1098976173398474802) (lf 67626206978075) (lf 67626206978075)) (lf 3424553)) (node (node (lf 100067236446375) (lf 945844442366623764) (lf 100067236446375) (lf 100067236446375)) (node (lf 1548473) (lf 9076491719979493965844) (lf 1548473) (lf 1548473)) (lf 14966972575) (lf 7526956208386795044880))) (node (node (node (lf 41784394874893) (lf 8043564128240474112028) (lf 41784394874893) (lf 41784394874893)) (node (lf 11879702701) (lf 1318982) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300559) (lf 90170288537626) (lf 114912858300559) (lf 114912858300559)) (lf 65978550091828)) (node (node (lf 47832447000599) (lf 8043618178033072422952) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418983) (lf 801715505160667144) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406036) (lf 1107976775717666854) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2072701)) (node (node (lf 8117414157133615890572) (lf 1098966828892192776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094074925) (lf 9002686725987477143566) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066907) (lf 13153910852) (lf 122610245066907) (lf 122610245066907)) (lf 3473729)) (node (node (lf 101716168319113) (lf 88521021374490) (lf 101716168319113) (lf 101716168319113)) (node (lf 5637767237) (lf 97866467393556) (lf 5637767237) (lf 5637767237)) (lf 2105565) (lf 7895918111459421437968))) (node (node (node (lf 42884040622095) (lf 8043681221830785957916) (lf 42884040622095) (lf 42884040622095)) (node (lf 133602945179827) (lf 14093918290) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027448525) (lf 9224254827052323602458) (lf 14027448525) (lf 14027448525)) (lf 8523817079)) (node (node (lf 13745439023113) (lf 8043618185729653817398) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639157) (lf 134149546344456) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164759) (lf 97867943788586) (lf 135804116164759) (lf 135804116164759)) (lf 2105473)) (node (node (lf 8191210140627843104918) (lf 945844441829752844) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341807) (lf 7748515294555805351950) (lf 4228341807) (lf 4228341807)) (node (lf 6241869853) (lf 1098989367538040902) (lf 6241869853) (lf 6241869853)) (lf 3408225)) (node (node (lf 1417261) (lf 11006148641) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 9002956945263654748180) (lf 14027399365) (lf 14027399365)) (lf 16174882985) (lf 8043681215233716191248)))) (node (node (node (node (lf 1368207) (lf 7822320290746845429784) (lf 1368207) (lf 1368207)) (node (lf 103915460010125) (lf 909820594022334506) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458688581) (lf 7453250300183650320406) (lf 51132458688581) (lf 51132458688581)) (lf 16174915757)) (node (node (lf 97316510998665) (lf 7896017198347805163550) (lf 97316510998665) (lf 97316510998665)) (node (lf 99517816152213) (lf 9002650693891923230728) (lf 99517816152213) (lf 99517816152213)) (node (lf 133055269994707) (lf 801730898323456036) (lf 133055269994707) (lf 133055269994707)) (lf 13872528070710259286072)) (node (node (lf 50031738724379) (lf 9150566947541339553850) (lf 50031738724379) (lf 50031738724379)) (node (lf 67623924949035) (lf 93467883945996) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384921) (lf 134151828045866) (lf 14564384921) (lf 14564384921)) (lf 3375385)) (node (node (lf 11544101029) (lf 1157559254183215118) (lf 11544101029) (lf 11544101029)) (node (lf 516153) (lf 137448483930126) (lf 516153) (lf 516153)) (node (lf 6376054815) (lf 9224471026222716846154) (lf 6376054815) (lf 6376054815)) (lf 3375485))) (node (node (node (lf 13490266249) (lf 9297870667660967264284) (lf 13490266249) (lf 13490266249)) (node (lf 792729753094504590) (lf 107762944622660) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 114912724033677) (lf 10066903062) (lf 114912724033677) (lf 114912724033677)) (lf 16846348531)) (node (node (lf 99516339658901) (lf 7600977379558972555294) (lf 99516339658901) (lf 99516339658901)) (node (lf 30239992635415) (lf 90169080578056) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 7453250308979743342630) (lf 134704470319301) (lf 134704470319301)) (lf 139105067163867)) (node (node (lf 51129237069845) (lf 725160912994074632) (lf 51129237069845) (lf 51129237069845)) (node (lf 138001260109979) (lf 134149814779916) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626072694859) (lf 111062620389426) (lf 67626072694859) (lf 67626072694859)) (lf 3506477)) (node (node (lf 26940786647049) (lf 1125988427461771284) (lf 26940786647049) (lf 26940786647049)) (node (lf 1515697) (lf 91269397528596) (lf 1515697) (lf 1515697)) (lf 761937) (lf 5829873768000938803216))) (node (node (node (lf 94568470151309) (lf 8043600157037493141532) (lf 94568470151309) (lf 94568470151309)) (node (lf 11879686313) (lf 135250735710278) (lf 11879686313) (lf 11879686313)) (node (lf 114363102478478) (lf 7231889373497756303386) (lf 114363102478478) (lf 114363102478478)) (lf 139104664576213)) (node (node (lf 47282624069655) (lf 8043618180232095678508) (lf 47282624069655) (lf 47282624069655)) (node (lf 7010591510958326464662) (lf 882780298453483528) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 115459861659686) (lf 1761367) (lf 1761367)) (lf 114852675792889672658288700)) (node (node (lf 52228882915351) (lf 725157614727577612) (lf 52228882915351) (lf 52228882915351)) (node (lf 8389107757) (lf 9076491716680959082510) (lf 8389107757) (lf 8389107757)) (node (lf 120410684874907) (lf 7748542345840383574084) (lf 120410684874907) (lf 120410684874907)) (lf 3408201)) (node (node (lf 1400875) (lf 10805788698) (lf 1400875) (lf 1400875)) (node (lf 13691846853) (lf 882786895523250196) (lf 13691846853) (lf 13691846853)) (lf 1777825) (lf 7379472327789397770256))) (node (node (node (lf 13892722831) (lf 8043735265026314502172) (lf 13892722831) (lf 13892722831)) (node (lf 133053390684339) (lf 1126015366369067090) (lf 133053390684339) (lf 133053390684339)) (node (lf 14027432137) (lf 1098962979258941466) (lf 14027432137) (lf 14027432137)) (lf 8523800663)) (node (node (lf 84628054252200188107210772) (lf 7896134305132256542774) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416622761) (lf 9224470989938833129480) (lf 12416622761) (lf 12416622761)) (node (lf 1108004270019068054) (lf 7453367404769078444074) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1056881)) (node (node (lf 270367) (lf 1157559254048997388) (lf 270367) (lf 270367)) (node (lf 4228309023) (lf 9224254820455253835790) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 1098993765584617542) (lf 8389369933) (lf 8389369933)) (lf 3514795)) (node (node (lf 24741897609229) (lf 1157559255659610148) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490495625) (lf 137448886583316) (lf 13490495625) (lf 13490495625)) (lf 16107765928) (lf 5829873772398985314328)))) (node (node (node (node (lf 22541666230281) (lf 6198817663272125448220) (lf 22541666230281) (lf 22541666230281)) (node (lf 6936768500368374268044) (lf 11409563690) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249052440094493458444) (lf 9224137731262988501014) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 131957100478636)) (node (node (lf 7674638256168252850316) (lf 9371765731446508404766) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702591025317) (lf 666607516339306504) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610195) (lf 945846087204782116) (lf 64327403610195) (lf 64327403610195)) (lf 16712130745)) (node (node (lf 49481915793435) (lf 9150548944137946316878) (lf 49481915793435) (lf 49481915793435)) (node (lf 103916399648939) (lf 9224173754562449391628) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711885001) (lf 882803388197666866) (lf 16711885001) (lf 16711885001)) (lf 3490073)) (node (node (lf 3154452519) (lf 738678859507204116) (lf 3154452519) (lf 3154452519)) (node (lf 1056825) (lf 82473304375316) (lf 1056825) (lf 1056825)) (node (lf 14967070935) (lf 137453047332946) (lf 14967070935) (lf 14967070935)) (lf 3473789))) (node (node (node (lf 1155085) (lf 6862963500321660567580) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 1098986072023400516) (lf 3288719405) (lf 3288719405)) (node (lf 13758931085) (lf 111060741341206) (lf 13758931085) (lf 13758931085)) (lf 16846315699)) (node (node (lf 98966516727957) (lf 8043708244528061857822) (lf 98966516727957) (lf 98966516727957)) (node (lf 93696104730989123407757334) (lf 765686708141637640) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307415701) (lf 9224137740059081523238) (lf 119311307415701) (lf 119311307415701)) (lf 140204578660539)) (node (node (lf 85837127663781805736280076) (lf 747686057956655112) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150620029082) (lf 6567707501054132387854) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357895706) (lf 9076743938051301589042) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3391797)) (node (node (lf 97318121824421) (lf 17248206870) (lf 97318121824421) (lf 97318121824421)) (node (lf 2105521) (lf 7231889370199221420052) (lf 2105521) (lf 2105521)) (lf 106390194915959185433296928) (lf 7600761199080276983824))) (node (node (node (lf 918828892453732493) (lf 7600896313666168111132) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174686353) (lf 1157540566511796298) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 7231925402294775332890) (lf 5436465229) (lf 5436465229)) (lf 139104933028021)) (node (node (lf 12282175639) (lf 7896134300734210031662) (lf 12282175639) (lf 12282175639)) (node (lf 3825655849) (lf 9127378952) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003847) (lf 135251071254566) (lf 65426781003847) (lf 65426781003847)) (lf 16980598973)) (node (node (lf 86441664369572614550798358) (lf 738678858970333196) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685107357) (lf 7748398200965493506062) (lf 12685107357) (lf 12685107357)) (node (lf 8191345281055680184474) (lf 9076743947946906239044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3391821)) (node (node (lf 3892690987) (lf 1125988427864424474) (lf 3892690987) (lf 3892690987)) (node (lf 5839118407) (lf 909808493555925012) (lf 5839118407) (lf 5839118407)) (lf 1990891) (lf 7527055287578597376016))) (node (node (node (lf 13892968591) (lf 9298140883638609985564) (lf 13892968591) (lf 13892968591)) (node (lf 29140480991253) (lf 17248993398) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027399313) (lf 9076707896060143026202) (lf 14027399313) (lf 14027399313)) (lf 136905775538359)) (node (node (lf 101715094462613) (lf 8043744286519220420662) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622809) (lf 9002650696090946486284) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 909820588183830570) (lf 5973401673) (lf 5973401673)) (lf 2105585)) (node (node (lf 1319071) (lf 725164211931660302) (lf 1319071) (lf 1319071)) (node (lf 8523341855) (lf 1125977980356050958) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 16509747270) (lf 14832853197) (lf 14832853197)) (lf 3408241)) (node (node (lf 11068316686594672459788) (lf 882796797234806822) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5235114059) (lf 693636810684973078) (lf 5235114059) (lf 5235114059)) (lf 1925323) (lf 8043483061248158040088)))) (node (node (node (node (lf 39584029343753) (lf 7379409283991684235292) (lf 39584029343753) (lf 39584029343753)) (node (lf 11142112670088899674150) (lf 1125993376136511530) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 114912724082829) (lf 97866601611286) (lf 114912724082829) (lf 114912724082829)) (lf 1657395039200477232)) (node (node (lf 29139004497941) (lf 7896044219945569435678) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 6272568599774962565128) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 111061680865316) (lf 64327135043605) (lf 64327135043605)) (lf 2056315)) (node (node (lf 120409073901723) (lf 88519813898248) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001394393243) (lf 9395814412) (lf 138001394393243) (lf 138001394393243)) (node (lf 1794139) (lf 9224254840246463135794) (lf 1794139) (lf 1794139)) (lf 3473693)) (node (node (lf 100617059377319) (lf 801729254290505748) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564857) (lf 6051225691885624573972) (lf 1564857) (lf 1564857)) (node (lf 14967038159) (lf 137455329034356) (lf 14967038159) (lf 14967038159)) (lf 3383707))) (node (node (node (lf 42334217805837) (lf 8043555121041219354652) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703085) (lf 111061479538758) (lf 7583703085) (lf 7583703085)) (node (lf 44535523106831) (lf 137449020801046) (lf 44535523106831) (lf 44535523106831)) (lf 68727597867061)) (node (node (lf 954862087519273109) (lf 9150566932148176764958) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 135802102669479) (lf 9002776794681489833992) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206549) (lf 882796791127900198) (lf 134705007206549) (lf 134705007206549)) (lf 9372081034555501002938)) (node (node (lf 103914386137229) (lf 88519813414920) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094124085) (lf 81373390077966) (lf 4094124085) (lf 4094124085)) (node (lf 121510733373595) (lf 137450899849266) (lf 121510733373595) (lf 121510733373595)) (lf 3359035)) (node (node (lf 12416524455) (lf 747686059164614682) (lf 12416524455) (lf 12416524455)) (node (lf 46734412161093) (lf 9224137730163476873236) (lf 46734412161093) (lf 46734412161093)) (lf 2105567) (lf 6862900443329807499280))) (node (node (node (lf 43433863553039) (lf 9150422815860589019164) (lf 43433863553039) (lf 43433863553039)) (node (lf 3624304691) (lf 1107996569813041226) (lf 3624304691) (lf 3624304691)) (node (lf 5436448785) (lf 9076599809669085937690) (lf 5436448785) (lf 5436448785)) (lf 1135043461982863540)) (node (node (lf 118209782210711) (lf 7822257255745224917044) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639541) (lf 111059801817096) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415315) (lf 9224480013630762303526) (lf 135804250415315) (lf 135804250415315)) (lf 14093889002893308837950)) (node (node (lf 122606218076311) (lf 801729253753634828) (lf 122606218076311) (lf 122606218076311)) (node (lf 16980091061) (lf 9224137726864941989902) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956382669815962) (lf 9076897070334237114436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424597)) (node (node (lf 102266259734699) (lf 801730904430362660) (lf 102266259734699) (lf 102266259734699)) (node (lf 48933166948361) (lf 1107966880113016852) (lf 48933166948361) (lf 48933166948361)) (lf 581671) (lf 8043618164838932889616))) (node (node (node (lf 9346855575561) (lf 6862963501421172195358) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 6272523563778688778248) (lf 64324987297813) (lf 64324987297813)) (node (lf 49483795300435) (lf 135250265948186) (lf 49483795300435) (lf 49483795300435)) (lf 140204310192311)) (node (node (lf 119309428007061) (lf 9372062982216054931510) (lf 119309428007061) (lf 119309428007061)) (node (lf 67624059232307) (lf 675616914617319436) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901717) (lf 1107978974740922410) (lf 8120901717) (lf 8120901717)) (lf 3514795)) (node (node (lf 1351717) (lf 801729253887852558) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 9076707889463073259534) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 1126035154961088582) (lf 16980353237) (lf 16980353237)) (lf 3506545)) (node (node (lf 103915460059301) (lf 11141390374) (lf 103915460059301) (lf 103915460059301)) (node (lf 129207314784459) (lf 90170020102166) (lf 129207314784459) (lf 129207314784459)) (lf 15772246187) (lf 7895918115857467949080))))) (node (node (node (node (node (lf 1237129) (lf 7896017195049270280216) (lf 1237129) (lf 1237129)) (node (lf 97318390243469) (lf 882798996258062378) (lf 97318390243469) (lf 97318390243469)) (node (lf 128657491869899) (lf 6567806584643981230102) (lf 128657491869899) (lf 128657491869899)) (lf 15772262573)) (node (node (lf 82209907429036952849055752) (lf 8043564129339985739806) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134702591025331) (lf 7453124191697502322696) (lf 134702591025331) (lf 134702591025331)) (node (lf 133605361361107) (lf 91270471270436) (lf 133605361361107) (lf 133605361361107)) (lf 1144050111280234678)) (node (node (lf 1269787) (lf 8043735281518988918842) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 7231889365801174908940) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 9076707904856236048426) (lf 14564384981) (lf 14564384981)) (lf 3457297)) (node (node (lf 3490021413) (lf 10805690382) (lf 3490021413) (lf 3490021413)) (node (lf 17114325167) (lf 9224317870850037137422) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 135253487173706) (lf 8523604059) (lf 8523604059)) (lf 3473785))) (node (node (node (lf 13490069641) (lf 8043492070646436053020) (lf 13490069641) (lf 13490069641)) (node (lf 96218744414351) (lf 17248436274) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793849485) (lf 9224254824853300346902) (lf 121509793849485) (lf 121509793849485)) (lf 16846332147)) (node (node (lf 46181367611413) (lf 9371783745845017919518) (lf 46181367611413) (lf 46181367611413)) (node (lf 1499191) (lf 84671522357256) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 6567806593440074252326) (lf 121510330785989) (lf 121510330785989)) (lf 68177976049722)) (node (node (lf 119859250970779) (lf 137449759055994) (lf 119859250970779) (lf 119859250970779)) (node (lf 138001528610971) (lf 115458116829196) (lf 138001528610971) (lf 138001528610971)) (node (lf 52232909905995) (lf 1107983372787433522) (lf 52232909905995) (lf 52232909905995)) (lf 3522857)) (node (node (lf 1384489) (lf 1098966829697499156) (lf 1384489) (lf 1384489)) (node (lf 1548465) (lf 738671707447132180) (lf 1548465) (lf 1548465)) (lf 778333) (lf 7600743184681767469072))) (node (node (node (lf 95118293082253) (lf 6862999529118679597084) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702697) (lf 2105414) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 9076536759274302636058) (lf 122609439694991) (lf 122609439694991)) (lf 68177573347380)) (node (node (lf 47832447049751) (lf 7822320299542938452008) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418967) (lf 97865662087176) (lf 135801968418967) (lf 135801968418967)) (node (lf 9002984002601856041108) (lf 111061815083046) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727732084797)) (node (node (lf 1302559) (lf 1157559253780561928) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 9076473702282449567758) (lf 4094074909) (lf 4094074909)) (node (lf 122610245001371) (lf 1098986069003124804) (lf 122610245001371) (lf 122610245001371)) (lf 3506497)) (node (node (lf 12416524453) (lf 909815645750247450) (lf 12416524453) (lf 12416524453)) (node (lf 117111747322053) (lf 9002812830075578630164) (lf 117111747322053) (lf 117111747322053)) (lf 1810593) (lf 8043492064049366286352))) (node (node (node (lf 42884040736783) (lf 7600977378459460927516) (lf 42884040736783) (lf 42884040736783)) (node (lf 133603213615283) (lf 17248698450) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448521) (lf 909811792090808346) (lf 14027448521) (lf 14027448521)) (lf 69827109511255)) (node (node (lf 31337759301653) (lf 9371783759039157452854) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639145) (lf 135249057988616) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568621101266) (lf 9002812842170206535722) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1056895)) (node (node (lf 8191210140627843104910) (lf 1157540562351046668) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 107761669537806) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 1107996566926999622) (lf 6241820749) (lf 6241820749)) (lf 3440993)) (node (node (lf 26941055131685) (lf 11006910500) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 9076743921558627172372) (lf 114912455598217) (lf 114912455598217)) (lf 16711753897) (lf 7600977371862391160848)))) (node (node (node (node (lf 1368215) (lf 8043699234030272217112) (lf 1368215) (lf 1368215)) (node (lf 12684992677) (lf 909820591874850858) (lf 12684992677) (lf 12684992677)) (node (lf 42336231399437) (lf 93468555034646) (lf 42336231399437) (lf 42336231399437)) (lf 16980222125)) (node (node (lf 114908697043081) (lf 8043591150937750011934) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322573477) (lf 9224011622776840503304) (lf 134702322573477) (lf 134702322573477)) (node (lf 133055538430163) (lf 97867541135396) (lf 133055538430163) (lf 133055538430163)) (lf 13872528070710125068344)) (node (node (lf 50031738740763) (lf 9298140900131284402234) (lf 50031738740763) (lf 50031738740763)) (node (lf 67623924949019) (lf 801717704183922700) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368585) (lf 135251339690026) (lf 14564368585) (lf 14564368585)) (lf 3408153)) (node (node (lf 12080971941) (lf 1107974028549603342) (lf 12080971941) (lf 12080971941)) (node (lf 499769) (lf 9076897040647423164430) (lf 499769) (lf 499769)) (node (lf 8523604047) (lf 9224480033421971603530) (lf 8523604047) (lf 8523604047)) (lf 3391869))) (node (node (node (lf 110512261177481) (lf 9371657643955939688476) (lf 110512261177481) (lf 110512261177481)) (node (lf 855780697969082510) (lf 909834887673495620) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 14027432077) (lf 1098960780235685910) (lf 14027432077) (lf 14027432077)) (lf 16577880275)) (node (node (lf 117108525703317) (lf 7896125284738862252062) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633258023) (lf 91268592222216) (lf 65424633258023) (lf 65424633258023)) (node (lf 117112149942421) (lf 7748398214159633039398) (lf 117112149942421) (lf 117112149942421)) (lf 139105067032763)) (node (node (lf 33537051025421) (lf 725164211529007112) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001260044443) (lf 135249326424076) (lf 138001260044443) (lf 138001260044443)) (node (lf 50033349713947) (lf 9224281861844227407922) (lf 50033349713947) (lf 50033349713947)) (lf 3359023)) (node (node (lf 31338833158153) (lf 882794047717539862) (lf 31338833158153) (lf 31338833158153)) (node (lf 1515681) (lf 9002758786880050085908) (lf 1515681) (lf 1515681)) (lf 729169) (lf 6420169578360718196752))) (node (node (node (lf 112160656195725) (lf 9371765730346996776988) (lf 112160656195725) (lf 112160656195725)) (node (lf 11879686289) (lf 137447141326881) (lf 11879686289) (lf 11879686289)) (node (lf 999913480378728590) (lf 765696603746287642) (lf 999913480378728590) (lf 999913480378728590)) (lf 139104664576181)) (node (node (lf 47282624118807) (lf 7527172396562072010796) (lf 47282624118807) (lf 47282624118807)) (node (lf 9076653869361651925142) (lf 107761266884616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106587207) (lf 9002956955159259398182) (lf 48934106587207) (lf 48934106587207)) (lf 14020102025499227422780)) (node (node (lf 34636696870927) (lf 725160913262510092) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389107741) (lf 90169483231246) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855771) (lf 111063828348996) (lf 138003407855771) (lf 138003407855771)) (lf 3424585)) (node (node (lf 32438747504683) (lf 1098966830100152346) (lf 32438747504683) (lf 32438747504683)) (node (lf 14228717765) (lf 107762072190996) (lf 14228717765) (lf 14228717765)) (lf 2105553) (lf 7600833256674315042832))) (node (node (node (lf 96217938927759) (lf 8043744272225569259548) (lf 96217938927759) (lf 96217938927759)) (node (lf 133053390700723) (lf 17248977012) (lf 133053390700723) (lf 133053390700723)) (node (lf 16174948557) (lf 1107970178647900186) (lf 16174948557) (lf 16174948557)) (lf 69826975031351)) (node (node (lf 84628054252200188107210760) (lf 9150512902146787754038) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416622745) (lf 9224479997138087886856) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568621101206) (lf 107763548586026) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 2105599)) (node (node (lf 270365) (lf 1107974028415385612) (lf 270365) (lf 270365)) (node (lf 8523341879) (lf 909805195021041678) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 1108000964973576262) (lf 6241755165) (lf 6241755165)) (lf 3539297)) (node (node (lf 26941055082509) (lf 765703206922960934) (lf 26941055082509) (lf 26941055082509)) (node (lf 972891882211803272) (lf 9076897043945958047764) (lf 972891882211803272) (lf 972891882211803272)) (lf 16644636840) (lf 6346382606463792283672)))) (node (node (node (node (lf 40133852274697) (lf 6346391615862070296604) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433647) (lf 1098971778372239402) (lf 1433647) (lf 1433647)) (node (lf 12249052440094493409292) (lf 7231925400095752077334) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 138554170245292)) (node (node (lf 7674638256168252850312) (lf 7379535385880762466334) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 134702591025301) (lf 7748299118475156291592) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158341) (lf 11006427172) (lf 64327135158341) (lf 64327135158341)) (lf 16712114393)) (node (node (lf 49481915809819) (lf 9298122896727891165262) (lf 49481915809819) (lf 49481915809819)) (node (lf 103916399648923) (lf 9002893890470824935436) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564270233) (lf 7748515314347014651954) (lf 14564270233) (lf 14564270233)) (lf 3522841)) (node (node (lf 3691323431) (lf 747686058761961492) (lf 3691323431) (lf 3691323431)) (node (lf 1056817) (lf 9002686729286012026900) (lf 1056817) (lf 1056817)) (node (lf 14967070927) (lf 9224471030620763357266) (lf 14967070927) (lf 14967070927)) (lf 3506557))) (node (node (node (lf 24740957921293) (lf 7379472334386467536924) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719377) (lf 1126007669787672644) (lf 3288719377) (lf 3288719377)) (node (lf 14832738445) (lf 115458787917846) (lf 14832738445) (lf 14832738445)) (lf 16309182643)) (node (node (lf 116558702772373) (lf 8043735266125826129950) (lf 116558702772373) (lf 116558702772373)) (node (lf 101717107957927) (lf 7453250292487068925960) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771093) (lf 7231925408891845099558) (lf 134704738771093) (lf 134704738771093)) (lf 138005018534075)) (node (node (lf 85837127663781805736230924) (lf 747672313591545864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150619963546) (lf 7231790287708884205582) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733439179) (lf 9224317890641246437426) (lf 121510733439179) (lf 121510733439179)) (lf 3424565)) (node (node (lf 101716168335525) (lf 1107974029086474262) (lf 101716168335525) (lf 101716168335525)) (node (lf 2105505) (lf 765693305211404308) (lf 2105505) (lf 2105505)) (lf 1827037) (lf 7822122127965194256400))) (node (node (node (lf 1171471) (lf 7822257242551085383708) (lf 1171471) (lf 1171471)) (node (lf 8855234388183685070992) (lf 13557309514) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436465169) (lf 801725400765317146) (lf 5436465169) (lf 5436465169)) (lf 136905641074869)) (node (node (lf 14429659287) (lf 8043708253324154880046) (lf 14429659287) (lf 14429659287)) (node (lf 3825655833) (lf 1107960283043250184) (lf 3825655833) (lf 3825655833)) (node (lf 47834326425623) (lf 137450094542886) (lf 47834326425623) (lf 47834326425623)) (lf 16980549853)) (node (node (lf 86441664369572614550765582) (lf 1157515273583230988) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16980091067) (lf 93468018163726) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675162) (lf 134153572876356) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457357)) (node (node (lf 102816082665643) (lf 1157562553523453978) (lf 102816082665643) (lf 102816082665643)) (node (lf 47284235075655) (lf 945837291111759892) (lf 47284235075655) (lf 47284235075655)) (lf 1982698) (lf 7600842263873569800208))) (node (node (node (lf 113811198828687) (lf 9371927859933582409756) (lf 113811198828687) (lf 113811198828687)) (node (lf 64324987412517) (lf 17249026170) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948497) (lf 115459056353306) (lf 16174948497) (lf 16174948497)) (lf 140204444672215)) (node (node (lf 119307280507029) (lf 9371909859828724056118) (lf 119307280507029) (lf 119307280507029)) (node (lf 9150418326558640242840) (lf 666609715362562060) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901719) (lf 945849385739665450) (lf 8120901719) (lf 8120901719)) (lf 3416479)) (node (node (lf 1319069) (lf 738678859104550926) (lf 1319069) (lf 1319069)) (node (lf 12819325111) (lf 7748542316153569624078) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 16778215494) (lf 16980353243) (lf 16980353243)) (lf 3441009)) (node (node (lf 97318390292645) (lf 91270270205990) (lf 97318390292645) (lf 97318390292645)) (node (lf 6040420427) (lf 84672461881366) (lf 6040420427) (lf 6040420427)) (lf 1925291) (lf 6641539518842936737816)))) (node (node (node (node (lf 39585103085577) (lf 7526983236581629083676) (lf 39585103085577) (lf 39585103085577)) (node (lf 11142112670088899641358) (lf 882803394304573490) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 121509793849541) (lf 9002812831175090257942) (lf 121509793849541) (lf 121509793849541)) (lf 1657395039200477232)) (node (node (lf 46731190542357) (lf 8043618172535514284062) (lf 46731190542357) (lf 46731190542357)) (node (lf 6936804533563976614036) (lf 7231799291609604079624) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 115459727441956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 69827377979483)) (node (node (lf 102265185861787) (lf 88520082333708) (lf 102265185861787) (lf 102265185861787)) (node (lf 105015911276715) (lf 1098955282677547020) (lf 105015911276715) (lf 105015911276715)) (node (lf 67626206978131) (lf 909824986230341682) (lf 67626206978131) (lf 67626206978131)) (lf 3490077)) (node (node (lf 11745435815) (lf 882794047583322132) (lf 11745435815) (lf 11745435815)) (node (lf 1564849) (lf 693635711173345300) (lf 1564849) (lf 1564849)) (node (lf 17114587351) (lf 137455463252086) (lf 17114587351) (lf 17114587351)) (lf 3539327))) (node (node (node (lf 24191134990349) (lf 9297933718055750565916) (lf 24191134990349) (lf 24191134990349)) (node (lf 3288670225) (lf 111059332055110) (lf 3288670225) (lf 3288670225)) (node (lf 43435743043599) (lf 9224470997635414523926) (lf 43435743043599) (lf 43435743043599)) (lf 68727329169461)) (node (node (lf 1237015) (lf 9298140884738121613342) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 9076563770976462258184) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470204565) (lf 107763280150566) (lf 134704470204565) (lf 134704470204565)) (lf 9372081034554964132026)) (node (node (lf 8117288054694580748428) (lf 909815644542287880) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094124077) (lf 9002677718788222386190) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139035) (lf 9224471013028577312818) (lf 138003542139035) (lf 138003542139035)) (lf 3375425)) (node (node (lf 11342766217) (lf 765700457674129434) (lf 11342766217) (lf 11342766217)) (node (lf 46184589230149) (lf 7231925398996240449556) (lf 46184589230149) (lf 46184589230149)) (lf 1826977) (lf 7379409277394614468624))) (node (node (node (lf 43433863667727) (lf 9297996768450533867548) (lf 43433863667727) (lf 43433863667727)) (node (lf 3892740147) (lf 1126010968322555978) (lf 3892740147) (lf 3892740147)) (node (lf 7583965257) (lf 9224173762259030786074) (lf 7583965257) (lf 7583965257)) (lf 1117027414004367540)) (node (node (lf 14429905047) (lf 8043618184630142189620) (lf 14429905047) (lf 14429905047)) (node (lf 3825541145) (lf 9224281838754483224584) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748119) (lf 7231925411090868355114) (lf 119311441748119) (lf 119311441748119)) (lf 140204578889951)) (node (node (lf 105014032031887) (lf 882794047046451212) (lf 105014032031887) (lf 105014032031887)) (node (lf 12684992669) (lf 97866064740366) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 9224471022924181962820) (lf 6241869909) (lf 6241869909)) (lf 3539285)) (node (node (lf 128654538801323) (lf 90170758578212) (lf 128654538801323) (lf 128654538801323)) (node (lf 12101460473106039095364) (lf 111060607123476) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 196820500791334) (lf 7527172381168909221904))) (node (node (node (lf 44531361882121) (lf 7527046288075924013086) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 630578719320277000) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5772050515) (lf 137449289236506) (lf 5772050515) (lf 5772050515)) (lf 1144050661371822294)) (node (node (lf 6789122479188201341064) (lf 9372080996614564446262) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33539064422427) (lf 9002686724887965515788) (lf 33539064422427) (lf 33539064422427)) (node (lf 5973385241) (lf 1125993373518839850) (lf 5973385241) (lf 5973385241)) (lf 3547567)) (node (node (lf 29140078370853) (lf 882794047180668942) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 9224281842053018107918) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 115462277578826) (lf 14832803997) (lf 14832803997)) (lf 3539313)) (node (node (lf 95119232770189) (lf 17248337958) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053962173398221003) (lf 747680006213517334) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16175161549) (lf 8043492068447412797464))))) (node (node (node (node (node (lf 1368201) (lf 9371765728147973521432) (lf 1368201) (lf 1368201)) (node (lf 11879686309) (lf 93469293461546) (lf 11879686309) (lf 11879686309)) (node (lf 1679437) (lf 7231889371298733047830) (lf 1679437) (lf 1679437)) (lf 16980517069)) (node (node (lf 97316511015053) (lf 6715425577628246376478) (lf 97316511015053) (lf 97316511015053)) (node (lf 103915996995749) (lf 7748272096877392019464) (lf 103915996995749) (lf 103915996995749)) (node (lf 1089990970954121427) (lf 6567806592340562624548) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 2039929)) (node (node (lf 32437673631771) (lf 8043744288718243676218) (lf 32437673631771) (lf 32437673631771)) (node (lf 67624193450011) (lf 7453250294686092181516) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384969) (lf 9224281857446180896810) (lf 14564384969) (lf 14564384969)) (lf 3490065)) (node (node (lf 99517413531813) (lf 17248141326) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 134149948997646) (lf 17114325151) (lf 17114325151)) (node (lf 6376087583) (lf 137452510462026) (lf 6376087583) (lf 6376087583)) (lf 3506553))) (node (node (node (lf 11342651529) (lf 8855148809891132719132) (lf 11342651529) (lf 11342651529)) (node (lf 105015105904783) (lf 1157559256599134258) (lf 105015105904783) (lf 105015105904783)) (node (lf 13758980237) (lf 909809593067552790) (lf 13758980237) (lf 13758980237)) (lf 16443662547)) (node (node (lf 46182978224149) (lf 7600959365160463040542) (lf 46182978224149) (lf 46182978224149)) (node (lf 31339772796951) (lf 9002704737087451774984) (lf 31339772796951) (lf 31339772796951)) (node (lf 134705007206611) (lf 7231889380094826070054) (lf 134705007206611) (lf 134705007206611)) (lf 69277487677498)) (node (node (lf 1286173) (lf 725156514947497992) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 9002956940865608237068) (lf 102816351084699) (lf 102816351084699)) (node (lf 67626341195851) (lf 1125997771565350962) (lf 67626341195851) (lf 67626341195851)) (lf 3391789)) (node (node (lf 31338833174565) (lf 1157559254585868308) (lf 31338833174565) (lf 31338833174565)) (node (lf 1548449) (lf 6272640663966070390804) (lf 1548449) (lf 1548449)) (lf 778329) (lf 7822104113566684741648))) (node (node (node (lf 112711552868493) (lf 8043591149838238384156) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702673) (lf 134151224066118) (lf 11879702673) (lf 11879702673)) (node (lf 122059751022794) (lf 747682205236772890) (lf 122059751022794) (lf 122059751022794)) (lf 136905641320661)) (node (node (lf 29688827412503) (lf 7527055302971760164908) (lf 29688827412503) (lf 29688827412503)) (node (lf 135802505322663) (lf 9002812823478508863496) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 9076707902657212792870) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14020102025499227619420)) (node (node (lf 17044242358287) (lf 1107974028146950152) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107765) (lf 7748326143371455447054) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356763) (lf 1107993268392083524) (lf 138003676356763) (lf 138003676356763)) (lf 3522881)) (node (node (lf 11342749833) (lf 945844442769276954) (lf 11342749833) (lf 11342749833)) (node (lf 116561924391109) (lf 9076599806370551054356) (lf 116561924391109) (lf 116561924391109)) (lf 1777873) (lf 7822176171160722800656))) (node (node (node (lf 10671497359) (lf 8043699236229295472668) (lf 10671497359) (lf 10671497359)) (node (lf 102266796671155) (lf 1098993768604794962) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948559) (lf 945840589646643226) (lf 16174948559) (lf 16174948559)) (lf 69827109511223)) (node (node (lf 48929945346069) (lf 9371846809433940754486) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639129) (lf 137448081276936) (lf 12416639129) (lf 12416639129)) (node (lf 999917878962176150) (lf 9076599818465178959914) (lf 999917878962176150) (lf 999917878962176150)) (lf 1056893)) (node (node (lf 8191210140627843072142) (lf 10805673996) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 9002893891570336563214) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 1126010965704917062) (lf 8389369941) (lf 8389369941)) (lf 3473761)) (node (node (lf 26941055131661) (lf 17248321572) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270277) (lf 134150351650836) (lf 14564270277) (lf 14564270277)) (lf 16644964552) (lf 7896134284241535614992)))) (node (node (node (node (lf 91269532598408) (lf 7896134288639582126104) (lf 91269532598408) (lf 91269532598408)) (node (lf 11611185293) (lf 11408850977) (lf 11611185293) (lf 11611185293)) (node (lf 44535388872717) (lf 9002776802378071228438) (lf 44535388872717) (lf 44535388872717)) (lf 138554573144268)) (node (node (lf 114910844559501) (lf 6863008537417445982238) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702322573461) (lf 6567707497755597504520) (lf 134702322573461) (lf 134702322573461)) (node (lf 133055538446547) (lf 107763145932836) (lf 133055538446547) (lf 133055538446547)) (lf 16712130805)) (node (node (lf 31887850700827) (lf 9371927876426256826426) (lf 31887850700827) (lf 31887850700827)) (node (lf 67623924883483) (lf 97865930522636) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711885013) (lf 137450362978346) (lf 16711885013) (lf 16711885013)) (lf 3424537)) (node (node (lf 12081004709) (lf 1125988427059118094) (lf 12081004709) (lf 12081004709)) (node (lf 499761) (lf 9224470993237368012814) (lf 499761) (lf 499761)) (node (lf 6375989279) (lf 134154512400466) (lf 6375989279) (lf 6375989279)) (lf 3416479))) (node (node (node (lf 110512261243017) (lf 6862945485923151052828) (lf 110512261243017) (lf 110512261243017)) (node (lf 855780697969049742) (lf 945863684692525124) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832738501) (lf 1107967979624644630) (lf 14832738501) (lf 14832738501)) (lf 16577880243)) (node (node (lf 117110136316053) (lf 8043699237328807100446) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633258007) (lf 9076545756577952743432) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470319253) (lf 93469628776486) (lf 134704470319253) (lf 134704470319253)) (lf 140204578791643)) (node (node (lf 51129237069837) (lf 738678858701897736) (lf 51129237069837) (lf 51129237069837)) (node (lf 7010609527555859234970) (lf 137448349712396) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626072694811) (lf 115460666966066) (lf 67626072694811) (lf 67626072694811)) (lf 3457327)) (node (node (lf 10920724719606218145800) (lf 88520752939030) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 2105529) (lf 9076545763175022510100) (lf 2105529) (lf 2105529)) (lf 1056857) (lf 6862891436130552741904))) (node (node (node (lf 112161729937549) (lf 7379535384781250838556) (lf 112161729937549) (lf 112161729937549)) (node (lf 16174686381) (lf 137449758998598) (lf 16174686381) (lf 16174686381)) (node (lf 122059751022734) (lf 93468823470106) (lf 122059751022734) (lf 122059751022734)) (lf 134706483601589)) (node (node (lf 10671562903) (lf 7600977387255553949740) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651826838) (lf 909801896486158344) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106587159) (lf 9076743931454231822374) (lf 48934106587159) (lf 48934106587159)) (lf 14020102025498824769596)) (node (node (lf 52228882915343) (lf 725162012774154252) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107381) (lf 91268994875406) (lf 12685107381) (lf 12685107381)) (node (lf 138003407790235) (lf 9224281871739832057924) (lf 138003407790235) (lf 138003407790235)) (lf 3457353)) (node (node (lf 3087368235) (lf 1157559254988521498) (lf 3087368235) (lf 3087368235)) (node (lf 14228750533) (lf 9002893894868871446548) (lf 14228750533) (lf 14228750533)) (lf 1712289) (lf 8043555114444149587984))) (node (node (node (lf 11745353871) (lf 8855419025868775440412) (lf 11745353871) (lf 11745353871)) (node (lf 1482805) (lf 16509747233) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 1125984577425817626) (lf 14027432081) (lf 14027432081)) (lf 140204444672243)) (node (node (lf 84628054252200188107194376) (lf 9371873831031705026614) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16711622837) (lf 7231763265011608305676) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553951382) (lf 9002893906963499352106) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2105597)) (node (node (lf 270361) (lf 1125988426924900364) (lf 270361) (lf 270361)) (node (lf 4228243487) (lf 9530032142) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 1126015363751493702) (lf 8389369885) (lf 8389369885)) (lf 3457383)) (node (node (lf 33538124849165) (lf 1157518573862993958) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 9224470996535902896148) (lf 1663051) (lf 1663051)) (lf 136355549610152) (lf 6862891440528599253016)))) (node (node (node (node (lf 40134926016521) (lf 6641539521041959993372) (lf 40134926016521) (lf 40134926016521)) (node (lf 25841409253391) (lf 1157559256062263338) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082885) (lf 801723201742061590) (lf 114912724082885) (lf 114912724082885)) (lf 138554572898476)) (node (node (lf 7674638256168252833928) (lf 7527109338470707314718) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103915996881045) (lf 81372987424776) (lf 103915996881045) (lf 103915996881045)) (node (lf 46734814781461) (lf 1098968476817080356) (lf 46734814781461) (lf 46734814781461)) (lf 16712114361)) (node (node (lf 102815008792731) (lf 9371909873022863589454) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001394393267) (lf 9076680866765797359628) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711884953) (lf 107764085456946) (lf 16711884953) (lf 16711884953)) (lf 3391773)) (node (node (lf 3691372583) (lf 765700457271476244) (lf 3691372583) (lf 3691372583)) (node (lf 96718788214909369626001440) (lf 9076473705580984451092) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587355) (lf 9224480037820018114642) (lf 17114587355) (lf 17114587355)) (lf 3539325))) (node (node (node (lf 42333143965709) (lf 7600833263271384809500) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288703017) (lf 1126007667640188996) (lf 3288703017) (lf 3288703017)) (node (lf 8117504253868195217548) (lf 134150485868566) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007157)) (node (node (lf 116560313385109) (lf 8043744273325080887326) (lf 116560313385109) (lf 116560313385109)) (node (lf 101717107957911) (lf 7748398197666958622728) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206597) (lf 801731997835083814) (lf 134705007206597) (lf 134705007206597)) (lf 138004481663163)) (node (node (lf 86322065875085) (lf 765686712101060616) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224218816401005428890) (lf 7453151216593801478158) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138003542139091) (lf 134152364916786) (lf 138003542139091) (lf 138003542139091)) (lf 3359031)) (node (node (lf 11342766245) (lf 1125988427595989014) (lf 11342766245) (lf 11342766245)) (node (lf 9445588753034933305504) (lf 93468420816916) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1827033) (lf 8043483056850111528976))) (node (node (node (lf 25840603766799) (lf 8043618171436002656284) (lf 25840603766799) (lf 25840603766799)) (node (lf 1466419) (lf 17248632906) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 7748434236359582302234) (lf 5436448841) (lf 5436448841)) (lf 139104664330421)) (node (node (lf 12282224791) (lf 7896026217641687826484) (lf 12282224791) (lf 12282224791)) (node (lf 8120639543) (lf 1125974681821167624) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003799) (lf 9076897053841562697766) (lf 65426781003799) (lf 65426781003799)) (lf 9445872513900345000124)) (node (node (lf 87421577519247) (lf 747686058225090572) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685058221) (lf 9002776797980024717326) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029609626) (lf 135253084520516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490125)) (node (node (lf 129205167038635) (lf 747687708901818404) (lf 129205167038635) (lf 129205167038635)) (node (lf 1646665) (lf 9932685332) (lf 1646665) (lf 1646665)) (lf 974919) (lf 8043564121643404345360))) (node (node (node (lf 927837191354318991) (lf 6862945487022662680606) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 64324987412501) (lf 1157562559563251828) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 9076743924857162055706) (lf 1728595) (lf 1728595)) (lf 140204444672183)) (node (node (lf 101715094446217) (lf 9371927874227233570870) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 9002677717688710758412) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 11409080362) (lf 5973401625) (lf 5973401625)) (lf 3449251)) (node (node (lf 1319065) (lf 747686058359308302) (lf 1319065) (lf 1319065)) (node (lf 12819325103) (lf 111060204470286) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 1108019656671526982) (lf 14832853149) (lf 14832853149)) (lf 3457393)) (node (node (lf 97318390292621) (lf 909818394999078950) (lf 97318390292621) (lf 97318390292621)) (node (lf 6040436811) (lf 9002704744784033169430) (lf 6040436811) (lf 6040436811)) (lf 16846250187) (lf 6862900447727854010392)))) (node (node (node (node (lf 39585103151113) (lf 7600770212876601507868) (lf 39585103151113) (lf 39585103151113)) (node (lf 97318524510375) (lf 97867339972658) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980293) (lf 9076599807470062682134) (lf 13758980293) (lf 13758980293)) (lf 1974481)) (node (node (lf 46732801155093) (lf 8855274911780210950174) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 82472499068936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400518164) (lf 134151425392676) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 69827377979451)) (node (node (lf 119857371906203) (lf 10805583942) (lf 119857371906203) (lf 119857371906203)) (node (lf 105015911276699) (lf 1107962482066505740) (lf 105015911276699) (lf 105015911276699)) (node (lf 51133398278171) (lf 945853783786176562) (lf 51133398278171) (lf 51133398278171)) (lf 3359007)) (node (node (lf 12282306727) (lf 88520618721300) (lf 12282306727) (lf 12282306727)) (node (lf 1564833) (lf 84672327663636) (lf 1564833) (lf 1564833)) (node (lf 14967038111) (lf 9224480056511715786868) (lf 14967038111) (lf 14967038111)) (lf 5756068777307456864272))) (node (node (node (lf 41783321034765) (lf 7527055294175667142684) (lf 41783321034765) (lf 41783321034765)) (node (lf 7583703081) (lf 115459526115398) (lf 7583703081) (lf 7583703081)) (node (lf 52232104534031) (lf 738675005982015514) (lf 52232104534031) (lf 52232104534031)) (lf 68177774944340)) (node (node (lf 30238650343447) (lf 9371927861033094037534) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322675) (lf 9224137723566407106568) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002018649834406084) (lf 945847186716409894) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9298289549712696230074)) (node (node (lf 8117414157133615939732) (lf 945844441561317384) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094124061) (lf 9076464695083194810382) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066955) (lf 909834881834991684) (lf 122610245066955) (lf 122610245066955)) (lf 3408193)) (node (node (lf 97318121808009) (lf 801729254693158938) (lf 97318121808009) (lf 97318121808009)) (node (lf 5100863557) (lf 801722102230433812) (lf 5100863557) (lf 5100863557)) (lf 1810649) (lf 7526983229984559317008))) (node (node (node (lf 25290780835855) (lf 9371783744745506291740) (lf 25290780835855) (lf 25290780835855)) (node (lf 3892756531) (lf 14093533217) (lf 3892756531) (lf 3892756531)) (node (lf 5436416017) (lf 882790194058133530) (lf 5436416017) (lf 5436416017)) (lf 1135041812513849524)) (node (node (lf 963870386419859607) (lf 8043708256622689763380) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8120639529) (lf 115457848393736) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068499) (lf 801734196858339370) (lf 135804653068499) (lf 135804653068499)) (lf 1153061709118423230)) (node (node (lf 122606218076303) (lf 88520081850380) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980091053) (lf 9002812826777043746830) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 945866977925742662) (lf 6241869901) (lf 6241869901)) (lf 3391835)) (node (node (lf 128655344107691) (lf 909817295487451172) (lf 128655344107691) (lf 128655344107691)) (node (lf 12101460473106039095304) (lf 9076707892761608142868) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 16712081609) (lf 7600959357463881646096))) (node (node (node (lf 82208726765350394861289480) (lf 7600833264370896437278) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 93091568025198314593222676) (lf 76974940848136) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6040485971) (lf 9076897047244492931098) (lf 6040485971) (lf 6040485971)) (lf 1144050661371822262)) (node (node (lf 7969822190145161576596) (lf 8043681238323460374586) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 67624059232283) (lf 747674508655378444) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901705) (lf 7748542331546732412970) (lf 8120901705) (lf 8120901705)) (lf 3375377)) (node (node (lf 28590255439909) (lf 88520216068110) (lf 28590255439909) (lf 28590255439909)) (node (lf 12819292319) (lf 115458251046926) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 9076743951245441122378) (lf 14832738461) (lf 14832738461)) (lf 3408249)) (node (node (lf 11611234469) (lf 1107976778603741222) (lf 11611234469) (lf 11611234469)) (node (lf 119860593524939) (lf 7748380190965030502422) (lf 119860593524939) (lf 119860593524939)) (lf 16175161517) (lf 7822176175558769311768))))) (node (node (node (node (node (lf 1237135) (lf 8043618169236979400728) (lf 1237135) (lf 1237135)) (node (lf 11879686285) (lf 93467145977898) (lf 11879686285) (lf 11879686285)) (node (lf 44535388921925) (lf 765694404723032086) (lf 44535388921925) (lf 44535388921925)) (lf 16980517037)) (node (node (lf 114908697059469) (lf 6862999530218191224862) (lf 114908697059469) (lf 114908697059469)) (node (lf 103915996995733) (lf 78074452492296) (lf 103915996995733) (lf 103915996995733)) (node (lf 119861130461395) (lf 93469494558756) (lf 119861130461395) (lf 119861130461395)) (lf 113643749955258445950812216)) (node (node (lf 50029859676187) (lf 8855419042361449857082) (lf 50029859676187) (lf 50029859676187)) (node (lf 32439015923739) (lf 7748398199865981878284) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885015) (lf 115460130095146) (lf 16711885015) (lf 16711885015)) (lf 3522833)) (node (node (lf 98967590600869) (lf 1098966829294845966) (lf 98967590600869) (lf 98967590600869)) (node (lf 516157) (lf 135249460641806) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 9076897073632771997770) (lf 8523604055) (lf 8523604055)) (lf 3539321))) (node (node (node (lf 13490135177) (lf 9150296715071022415900) (lf 13490135177) (lf 13490135177)) (node (lf 855780697969082534) (lf 1125997774183022642) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14027432133) (lf 945838390623387670) (lf 14027432133) (lf 14027432133)) (lf 16443662515)) (node (node (lf 46182978256917) (lf 8043681222930297585694) (lf 46182978256917) (lf 46182978256917)) (node (lf 34638307680279) (lf 9076491713382424199176) (lf 34638307680279) (lf 34638307680279)) (node (lf 121510330785941) (lf 765703200816054310) (lf 121510330785941) (lf 121510330785941)) (lf 140204713140467)) (node (node (lf 15944730714125) (lf 725157614459142152) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001260109995) (lf 9076743917160580661260) (lf 138001260109995) (lf 138001260109995)) (node (lf 67626341195803) (lf 7748542335944778924082) (lf 67626341195803) (lf 67626341195803)) (lf 3457325)) (node (node (lf 22542605918217) (lf 1107974028952256532) (lf 22542605918217) (lf 22542605918217)) (node (lf 2105533) (lf 7748380189865518874644) (lf 2105533) (lf 2105533)) (lf 761945) (lf 7895891089861657165840))) (node (node (node (lf 112711552966797) (lf 6863008536317934354460) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686383) (lf 135247849635873) (lf 16174686383) (lf 16174686383)) (node (lf 999913480378728590) (lf 91269800181786) (lf 999913480378728590) (lf 999913480378728590)) (lf 136905641320629)) (node (node (lf 47281013456919) (lf 9371765739143089799212) (lf 47281013456919) (lf 47281013456919)) (node (lf 135801968320663) (lf 9076599799773481287688) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002018649834291348) (lf 9224281855247157641254) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 14020102025499227619388)) (node (node (lf 34636696870935) (lf 1125988426656464904) (lf 34636696870935) (lf 34636696870935)) (node (lf 4094009373) (lf 84671925010446) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855819) (lf 1126007667170000964) (lf 138003407855819) (lf 138003407855819)) (lf 3547567)) (node (node (lf 6789194545579406164104) (lf 1157540563290570778) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 116561924391109) (lf 9224173758960495902740) (lf 116561924391109) (lf 116561924391109)) (lf 2105561) (lf 6420241635954756255760))) (node (node (node (lf 11745239183) (lf 8043708243428550230044) (lf 11745239183) (lf 11745239183)) (node (lf 133053122248883) (lf 1108000967859552338) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027448465) (lf 10335338522) (lf 14027448465) (lf 14027448465)) (lf 66528440148023)) (node (node (lf 84626873552489231146975240) (lf 9371864823832450269238) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16711622839) (lf 9076897037348888281096) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 882798990151155754) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1056889)) (node (node (lf 1318945) (lf 1098966829160628236) (lf 1318945) (lf 1318945)) (node (lf 4228309039) (lf 9076680867865308987406) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 14093533254) (lf 6241820701) (lf 6241820701)) (lf 3490145)) (node (node (lf 33538124898341) (lf 1098968479837356068) (lf 33538124898341) (lf 33538124898341)) (node (lf 119310502109321) (lf 135249863294996) (lf 119310502109321) (lf 119310502109321)) (lf 16644964520) (lf 8043708236831480463376)))) (node (node (node (node (lf 1122313) (lf 8043744270026546003992) (lf 1122313) (lf 1122313)) (node (lf 12684992653) (lf 11409825834) (lf 12684992653) (lf 12684992653)) (node (lf 51132458639373) (lf 9076563778673043652630) (lf 51132458639373) (lf 51132458639373)) (lf 138554573144236)) (node (node (lf 7674566190327676371080) (lf 8043600158137004769310) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101716973625493) (lf 7231790284410349322248) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 909817289648947236) (lf 1744981) (lf 1744981)) (lf 16712130777)) (node (node (lf 49480036745243) (lf 8043744299713359953998) (lf 49480036745243) (lf 49480036745243)) (node (lf 94905178124558541550600218) (lf 9002812825677532119052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368537) (lf 9224480015829785559082) (lf 14564368537) (lf 14564368537)) (lf 3473689)) (node (node (lf 1368103) (lf 725164212334313492) (lf 1368103) (lf 1368103)) (node (lf 466993) (lf 675621312663830548) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 135254024044626) (lf 8523603999) (lf 8523603999)) (lf 3441021))) (node (node (node (lf 900812294652559497) (lf 8043537106642709839900) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 855780147877691534) (lf 13154656324) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121509793800333) (lf 1125982378402562070) (lf 121509793800333) (lf 121509793800333)) (lf 16846315731)) (node (node (lf 117110136348821) (lf 7896134291938117009438) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633159703) (lf 7231889363602151653384) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771141) (lf 9076563787469136674854) (lf 134704738771141) (lf 134704738771141)) (lf 140204578791611)) (node (node (lf 85837127663781805736280084) (lf 747672307484598280) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150620029098) (lf 9224470992137856385036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 67626072629275) (lf 9002956961756329164850) (lf 67626072629275) (lf 67626072629275)) (lf 3522863)) (node (node (lf 10920724719606218129416) (lf 10805755926) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1450145) (lf 6567806583544469602324) (lf 1450145) (lf 1450145)) (lf 1056849) (lf 7379400270195359711248))) (node (node (node (lf 112161730035853) (lf 7527109337371195686940) (lf 112161730035853) (lf 112161730035853)) (node (lf 11879653521) (lf 945866983227408458) (lf 11879653521) (lf 11879653521)) (node (lf 122059683872910) (lf 9076563780872066908186) (lf 122059683872910) (lf 122059683872910)) (lf 139104933028053)) (node (node (lf 100615985504407) (lf 7600959373956556062766) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655861) (lf 945830694041993224) (lf 3825655861) (lf 3825655861)) (node (lf 52232641470487) (lf 134151559610406) (lf 52232641470487) (lf 52232641470487)) (lf 16980599029)) (node (node (lf 52231030431771) (lf 725164211797442572) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685107373) (lf 7231889366900686536718) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675210) (lf 115461874925636) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490121)) (node (node (lf 3892674603) (lf 1107974029354909722) (lf 3892674603) (lf 3892674603)) (node (lf 5839069255) (lf 9076680871163843870740) (lf 5839069255) (lf 5839069255)) (lf 9445732885817342951584) (lf 7379481334988652527632))) (node (node (node (lf 13892837519) (lf 9150566931048665137180) (lf 13892837519) (lf 13892837519)) (node (lf 31339638579237) (lf 16509837430) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948553) (lf 111061009776666) (lf 16174948553) (lf 16174948553)) (lf 136905775538391)) (node (node (lf 84122774184073) (lf 9371900852629469298742) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416524441) (lf 78074720927756) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 9224254835848416624682) (lf 5973401685) (lf 5973401685)) (lf 2105593)) (node (node (lf 270353) (lf 725160913396727822) (lf 270353) (lf 270353)) (node (lf 8523341871) (lf 1107963581578133518) (lf 8523341871) (lf 8523341871)) (node (lf 14832853205) (lf 16375513158) (lf 14832853205) (lf 14832853205)) (lf 3375473)) (node (node (lf 11068316686594672508940) (lf 801732003941990438) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 50033081294923) (lf 6051225692985136201750) (lf 50033081294923) (lf 50033081294923)) (lf 2056427) (lf 7526974227183351070744)))) (node (node (node (node (lf 40134926082057) (lf 6862900449926877265948) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637770743823) (lf 1107978977626996778) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027432139) (lf 7453286328980669349910) (lf 14027432139) (lf 14027432139)) (lf 1657395039200477232)) (node (node (lf 1220629) (lf 7822257243650597011486) (lf 1220629) (lf 1220629)) (node (lf 134702859460773) (lf 9002677715489687502856) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135158293) (lf 1107975676206039076) (lf 64327135158293) (lf 64327135158293)) (lf 9445854497302812229816)) (node (node (lf 120409073885339) (lf 9372062995410194464846) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916399583387) (lf 945832893065248780) (lf 103916399583387) (lf 103916399583387)) (node (lf 9150562459341049888920) (lf 9002893911361545863218) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3440925)) (node (node (lf 29689901285415) (lf 1157518572655034388) (lf 29689901285415) (lf 29689901285415)) (node (lf 1564861) (lf 9224047658170929299476) (lf 1564861) (lf 1564861)) (node (lf 14967070879) (lf 135256305746036) (lf 14967070879) (lf 14967070879)) (lf 3359103))) (node (node (node (lf 42334217707533) (lf 7822194192156302082076) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288702993) (lf 111055641034785) (lf 3288702993) (lf 3288702993)) (node (lf 1695823) (lf 135249997512726) (lf 1695823) (lf 1695823)) (lf 68727597867093)) (node (node (lf 116560313417877) (lf 8855419026968287068190) (lf 116560313417877) (lf 116560313417877)) (node (lf 135802102669491) (lf 93467615510536) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330671253) (lf 97867675353126) (lf 121510330671253) (lf 121510330671253)) (lf 9372081034555501134010)) (node (node (lf 121506572230797) (lf 801729253485199368) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227823600260169882) (lf 7748299121773691174926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733439131) (lf 135251876560946) (lf 121510733439131) (lf 121510733439131)) (lf 3522871)) (node (node (lf 11879653543) (lf 738678859909857306) (lf 11879653543) (lf 11879653543)) (node (lf 1613893) (lf 9002776801278559600660) (lf 1613893) (lf 1613893)) (lf 1827025) (lf 6346391609265000529936))) (node (node (node (lf 43432789811215) (lf 8855274910680699322396) (lf 43432789811215) (lf 43432789811215)) (node (lf 32439284441139) (lf 1098989370558283850) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965261) (lf 97866870046746) (lf 7583965261) (lf 7583965261)) (lf 1135043461982863572)) (node (node (lf 14429708439) (lf 9371765743541136310324) (lf 14429708439) (lf 14429708439)) (node (lf 3825639449) (lf 7748542312855034740744) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 9224471006431507546150) (lf 65426780905495) (lf 65426780905495)) (lf 115457138711704186634616894)) (node (node (lf 105014032031895) (lf 765700456734605324) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685058205) (lf 9076563774274997141518) (lf 12685058205) (lf 12685058205)) (node (lf 9224362949183415074970) (lf 137452107808836) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391829)) (node (node (lf 129205167055019) (lf 765702107411333156) (lf 129205167055019) (lf 129205167055019)) (node (lf 40136939708425) (lf 1098959680724058132) (lf 40136939708425) (lf 40136939708425)) (lf 974887) (lf 9371765723749927010320))) (node (node (node (lf 1187857) (lf 8043537107742221467678) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 1126035157578367094) (lf 64325255864357) (lf 64325255864357)) (node (lf 50033618231379) (lf 134150754304026) (lf 50033618231379) (lf 50033618231379)) (lf 136905775308983)) (node (node (lf 119307280490633) (lf 9372026953419035902006) (lf 119307280490633) (lf 119307280490633)) (node (lf 33539064487963) (lf 6124994649384040972300) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973385289) (lf 1098971775351963690) (lf 5973385289) (lf 5973385289)) (lf 3482023)) (node (node (lf 1319057) (lf 765700456868823054) (lf 1319057) (lf 1319057)) (node (lf 12819325087) (lf 9002920913168100835342) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 1126034055449444422) (lf 14832804045) (lf 14832804045)) (lf 3482023)) (node (node (lf 11879686315) (lf 945847192018108454) (lf 11879686315) (lf 11879686315)) (node (lf 120410416455883) (lf 9076491721079005593622) (lf 120410416455883) (lf 120410416455883)) (lf 16846250155) (lf 7600770210677578252312)))) (node (node (node (node (lf 10268844169) (lf 7822131141761518780444) (lf 10268844169) (lf 10268844169)) (node (lf 97318524510351) (lf 909824992068845618) (lf 97318524510351) (lf 97318524510351)) (node (lf 112713566560397) (lf 107762206408726) (lf 112713566560397) (lf 112713566560397)) (lf 1974449)) (node (node (lf 46732801187861) (lf 9150422816960100646942) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 6051225685288554807304) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307530437) (lf 135250937036836) (lf 119311307530437) (lf 119311307530437)) (lf 68727731871803)) (node (node (lf 981886983952629915) (lf 111061479989322) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 138001528610995) (lf 1125976880844423180) (lf 138001528610995) (lf 138001528610995)) (node (lf 51133398212635) (lf 11945951282) (lf 51133398212635) (lf 51133398212635)) (lf 3490079)) (node (node (lf 12282355879) (lf 909815645347594260) (lf 12282355879) (lf 12282355879)) (node (lf 2105535) (lf 9002704743684521541652) (lf 2105535) (lf 2105535)) (lf 17114587343) (lf 6346364587667236257808))) (node (node (node (lf 41784394776589) (lf 7600842270470639566876) (lf 41784394776589) (lf 41784394776589)) (node (lf 7583703057) (lf 573473) (lf 7583703057) (lf 7583703057)) (node (lf 52232104501263) (lf 7748371185964799000602) (lf 52232104501263) (lf 52232104501263)) (lf 68177774944308)) (node (node (lf 47830836387863) (lf 9371765736944066543656) (lf 47830836387863) (lf 47830836387863)) (node (lf 100617327796375) (lf 7231925392399170682888) (lf 100617327796375) (lf 100617327796375)) (node (lf 8117540287063797563540) (lf 11140644902) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9372076526007534436538)) (node (node (lf 8117414157133615939724) (lf 10805641224) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389107771) (lf 82472901722126) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356819) (lf 945863679390826564) (lf 138003676356819) (lf 138003676356819)) (lf 3440961)) (node (node (lf 11879653541) (lf 882794047985975322) (lf 11879653541) (lf 11879653541)) (node (lf 5637734469) (lf 7748434233061047418900) (lf 5637734469) (lf 5637734469)) (lf 1810641) (lf 7600770206279531741200))) (node (node (node (lf 42882966880271) (lf 7527172387765978988572) (lf 42882966880271) (lf 42882966880271)) (node (lf 102816619602099) (lf 14094180434) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965201) (lf 107762474844186) (lf 7583965201) (lf 7583965201)) (lf 2023543)) (node (node (lf 1253401) (lf 8043744285419708792884) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 9076743914961557405704) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631447) (lf 7748434245155675324458) (lf 122609976631447) (lf 122609976631447)) (lf 1153061708849987774)) (node (node (lf 7010483411371519295630) (lf 909815644810723340) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228341815) (lf 9076599803072016171022) (lf 4228341815) (lf 4228341815)) (node (lf 8389369947) (lf 13556596806) (lf 8389369947) (lf 8389369947)) (lf 3375457)) (node (node (lf 128655344124075) (lf 945846092506480676) (lf 128655344124075) (lf 128655344124075)) (node (lf 12101460473106039078920) (lf 115458653700116) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16712081577) (lf 7822320286348798918672))) (node (node (node (lf 82209907429036952849072140) (lf 8043555122140730982430) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101716973740197) (lf 9002641686692668473352) (lf 101716973740197) (lf 101716973740197)) (node (lf 6040502355) (lf 9224480007033692536858) (lf 6040502355) (lf 6040502355)) (lf 1117028513516011702)) (node (node (lf 7969822190145161576584) (lf 8043699252721969889338) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638576115739) (lf 7748380185467472363532) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973286937) (lf 111062083518506) (lf 5973286937) (lf 5973286937)) (lf 3408145)) (node (node (lf 2953117733) (lf 909815644944941070) (lf 2953117733) (lf 2953117733)) (node (lf 17114325175) (lf 9002956941965119864846) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 9224317903835385970762) (lf 16980353181) (lf 16980353181)) (lf 3424633)) (node (node (lf 103915460059277) (lf 1125991177113255974) (lf 103915460059277) (lf 103915460059277)) (node (lf 128656686547147) (lf 91269531746326) (lf 128656686547147) (lf 128656686547147)) (lf 16980467917) (lf 7527046284777389129752))))))
set_option maxRecDepth 524288 in
private def p26360 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xec41d68da9040225a401489430012071a07ec6250ba5010e37d8712805708f411c802b0dde174437685f30bde03f432b86350dd619f42f886f10b8e17042f385e504fa12fc21886150086239a13ec4a90052172c2e383ea847b17cc71982398dd61bbc47c86ed11f609f411c86350c6e185c47785f10de21bbc37685cb0bce17940c28e170c2908e611e81790dd61bc447b86ed11f61b84018820d118e08e41a481f10e4a1c9c37986f70ee21e4436685a90c3508f613e802b0be2174437586ef0de223dc37688fb0dc2172c2e083b3074e0504425856d06961b343c586f30ee2273432b89891c2e1854473818508ae22fc11e861a84fb00ac2e886eb0dde23e437688fb11ae196431c8617139900ae37586ef11f21bb447d86e1012e00ac0bc88e311ae063431c834505b2180c13e88e70e6615a437a878f0d99238e01588ed0c2e17bc2f885f30dd61bbc47c86f10dda23ec2e583a7073e0a2419788e3122e18dc47789891c2e18540c285e693131bbc37885e491db174437786ed053219622c6c32f11c500ae37586ef11f21bb447d858d0056235c31c85d10cb229aa2c6c5f10be6174437886ef0dda172c2e083b1074e084430a84350b1a12ec32b458d8be616344c4402b8ba21bbc376802b0cae16345354891800e374a015c5ef0be217cc37686eb11f617042dc83a7073e02b40578805109600ac199855511c623d4084869f13a516362f785f30ba21bac37788f90dda23ec1d683a7073e18dc31c88ef11ae02b4057829d04d620141998e3300571bac37788f90a020b7c04b816d0dda23ec425856d0696040c09787150de61c2c076800f0ec21bc447b86e10b960ecc1d8802b0c06239c0258457012616c4034806511da1634448402b8be600aa30bc617012e17bc2f980310dd61bbc47c86f111ee1bb447d83a7073e05e410688c7031a08e41a481f105121c9c19786f711c61c6448b863711de02b40578805109605b42b68132922f29d450a83091449185e2e880310dd61bbc47c86f111ee1bb447d86e10b8e170407e8179041a231c30a8239069207c42188727098e1bdc47787910c6e159436640fd8dd61bbc47c86ed11f60eb41d382a111ae18e44f489a504e2099c51240438dd61bc447b84570dda23ec2b480310dde23e437085c107660eb41d38659122e0a6c71a884b008604f43eb816f047e09ac08b811501fa23d444888050b0a14042d887650dee1dd430b4e358ad21b841d3839f02d60d2c36687930df21c6c09881031c4b0ccc13549178dde1bb432c86570dd623e447d86e10b8e17042dc8097122e02b4057854f100a212c47a816d0a020d2c71284e311e500ae7198031012e1bac37788f90dda23ec37886e1118e183c30a83490ba2179c2f2802b14d6195c32c80ad015e2014425816d05be14042b6868b0266370c3be402b8dd61bbc47c86ed11f6171c31b863911de235c0578049005637ba719c6eb0dde23e437688fb0de2172c2e083b1074e084430786150ba217c42f284350786195c4778637131127364d286eb074e17041d98141109627344c48969142a172c2e383b1075a03f440280990136235c477829f098218cc13582f5039e078401981890fae008404a49cd8dd60e9c2e083b30282212c4b489a5024e27342e383ad01fa201404c809b11ae23bc14f84c1064a38c6319826a81fb171c1d983ad01fa000c0804989942a25a437583b1074e27a410881e9118d250e4c486eb0b960ecc1d88943012601e43eb4e2f8c620ca41354e2d8652046a715c279030538a6294847c9c4f0d9c16783949c4b15842c08e209c4709240c281c69077388c19f833b1075388e418834910b537be2348dee9c4338040994e1f8c5a09aa6fec5b11bfa12720ccc1990459229645285509c3b18c41334e1b8a161302707c4630b26385470785cf07ee386628583cc9c2f0f0c2bb84349c2b15bc2b883cc9c271cf41ca4e1184120632707c463088d233e1fb8446914b121c244862f0aa92206452805900ae2202452c8a500aa233a706c6210cf9382e31682689c130c2412e4e078df61daa702c1990591380e37a877e9c0316c438a878d0ec137fe3c687249bfb1d843abc78d0ead1d9e37c87670b6137ee1a4856903e2104c39487558ed21d523cbc7990f2d1cc63c6873099b70c2c66d4df98bde184a18fc31f057637de318826a9beb17bc308495392a625441da4df38f021cca6f8c6290ba537be1e183ea9bdb188c6e84deb830a37a61aa829c9bcf17bc2e940fb82ea03ea6f2c71b072a1be43a149ed93d627b41da4de3842606826f0c28f1bbf06cc0c54ddb8162376c05b4ddd85de376e2878dd29bb30a240584997932a265c1da4dd78c62174a6eac1750a2603fa6e9c17501fd057e0b8837702bd37462fb85d29b9f17e42e94dc5869637126e6c2131b91372e2fc84029b9317dc6e447398f321ce26e4c32703bd371e20283f28db31b8c36c4dc58dca15b41ca81330e7a370e3c687149b830e543ba87770e8136fe255848a9b7b18ac2464dbb83f601226dcc62d0ba536de31682669b6b0a640c64db3842a07426d8c145022536be31785d29b4f1bc43768da69b5b107c1e64da98de21bb46d44dab824e04426d4c1fd0c1d369e20e860c9b4b049c0534da384e6096a48bc6ef0dda12b432b46678cce245a6d0c67b058613926cfc5d91485) (q (ReplayFast.packedGroup 6 0x5bc42547138dd21c4a36fc50b1bdd1b761748e228dab0ba46f5409582ee0252047c177011d024e0bb8092827b05cc09e413b82e604ea09fc173027d05960b8816482c305c40b0410182ea040234bc5f11b4d199e37586de8cc71bbc34b416382e2058a2e0c6eb0db916ae37686d489c705dc47c41ad835a0e5439f87810e41113e1ca85b11c0e1d12224c73b07290abe1ca87470e8908be22785b7089108a6114839b045d036e37782af0dd6036c315867d0de2220c0ce85e688b718ac2e943ad88b616aa014c5b90b9611345388985122600a21cfc7990e55036e37786eb0b8e16e406d85f70cc60abc314867b0cfa1394163839e855f269452140db94861bbc37585c70b720eb42e880db055e0eb42fc84e2855f16e41d686ef0ba21bac2e382af01b719ec33e80db09c90abe0048053075a17e415743ad8b9616e44418009089a0eb44a183fe875b29cc4d28883121e0b1c1d987730b8216e42a785cb0012113433383a7075a0a745118a6314aa261453589e50a5210ec13988dc921f17042dc854f1106002453985c70b7213942e5844d14aa261448b890e934b175453849438de21bbc2e585c7083a179422d83ea89c717042dc854f0b8e138c5388943130925a62ec89fa855f17042dc854f14e6298c52a852912d20aba441cd9f13f5199e37786eb0b8e16e4333402980521bbc3758882931317cc10081dc92d3001c4c248eb80f20182335c51908010e7e37786eb075a0e7c33e867b01b60b22333c62d1b4219f2331c6ed0dd618c44b440298dde1bac33186670051198e331866b11d524562a484029107220c48a49139226290a4b4c3270d6d250e2dc85cb00a611345398a4314aa250c487c43b121d250e52184d114c5244e21d8a54855f298c53889fb0b8e16e41d6839f059a139c15789b0921f1bb43758913122a1a6c487491794c6134c4d842af855e135447849118a5e0fd2441c8e90cca24423e8c7d10fc6016c3de47d591061f0c02d87d49107015c02c88828fbb22043ee490d828a018a47dc16b01360b6c0764737802608dc01987368123092c04840ff8b2a1b7a012c02501fd23e623982510125233e23088ce91ef11a42b885ce8c331ba430c45798caa15e436a48f58dda0bb43288696828305cc0a048f3876a09fc10848ef8c5a1232476c34b0d95235e282859908c6173a209c3b908aa104a39ec3450dca08c4713873d11ad239e27a80bf01d123960b780350ad604ca471c16b068e00cc09948d78dca159431d86cc918f09cc13c8bbc917f1894256848a8e070b7c28085b10e0603a2111c22303bd21ce20f804a90bb026c2b386f28e0b1da4382484b847e117c03f482b8a921002402c1e1009d1f5e25d83ca8e3b15b438e86cd0f261c6e3b4871a8f1718842e947838c4e174a39ec27d0e791dfe3bf887310ba042c415477f8efe228c083890c8c37370430d477f8212041445e477d861a073a3bac16d0ada026438e46f382da1bca3b9c6ef0dd638323a6c39501d61cfc386c7810e191d2639f83948e6f05b407680830e6b1c343c087008df71e1c15886fb0e6d1cce3cc87348e4f05ac08385850e4b380409847118ed21c42391c009044d1c761a581328c2f18e430b47158b621c0e38687810ec51bde37b87028e0f18ac24546f98f321c7237ac027019a374a379c0ed05ba04ca370c299016200940c545ab8de21bbc2e585c707d617922c6c4bb079913e61ea83bc89e70fa41e4445b8de21bbc0dd85e688af1bec38343db872a1cfc37a877f0d150ece37886ef036a179a16ec7150f1a1c2a11ec6f70ee904be3c187770e9902ae1db80a9812e131a016c6fb0e4500ae0e28188805300ac37586ef11f21bc447b86ed11f61b842e385c10b72183c3068029005a169c2d584f309f213f428088f311de239440283c3097a12fc31a80ab015a212c32c834b0c421b34273878b01de1bcc11e87710fae08fc30d402d80521bc4376802b0c1a1bac37788f911f61b842e385c10b72115c04b802d0c6a18dc31c88ef11ae12f405680af076e10741e18805109623940b6856d069602a437987150f1604bc36581030aa223d4296852f14a102a637586f111ee116c37788f905be05b437085c70b721c2c3a4877d01d20f6c34480bb09ae197c27388f2805b115c04b86eb0dde23e437888f70dda23ec37085cb07660ec4054884b02d615b41a583490d9a0e3c16e82df0f161e4c45f88050de61be43b8871b0c3604cc22d845f006223943eb802d012902a622b80970de21bb4015860d0c1e1bac37788f911ee1b842c6868b0efa1dfc3c286f30dea1be43c587730e2202a4402816d01da003c11e87d70e2708fc22f861a81531bb437588fb0dc202ac05488ef11ae159430bc3450d99163616f82d9100a02a446b445780521bc4376802b0c1a183c37585c107660e9c22b858d1096011c0a0458d8dd61bbc47c86f111ee1bb447d86e10b8e0ecc1d6856d06961b341a4878b071e0b7416f86f3117e20143b881010c3600b422d88e488af1bac37788f90dda23ec2e385c10c6a18dc26088ee86930d2c2b6868b0d9a1df413ec78d0f1508f62e583b30762011404a402980521bbc37885e6805300a44c442398c66174a014c6f10dda00ac30786eb0dde23e447d83ad074e0e7c07e85d30c6618bc6f588d70c7200a448b858c805300ac37886ed0c1e) (ReplayFast.packedGroup 6 0x140c484e3040617a476ac47101253b4e2c9844c9da307ec0ee4ecf9a5210ec68f4ecb83f63b2a766c1fd0c213b2e0ed81dd1cea090a764c5a102393b1e24983c09d8b17e41bd837303bd3aee2fc8eb5031a06240ee834d1d753b0e1ff83cd08020f2428585930ade118c1da48f78b2223da760c40b07793afe0fe8612848707ec3928eb30486063275cc1dd03b606240c68eb5069a3ae2121c34d04853af619581209d7717e474d81db1d730dd4121c243066d15f62be81409d6f15ec0a04eb5831a0ba40c441c18382062a759c1fb0e4a0ba40c64eb18a0613aa757c18906aa062a756c1b503113aae1eb83bc8b3f167c3334ea981c20072753c52907e9389e2a38e2691ef141447b4ea58be6174a751c20100993a861718e989d3f077c74c81da81b30df406c8e9d8b3a059274dc5f903b93a66124834f066d3a5e24c83be9d2b06d42f549939372049c4c94e9382e205cc192811a9bb305cc0ba8dd89d2312f46da84be9d1f0f540174e8d865e046a406c009143a17644f747f982e605d405947a782ee05c40ba880d0f4e015c3fc4e8b8c661222744ca390bb227d2743c59907693a1631882689d070ddc2cb811902c13a061ad813c9cff17d42004e7d85ce19c46f34e7b8cee0b9a72ec4e10c5612226e1c56d04fa370c6ff86cb02620c340f74833883a39723e4c51505e204023d7c7af006a00e43e447af906600dc3d742dd85ba03a273cc547080139de21883c89ceb076c1ba81dc9c9b013c025824b0125383e05b80b305d6374a014c0291c9923b601488ec94e700a45394e058052381229ac0290a6927a601489e891ef00a447b48d78052235a3b6c0290ed9173e0148e0e876b00a42e7433780520ed219ac335072e0cda0fbc1f703b539ce2fa8dd68cd710143354e7189920f4a438c8711175216e083885a9cdf18cc2464e6d8b1e0dc42274e6b8c5e3742734c6291ba1399e43288ad020a23fa43fc54b023921e6409887f021221e2732c5f706560772731c63304d1398618681d094ab0aa412c43a78bee0e9a438c90b020a21c2521c52b08f9261624983be92d304d402748999132223406087f491471a6c4514913883e0ffa392c1fb03111bc632f86d68ddf05ac1a380390e491bb613c81808dd7080421a45cb865626222e3c1a302fd16e62f885d2876717cc10081da876309f43a043ad8a5211fa1d3c32b03bd06761fb854e81b70c940ef4029948625a42e58029122600244c2402987660eb42e58a550dde1bc42f380db0dda0ec41d38e61042210c430685d100121bbc37585c70b720674005867d09d600a2730c6f10dda185420283f09cbf17644f646978be210941ff45cb8d2e17c406d86f10dde1bb42e585c707620e9c2f2860f0c1a179c1f58425038a084272ec5f107fd04ee09d813f06ae02d272dc62f0a96122a72cc37b0595395e0f081ce9cab13545284e5389aa11ea710c2a31c413946264848f0911393e2a58e269c9b0d5412083b492c7258c4b083b4938f271c4e283b49c97124c32142ab855609625d5c49317550c56318828506293926710818a9c8f0a2c1334e45891e390e28c847c812311b40484e41880a0f3271fc3d5079538f62ad83c085cf0b9c3314e3b855a097271cc519091638de24783c09c6b129c245453f89520f3229ac5350a7e173a719c4a90911389e317848c9c47021402448ed826a212c08e80b3016e0c64191817111d9388613682589c2f0ca44254e0d87aa0f12703cbc9092e350a702c11d02e604dc2e74e01892e11ea6f7c52b07e937ae33185e69bbf0ab44794dc587d20f2a6e0c00b1851369e247847c8d77175c6d346b98d76174435c4da9834e05fa6d3c5d5197d368603280cd02c9367e38f839494eb101424783cc94e70f2c1e485030aee173a538c2f51b6529ae28c83f294c708540e64a5181c20322512c2ad04b10c5618a826893d30c644f44a238522377a50ac27504b127ee236809293d30c8c1da49e58a2a02d24e9c29503191a9e35385d2939b10bc1e649b186fa05924d2c26d04b5250e1518e2e8f03073c0c182f50f01245e1388258921f084c0e648fb892a11ea47cc079007d23ce139825891db0bac1da48e7860e237612d81cf04da07840c648cf892611ea248c2af092216c2396c21b0e5a1cea441c631065209a242ec6230ba5212e09a81208f33050c091478d8a5611fa3c0c26d04d11dde09a80b68ee708f43a2476d86aa23ca3b5c16b1c411cde22e87368e0705b4381471d82d61c721a4c6e506911c9e2b087268ed313ec42e476582d637123b1c4fb11f5009617780248ec305b447344138ac6104a3afc6e511d9185e37386168e8f0b8c702468b8dce1a2a344c6e70d1104c60b58130826705ac09946d78dc61b5a03ec16f00f91a1e37386868d8f1b94363408382de020a03fc16f00fd03b60b680ec81d305b407440e782da039a075c16d01d51b2637286c88d9b1b9436646c58dca1b12365c6e50d951cbe3a3872e8e9f1da43a7471f8ed21c7a2edc7770bb51d4e3bb87528e5b1ddc39647598f021d623a5c7810e951d763c6875c8ea31e343a845db8eda176a2d8c76b0b611d163b285b08e871d8c2d847418ec216c239fc75f0b610e563a183948e771d041ca415182d20542040c16f0101054e0b481528e57164c46740ff8dd603fa2bcc6ed0af102460bb80908e43))) (q (ReplayFast.packedGroup 6 0x4ac0bb87d902ea201c1d285c30c0e180430585ab120e23fc01a856b0c961c640998097103e026446d481f87560e946eb829e8c9705dc7b687d8868708f430c417d87da112c480412b9efa05dc3ec8175100e0e942e1838d068e04ac1a1834b1192236c48586070c02241c325801102fa230431a86d51bae16aa325c1770fb2117c04187050ef218620bec8c90c02236c0bb87d902ea201c00888c1030a05f42e9864b13cd0ec636684590761186e11f845f0c3520560b981770f6a21547be8237047e20e4303886c8c9305d40b987f10c4e19243258869108a02e404e89988ee71814450475b88be1dcc389475188b200d43a08751082101ee0b881731efa3cfc40a86c5020e3ddc3bf85830dc605dc3dc85611eb218d40b381750c9e194405c8897110e13ec04d82d700f51b167be88151eb23cfc31a817702e2059c0b981750f5a205c7bb85850efe1b8c362864f0ca202e442988430ab613ec16b809d00f726a4297852d133e126c2f88f790eb61d5c4a580430e8201ec07646c582e605dc3d68f5902ea216c450855f0d8a1e4411e871310ae177c2ee89091059205679f86351efa05dc0b8817302ea042408587a90fd23ddc3bf86a1102a20a419f86c70f2208f438988250bbe17744848810902b05c40ba81730fd2193c32880b9103e205404e89a88e6305c40b98f7d1e7e3ddc3bf882306c63d5431a816705fa3d4c185864f0ca221a442282d7013a384c398827a90db05c40b9886d020a22da3f0cf7d1eaa05dc0ba85df0bba00bc7c4893f0022005c3f04f8982e205cc417810510ed3e1e00882db010604ac1574f8582ee1f640ba88070bbe17744608909805e004449f486f9efa21bc48448719efa05c40b9887091c30d9436b488d8b920eac1d285c3012e026c04c829f09822362437c17102e621ba423cf7d02e205cc470888d020e211a7c1c44d07f53e062f786bd0d7e3dfe2f786a691a71af435c86290b3d1f360bb81730f9a00d441c47e782ee05c445887e700aa234a7bec17102e6047c4e44f7b8be23de621284009eef16ec1ce85c09eeb1a342f24f73800a26e27b3c68d0bcd22f60f081dc91733c2c1de48a391461a7c34e88bc9147228c44d472182e605c40ba87e909ea14044108673104d113e02184571ecd01c6038822c825b117c22e889d0bba224a094c8b908be08fc2278395025204b438287110e42051407448b9847e22e20a5c23f0a020b7c1a5814b1173053c0a68149072a1c1438888b882970d2c2b6845f047e140416f844f0b62052c0a384570e42049c381436982e2226c0b9837106d21dfc33a88e09ed31c4438284ff1ed13dc60b882db0bc621da7b5c5c9075605c43cd87950dae197c33186350c9e3daa339c5bb073a19cc3334f6f82e205cc1af8365111e3d9633a877e870f0b6c11d8011072a0e1c3828f648d9305c408281770f860cf42e488f505ce3d5c45d86350d921e447b6c23d0e2519d62dd839d0cea199a7b5c6c911753da6009845d1ecf03b47b2c12701050e1e008823b070e03b27b1c6610dad3d862ec821a91df18b4135867911dd3d7e32988689ebb05dc0b887b9047e22727adc17102e6227c083885890b705c40b9885a9eb305c40b981750fda041c3fa48b98e42049c074486f90de041445c4f57820a15b445d4f5582e205cc0ba87fb020a1fc26cfc0bd05a6367c0a94f5382e205cc350869d10e122860b881730d36216e42d88a09ea313447004f4f8a32100a7a6c57502793a062ba8e809e970c4c1344f4983d205fa080c2eb015a143c0804f478bf20ffa04ac24b012912d628784bc895f12bc25a83b49e8b10742004f438c5217bc35f4f41880211842014f3f8bde188c36786bc9e7b0c9474d4f3b8516189c32e4f39922a1524112c5d10919087e112821f066d3cde13482e104d53cd620f83fc9e6709c40c1825b03c20bd40ee4f318be63ae2750c373031a3a840c54f2f893e0f2a796c49508f9136e25084db090d3cae419859308013ca60da85e89e4f0cac08d4f258bb21ff600489f88f8b1f1400987fc9e470bd412d472382ee05c41d7839d0e4601d2790c5d513593c7e26a847e9e3b292478dc5d713e527f62ec85d513f93c6624989a29d1b05cc0b883a5073a3a3278bc4d308fd3bc64a480091de13c564c0854912e13c4e17a811a9e232904787c5d913f13c362ec89b89e1727041eb892a9e1305dc0b980489e0f05dc0b9804a9e0b00247444f0384e2096a780c5d913813bfe34686589de33bc44aa4e5f87560e941d7839d1cbe28124fbc981001227dc2ec8a3c9dfb0eac1d283af073a258c24a895a9df7270477cc5d5139d0e1e386874885bb0e1c1c482dd02653bde34685ea926324c42eb89449deb07840c14ef38c4e099a492c17702ea068c008802f12493bc62ec895c9ddf08340c64eed8512062a775c52d08fd3ba619b83130595191e2f385e90a220bb432386630c5a0a7a773c43b07e11cd6170818a8d0f117c30c44ed85be14040758735010113a627685b509d1058e20384090e85057e16f868681b318cc06c826b02be0ddc0b184df1dcd0366319837d01b2058c773c59709193b96296847c9dc7082c10283368413080c10483369dc30dfc2cd86790ccd15e61ac85789dbf1b3c35b4edd8bea37c276dc4d308f53b6624780b2811f06d400284e3011e11c42f44ed7836a) (q (ReplayFast.packedGroup 6 0x1fc40bb87b502ce015c6cf88490cea21bc16f873b0dee020400780130dbe2182099c8710266026e34c85bb073a05c40b98f7d10e201f404d8854826705cc03e8855067e1b94082817110460d8c0ba87f11efa17241d581670d961e243c987950f2e0abc16982df05ae212443788450cea1dfc2c786d70ece197c27d8f5f0cc504160b9807d10aa05c4411836302ea1fc40bb87b51efa059c2d785a908b2117c733886d0c121814438883b020a1b2c3ca82af05b60b7c41781298bbe21ba082cf7d0b7605c40b9839d0d32026e34e807f8b821dfa03ecf7d02ee05c404d8f55020a1f0c099814f02520e2418283611ede21bc280807f10e23d5c3af878f0f221e5438686f702fa03b422780eb024e114c486807c82fb3df404d810502e205dc3e18f550266053c0948389060a01fc7ab88710ebe1e4c7b488a70f2208f400888770bc21c4c436407f9efa026c7aa81050266053c0948f6f10de14040b8817306ca1dfc18181770f860cf42dd81670b9a05f4436845f03de21e430588ad006a15ac0f887790e0a1d543b3807f082210f402983ed089622c20f8c17702e21a1c3e141ef88be00cc0f78dff0ee218620bec17102ee1f0c2dd8173073a181430388ad00a2170433380351cd2255a0a7c17702e23df404d81050f8605cc37486e510da22ec3028607115a014401a891a826705dc0b88f7d013604143e185bb02e60e7411b823f10f221b42fe860702661704333814b8c521af2099c17702e23df404d81050f8608fc4368173046e21e430488ad006a181c7ab88710bfa0cf47aa83ab074a1ae4451875f12da1e4c4c4820d0e3628644728775060e174c04b888b144e189c150412982e23df404d8105067a3d540b38173074a170c09485a50b4e13d427d850109fe22d4459886f114e19cc7b8877f055e3dac34c8f530c9e16aa094c1711efa026c0828f5502e604a416982df05ae223c437888b0cea1dfc09588711eae3d4c3af87930266161c45a86770fc21b24436413382ee05c47be809b020a1f0c0b3876708be1f84436412b8b920e942e188f50ca23d0c2d5412982ee05c47be809b020a1f0c19e8f5502ce1cec7098395047a3da409483871efa026c082817110ee229c30c85e110d904a60bb81711efa026c08287c3067a05cc22c845f1cce21b4302860910e221e40198dc281373df40bb817102ce05cc0ba889b100e1f6409581330136053c43786e70a02052c79f8f770efe0dc4094817d120d052e0ba8807029e21bc28086e7013604ac0bb87d902e2226c7be816702e60e942e181f1120e052c094890b06e216ac1b4cf7f0efd07c60b8889b1efa16ec0b9839d03e20dc43bf83498b82199c16ec6291bcd07c60ba8807029e21bc280809b026604ac0bb87d902ce05f637383490d16242c3c38607055e08dc464414f813604cc09581770fb205d44038f7d02ce0da40a789210c36241c2ef85dd118200bc0088940829f3df41b4809b026604ac0bb87d902ea201c0b8889b02ce05cc79f8f770efe1b8c7c28907047e04a415785a709f61e5448186cd0c9e242a04dc133025605dc3ec8175100e05c444d8f7d02ce05cc1c882d305be0b5c423886f11b619d43bf858f029e19443298871120615b427d809b0d9a1c743c98033006a1d9c4648e6708be1824483414f82ea201c16f886f05a6211c16d88c1071e17241d285c30bbe39f448385ab103e21c2099c175100e17241d285c30c6a053c48585ab02660b4c16f88471cfa21ba099c3a50b8618d40a7890b0b5617bc0ba88070b9204cc04b809b120636bc260413382ee1f6409988c9046e04ac0ba88071efa059c0be85ad0b4e1404471886f0e360da41ca417d874a170c31a814f121616ac2f781770fb204cc4648175100e3df42e4817102e61cdc47e817d0ad6159c7338903078636bc25e417d82ee1f640ba88070266232439b88fd006608dc095817111363df40b388e30de61c5c38d80110e1a230407485e3028e21bc3738394829f05dc3ec8133119200cc11b8175100e05c444d8f7d0ada05f4437850105be053c04b8765028e0b720a7c17d10de18dc481863911b605d440382df029e05dc3ec8133119200cc11b863502563df42e483ab074a170c15084c702f20f0c0f888fd1ed21ca20bec1770fb204cc4648237103e241c372812b02ea201c7be816706d2177c2ee88c111fa0b6c7b48394829f05dc3ec8133119208dc40f8907006605d4403817311fe01440a7886f0bbe177449288c0829f05dc3ec84590266232401982370c6a04ac0ba880702e2226c7be85c907560e942e186390c6e140416f88db1206053c04b82a1098e05e41db8dfa829f15b43728765029e1daa099c635025605dc3ec8175100e05c444d8f7d07560e9432588710dca15b40be838f047608fc46089070bbe182443788ff0c72140422c803511b60614150809702661dac38b81490e1a03a20bec64b10e215b40bb87d902e2226c2dd85cd103e241c30488ff08b200d438c86f70ea601fc208805300ae05f238cc1770fb2192c438881f120e182447f80350bfa04ac0ba88070b920eac1d285c30e3223943ba80970136236c14f89030472130240fc56d0dca04ac0bb87d902ea201c0b8889b1efa059c0b9814b08be21bc1b487130ef21dec11e8705055e3e1c16988c1108e178c33a88fd0efe13fc2c787448c97) (ReplayFast.packedGroup 6 0x16ac2f78f430d7e18c4317888d0e0602ec16584e7113103a61d285c30d3216ac450409b82e205dc3dc81670bc2026a073c01308ba02ae22785b081371d6c44e407b8b760e741a4402d80fa3df40bb817102ce05cc0ba802d020e158408487b90fea227c03d85e30bbe224c096889d1eba13fc37487130ef23da43b382d30b063d94423407b80fa3df4016810702e2042444f81750fea05dc3dc85610756059c0b9839d10ea0b6c11d8011013618d479f8f7700f61dfc42d86e311420d2c36689470f1e1e543868df3055e1d8c1b58897108e194c443809904f6039c12a80bb000a0b2204dcf7d00fa00b4084817502e2041c3fa81770f72004411d889f0b920eac0b98663025a026c0418033006a21e444a860b0c06174c42d866d0ce219bc31488a3113203744da409b82e205dc3dc85c9025a05d43fa801104760b6c2e187010e0a1c343a587790ec6186444b889d0bba224c27f83df015603b2016c07d1efa05dc0b981050d8a026c0168f590f5a0524074845f08ba215c2ee884c81d305dc0b987ad105a004411d80e9010105260bb81730f5a05c440b805300ae2144099c5bb0253173422640e982ee05cc3d6882d002208ec16d8171102e16142e481670b8605d4380870508ae1c343a587790c32215c2ee802f109a246427f83df0b6203b41db855b012e131c429402d80fa03a432f8f7d02ee05c40b9817502161ea43f481291022004401688250bba00bc49f402d82e205d40b98f7d00fa042c3f481770f52004411d82db02ce1ba422f87130ede1de43bd87970e0a00b404181af02661c843bf86a111c104ce38882db0ece03b42ae855b1b4a05ec020409b9efa01f4082809b0bc605240bb817102ce05cc7ac87ad102e215c42685850dd2117c38984ff00261de43a7876702660f7a0a4c07d1efa05dc0b8816702e605d408587a90fd2209440c86e908be1c4c27f80130ef208f43a783df02521d14099c55d1c7904a603e8f7d02e205cc2c185810efe19cc410410582e205cc7ad810b104d03a603e85c907561b14331409b82e6026c2ef8858813701f47be817102e6042c2ef882680fb3df40bb817300fa21543da80e9047608fc417886d025201f40748f7d02e621540bb87b5047e21b4082881510e208dc41c860910ca15a422c85fd047620bc1198841071e0e4c0b8882302ea1fc40b3839d0a02026c07580bb017a052442487670e8e1e4c30b81ef1089026e03e80e9102a21c40b981770f6a08dc41c8f7d10aa08fc436860910ca15a41c6870b04fa026c365412b828a053438a80ea820b05cc0bb87b5047620bc0ba87f10026178443040e982e205cc03e882302ea1fc40bb87b510aa3df41d583a50266054c0a28223029e0e2c19d82f7067220e44228601025621bc280810501d603a40088097105e061415086490ba504160b9807d026621540a78f7d067620e4303886d020a05f61a1870e829f05c40b98f7d00fa04cc0a9882304461dfc371817d029a051442a836302ea1fc42e483ab02ce0664130886f029e11243a487970e1a1b5c075865f09f6198c327886884c3140416f874c844716ec1ce8f7f0b8106660be817300fa05c441181770f6a054c02a88411efa0534029813310aa0d8c0ba87f102ce0044009882f10c2178c43786e705be11243a487971c0609842f781990d4e1dfa0ccc173075e0e7436b8665033221220bec17300fa05c44118f7d026621541b181750fe2059c1d285c302f9054e099817300fa21547be817110460d8c0ba87f102ce0e942e1815302fb1a6417e85ab0c6a3ddc3bf86e30e6221bc28082df07b5054e099817300fa21547be81750fe205dc3da817d001e0044417815306760bec19c883902fe211430086dd030a25cc11189d682a705d40b9807d0fe204cc0bb87b502fa0044417801310c2178c43782df0dce21540b8882306c6059c1ca87490e3e380c13085ef0d4e17bc0b9807d10aa05c4411836302ea1fc47be83ab02ce0e743bf8f430d7e163c31881531b3e02ec165884884c305d40b9807d0fe220bc43085e310de0b7c28083a50b8616ac31a868a82fb04cc082817300fa21540b8882306c605dc3da85c90756059c040870502fa09844378663029e23d479f884512460ce41ca426182e605dc03e87b5020a0204382813310aa05c4411836302ea1fc41d58167073a1b9c16f84ed072a02ec05e833b0672212441c8845059618040f7c2610ba505f60b9817700fa1ed408280810dfa1e5c382885502e2208c1b181750fe23df432f817d10de13b405e80bf0292212443586d70cf21dfa0bec13302e601f442a817110460d8c0b3814f02fa0e5419d833910722114300812b0cda174a0bec1731efa05c437183691245053e0ba817300fa1fc416982d71092211433a812a826704140b9807d10aa3df40b8882306c605dc3da88710266168c2b485651cce21a404d814f0efe1ae40be830301021bf40f787970de10c0e0ba81730fe205dc3da801310c20ef40f8c3c3146507be04d817300fa2154438833f0dca05c4411836302ea1fc42e483ab02ce1bfc382827d072a1b1c16f86350cc621ba0bec17102e601f441181770f6a16ec2e6805300ae1134433414f82e601f42dd839d029e219c2cf85c10c523e020a7c17300fa21c4099856510d205c47be85691cce168c42a833f0dca0414411836302ea)))) (q (q (ReplayFast.packedGroup 6 0x1220eac419044506660cc81d4879f0d4409e43b18d560d4c2d5439388063d04743439191aa221405f8800871f0e3c44480bd10050e3e06180c10fe50e361c08164871305d40b980b0870f0914049433d867a2cec1388b5c86e3068c15181a0848f091c115436b834606821b4c11b0aa90d961078207066d0d8e2c98ea308ce11321b0c3091b450d2e2ea8b86869310141e04343931617544be433f83c20bd474d433d84e609e45984339860e096a182c4051c861002181c4d300162d0217ec125009d0b7e160826685af11ec1e783be85a7143c05842af8ade15dc20042ab84e60aaa13dc3271cc5098629583f2848709cc52a423f864a09a211ec4c50b7a130a11dc3071b4508ce0ba8173017225ba111c423076907c62a9801283df0c2c12d41d5966e12645bf41af8b6a154a0ccc493092a2cea0b7c16f0ea105f63718e6c82bf0dcc77441538ad61bba047ced7011d053e1ba824281531184054414d8c4a38ca016c34f0059052e17187348293107479541478be23d12096c3e51e5d04ae0fe8f30820f17d473c4105864a048a012c175004903b62fc840080f70de403d40eb8a0e39ea074c5f903bd039e3138e46815709ac1a682a08153118c1e4409b8ab216cc2ab40818c5a0b0c133407f8ae616aa03ec20d031101ee35880438b2a1702016c6b503aa0cba009c5bb02e205cc1ce8f7d00261dfc01685c10cce17bc0a5402d82e205cc7be801304461dfa009c02d1efa01f4009810902e205d40b9810b0fd20b7c28081770f521b9c0b386a10b060d9402188290abe0cfc36587930f2a1d9c157845908be08dc40d88250c1221e2021c01306ca01f40168f7d021205c40ba817302161fa416f81770f521b9c0b380430aba206c302860b104a21e419d861a80873df403e80130212042c02183650b061a84016817102ea05cc3f485010dce059c39f87971ec5010e0b9817702e21ea422c845f103618144124013805a1b9c03e8f7d02ee05c40b381731eb2140416f80430c6a3cfc03d81070ac21ee47bb877f0b0601fc009845d01ce026c3b3838d046e1e4c36688790c0e216a03fc07d02e205cc7be80431e7e01ec0838f770efe160c0bb87b90ac218d40168f590a021b9c0b3807f08b21d9c3c2808080ff01f47be807b020e05c40b980431e7e3ddc3bf858302ee1ee42b0802d1eb20b7c28086e7112a01fc04d86090bf621e41a380330de6026444387690ba6193444b409b82e205dc3dc8167113a3d7422f80aa810703b424e87570e1501fe0b8889302ee1ee428086e70022026c43a407b80863cfc7be807d1eb205dc0b987ad00f6004c426807f0aba156c290884f077a07c4429407f80fa3df40b88173102e05dc3d68f5900863cfc7bb877f06e2161431a802d05be1404373816700fe020c3c287870ece0abc22c845f109e215c30486051075020e28080818cc2057a03fc17302ee1eb47be807d1eb201ec009884d002220b411f85e110ad01ee0b881731efa010c79f8f770efe01f440b858502ee1eb431a802d1eb20b7c28086e702ce01ec03f885701020e3411b88310c12181c42783b110b502060b981671eb205dc3d68171102e161403f885706e203a422c80a90ee6213a03fc23f08be03a203dc1731efa010c79f807d0aba156c28f8521109e296c20e83c11465010e0b9807d1efa01ec0838f59074a170c03f855f0aba156c28e885b109e214c2d585ff01063df403e807b020e05cc0bb87ad0086215c22f823f005a3d6416f8501010205140be80ea810705cc42781770f5a004c42683bd0ba60f0c3178a2c810305dc0b987ad08be08fc04087050ef21c4a03fc17702e601f47be807b020e1eb402188570b0a00b47ac85010dce059c3ad404382e601f47be807b020e16140168f590a021b9c2dd817102ce0e740958105105a051c2d8876708ae010c3c9812d1062020c4278605029201fc42d412d825605dc0b987ad1eb20b7c28083ab074a181c42d8617108606141508097025a03b2041c17702e61eb411b8037010604b6009812c829304ac0b986090c0a20ec365885a828f01f47be807b020e05cc082882d02ee1eb422e812d8bc22132082cf7d00fa041c095817702e61eb42c2802d1eb20b7c28086e70b7605c40b3839d020a1164427860510b604b403fc6990d3601fa096c10702e605dc3d681671eb21614095810508b2213c302885b0c1220ec008823b01521b2c0a3878f0e1a03aa095c1730abe157442d8605109d0416008823b01d304ac2d88457010102a60bb81730f5a059c2d48459109e1824302883b10b60abc3ca86ca80f700b47be807d1eb20b7c28085c902ee05c40b985c30f72205c2b0807b10ea0044096877f020a03a422c845f112a2274304860510f21ae41a3803312da1da437984310152225a096c17100f621d40bb87b9005a01f47be85bb073a04b422c845f112a227433385c10bf618140a5412d9eb205c40bb87b9002208ec0b988170ac20b7c28086e702ce0e942e1844f0f2a16c4293875f10b63dfc2d5407b82e205dc3dc8f7d02e604b47ae823710f2182444a845900f60412096c07d02e205cc40b856102ee1ee40168f7d1eb20b7c28086e702ce01ec3bf858301ce026c44941059efa01f40b881730efe03a42c188170ac200b47ac85010dce17242dd83ab02ce0e942e1839d02ea1d9c3c9875f10b6) (q (ReplayFast.packedGroup 6 0x4723c8c8f70836235c201478f879a23dc2454789883e0f223c3c52d1b611e165f3878b17c91dfe24983048ef70a640c54779826a11623baccf5148204aa3b5c2a90ed51cd62ec87348ee718ac16f451f8bee147a0a4c5f102910b4e09a82d30eed1dbe3248da90396065a3b5ca55042a065c0bd8a628ecf04d408d475b85d60a7236dc5d716391b5e28c81228d8f153442546958a323dec58c4693891e1b1a343c037003500fe00a803e8cdb124c772464d8a3236c2302c43b1bdd042e085860509a602ec38b85570d0e19343368d031db60c1c23f848f092a124c2968bdd1b0e096c6c5826d0c46001432d86950d26374c05a466d8d0e1814336870f0e2e134c23f852d1b3519b634386050cda1c5c2698edb08fe124c28c852d15ce36741eb85f50db60ef2326c6870c0a155c38b864d0dae361c2ab871709a611fc2968ded1b151b5e2d486048c9b1a1c30287170216134c36b870f000a11fc326852d07ae2baa36bc6870c0a1c5c33684d31db6193424983d715cd1a1e30287670c421d6c36b85571db6123c343826d04b60c1c67f47678dae18142ab8edb092636023adc6050dae1d6c73487208eb71d2c30246db880a0f4c21b83fa8daf042c3028edd0e9a16a400486d70d8a366236bc767171919b6002810b821618142ec84d30e2e19b46578edb060e11fc24784930a5a335412d8cd904da188c367865c8cdb042c30285570bb21c5c66284d30ea217e4775875b19b1042e30285570db61884085866d0dae32a476d8307091e1daa36bc66d0c0a1b5c36d474788de14141f546d78c4218d42698edb08fe123c296868704da3b7436b466d8db618846e781c90c0a042c2ab84d308fe14b4336878a8e3b0bd445e818282170aa4269847f0216192236dc6050b521764667464d88fe19341de46058e2e1c7436d8cf9060e1d1c6b1852b0c091d1e3a3871d0db633e418386050a5a1c3c6bc47478e3a1b6c67c87471aea0c1c11d8c970e7f096c0da876e8e3b1c5c3a386db01761c746ba8ded1af20024296830b0e7d1c7636d810309261c743a8c4930d151d1e35d86db8e8e1d4431486db0d1a1e3452184c9091e19fc71086868e8f1d4436d852b0c0a290c18384931cd233da33ac2130ce91b6e3a887470db6323c73488e719e11b6e3a88747017611d43b98cf104761b6c6b047739cd21d423a3c5f510ba1d1a36dc68d0c521b3c3a4876504da0964151867d0cfe1b6c28184e48e8f1d1c2fa83048ee307140c5476f84da062a3a8cd7306163b9424784930ede35ba36bc0bb0ea21b5a3b7c6210ed726943434767861614b430247658c423bfa3b1c6cf1bf11bde2fa86230ded185e2fa86168b0b17d42c2475f8bea17dc67f410b8216032a3adc5d50bb2217466a47599bda35d23abc5f319c11d562f985f119e11d46183864b0e2e096c66b8cd90e9f09b434e472189a61c8423f474d8be21e2a3a5c52d1e2d1d26310868d0cad1986330825a8e8f124c6b746618cc21a8a39fcc2d1b622dba1b1c3631ef51cde15684d50d911aee35d8cc10e6b175c6b847318c5a373a394c1c500f91c862958d848e3f14b46b2471d98d6290c6b1468b87821014345847c8e33093c04946f78d9e197432c82af0ded1c5e26a82ad08fe032c0858e3a8e2b0c2471d47138c46379a388c4030a323cb2387c5f510b91c362a880128e1717cc3c5470586121922381c401002610841da46058c0a11fa380c40b07e51bfe0ca825c8dfb0c246d941f1873a170c1d2833103e11bde28684be8de7166c2e046f18bae360a377c30b1c751ba665686e38bae342a36bc25b04b20c2c60882a919610cfe19f825a8d9b09b40c046c9828a032a334c6690d491b1e13686868d8b14b435846bf84da060a358c30b1b61193628c864c83f307e44e946a78a520fca350c33100251a7631086868d3710141fe468b8a3203b2343c68d0cb519ee09b8e4c8cf31884346867a8ceb17dc0ef46738a5e0fca10fc337043e0c840ec46718c623742337cecb03f63c22336ccc70bee32a2330c6c10cc119962fa8dae8cc309b432e4651886e10147a3464f84ea3252326c40501d9192e183864985520972097c689025e0f72219c42b086518fe24c8da48c731d2c38b463783c200cc0ed821300b9186e2a68f7a8c33078448746178a9a10022b5c125017105be2b5816e8c0b044c061825c8c030c2c67d45fb89320f020b0c37702c1178e21d83f48bbf16d40b245dd8dca1b9c31f45b1887624322d7c30903a105ae0b5816d0141126e3ac849a8b3f05142cf45ad83d2060a2d4c4931db50d6e1ad81dc860b0c141e045a7892e3b6a2d2c49505ad168e2028e368b3f135c0654587897a02e22c2c54d0805160e2ec8c828adb09c40c0456999de31841838d188acb0c240e745618bb232ea2afc275014915661eb8e968aaf134c3c6452787ae2612290c3d7092a0efa28fc32703b914062498a4289eb125c23e44ed89aa3baa273c493092a2f5a262c34907fd11e62958478898707d40ee443388660ed224ec1350165117e25e87f888bb16fc2bb8e4c88b301244fd804e86c710941b1869688af0bac2848dd288a70494088444f869a38c2111c35706aa088c1d1835706aa024c024443d8a06131a211c2c1034105f60b4817c86f70dec01444118856022c02643df860e073a1edc13903fe0122111c04f08da) (ReplayFast.packedGroup 6 0x267c13a8a56910f153c08e47a7844e002c3d38f2113651e9e38688871bb2089c005888b0b9216ec27585cd088e001444787a7112b17544a247a79bb21e9c2ea89a68f4f224c07087a714a2262c4c082a31ea2039c4c3489389a6135c533488f927225f4524899d147a038426a87a69117290444385c9044e002c2dd84eb1cde1464447888b09ae29642f1898a9117089c005888a911f089c005888b0e1a221c6ec85c9044e002c2dd84eb1d16123c00285d5128a208c4d347e58b761734223817702e20ebc1ce822b107e1f92446c5bb0b9a111c0b8883f0f4e23a405e88ae8fcb22bc3f2805511a1221e113800b073a0ebc1158886911717544d94887873a0eac165870d044e22160da81a090b30fbc23f483f948210ec52947dd8fba27c23e9c17102e620fc02a881c844f397c386820d0b7617342228723075e0e74113817702e63a2442c8a4113f2260c4b2843b042a20fc01a87d290af05dc0b9804b080a16ec2e684450e46290442b8a5290f318bc6f348678b760e942e1839d10cd21be2dd83a50b860e74197854f00251bae2dd83a50b860e7437548678666155400947e78c62379a1b4c5bb02e205cc1d285c3073a0cbc1b480128fab05dc0b887d50fcd1fce4c3849912dd1c3638683af074a3c1c10847dd8bb228a23d2c5bb02e205cc2e1811d02360cac2a7470d8466078420283a5075e08442188a2b10ce280a375c32d0e1912fe1d583a5075e0e743d242338466078420284bf0b8f05dc0ba83bd07aa171c01744bf897e07f44308005046712fc37581fd03c210143ee83f710f21824119810310de221444380091d4a1fcc4ac88f912f11fce2dd86710c661fca443c233020616ec44389d90ce21fcc444c6331d49221e1d783ab038e08cc0f085c9110e3a9431586251bd5221e08185bb0b86154c3388da913dd22160f084bf03fa1bac3ee83f710f21824202823310de040c2dd89370ce21fcc3198ea5097d21be442886f12592216202888502fe068c27c85e8910b0eac1d283af073a254c47c89731e4a276a119c1e1075605dc0b88173074a0ebc1ce88850466254c4db811b03a601d447c89728467221445c85f903c205dc0b88173122a046c0e9807504660eac1d283af073a258c47c8f14846705cc0ba8711098a123c0c1826d017208cc47c894a910b17e40b8817302ea24ac48a811b1d2624f417a89370e2213144948881891e269405c4879840212fa437c18304da09c4437487792fa36c44d6487584da0e22375c4bf076e17342e186ea8fbb1f7425f487190da1132437c38912511f763ee886d8012215479289f290ab176452047dd8266372a2c3c5c902e6170c0ba862704c618cc2c347a5930223e44b1470392ae25644a6894f0def0c1c6d846b385320e22301c0170f4912fe35985c30b9a0edc21a86030c1618243ee84bf0b920fac1db85c30b9a10d42e483ab0ba61794331862d0c5618a438144bf875e0e9410883b7097e062c14c8854897f17242e18185071203f425f86f71e761c0e2e485bb02e205cc1d285cd0b860e74197870310d3046c2a948558c8e174a3eec6b3080a0ebc1d2821109f205dc0ba81c5005d1f3e2e481730b8605d41c480b3053212f23ddc5cd0b7611341db85c907d605dc0b88a41127e260c1eb88810fba1f3c02d87ba8fbb05dc0b887dc8d671acc202842510a91ace1db85cd0b860fb421a82010c061aca433c3f3039e219628c82f500251ace2e983ed10ca16ec0b88173074a170c1ce88670d6618bc19783688d6716ec0b881730b8615442a786b30235219e2e485bb02e20e942e6839d0026381419648658b9216ec0b883a50b9a170c1ce86310c66153c0098e05066521864ea85d913b5216e222807490b3290442bcee7130521560f08a0910aa001400089f514c625fa42ac93b1d5628e2428c0f3096602ca427c4b1096e0ed237dc6fb0d1121361bc8332909306cc13f818a879f15ec1e7484788160f02418c1bf1061211628780dc889f0b0422787728b3339bc1c985030b3213aa420c3d707a503fe33380ff0b3639ba41dc5090a1e122216fc62d05bd1c7e41d8c630e3e357241dc75d1ada14bc632475d8a5614a463645318e821d742984839800605920f9c1f3037b06f40c4483184960622417c57b0981147e12f8393015e04820a0c35702811296252824686f70b8428f837b1b9120b636785ef1e7e1adc2ca856f0aa10ade15b828104cd20a624780b4904f12b4123862509121a742c8865b09d520963138268904718cc52882a304ce0e4613687ac871f0e3c1c84821836e068240fcb4516e614bc5c148198bf20c6c11081de902f334c623852f19850e4e319848a855f0abc1c948158be63afa408c5f903b5201e13f82b70afd0a2e14581869007397427082c30102000c08080dc8fe71fcc04d48018c5a0b04341435b86b6046a0d7c56f035e13023fac7f517562e9a3fac499092a332a3f9c5530ae23d1a3f4c11b06fa09aa3cdc1b10f3515fe3198266827f15fc09f413d8af604f23cdc1f303111cbe397879a8fc3189c14582671d4209a23ecc6250f1e1222123c6250915066e34686210012067c0cd867d1ece0e0c12347c3836a062a3dcc5fd1d591ed6025846700d239323d6c0e101490e4e28183928f2f15bc281859107691e3e3c783ca8cb7279432d479586ee0cba3c9c32f06ee))) (q (q (ReplayFast.packedGroup 6 0x434319848d024e00e4264899f0d92376415189dd0d7e099a3d7c3ab074a0ebc1ce87af0f9a270c4e886a7138d1f363e688539196214c527836914d1214e4658db10f0e14ac52d47cd92fe09844c047af8b76170c2aa864c86d314bc6d8413380c204cc09483691d262824396840b0c9a1464099812900c23a4c50487010e59193671b8392825304cc03081291d26283a094c86d026619344dd85bb02523d1a326c13300e2232c1d2839d0f5e0ccc4bb864d00251ebe465872d00e201842dd85c301da14642a98db112fa36ac4b785d51bb2262c4b985d912ea00143b987af04da3bd2396c13300e201845018e931e0e256c3e680ed0a323a4c39647cd937e28cc2dd817702e2170c51585550a5e004c45983f507e6044421b803900ea074c3e6472d8e5a22ca421c17702e2074410983f5086e01d2409c5291e3d1ede0bb817102e621ec40980350f6d1f8e26488008d1705dc0b987e3119a00cc431413380e20744109886d0d1601c409989831cae015a3feca3d117227023d7c97d0b9217341f5892707ae1eba099c86d02651e9e4a58dd912a11a2e038817702e6259472b8050833f0f5434285ea80e3018417a81e51cc6004c2dd817102e60e942e183af02361554038828d1e0e37642d5819f042223920cfc0611bb216ec2e1801302e205cc0f2811b0aaa398c1368e9b03c2067c0c18860833f16ec2e1801302e205cc0f2811b033e1552038c5bb0b860bd4009817102e601840f2811b0aaa0ebc1ce868b1e8e03a4038819f81d2067c718468b82e605dc02582f500c20794718817102e6046c34586c305823bec17a81e51c620b040098e6304da146446587a7061a26a44b68127021e00244c647a787560e941d7839d132e1e9c4ab410f828a043a3d3c7db0b9216ec2758e8b091e3692361c9eb13720c344ff468b85ea05c40b9811b0d161764526468b941e0c3478041e5802616ec0b881730b8621a2030c17102e6018478981e500c21ff434588b9143e1b0c3d346498c9227d23d3c8cb143e38ec12d8a590e16222a345c1e500c21e9c44f85191086214c3458f2d13311a2e3d2817302ea3b6434548538f4a214c42ac17302ea220423e485391963c7c79689a70bf21d443c589a29087079403087a5101b232c51085f91c76096c533826d101a0e244d0480d84ea1e2c53247fd8ffa0fb44068f0704ba2562406c1e51e0e232c1d583a50b860ebc1ce8959055a25ac38585ab12ce23246d189528ffb01843d3840b0fdb23041f947a780c2232c50d87a713e222ec17a86488f4f00244bd87a714560184514843b113e1f7628c83f48fab16ec2e184750a52153c3ea47a783ca3d1c099872d80121f72030c39d074a0cc40f285bb0b86004c2aa80e904263d1c21b88cb00c226f4486880c80c30e741d2833103ca16ec2e180130aaa3d1c030872d1e0e25b2396c0130a3221b478388cb129e1ac44a44061873a0e9419885bb0b86004c2aa80e9042610dc396886d12e2018403c892b1ee60ebc1ce818f04591cb64658213086e2434396830b131a002442a89fe8e5b232c32487fd026507962e483ab02e60e942e183af073a0cbc3d388f50e5a0a7c2638e8d10ea23840f28a191376265c509830b11c507960b9817511aa07944e589a3024e214c3f6809d1085079646a81e511b2263a0f2c17303ca26a4471c1270932214a470c1731462280c4df899b04ea2354093884290eb21d4783895a90eb3a343d385c90b861cb426383a507560a7c47a839d065e2384783887512cd23860bb8173131e252c4d4899511c6014243ac96d11c2255a396c3a5073a0cbc0b88173023623d446583a5073a0cbc009851907560ebc47488d50d8721d412d41e59196004c32485190d461df46d886e50d86079435288cb02ce0744704836f054a1cb247ac3a5073a0cbc00985191196289c50088bb137a0c346d8880d901a25e2470c30911b3126413a88d88f4f1e9c1d2839d065e05c40b9811b11c123a650c89bb061636c43248977001227b2472c5f10c25238e0f0877c91c3219c46dc5f101f92356183830913a11f1e3e3847c91a3123c70648cb8fb626ba45ec8bd1e0d23260bb81730b9a170c6dd8435102923160b981751db1226e0b881731136047241bc037106d230628c889e917b08cc78448bb82e205cc08d48b98a92227a45bc547083a39fa459c7db137e25ec6d889aa916300244fe48af8c620c9c13548a7891e3a2a451c1e9039d22864e0899d024e257241ec17102e629c408d47d18a3211fa02bc17702e205cc02b87d111422314019883c9143015402c88a8913715242a687a690bf10141de485790e6215a3edc89b14811ebe0bb81730f5e217c3ed80331195227e0b88173023922760b98175095602ca44dc00b1e1d226620e83c8912f25bc1388972911f12a41e5486f84e61bae0d3818083e307c47348edd0dd51f4e2ea8a668f8f146408e47ab8bde1e2a22fc5c90b86117a3d3ce8d03e316ec0f8470d881617ea02dca57133e17ec515405782ee05c438680570f4e00e43db805b0f8d1e9e0bb817102e61eac02d87a880af05c40b9803700ae00d4409470d8c5200d43e9462982ee05cc3e580390f610da62dd817102e6170c4434227844e1e9c38683af073a21bc11581b5084618a46f3836890df002411346298c5618a443747a7844e00243d3488b943e) (ReplayFast.packedGroup 6 0x29d4521438993a227144e187d512e10b6e1d2839d05b6004c19981f1002600c41c984a91e2200c444e83ab074a0b043b98db90542075c44242db83e218b42dd83a50b860e742aa82db0582373c71242db806216ec2e18555113a0b6c52085d9006205cc0bb85bb0b8615544398519137225544c986c302210bee20e85f10c190b6e39881f084f70fcc51c41f18b760e942e1839d03e218ac16d8dcf1cd209ea16dc1f10c56174c2f881f10c56174c2f7886684f71554350423384be0e22108c031113a1e920ddc5bb02ee05c42e6885a82df19dc32b403f84ea0e3a018c17102e605bc01f81bb117238b40f282110f06174c2c3803f1d2605c40b9816f145e04741d7839d00620fdc391822b046600143dd4233807e3a4c0b8817302de28bc08e88b9141e00c41fb8723080a0f043f9883d0fe906ee018816f042208cc1fb8a2f080a05cc0ba827b03761c441e08ed9133106ee0dd8211046614644658f1f006228bc2028f2d134e1e2c78c83c084f705c40b9816f007e046c17a889b11722032119c89f007d08462f8816e837705c40b9803f02360bd408e851910a900fe0188a2f046600fc0dd81888143038405041bb807e06ec20681b51e3900fe0dd89db04f606ec2068a2f02de00c421285f1080a05dc0ba8a4905b6068c01f89f3077a069c17d403f82de00c421285f114920b6c517895d080a084450281e9000a24e401f83bc85f73a3c49c42db92ba3c6c1088f49140908460b78031145e08cc3ed85bb0b9a3a6c00482f510ee11347a741bb82ee05d416d840d04220f5401781bb13f90b6e0b785f105b60bec2e488cb145e00c420287db0b760f04247840d09d608441eb8945128224b46ef85a9126e3a2c49e440d82de17c419642fb82de17c416d82fb065b174c6dc862b03e10bee2e685c907d628bc1d5866304223a541eb893085b728bc3c5821107ae225213dca2f00622704202817702ea09ec78681bb09f200ba13dca2f1e160846517885f006105be0188a2f0b86173445e8434826718cc256828d0cb9043e78b88ca80e307a447c40338066018401cc03500721e7a030c17702e605d401987eb006e1e72018c031145d015e2e388ca8063018446583a5075e0e7402b861700e200c4099816f04f6051402d821105b60bec19680130a32043c09387cf1196266408589a085f7015c739806085b71994030427b80c2015c30b89c882df018402b810713ee232c0b784d3148105be02b80610bea1f44200413380ae16ec2e688711e8d01c603080570c2e232c45e894f026603b47a3886d0a3210dc038894882673bc430b87db07560e941d7839d1cfe14642a381330e06258c79687a68267253c4ab88cb028a246c1f687db07560e941d7839d0a32151c0998703021e36c44b1863105ea0bec742826b04da0a8c0c081830d92031416d81cb099a133c3b4805d02de0f02099c94f12ae232c0a287db0a321c0c6d8863105ea3a14135826d054606040c180c50396004402e40719b62243417a867480af04cc02b807100c212fc13d8057075605dc0b88173074a0ebc1ce822700a2252c20689631dfa1f1a206c17300c205c443f427b80c212fc113817300c205c4206405780c205c40b9840f04f604cc4e1840b0e5a015a207c0570e5a089c02b813300c205c40b9840b138610363b1887f08bd015e09980610d32232c2e481670b86015c205840d081e247c4e1899f097e089c02d8763098e295c72d8499149e11ec7968589099a14c225fc17102e609ee43f87a480af21b402b405b8d661eda019c17302ea00cc3f740578266018413d805b131e12fc4cf822700ae265202dc061026609ec2fd864d044e1d8c509805b00af0fc41f984370a32015c009821305ea0742326c8cb00c204cc2fd85f7097e272c326801305ea0c9c4de8e3b0f16273a326ca6b138512fe0b881731e4d09ee0b8817312e225bc793822704f500ce0bb81750ffe00cc3d0427b8bf61d8c4c3413380c204cc326886d04f61ea420584bf0f5e25bc2fd8ded130d1ebe46581450d6607f43db47a99196267c4bf81270b8f05140868865021d12fe25f896f0782049c3f9804103c21d8a25fc8cb02e205cc0a286b3103623e409389290b8e264213dc13304f6102c396427b80c204cc32684bf10da232c2e481730b8605d452b897f028a1acc3db81fd13ba060c13682730172287c13d84bc8e5b23141e046b382ee05c40b986b3103600cc3de46b382ee05c40b98039006e1ea225fc4bf0ec61acc0f086231196040c0b9817513ba060c13680b9095a293c416810b064e287a25fc03108161d8c0f086b31cd621b446581030b76170c2a8801305ea0c9c25f810b0a5636c44bc44bf93be12fc2e3893c8c9b01841138763044e04cc2e485c30c9a131c39685c90b86131c0bb8173133e295c02d8127093220dc3d9472d82060e941ce840b0e0214642958013065a0e4c4d085fb14c919363fc80610b92170c43c84bc80c31cb40308133917a2592094c97f0a5e2632038c8bd129d01862dd85c3025204cc2aa872d00c201c44e189d108160fcc294864d138901c6094813300c201c439687af02e200242dd85c30aaa232c0ba87cd10c219343398a690a56202a430c06100e21cb409481331e0a1eba405c47f115a02fc40547cd88163a223d7c5bb0b86155446587af0816270c4bf814510a6)) (q (ReplayFast.packedGroup 6 0xcc02b4013802600d420280bd0a320fcc52940358062107400940338fda287a009c0570066004c460803880273c9401a801300ae00d41f687a48027015c46580370656185c0098a4f0a3211fc2698038806f16ec2e68109089a3d1a01ac0571d2600c40b881731172227444f811b0a320bd401b8035007e015412d853f1115015602b889f0a32178c01c403f8072178c50f403782e20024465805702e6046c17a88b91d2600dc3248a1e806f015c44f8519006205c40b9887f0b860e9429f85ab07ea015c0b88173023605dc21b807503ae074c309403580ae227c28c817102e6046c17a887f006222747498979131a096c35188970d822052019c03110da00d44a48037006613cc493403792fa232c4c084d3017a146404c403590da00d402d803f12ba255c48d80570062232c2dd817702e205cc2e6817511722274223895f129610ec0938519023e0fc417a81d1039e01543d187b1006e03941a384550e4d016e01a895d12ae246c4368057020600c446585bb02ee05c40b381730b9a05d402d88b9113a089c223895f129610ec454887d024e1efc40e8237068e157409880630fee1c6c10b80e30729016e01a803f92c2257446584d30fa202f201ac86d006216ec2e68035089a20ca01bc8cb017e0f4a01ac5bb0b9a089c223883f006900ce02b8031119605dc0ba88b9113a089c4b780e1006500d60b9868b0c5200dc01a88348073015c0188039007e28747498129021e28e44658039099e133402d891d00ae040c0bb817302ea09ec11383f5080a0144228895d00c2054c01a879e8073043c02d84c900ae040c018817702e605d451e87fd113a28e44ce83f3080a00fc50e8e931d16089c2478051014600e44ae403f821e05bc05c899d0992030c01f809d00b6015c2dd81730b8605d40dd826d013e09c43f889db0a9e063425f82268377015c12d82f5117500fe4ce82550062232c3ed83ab02e20e941ce8175091205343158a45053e0b2c01f416f821e02e44ce805b099200c42af847d148a053451e40c38172267402d8031091e157c23e8a45095228f205cc03102e605d444e8a3d1b4e02ca04ec057020605cc0ba87fd08fa123c059848f021e232c02b81030ffa1354524805b006205c40ba899d092e291404e825901861fec3c583f90799027608788cb00ae040c3fe84d51492125c52286210062123c13682710cba276c0c6860b0799016e08780570206232c0b981750182016c7498a1d02de1ff412c826d08fa123c04e80b9133905be08788cb00b6015c7498a1d018228e4108899d142a29146e38031079a14fc247847d1479016e018817702e6215c02b81030062257402d87fd025310746d383cc80b7232c08780bf044e28e46e3805a824f0fd44af410f821e015c45c847f1479043e087805702e205cc23f887f1479043e0878a3912fa20fc1fa410f821200c444e810f1196267407080011271043e02b88bb05ea232c51c800913e6210c06482a9140a3a4c50e41098b76170c2a780bd913e015a04cc47f1301015e46587db0b9216ec1d285c3073a05bc27580570212155400983311cde0264524871f1e3e28f204cc16f1df216ec2e18057021215540b785c90fb613ac1ce83a500260cc473788cb11260bd40b8817510a6043c40788b5013202f411988f0821f04242dd85c300ae15540b785c90fb613ac1ce83a500260cc473782f510a622c40944099873a0e9402b85bb0b8604242aa8013066205bc2e487db09d6232c1d5817102e605d440788b510d602f447882cd04be002446f809912dd04260b7803102e605dc4398109139e043c44e8a491e4a049a087c16f021229244e7805714ee299c296810e821300c40b9817710e6015c46589c90baa29342eb89f30012079444e84ed1479015e0b78efb10da0424018817302ee21cc02b85d51196079444e8a3d09aa231423d4057919606ec0a2803102e605dc084887302de17243ed85bb09d605c4524896b00ae049c44e88930f8200d420e88aa837705bc1a1410982de06ec783840510da0d0c0b7810914b23b9c52441099196272402b85bb02de17243ed84eb0baa28e413083f3147a14640848e6f065906ee0b78efb006206ec44e816f03e221b42ea812792d6262c4d3812700ad07c601881bb113a21b40f241bb8376123c0b788cb03e2292451e89c11472135423c41f182de232c449847b0fa506ee0b785c90fb616ec27588cb07560e740f8801305ea0b6c1d78631059621b41c48893111a06ea1d7c16f0b921f6c2dd84eb03e20b6c00982f5119637441d78a49147a270451c84d50f190ebe0b783af0baa273c5338a1714b214ac42143af82de232c44983af12e226042ab897e875f05bc2e487db0b7613ac3f24389919605bc524832d9c76287216dc62f090907c60b785c90fb616ec27585c3114907964e088a100ae25f20ddc16f119625e44c589710e2e26020b7c1f103760794018889d07560e94196838902de0b6c150416f8c5a0534254848b0d6a1aa40b78e30871307c40f287731e210b6e0f8832d037639cc2fb82271d5a3c420f2c9c914be07c40dd81e50c5a17d42e941e5837607c42dd85c30aa2294c2dd85cd088a004c19387231196004c17a852b1b62260a0ddc1f10c5a00c42dd83a50b9a0e7416d81e505ea0ccc6dc8dcf03ae06ec225838910a626044bf838f84c2) (ReplayFast.packedGroup 6 0x179a3e6c03300e91f1e6e3804a82c30c6c15b8038822b01d40038161022a012a221c443007d1f060a280e1018d1efe3df8d330a5e349a3dfc52b0a5a34aa38ec71d1b45040610e845881f7040407d828f1baa0f2a298c531016d0dfe299803e80871a3433c867f06fe010a3dec30904b51b6613480e51b6d030e14486d91dda36dc061818c88df1a347b385eb08de0faa1b7c4ab0795086e1b7821a875f0e6c1d7465b8966196a3d1c6350f4519de17086768f770c743f4419d833a178232ec54902dd13b631784ec8caf0a6407246158be63b32061c2e3018517862b8865c876315cc1d843598d1a188432b83590d39066e0cd81a08b3719fc2cd867c8af339dc218820d00fa3bbc2f08df50af107de10e81f68af306241e683c90af2178430a47b781c200620b8c78f02e11ece2fc89128f6309c45a542298452091473a822c8f5f176467347a9860e074227cc50309f11e9e61a8c771aa6042c6c647a58bb2347a3d1c791092e126468947a18c9e34844638c888cb31b3c32c436586ca1e8466084d319991e8626a84d71979193e327827104e62f5a327c64f17451e7e2a2803e8d7b0e0c1ba86b68b2b1af42ca86b68ab70dd401442db8ab60b6a3cec5710b2200fa0e2c541007d00be1f48dc50ee20714056802e8f2f0b0c01a84e10ea701ec31986828cab164427585bd0aa90d461a882d68a6314c424440ff8a96396c44183291c5e195435c837f11de03fa3a2c41d1c322262231c41d106605241e683c908c606ea05cc98901720eca307c40b1d8d157e1d081ff0abd0b2e1658039049a3d9a301c1c507d200c2288c135009111a6234851107d50e9600e80df0749158e367860e89ef0e0474e419d8b6a16f40ce4433979e2f8c5e28b9502162e82209c4550ac610ca1bec37d007100562b184f70e8a1d4c20940118022180c3ef4011802a00444044791977e2f0c2498bba8f1f16dc2e284e48edb016c1e447698bea0fea3a1c415007d1cc62f889148e5f12a4123412b829204ac22088328de719fc33e83790de502c609a80b08e5b128c01f472b85120394133472780963a0402643898c4a1aac1c44723858238ba38dc4050ec513ee05381251e460482041c4fb01051c5e1cc83a105020cba039c5a100e60e32243c3d707a60fd42648519077e123c2434711880a3aaa384c59d07f11c0e27783fe82db15dc01f4081851a02020b4c16d02d2134c06346f9851a3bca36cc2891c151b0e14682de8d8316442aa46b586e60df408d43af875e0e0408d46b385121f0a354c1b305720682350c03902521a2e0df81888cef0b2c1cb829e80bf01e402f463b8c6218ea33ac2b5050209921a8c3d308ee0fd209fc351022e04fa0fbc5f303ed19762c98461007d193628886628c9310c4279463b864e170e13485c304d518a60c6818904da068c3d68ea90b9f123c71f416f895636fc2e8840102de0f2a2e6c549083e105420d84ab093e00fc2be85c98b3a168479c457d824604741a8857c82df0f0c24584870ba205ba2e3cf7b0d2e164c212889901520f342858e15007d170e17080e91d363b1401445c1823a0fe409045bb826a1ddc00285308abf07740ed8321062e157a2d5c54d1d79161e64882731ad11606043804a8abf087401c455d885225a22a8c5371c6914d62558e5a827704ec059453188ae02ca27cc509016513be09a87b489db151c24544bf8e560f32257ce6f02ee0e4a12fc25f01b2200a0b9c6311c5e05cc11f449b848a3b520a8c7090df20542242c4710046024a06ac0d51361086e36c872f043511e600382f086630cc419a837503b5117e25183cc8897141401f40c386e6030a223c3530071111619a833106ea0eca21ac625095a1222219c4f7077237f2207c3e5079510366a3830919cd0bc617885151ba50fe61bb8164804f009c6ea403388da00ca1fbc51505e2198a1dac62b09ba12321d7c34d06ea00e21d5c25b08fa18ec35143a583020efc136882880ab20cc0a3805511310e762fc85850a9a0cac4694395893e144c1e54175895205d20ecc3a3072e08b40ec4389890219721bdcbc917a62e3c5de810b17350d965fd8c0109a22ff21adc1bb07950d0e0f481cc866f2f1c1398bec865b379409842db8b0211dc277849b0e850abe1d183a9053d03ee17580fa84f712ac0ea42618a9638bc28f888284bf200c2708035023239ba11bc11d06a20cba119c5970b3a39ba113c5f70b81087e192826a84230c5c1ad420984122b1413c8a8c841309cc1388a9683e30f841e441e5879210a404c41d788763a9a0eac1d50911004e00987e083ab004c3c741bb8026213a0bbc013055d05d600987d882e7004c1bd417180261e5a0b7c0130f21059e009843282bf004c10f4153802607520a7c01306c904ae00984ae8253004c10441278026057a087c0131dc50426009812a81cb004c75040e380263a7a061c0131d3102f60098eb88173004c0a7409f80263aea04ec0131d8500a600980288133004c5394095802614d2030c01313d1016e00988d680af004c3b640558026173a01fc013076900e60098336806f124c23e40358586387a019c045012900c60c483c90c1217a2009c5cd02e605c40bb85bb0b92015c009804b080a381428c83f30026015c0bb81730062012c20288730092089c74981710066046c17a821103f6267c78189dc8067))))) (q (q (q (ReplayFast.packedGroup 6 0x9862f786230d9e1af207fce4f0a9603fc4418e2f065209841c582e10da20a821c4c8bf086a1b941468388901317645ea47ef8bb2357a22ac1f50071005622a801487bb1bac1ee460b84e21fd22d5c5d91acd145e1de83c107aa123c28b40478c2e16ac0238e64873b153430b832b074e3994305839d07061ae23f5cbf900062aa2155c5d90556324a23bc61d0899114e247847708a51f9624a83048d0f069c1eb8da90d0e3aaa3f1c26d0dd50aae2ec82aa845308a40ed47e185ba1cd23c7c77f1a210aae16e85f510ba1f9c6b78d710556347a369c713163504ae231812a8d83175c6ba46638a8e17d4257453f83d2073c0c182f504da3a12225c133117e10d436986c0844f07a43c0409b844e026c3c78c6f18ce31ec63985291e2e2fca04dc80f0ff2026a0b0c62d058236e40dc84e91b6e108413582a1063608744108160866b101429f42e78cc60b9c1768266844f089c734809a844f089c04d83350bee2174225871d84e61c72225c83f18f90cd63388c530baa3162113c09b0bee37c4406409b9052202404d8c41066a3134225822689d318843468098889731ec274862108961a3404c82a31c1113a61848da318ed089e63783350f1e026c404822708ea2fcc2748c5b18a61f8478b44e998de31ec29487e2844f315c04d88291012089c63944a98346108a19ac2dd0135089e160862d044d026e4148c6f0fd612a419a878f0fca310c6278c5918fe2fdc3f78475013613a463584d310291fbe62c8c7f18ea0c246d187ee902b0c2429489048fcb1fac254878f107a175440d478f8016202232ac4d108fd12a63f5880918de12a432a8c6b18fe3a9c00487e48cab31bc404800b0baa2fc426a875d08fd12a63f5882910121e3c6218c75001619542548bf7091e12ac63e8ba104f21eb440a478f8fd620a44048845103a1e3c32a848f0956002c002884318d22a945fa8b9f09ae208a421c843109e21342ea8b9a909f17545f8484d84f21eb240ec7eb1052202461f8c3d001619545f7848f0956135c5cc8823103921163f5882910121e3c254c4a90ca91fae40487e718f21fac389883d107e09cc00585d5144a2fc2421c5d5154120fe2ea8c68907b17546294829907a20a46338809001231bc5a381d718f51f8e31682c104d6108442687e308fd20f616e880e906f175463c483587ae0d42414cc731052317a348c2c1089e38c4401831b0d2220b601c821d036e108a414c80918de319c0048b47087600142438aa2904b0b04457481d800a2a7a32ac00b0ca9206e5f886011c75203e4078c78902b0014553480f8baa319a406c7eb1885202e184866090131fcc623474988620f321f3c62b095636fc72e84890a6213741f345ff9b8e13ca2b9c78b0b1a12ec2ff8748889718ac254888f0e920f840a6848b0ae6112a401c62d0de609aa3ffc48f1cb9089e3a0857f1c62108411347fd892638a23fdc3d71d511fe63158ea48feb06040c982588e8f13843a347f38bb2319a3f8c26d0ec91fbe0ba8c7c8cab0e4c32a8e8a8fdb10ec24347eb8baa30f23c7c5d518c90a2e424810f0515026633f859b00161e3c2728098806b0bd401a47cf89761a72113c5d3044e1a343e742278b36089a3e7c69105411e5e1d08dda8ea718ac2e98741036a1f3c0c58eaf02ea0a7a356ce6f0ea638c233cc0430f161ab433c47478f2e39ba357c3d7077d0d660da85e70e8e3a5214dc35905361a7233ec8850ab63ab21f3c5750aa9089e33e83790d5e089c42640e58afe039473141c1851e07021f1c3e707c505b6230816c859b00e40db82cc8897164422547b18f622ce211bc23702450e8e1cd83a3065d1fa61a6832e8fcb2d2421d8c708fc314a42978c5482ef18ac24581771b79119621d83d2888709cc0f74225844a20aa1e3c5190cc10bee232883280b712a40a6805b078d01fe2f882fb028e01fc30844418946110c25584410cba1c9c3b6c47107911106251844088871524220ce6f0eda3cd21aec441088501fe1ae807e8fbf12ac1e645058a16141474547db8b6616d426045c38c66170a1c3c46d070d197624f837e8c03197466e86011895197632e87d9061a349232ecc53061231b22bec41f0cba15f23ecc30b060e33ea3dbc24d0bd91cb6281872c8f13016c3c447a796fa01e456e4787807e1d0e25189cc88a7114c05b43e387c600fa26fc41b0e850256317803f012a137c24647418c5609ea37dc62d0f010cc609c83308dcf0c343c3442184d60d34133437f8a7a0dfa20bc421082e00fa2b4c5690dce0c341848c508dcf336c624468b8d1600e20d8c1b1036600e2095c41d0e8a051c1e68e1502561302372c28d10491b6e28188448acb06240f085648d971e9c69a43119602176436d421d843a0c4401c46898992229a321c07b100118f60578eb6808718ac021848c871718c41358ee10d710d161438f4a85b30c346d842d589260b5a13ec64106be0b5437d41638dca101c0b187411c0609f41a2868907160b643658642868b190431e83450d951b9637286e70c7901de1a883b905ad014620281830f5a02840f083b9024a1edc03b80508f3b07a46d4450989aa233a283c5090f39111e1ba844683b3141c236879c812307fc0ec4045808a02423eac01f05ca374a3e9c2e305d215fa0dcc5d1001606e4348867f0b3617ac272c50509c91f3e0dc86910f72) (q (ReplayFast.packedGroup 6 0x127c0f28dbd0a821e1c21481f083cb137439681e482df15240bb413b8956117c0b784bf0a7a1ecc09d40c180b603020a3c147029210742998417093e0f941e243418b06175464f82dd19360d0464c8ca10a521d821a0c58319360d04002876f15510d9e2fc878a8683326c00e834119321e745a581d7194217547348c9e8683326c646859d17f20074269847f0a32372c21b85ce855b0ab42cf404d886239dc10083b309360132167c5bd0b6a153a060c833029201fe03f82fb089902ae3478680803b1e8443c87910f3a2d2c3d080ab191a2aa400e87ed1931007600e844b0e79016630e803e803b32840558c8719160b3c5a5801d001e1fac38287a2803b323455483d706121bf40e88c830426382400582a317f206840d1801d0036030402c83d2859f014c6438ca1191627844f183091c1207441b381cf04b608c4167834108920e7c7b047e387263ac473747d5861a1a923ccce3b055a135c17a879901951eae3cc806289b7152409a84db023a172406b815304491e8e0028c828f43160c00280ab191a326c55483d70f4216745fc83511d560fbc78b47a18156326c64c8aa9191a1dbe2938c9d0baa1d3464f47618bc61d82055c5830ede02ac64c8009169610ec1f885d507ea101464f85190c56122c6de83b507921cb61f0872c8f3b00242c14791800a160a3b7c0ab193216742c18c9b17f21dbc2e7c4d31db6173c1e9476f88761d860048b4a8b3b002c2c144e189c236f20b8c17109d6167408e43ab8a2201943b340ab8b0602ac45b837e8157175464f82dd0156322c64385f11936175464f878b193a328418484df07550dfe02d8833029201fc17d800908990dbe1b7812d07c20dfc0b747598c4a09ea163c2c709d1137e28c81468157118c2c184df0e7a18b416082df1b7206e427480aa8e7b175464f467b8d1a1bca26fc6330b71112e2f88db8872b107c09a88730eda393202dc41d08be016a09dcf4702760e5426f405b80b620ca1c4c3890895110620f84411b59105e2f8835d082e0ffa217c42f0cf51c6e5f2871317d10826104825a8dff123c72083f28d47096c39e86a28deb10a40dd46d9861a36aa369c1e10c511b4624c884c8d8307ec1148dba8d0f01cc091464d8c9a179a33cc27103dd196e12784588c9f12643d6463d895a1dda31cc207090910f609a843c8c1709b4072458b8c661b022c4c6251d49161e18488dc89fb189445f84ad078d0d660028358825f13f4097438b8b660e2a098c3b702610b8e33c8dbc859b0b8c166457d8b16086a03fc41d00fd06e615c81b88af718b436c43af87320eba110c41507990876110821c8ac715242be42258a92089222fc41b08bd12be2fc84ae81a303443ea453f8bde158a0b8c48102e114de28986f4856f0d5c31e41518c5a0ada052c179014902fe2c480bf02a21d8227fc2ad122d0e2e29b83930af617021b4c53709490aae1868368826f16cc09b85370b81065e1498026814b065c1c580a5000239940f085f70bae36a46f88ae282631e443d184951a5d029643c8197014a15b42ec800700022b440d38c2905521dba052c0a5026215b41c5819700020aac56185d90f3a36a458581e10da10aae441826d0dd6176456841318bb2065c1c5800102622b0437585d70f421eac6914131910609b43758ad0814b0e2c3ac80a5055613fc333838b026214fc2ec838b0f3a2c5c0cb8135014e1bac6d4826d0b0e0784311865b02ce25a229fccf30d0e2c1c388853e82630e2c2b6819102621fd42ec82730da515b62ec8cf489ff2b2c2ec8acf156206440988a7c85571d6427f85d9055514fe4b481e11b510aae1c582ab0bae17bc6f88d2289ff1f9c29f43dd8f7605fe0a78e23007102963ac80a502fe13fc1ee8bde89ff182c549417f814a1d641c585d9159e05fc0d3818104da09e444187131a5d05fe3f38bbe814b1d64052817f0bb213fc1ee8bc889ff065c547827114aa001c54d417f8eb202942ec838b15920aac68a40a58bb21d640bf84ff014a182c54886eb0e26193a052c0a5071514fe2eb8804814b15b424a80a5158236a437583c103c21c6c3d040a5892a040c441853f04da02922b6ca9105562ef227fc4ff0c162eca27fc75907162ac466e82ab8fc6220a0bfc759055605fc5668bd107bb069c2b6417f87160aac68d888304da1bac56641318fea09b40bf40a78a8a057408e40a583060f040f38409080e0efc05280a709fe04c431c83dc8d83102c71c870087170e2c155809b0fe21bfc2ec8cf50bee1c746f886c08fe30aac04d838b0fe21bfe18386ff0f511fc62ec880c8d9f1b3c3f8480d9bda33d2402c2dd158d1dae2ea8d828eb300040cb43439cee10c41a141978bb2065c5b6434387c239320cbc5d90716065c1a146b79ace09ec5ea4197842a1dac2eb81cd1b66065c37582dd185a000c56943438716175c67a85f70e3a37c43ac4191868606447a4419386561adc1d3417f826a20343bb82f5091e09741e08193080a20140bf4709826a152c727887f1096035c384480d8eee3914425425782861b5a0cbc17b04ae065a2b5c26d01be15aa368c43112d11ade42586b70ecd1af619583a710961d9c2a2838110711ade2a2838c8ccf17646a045958eee02c421884b482c710240b1438b8fce0e2a130c6cf0c4617bc19583a70b2a1adc1308666871717bc6f885d71a6d) (ReplayFast.packedGroup 6 0x2c20685e508861b2a206c00b0bf21c74365413b80a204ec231809a87cf17e438e8c768277014402e840d02761d6473583e70a6209cc0f787a08a6336041e28d98881b017402880f9081a002c6f685730a62363c6c886ef186514c6302876a881b002c08f82730e3a07bc2ed411f9b0218146c640f988c60146005805d01f2047c2988b3904e22a1c59f8b6316ea3aac028840c898b131459f411f81f20174298809b023e159c31bca9517b61fb45e545898be61c722b3c00b0acd047e2f9811f0b111796365871d0bb717dc3908d908a6303e429885f900161c742ed885b01fa2f922edc85b0acf2f7c5c8810b17950dee5e6885717c103e602e80f906f6026c2ed81750ace17dc5c484431709176e0058557967e2df42ab8b7486f703e442d8b3881f3017407c809b06f605d42ed8be504e61c740f785f717d1176e0ba800b04e219e42c485d10bee0754572851f1871162633c800b0e3a16246cc437b86f62f7c3028bda86f719e41bd85f71b0a16be3028d9086f7002c38e837b023f1e2c33c82710016096c17a81df0426047c6f68c3886f719e41bd858984e2096c73482f503be084c08f8c3481f303e4298c85b173903e62fc800b0e3a03e43328175015214c45f282710cf230ec5978183028a18dc05040f98bf21c74005885b17ca17e43c58bdf01f22e422b3c1750aa71c745c245318e3a2ba433c8a9689ff1e2c40744c596fa042c5b1446f81fa2b82206cb6310522bba201cae51b2220d46ab437b9b1218146c9434795b60f5c6a6433f9b02354c3f68ae085b70cfc6bd8add14ba29846a7843b07ae3aac35783d3080e0b6c1fa433f867e042c302800b18610cfe3028d4a866336046a98d8d15c210ec41a411f8b6213fc6c140f98e6e2f9a02ec0f9097d00f628c807911d601741f78143007a049408f432d893a1d6c3bb40f981f2347a0cbc1a1036e1de20b5c4bb0fae1ddc0cb849c81f32db441780f9065a35cc0b5833106120d8427e8d6e86630cb467a42f98016301a0b5cd7317aa063c138800b0306060412c823505a23c0c0b5830905f20c045038c070e7613fc2ed432d81f217cc2c4883e85f707842f981dc854f18942568530854b136423741a984e209640c181810f5a028415382a5068e06a42b3832c82db1bfc71440f99ace217c41780f902da0bec2948a3f19ea16bc70483091c521a8c0e742fb831e359451b8a3b19e20c240e781d103c6079c10b825b04de1cec00585db0e2a30920b6c005105e0bec6b9816d066220bc0fb8bd48663359c2948b191c521c041f9848f1c8235020fbc5f303ee08044c487790662116217dc5f31e6505b66af80f98806236c07c41018bf203f207cc00501f2100c17d882f0b8e04046b985f1084a1a5c7bd878b0b2605b427785530aea1ed20b6cbb317b21c540058b8e820309c47bd8519020205b479687bd19e505b6138840d04b504066b68f2d1a8d03e6002882f05f6100c054833f06f62f540548d410bf2002c633813502023bd413680b10eee376c07c816c86f7359c2fc87e51a8105b624784c509de05b40ce8ec8867f179442d837b061617e4005833f04da215461386ef0f1635aa2f2cd6d1a8e042c0058c2e880720bc17d8d730806179432285f1084a20ac3438c688e8704742e485c0844b107c2a482250e861e2479a4645800a20bc17d84030bca171c6b985f1084a1a5c7bd85190c8a1a1c27787551b460c2427a8bb28eab0d84679468786c2312a322cc691ad2350c27784e706091796201882f05f61f647bd8519109d100e1b182fa8203040440840a98bf2107c3d984010b2602a21dcc273067d0bee002885f05f61e5c58c42fb96320ee41f6882f05f633cc2018cf70eaa03f2201c2731b4623cc0c0800b05ea180415181a30a9217c40d0868708050bee2fc82fb01fa359a17dc5f9107d08862e981491066113411083e105f619142f243b999ea218442d85f917aa2b4403c833f04da0ee46a0486190c2216c5ea858d0fae10141ea8ad111f2006c0bd833e90c317e442d871d08c62f5a42fc82f1ae5216e138833f867e060a1dcc3b90609215e0858b9290ab3b942298eea905f20bc68f4853871e314a417cc930e2635bc00582dd1852377c6b843439cee10c41a183e5079a04d4417484f9b62368c427401b80f2006a427c00b1855211613985ac9087306c3bf8c12907f1c746b7437b8206002c1bd483d8a9a161408e85a10b810ee624780b7016a049406f803d07720062414c3d71d8120766c585d51ac9206e2ea8d96902b1dac6af465985261962406c7131a4120162ea8d548f1b1e341e88dee8fe308ec6a947eb8546245a3d1c5d519e91e862ea8d9a8f3b175462747978612228a3c8c68f19e91e1e2ea8d308edf05742a74761865e0d343cb473d9ac214a46bb472d9a3e3064694855718ad1c8663d872118711c1629e8d1e818b0384062468f8baa342a344c5d5181d1a060f48e2a8c9b134c528461d892a3b922e7c1e90ef9167e2ea8c368b3b19342f445838baa363a29ec5d51a6d095e2478eda827b04f41c940cb89aa032c12b8f1e8a67084c3d5451f891e1eb2054c7b30152113225fc341192503563198325043e08fc28f87670a820352064c0e101921a243d64341868212ae00e85d50ff2327a0bbc51902ed126e2a48f7a878b14bc2f1416f8bf205ba0f2c62b03aa))) (q (q (ReplayFast.packedGroup 6 0x149c0bb85f91a0d05de293871d1a0d041e16a83b9156902fe2f8871d19d5006e00d807100ba015401d8103017e041c0bb86af1b1a3aac20284950be20ffc05a84ef00162e4a0bbcae9084a1a5c18484ef0411041e6ad83091c12073c0e88f03054607841098197179902fe02f80790be202fc6c980df8f2e2c9205fc019016a002c57d407994fe1e5c574405f9ab61e5c589401b9b1a017401d8055003601546a98d09007601742fc855f0fca2f94196800b091e3b6c61a401b9b1a2b840818d530be22ca400cc3d700f2006c75581ab0b4a101400c83ff086e017c47583d306da02fa041c00b184101c602a803b00ba01c4041861b04e617d42d68df10baa2c543bf8b268107186c30b84050b0a10dc2fa839d04e6037c75580831605037e557877f156901c601d8617080a015402e80df0c36041c0388eab1625041e2fa85d51be22b9a06fc617080a0e7455c8eab19d9020e47582590302084c1b84051957a1c74574403b80a2315c0288b5b0076014404187131d9e34a44888d38810700ec028874d0a7a017201dc05116b6037c01d808300a221e40058c191a520aac69c40df8076014402e80df0f7e178c6938f170016305a06fc2dd0a7900ee0288b5b01be020c028805d00aa2b0c01d86650be21a5c7bd84250b26041c0f0877d1a71041e23b8610807721e40bb810703061df471583371a322c441eb86af091e00ea083c1e91619037e028805500ba037c696403b80f207a42d6803b0ad6006206fc10701bd05de58785cf1a75041e69a85271a29037e56282d5157d020e0288c57010601445ad408380a2020c06f8ce08203121c68a40df81be014402e8d29078a39ac69c40df80a2017406f8d27078a34cc734878681bf0144005872c8107020c0288ce08107020c02e80510bf21e2c29e40838106014402e80551586345416d86af0992175424784890c5634da041c05d00a201546968ac30bf2037c2fc808281bf1dfc68a40839a2e0b6c269800b108501460418b470106014402e80df16a604040838625060e2a1c3898b7502ee121c75586af07de123c3308b8882ef0c1c12d826d04e2002c0ba88271665047e2be87d4820f2d4c0808307031e1c4c3d483df0462041c5c18b73103e24442ea857d0d49041e183825b0f1a09b41388b3510aa2dea080c23b1709037e06f88db01be020c028805d16a61c3c08081070be21e2c2ea8b80820f042c2f8878b0baa002c5a14101820201545b04101860e096c136827102022da442a8b32820310742f885d50b1a1e2c59e40df8106014402e80df020205dc11d8a8907ae3aac2028107171a07bc3be811f067905de1838da300aa2d92080c05d00a2020c06f8b5510f2040206fc0df060e368c0bb8b7f171a0c0c77541778476175416e8b8a81bf2d5406f810188862d6206fc5d505ba2d5a041c05100ba020c04d80df020205dc10c82ad08760f14243871315c90ab610c8ad907ae1c4c6c283df0cf207bc08f8bda84331c4c10c843b07ea0f1428c872f1aad08660ba8d4a82ef05dc67f843b090e2ada0bbccff087633ac09dc33507e1040602e80830136037c3898101078a16ba080c7131af6002c2f240df80ba020c04d805101be040411d88790a61047e0bd83a48203342408082730302068c47982a303de34140d0800b042616c46084101820223cc139818105a2060c11a8da305ee0bfc506818f142211241cf82190b62002c60541018c5e1d7c2e940df80ba020c04d805101be08ec08f40df9a0e031e3028cfe8107017406f80830baa031a041c10101be020c63b8da30612199463d410181be014462640df81060174080813b02ee1abc24782ad0016091c28c85d50dee037a156ceab080a041c1eb823b1b320f7c33c81ef02f60e945f2417782ee17540ba874d1aa905de02a87f0827708ec2f8846e820301740418051156e04047558405020e04ec31286af091e34341858679176a0f1c45f413b956e3aac20281071a1209cc0f78d0c82030404332805519da15a46d1410180b633aa041c08318e6020c02a805d1546317c1eb85d5130a31dc063c74d18f102d6755866b1e2d020e02a805d00a2002c0418d07016a30cc2f882ad0bb502d611d8d8c8107002c080823b060e096c1388083016a042c2ea80c701bf1d3461b40c787ae09c411d837b074a05ec1ef40b5860e04ec60f830704b609b40a2873709a63b6c063848f01be02d43a684328277096c136837b10aa17546ad8edd1ab1020e12d827104de020c0858a9c8107020c54d4101801604ec0bb810107ce042c60543e7980a1b143878cee82ef149c675413b9532042c557410199da042c60640f984e22ed2041c1451e2e3b6c269851d0106031a028c101168e0404028800b01f204ec0bb840d170905de38e85f708862e2209dc0f9020217e407e813a81f30404005805d0aae040400580f9098904ee2fc85528203040404d813b0bf203f41f3413b80ba040404d813b02ee17e427f42db87ae3aac32883d282ef31cc63b8aa30a4e317a080c13b00a2002c02e82db020205dc206c435117e0a9c2c885750aaa17dc07e41778b120cfa080c00b0bf21c7408085f90cca30d46cc82ad0d6205dc6cb42db80ba014409d8567081a18d404b82da8bcb1c841e286c51861159e2b3840c8bb71e2c6c745678bf2002c3c588050b0617540858c36881b) (ReplayFast.packedGroup 6 0x1dc773401980322d6c02e803b0876006c00c8ac30202014201dc01b0032017401d80511586013476780831a29014600d801900ba2b0c02884371d9e34b468a800b18323c5c28c869b1d5501465618d2d1a2a0f5c0058c1909a60f4a026c7051a523454315854907ae39c4246401b809a05d400d404d8032006c02687410e09013600c805d0076006c0288ce1009a34d43408bc080a31fe429e404d8e0a0794586401b803234b400c805d009a006c21d84d307a63b9c1ea84050791013600c80551a51006e0058c188033014400c801b0076017405a804d01be17540e48b870016041c13688270f61037e02686251d4a2d4a026c04d01be2df40918b6281bf2a1405f8a8a809b037c026412387ae0d4475583d110b1037e2ea81c9170e1b3c083404d809a2d4a05ac01b02ea017400d801900a202d42ea8b8716fa2e2416385291e2e2cfa05ac0b5039217545c3810704da1f3c3d840b59bda2d4a028c019003601745ba85f100a102a60d18de280a31e2c1a54019803600ec02e801900a202a421d83ed07ea146445f82470c6e123c13884fa815310ec09d40518036006401d805d00a205d446d81c90e2602d418487971e06002c5ed8b21086a12b42dd4051803600640288437015201743b5870b19fd02a6398803a80a3017401d801b003205d402881750c4a352c56c83d70d5e39441e940518c4a15246e7848d156e33ac26488408033017401d801b0032014406f80a908760fc420281371b221e5c18481cf03c22f7c4b48b2281bf017400d801902460142054c12308760fd4294852307e2101431a813700ee02a451a80df0016308a054c58d0152002c5cb412388760fc420283f50a323cfc3b182f51cad037e26981691db6104c23240a989a63b6c468846480a3006402e801b00760144054871301be352456b8d7f0d5e0c242ea848f04b61d3c6be40df8be21e2c2ea8d511b2a2b7c3cb83090d5e096c5938f03091e09b43bb8be2815302a406f40f987ae0e9205ac3471a9a20741df86210d26041a054c5f10f1617546aa8ae3016a018e005859e80a3017400d80510e9a02a2028c0550ed5006602e801b00320144683843b0baa0fc420280771a1633ac2c680f9020d014602e843b0076006c031812307e2040c56e8a6114ba160c0b78d4f00a2102c0fb817703522f7a0b7c78b0ae60b1c0dc8bdf053630cc138851e824710ec2ea83f50a52366c201857309d21fac5f4406388760e9c109806302860cac36b83f48033017400d801901bd041e12c81810546068c0cd40df95b21dac310868d0152352c357848f0d3a09b412c81810546068c005867f0b36139477b40a98ae613a43f58bda8033006c02e80190e9a1a3a00cc03b003601742fc80190f16160a00cc5f901be18d40818f330baa1e2c3c28019165602a438187111aa900662fc878b0032088440240df8baa1e2c5714071849e1442026c2dd04c1006e00d804d00ba2e14038887906c22e22038cb530baa1fe45c3401b80ba01c401d810700ba00ec00d804d00e2037c21d813702460fc420285d5067e1f7c5f68beb0f2e079457a413784e20fd40c1851904b60bd40e587aa8247048c19f853517c9048e138818104b2068c151825b03420bd4005812281bf0174038803b020e01740268d090baa1fe46cb407181be013400d803b00e209cc6d188f303020bd418482a3034606840058d850247393c2a584f70245037e00d80711b460bd467f827305f6060a038c01b1b01013602e803b003601340388b8501be368c18485d517060b745c040df96ea2e1413982d50b5a02fc2ea80df16ce0b745b440df86862bba05fc529075a0f441fa4071809a2df4026807100f3002c59f4071809a017400d8b7509a617545a98b871cd2017e1d68b8880a32c8c4148adc809b017401d801b009a014421d80bf066101466c08d7b1a96149c56c404d809a017400d803b00a209cc2d6810706862c82028c04d00ba006c01d83431b0210ec1fa80511b3214a406f404d80be017401d8107003633fc026805f00ba006c01d807100f2041e21d80bf9b460bd41398259054606040d183f50a3214cc0d0407984e616245068ab3160a33f45058d050306060412c8da303d607b40d182d105460c040d0800b042630244758f171db610fc21c851b092101c634c82730206060c0c0825903c208d41688da31cca0cec1af8a0d061e1ce42ee844880bf017400d80511b0236340eb8d9880a30b7440d401b8076017402a801b093601441398549030209640d182a31b46068400582f5024617241c6405180a2199403c808300bd01462a48071017e01441b18ab7026e1744245848d0d1e13841da810680a319940418050826f1c44415405184e6063c02883b9141a29e449a8183030209640f581ed05a2368c18081ac80a32af42fc8050817f02fc0384107826e10f42e0407180e22b84041ceab080a17c441540718a9233b40b78d590f32020a00dc0550076017400d8071020e065c5b18b7d0a4e0d845454197971a2d943cb8af116fe17c42128697060a13bc0cc410780e2185c20285f5020e09cc0cb877f1d562a120cbc5ad0c362bb2083c617080a2a247558b6480e301c42fc8b8516c61dfc5be407196a22a045aa8527169d006e02a805d00e2006c0838da30612355c16a8d9082ef002c619410780ba015400d80bf020e)) (q (ReplayFast.packedGroup 6 0xfb400c801b017601cc04d8d710ee60b04401858b1c620bb458c80b5063a053c03d81170092013c0ec88008153370402680e3020a006c00c865f00be0fb46b98cf50556026c2c58b19019215fc718826d05ea074405481808193001456880bb05460aec15981071cc609b40648bd500a3212c0288766820f053c05d82f50626049c1db81d104260b3430f85e904a6141423883ea820b0064444801a81c721e400d40cb9852097c6b8405f80be3702039cd73055633d202fc01b0032350431984750d6e18cc0028ad100be0a8c2bf826d0f5a123c0ea405f8192294413c84c9029a35ba028c541136101366e08d5f00a202ec026805f076e006c00c80730a920e4c24780b50b320d241fe40b59cde0e4c281838b0ee60b0440183b50ca617042638135056d01ce03980b51ae2031e3b982c104da04dc71840b599f21dcc22782c104da38c4057c1810666068c1ba842280e712bc2e185190a920bd46d88c6b0ee60b04063880280a3013402f80190036197c40a865f0176014403980998a920e4c2cc85a307f901ce6b98c670efa0c340f486951b61014602887a2809b013400d405f9b82006400d8633009a01cc02f8d3d1ac61dcc22782c1100602260ba82ed010709ec150405f8176006400d80510106026402f8088813300642a4839301321dcc22782c110060ed417686530b8202bc15040998a920e4c6a285990b9a0ff2044c37f18b9020e6738cf90ee6113c160880302ea0bb41b782a080e7006400d804d0cbe205432f80bb00e615243f1859907fa08cc2b18d4080e701443d18c6700bf017c0f4877d1ae5017e6a08441163101463198dce809b19946af401b80362df4026801b02ed0136028804d003601cc00c8d7b00be026c2c1862d05820b7c135821f04da0bd405a8d0680bf10ec1fa852f1b210146026801b00e600646bd805100bd01e6044851080bf160c0918d0680a30134039801902e6026c6e685b0809b359c00dc01b00f20134028801b09a6017c02885d5003600640418123170d020e00d80cb16a50136028801b009a01cc00c808316f2001454185210a4e2cd43618b7681071754028cb6d00370134041801b003202640838050813301cc0058c3100e6020c028809900320b04316826b003236143a5809b064a33fa04cc019104a33fa028c05100e6360a041c051009a01cc00c80830132038c6e081071af214a43738e290e023cb404d848f09262c745ec8777051a35d2071c0990106014402680191b821a640918713148e35d424988cf0782133c26681628107014403980190132358c31681051ac501462ea807300a2370432f8f1f1ae614a440a40518106013400c8dc10d3213542848f1f08f6146424a80510e360ca444186e51c2e09b42d68b28819719c400c409999ea37040418073003202646b8862d058209ac10f82f501361c7c6d84099904a35c2041cdc1013202ec32f804d00e6006404180e30c4e032c779826b08420a0c10e831b104200e2065c4d505461b2404d83250195038e284873d1e3d026600c86710f4501ce03980190132175407181071b1d048e1608df702763872071c5d501c6363c0808d0681c718ec68340c785da038a04ccd6700e701cc00c804d018e041c04c4105858205a204cc0630b52175404c8d9680e7048c063804d003201cc0028101156e14842938bb50d863422039c123018e013400c810502c21a3c41b800b00e6134461b416182c21954796847d186e2f9c24982bf0df2365a039c7d100e5041626980bb08fe14640b088370d1e01ce2fc80db020a01cc6e541618a5a1e82091ce730031031e0268019018e0b0476e8803058218b413582f51b6e09b405a82c10c5a09ac6db82ed01c61a14091868d19ed048e1608db704da124c32040e3903217e407140c7803201346e08d710a1235bc04cc5f10f05014634c850909aa394c24a871b00a20a8c364871318ed014637c8d6e809b01346a7804d16c60264063804d00a2006400581230e4600146a5843b1d4e100a091c09b1a9614ac78b8c1e818f00640268099018e04046758107858218b40b44101858218b440c85f9100636dc13582ed01c708740718422818f0b04316863b1b6e09ac13682f50302068c211821303a233aa04cc051100a013600280c700a204040838b7d0032013411785830c5a002c16080991a0e35ec6c88c330556026c16f826b08420bb418e803909d20b7c21d81b70686108c591855b048a1e9c0f487ca820f031c02880190be236e42c14101818e014400c81610b05031e08380510032040431682c1018e2d4c6db826b04da05ba063c0190c5a048c1608db704d609b4063816f826e0062063c0c719fe075c68640c780321c8c063809a82d336dc135813b84da04de17a80b48247112c00c411f85463952083c019020218b416085d3037209ac210831b10590406028805502022e1c00c87e70ed6075c6cd41018baa014206fc59702c902d60e88181042612a2041ccfb19f233c44098c0680bb0c34296866908fd01466b3804d0106014400c805d0c5a0b04002880304d635046af8cf50d1a0bd41c7809b0686228c58c405d809a014402e40839ace0144026801900ba01de3168ea480bb35cc6b88d5f0a523c7c6e040518032112c6b38d41001635c461484df1e3d01363f3801980ba0d0400280188077078c08f401b8876) (ReplayFast.packedGroup 6 0x6fe31681350f7605fa0a8c345026a1eec01c814f00f1013e3d286670e6a112c027813d0b5602942ec81ef1abd013e0278734822b0544315854903960d1409a8e6f10960ed401c811d09b20214036806f02a6045209ec035097d013e33381bf0f4a10c41e68035003212fc31581e50f020784027813d079e0d5c73141bf806a12fc0df8191161906fe3158035097e089c0df417f82a20d1409a817e830f0a440e1818683d7123c1dd412f880e04ba01ac109006907566d6849f044a117c20f835d1e6a19740438726815f008402440358ada1f842ec803502c202ba01ac0351a3d06fe2ec8b18806b1f9c01a41af837e0624126859c806b042401a4199864a087c79b837c832f0c940904035806a112c39a40c78792386c1e6403d8be21074064812b079a1f6c0d78f82806b004c0f680350fde031c3338809007a03960cb8d72807b125416a8e291b3100d6009803519fe00f401a85d9018e2ecc67d819919ed00f601a80e51a0d00d6009803d03e217640038b6b1b6600d4378403d83e2000c0f881ed0bb207ac0ea80e315aa2c7c6bb84f50eba001c5b8821514e200f20eac5d701c635dc6bc84f503aa1d720f8c5d903da031c0f88bd11ac2309424b8e530c06358c56683910af507c62ec81ed03df038c6b941ed8bb203946b341d98da6073a0eac62d0af606b413f81b70d4103ee70a854e81cb039407d873481af047411980d707f103ee31981ad100e072c07d41ad850a3d2a072c7f30bb20764072826d0c66075424781ad08ea2c646d286b6837b00e408781bc83b31fcc2ec81d9002635ba0ecc5d91a8207640f5c0c717a907660d68b190c1618fa0ebc7470e69072e31981b7857a06da09ecf4d027906e601c8129037906b62bc81ac836f0c7413541ad818e004c072826d0bb21ca4333873515a22f546b7874709321eb461441ab825610743a283cd09821f6c2df8e15089a1da20d4c4a303a9066629484f4813b17c420e809c832f12547144195826a1b020afc7f90e69032e0fd81351c4607e4759815e818f042406380ca8247048c3de40cb8bb2347c3f0856d0bb2032a0bbcda70d3905be28c8dc682db04d43c9884a82d30a547084161861238240ca81d0829b102c3534145807201840a0c15b0ecd04ee0948188826f07e40f981c10071049e36d84bc824709b43b84117814a12fa00cc73505ba0062083c007026a029c080800103760362080c4290b0103ee087868a818318c406040d9893a03ec3bb405f883e1f7a00cc0190e821cd200cc0190212118c080805e80ef30642698d1e80bf1fbc2d58077097e036408385d900bd041e2ec810680ef006403b873481b31fbc2d580d90bb2000c25f81079a3e2b444378d6e81b3006425f85d9020e174439a80030586087c04d80d915a1041e6dc8734820b0c8405880f50071036629586eb148611fc1368e0b05ea114a02fc05f097e34946bb8243185d006600c80d902560152080c5730e6903662ec8cf50bb2359c25f80d901ff064458c40d98e92123c3f7804d9c5235ca00cc04d019200640a480d90bb233ec6798cf101c714a40b640d98bb2031c68f80cb8b0e35ca064c42703e1031e061873481830a243958268816b02d41e483cd096e0f8a05ac41b082a0f8c1ad40b3864200e2017c4f30056011401740af8bb235ca054c6230cb102664028d40812316fc217408f8b3e30a2044c08f0029020e004801480f70d046404073864e1b92031ce77086204d4025863912d1017e29485fe809b10b425b83cc80370c5c04840198376103c01f40179dca026a00ac4bf0032006c00a82c11c621dcc002844f04be18cc041801701fe018c3794017802a0064160801b0c6638c407186f30ee6113c176805f0846068c3664015802a0d2c5b640158016006c00c801701fe005402686330b3e1dcc22782c1000a020c4018e3100c7115c1768089016a120408b80a8802f005402680190036005c12f8bf3089621e461883c51871017e1ba821d0665005e00a80630099005600c801b002a031c00b4015809a006c00c805f002a01cc2ea8d83000a2b8c1eb8464802b017c026801900360054039c4c909ae39bc28c85e31b05005600b805f0036006403980ff009a17546aa800515c6360c21d8d9b14de29b4319827b17ce208c1e9822707ea0fc4292801480e7013402f809b002e038c2ea8d830556366a02fc0170176013400c801b00be026403984c909ae39bc713851918f20b646cd4073839201cc40786330d920a8c2bf8e31084209b4199818106ea0daa039c0bb0a8e13b42fa8599091e0d241fd405f809a006400d86630182201200bc0bb009a006400d805f0ee6113c16080051c6201cc0418457002e0edc03d809b01fe02d4401811709020bb4054c0b30d1a0a8203dc2c11c620bd43b9826d000a36c40c0851903460e4c211848f04261abc2d88ad8802f017c03d801681070b0471886431cdd01ee00c801b0ee60b0407f880305da18cc10f844f19d605d40414017803601cc117801900be1dcc1368005058202ec02680d901361ab40a284c908ae01ec67f8ab708761fdc1e98017030101ee412869080e7006400d805f058238c43b9826d089e02ec3328101015e1dcc33286330a920e2c1da80b50b8236fc220814080bf013400c801b11121a3a026c01b003202a406581050152038c02f83b7009a)))) (q (q (ReplayFast.packedGroup 6 0x54002817d041a0e6c3bc40278a2211b44b4402580d202e40e580ef093a10d406988bf0c4a20ec012877705d6009c2c88ef709d502e605c8777093a0bac72d8069026a03542888969046202b4202846d0ece047428387e9069a146421a839b065a116401a81158012035e1f98cc281ab1ddc24e82eb01aa035c004800708f21b7401385ea81af1ddc24e82eb026a035c00a818502521ad41d781a081af0354034877706aa078424e800d019a034c3b3843505ea0cb401a81cf1959035672d80690eee0d540b68541093a04d400f80f702ce012a046c32f01bd01a612a811b011a01a406a80d71986003c67f40d780d2152408a839280d304d40348325032e035c3b385971e7a03a40fa81ff00da0e341c08675007101a6046811b04aa04d40a8816505020a1c1468069198605c400787bb19d233f4680803909260d240cc4069826a17c434b8425009601a4233813882cb04d405881650be21094025801f0e05059608d808d02fe330a0a8c01908c6330a067c777096a02c2056c0cd026a1444118806508b2374c1cd85de811b02b408d808d0c5a010a056c0ad04ce1ddc058850f026a03443e38519023a033c056c3ed026a0a04143824302a21eec01c80ad03310546318826301b502b61cd824304660fb409a80ad0b6a03cc289851502a2059471182490f6d05462da85bd1c5a221a056c233015a05bc09a811d019a04d40a88e0e849f14dc1e54243846602b41438281026a18cc1c987bb0a3200e46e3819884670a1c1408135093a090c31984a10f7600e40cc81670466150408e4243893a0fb41218281026a12dc2bb817112d21eec0a74243893a0a1c14083ed026a090c127817107b9093e1438281026a12c4080803f014e057406d811d063a164c01c80851c46090403a4243893a0a3412180630979091e7148cb084870fb424e8287050204d4258850d0a1605c43dd814f0072144412782510bd9070e2de85b50a9e1702046c08d04aa003c1f680d70ad906de0b280011c1d066609a804b049625a20bfc1350032035c0b880cf023a1ddc2b780b10a1e12f413382e504aa003c0a88dd301021b8a067c26701620b943bb850f019e05446e94171826a18c431380db04c60c743bb80b10a1e12f42d985bf0ade15dc7028da10095036e09a884b0ece165c2a785bd0ade15c424e804b019a007c70740d7826a05cc19281970ece165c2a7856f0ae212743bb896905d60a1c0fa8199007217441d780da811b006412a800f01aa1ebc319808d093a1ddc74580d302a2115a046c135091e12840b8808d1cde035c425408d826a18cc3dd83450aa20fb40e1811b0a820f0401f840502a2012c006808d0e8e00e41738281056a1f4c07882f282e312843198551026a05c47378541007e021c215804a82e3001c25081350c661eec0bf817081ab18cc09a87bb036e035208dc11b0105045625081350a92079426d8e6f022a05c20e5c777093a0bac0e5832d1bd20d341d5423584b609f412c4231803e1442077c32d026a1ddc24e8397069a088c07780de845f04d435a82c905ca0b8405842299c2a1e7a112c1e90d7e36da0dbc345047e0c941408455075506ce0d98dd2831b18b40db411b826a0a240c580b1031a0bbc094831d0d6a099206fc12101be046a110ccbf0876330a10fc25b1a2108760d78038843307e400a40e781ce06d415d828a842b2db400a834b05ba075c0fc8b8916a6161c5ad4209841a3ab20fcc849058218b46db867d04d505f66f0810f02fa06220fbc1350eee02c428784bd0b6616fc29c8e05019a17020f9c1e11d5907c6185873e83df06d42e987b90b3907b60098014837f06fc3a9416182c2003a0ebc1b503fa06220e4c16902d906fe42482c10ee619f471841b385d60bbc0c5401180221f1446141b1909206cc51186a91bc206840d3c677031506960888c828323320c052811082fb06c408789d282c70954007414985321a720a3c5a5175104e62008ed307fd04be2b08bff0216311a088c17901060442089c179010504460268cb681cb17cc4c4820104520f6c2888444816f1d34667407f89a60eb202dc5611971013602685f30f161c74667404f9066052445b805b028e01fa026c1790106010e65f85d519a1003e3d285d9001e063c22586ba801f1fbc02785d9027a010c07f800f014a072405b86f9051a1b941b98051091e029402640b7814a039440440518eee04e405b4043809e176409e800f00a216ac39a87471852189c0e180a5006a1e040f08043013635cc339830d0a5e101417e8110808702941b4880900861a3426484dd09b2200c01f82a3082229445684051809e176409e805103222c5a007c7ef0bae02940078d6f119e261424984f11c5211f41e08a4b0a46058a007c00f0b5501462c58b18801f35bc0eb87ef03da003c0528035185235cc089805116d9044e0528d73031e1aec319878103c6079c01a8001037e2b4404d81a70dd60c3429789110ce60e9413b86a50226114420483d902f901466d982ab05ea026c0288e30801f1fbc2eb81ef001e2f543768279093217ec74b81a5025e19020f7c80918521b4456841ed8c66089c58c413982720cca0f2c13509b615243a141cb826a000400382a6838b0a94021413f80ca021c0e2811c82671b941468133095a22fc09f80b683870a3431e838882a3054414080f50161) (q (ReplayFast.packedGroup 6 0x5b42a7806f0d2d00ae000801500d204d43bb80b105a600ac25c80071bb60bc41d080a9065e1d9c069815d082d00ae0038001004a04d4107802b01161652015c777002a01a409a804b010e00ac0dd8065014e0cbc3b3402b826a012c3bb802505a612f42b780650239006e00a8069026a006c000802b109604740ad81550ec200bc101812911da0a3c0588ddd031500be015884b026a006c08e815b002a000403481550ec20c64083802512d2388c6da808b00720a3c067402b808a006c01a8519005625a42028114805700ac2cb876705ea15142da80450036000401a8015004a04d40f08009000e330c707848f039e091c655402b8036000409a802b0b7a15bc0038e0e805700cc4b4801b005602140178045004a153c01f82d3051e01840a081288067006c0158085008a000401285710066153c0b48eb5028900ae09a802a805f006c0008025026a16fc2e28101010e012c00384611c1e00bc25e80b11bba1dea022c01b026a011c2a1804508321602022c0470a72011401f829505a5011e00d801500d204d408e81c900de1612022c01b001201a4003822f000200d409a8539007e13e4169828f008a012c4b4870300ca04a42e8876706f21a0c02140458036002401a82d30a9a01a4012828f026a13e4003822f033a00bc042806500721d9c1bc80ab008500be09a804900360a3c094815b075e01d200dc135003600ae1068048803700ac023802f00d200540e48571008a11b400d8025059e3a4403e849d04621c62015c047008a36d4236802f003600540128069026a07dc14a802b00160014046839b012500ae023846d0056000c41880928057011c022802b0019011e1068968805f04d40178047009600840334047805e000c09a80470b6615c42e04047880a011c101802f026a1b8401a800500360094067828f00c2212c363806b8a32035a033c02f000604d4370801b004a007c011849d00da12f428685ea808f00bc2888021031100be09a820d00fa196c288401b826a05a400d802f0122011c2da8545109604741918159036602c41478129007201c409d4047826a011c0dd803f093a03cc06c404788521db4025402f82d207040dc8323109614ec2a283e307961bd41e4401b82d20054034816d00360e542a180b4803700bc0348169002a009406d832f026a05b407d85b71c9a10141ba86b50a3200d444280d6802b009409a80150036011c03384b701661d9c08e832b064201ac2a740b380d2006c03380b302b206ec2ae81fb0032044425f40b3808e005401281350326036c19083f900d716dc0358dbb0e4a04dc38c406b897e006c00c80690221019e00d849d0eee0bac127849d0eee0bac00d8047003200540128069026a1d9c08e832b062e0c841678039033207d4214851104621c641c380d1031206840d24047803601a400480190196069200dc5cb00ce02c424e801500d204d400d804701a60c5c190806b0b7a15dc2b784b912d2066408e86d500720bb405c406b802a019c24e804701a60c8418b80b1004a04d410085111c4600e41d9829300d612f4167811c80f301940254047804a019c05881350036127422e8015008e070c25e8299010601a4072401b80ce02c424e8047002a009409a8001000a006c06d832100da070c25e8293007207d403c406d8b6615bc2e04067802a00940368067000208c407a86bd003602cc06d40678402019a05cc047026a383c0ae80b881a7009442587670ade1dba05cc0650096022c36f803f015f11ac2f640678a2225a41d98067070d022e2de85771c1d01b609a808300121e6c0fd823108b1011e10080030a2225a41d98007070d005609a85f9008e005408e8dcb1e8216842264015808e17e4036811903be130c7688381002a08b2036c5430a72011c2fc802500d204d4108806d0016000c381839502a6214427c80f3019e03741708195053901b6023806d102207ec00a800d0ece17e4108806d102207d40fd84bf03c21afc082406d8ece0c8417a85f90422150c0238069026a074c2888969048a101420f8153070e00e427c800501ee041413682ed00da145c2ec821e80db145c12d8cb2808f011c2fc8025026a00040038703011606740368767015e019c0e98048815f1f34408406d80da3a0c074408b81160472012c069026a0094332854903ca136c425811d00020ddc3b0808b80de372a012c135004a129c250808b027e012c057815d02cd02be09a8025094e1284045813f00960124003800100d21d9c43f811d0bc201d40e983750ec1022e01284a1094e01a409a870901a602bc05c804b003e022c058803f06aa1504100816c8173009405784a1023604e4384806901720d3c3ca40b98172212a09cc201015d046e2508135023a02e62a08166815f02e40698025095a12842538069026a14441188027015e008c058803f0a82212c1a6829d01df0bb42f540b981a604d405c80af031102e605c80351986034c38480250942129c034813503f6072428c8541007e022c3e340d38172034c01240d584da060c25f40b383ea02ca069c00d0e1212b42508069026a034c100820d041e081c0b68541090612040b3804b09c6121406a839902ae1ad40e3876701ba0de434183f70bd90356103820f00d200e407880b10daa0bb42f640d38e1201a428889690ef20e1c0b3839b076615040ac82368173) (ReplayFast.packedGroup 6 0xd42c3887919a5021e022801d0bb2333c6d1807f04760c2404d8085804e334a03fc045195901f63328cd280e330a4022807d0d1201c42c38879187101f6042807f00f902160228c0a80ff161c038407d85ba30e203cc1b50ac901c661485d901062ffa037c65f011d01b6022801f19b901160af80418212020c0208045199101060208109190501365808015175101060bc8cbf0082330c026878d01350136026817302f20642026ccbf009a0104661806d087601bc5a6406d8082330c7538cd2809b01046618cd300fe32fa022c7f900350106020804d199201340228dce80830104026c1d70105010602085f91b72006a020ccb7009a010465f404d880a03b402685f903fa184c30a81db03ba187c223818707610106026804100b6180c026806d000e2d3404f81e10bf219bc55588f9160101b6036800c808301c402685f90cde013400185f905aa333c05e81e11602175402081250dc21e2c23a836511f62eb2038c07106ce01d616a8cce80e317547558aac80df001c5ff406d8002027402d806d199e149c555406d8bf21e2c00d404d809a01ea035cee7169901a6310867a80bf017c0ea406784422d32032c64b001d018e37e800e80c3002410c404b8bb2330a023c44b00350116315801a80671d1c00d402b85860892013c0450056009c2f7885d1be2206c16a809880571f8401587e7196e1f840158045004e1f9c2f78083041221740198d11161a34a43078d34808b1f843f38045005621e469640458bde21e46f8858280873abc0174033836a00140138617006618240c4403f806a003c642402b805632fa019c1b51e5211a42f3402b8e2600ac041803302fa0c8c6f081fd03c206d443c82dd0f86002c2ce826d0c0e0964151888504260e0c0e686b919f233cc60385191e3d00ce01587e7010607f41058205036a0b74016802f8012062c1158399053d00b60da88850016069a015cead0105009e01380830051009e43c802700530b7400d402785ba15e46f3862300123ab40da800b01920814105818b00620f941148027079a18243238de10b39009e1e182b700da04840638de100c1009631781a90129008e56081d91829008607080a2803f003c65a401b8e6a010a00ac069002a007c28880270052009400d80b1005608c43b383a3012600841cc80328043006c00f80b10462144409a802b004e01a400a80290ece0e8c04980070ec1006e0128029003e009c4b48511002a01a40168571007e165c3b387170fd20e6c00d82310066024a00dc02900d20054016801f004e00944b48571007e165c3b387e90736006c38b834d053a020c24e86530042000436f81c70bd500860348029003e14440128969005a009c2b8803f002a165c3b387e900361c5c1a6829d093a194c1cd8779004600842f5402585a60094016c029002a01a4425834d02d90096012801f005225a421282ce8053007c4b484050036020c014854d0fc201aa014c135023a00ac4258319003e00a4016801b003e25a4015806909760f0c14e82e901dd00ae00f802712d214443bb80b105a615dc118803f02ba056404983a91ba500a609a811d003e00a4015802d893a0bac056402b90960c8c18c8135023a007c288801b00d200ac01c829d04a214fa015c01f12d215dc01283a905261de425e85b5107100a609a811d003e0194288401f802a01a40148397003e212c191816c803f006c041802b0a32007c20280d707e61fba00fc029005a16d42db801b026a0e64025802f016200cc00f8e4c80670004448402f83c20352016c135005a16f42df856f0ae21274025801f026a383c0038e4c805b00ac0148397008a0c8c2f7876702b60e14031802d0c463b7a016c399072e006c0128069053a033a015c01b00520e6403481351ef6109434b85390a86012c2778467003e00fc24e80b1096637a2014c01500d204d4014802b01be0d3c197883d005a1014014801b010601a409a802b01be0d3c00a8067065d00b60168029003604d425f81e10096393400f86bf016100b6014801b010601a409a802b01be0d3c00a832f0fc216dc2e08519005a1aac2a68cc307e6101402584730c1900ae0148003005600bc1118046805f000c00d8029004a020c09a802f0dba01bc07882ed05261274031845d097a171428580331c9901be00d802f005600a40348135053a00e4428819902b2054c001813500de00fc22e80cd093901be202801b010616fc02280678fc201266618b4d04420fc2022c015004a01a40224047819a02c2022c54f02d900ae015802f816203c40a7402b826a04740348767069e0054197853b0052009401580f105c20a4c24e8063024d00ae00d808300d21d9c1a78015065e1f8409a811d0a9a330c28c803904961f1a014c00700560d54000801b002a01a409a802f0ece1d840538029020205ac0dd832c805304d4017811d002a000403487670ec214ec012802b008a00042e280871c1e012c25e8461052600a403a4045826a00bc08e8015000201a43b387610a76029c00d808300561b741aa803f029e1c4c176832d0a1617aa017c001026a00bc0458078805f0574012801b0106000401586dd026a00bc0db803f0202021c25e804b0ca61b7c057402f805e006c0418069000200ac36e8355026a053c38982ed065a142c03c80338c1217b2017c15d004a01a40158355002a))) (q (q (ReplayFast.packedGroup 6 0x2fc661400d803607a437d800d02f2012c00c8cc3071e026c00c802719a61e5c65b400d8032006c76e8cd3009e1e5c006802b196d013e00e812a8097007400c8cc8808b15e404180150032311c2bc8083003201142e38cc2808b00742bc808300320e3c6644043803a332201fc097007e00640218019008900fe1f687af007500ce01f803b00662ed41468015031e1ba4584869d091e211a01fc03b007e00cc5da80150f5e34243078b08807700ec5d8802d194900ee01f803300962e9401d8bb7009e1ff45dc404f8076020c424831f0e460c5410e404b808601160418cac80870a243e18cac807f00746834033803a341c67f8033007e010c01a8bb519d6321c0528d0d0ffa342437c828d0dca0dcc19983530eca1ba2021c033195900fe0198bb5003232b2019cbb5005b1acc0414025801e32da00ec033005a009400e803b801207b2019c01d004a012c099402d803a05d4012804302c600fc0168cc30066019c65d848700b100ce012804302c600740ba803310f200fc5ff8cbb175217540008cd11556017c0e240338066009200ec025009e01840218163003a112c661401d804a010c0b1804f00c201140bc83ed0e8e007443c8cd30cbe18cc028801501360c342978bff0f02074448882ab00750146012804302c6013c0308ccf008a014465d8ba904f212640c081a30c82067c74b4051804a010c0b1804f00c2333c0228747003a1d242478bff175221343248aaa808b0074012804f00c2010c0b180450af2320a022c045009e0094021816300c232ea022c04f004a1d1c021801d02c60184667803f06822ffc0618eef0e522ea4136864f155500760318051004a010c01f8633008a089c00e4063804a013c030804302c62c02028c025009e018402181631602013c01280c300c2010c0b1805100c62ea2028c04f004a030c02888790086058c0308cd3188e205c36c8ba880c7009402780610086058c403818d0c6606b40de810f00c601446618ccf0e1a32ec3148aaa80c7013c01280610086058c3a38bfe80a30094225804f804a18cc00d8083109207ba021c043008a32b401f8025008a0184347403f808600fa025c02510f20114372828d0df212b41b98050808700940b18086807f32fc01280610c66174c01f884901ce06d42ce85fd031100fe0418cbe805b17c411c8025804a00fc022808b004a00fc036804b10f2010c1f6802d009e138428c83f500ce014e0b08d72805b009401f802c8087010c027c03f0035010e012845b0be2357a01fc02500a6347a012c02500a60094021834110f200d4669858700fd00960218045007e32dc0418209004a18ac3824025809e020c0318005004a21e458687050b7206d469481c50e021464047807d0919018e0128d14809f01142ea8ce50eae116a021c5d902f2020c0468cb6804b0094021804f197e21e4022856d1ae6018c5b6404f8122010c01285d9009e0192048c025013e01b2021c0430122027e2ec8025196d010e012802d812201b2012c113004a020c0df802d004a020c0ba8045036a3ab4442818b040a010c14780a2805b027c012808302ea052c72c81b51d5a00b4051c59d0c121f7a04fc00b004b009409e8cbe804b176465b83b700490236029804b011a000c555408d804a0f5c025805300361ffc1df402581221764012834100a6023465d8175116e333c669836100fd023602980659986019c025801b0fba1382012c03500a60114656803500a6012c032812d011a22dc01283e1079210140038048811b014c01a808c8123001c02540658ac2014e005804b8096020c10480530122012c0328083008a06d40c585d504da0964151808f1a15024602581bf0105014e02580830122011402982a3011e33aa048c04b00ca02440518005013e17540228cff008a102c3808519156e342c38383d703d5024602580830122029c31585b8814f16e4032804b010601142e8862f000a029c3ce85d503e2343a053c045105610142ea8eab1575028e04f80451611027e02580958106023c049c2a300a502460da808f0546012c7248082811f221430c8eac80fb03ac1ac407183e60f7a032c87900ca011467a40659ae6012c2c3808280a706d4724404b8096021c038804b00a604f407f806518ce005452a82711011014e2ec804b809632fc029808f00fe17c4255807d0612228c22d8310811f0114656808f0095017e0d187fa80a7012c3328cd300a60244049805f097d024e3328cd3008a32b4184825b04e613f466740918096024425f807f0cca334c1848f0317510246029804b0cca334c02fc12300fd014e00680531556012c65f809100be012a048cba90ac2006c2ac80b680a70114656804b197e00340488053002a199466983090126333c45f82a7068214640928c4707be39843ea810d03c617542c7821a8127199466983091b4612aa048c07f011f1994046c58719a5012e046804b197d023603882a9011a012c7048035022e35ca046c04b008a022e6538087808a15b2025c08b0bb2021c0258ccf068209cc11d809b04b60c24042404b80962aac43c812319a5021e02580599986006c55582e30992136426e8001169a019c23283f507aa14647ba84a500b1012e025808702ea189404585d91976121c1eb80fd077a0efc2f783ef091e202c669408b8bb201fa043c08b010e00d403f408b810e) (ReplayFast.packedGroup 6 0x6a012c003003a040c0148d3f03560092014c029005600740d5402b805217c46f880988053040c0128bc9092e3b946a34025803a00f200fc00d000e337200dc00719690056002800f997e001c007856d001b010439a85f3000e01046dc87a4800f001c04181b5031e010412a8003002a002c757818b036209b414f800d00621e4200ac007031e010412a8003002a003404181b5031e01047568eaf048200ba00ac007031e010404a8790800f001c00a8003101209c400a87f5000d005609e8007997e000600e85d9000e33242ec8007002a333c00085d500062ea413a84970b4e38042658234802b006c00385d9002a330c05f871319a5006e00e80070bb2332200ac0070bb2175466880b70bb2000c0038ba9000217546688041195a09d476e87bd19a5000600385d9196e000400380468003001c2ec8cc3003a000400385d90baa33446648cb70f1a02fc1618c471c5e334a000c0070bb232dc003801b002a001c00085d9004a330c76e801d17fe3324316801f0b4e0a8c667806904d500960008015000e1764021878d017e334c00f8943188d007e00e8cc90c9a2ffa00ac0070bb2000c5d44007800e0054041808f05720b140878eac802b001c04181b51d5e00544248013035e00e400bc2bb011d005600e8007002a020c00481b5031609b400580010baa000c00b8d31178a2d7c60e84d30142076478b87c1024a0bd428c812118b1005e04181b5031609b40188006802b00742ea800317ce35542d28582800f176402085d51a16007400380830bb2010400181f9001600345d78cdf1806169c67140078bb2010412a85d5000e342c006c083036a002c0cd82b9058a1f0c14b82cb1d59001e12a8083036a17640208003031600240058eaf055e0a7c1cc822b0361000600385d91556007400385d91992001c2ec8003028e000400385d9197613cc1f4840511320122003c5d50106001400381f915c5001e00285d900822adc0418005000e175401f4007800a2b0a001c015006e000c0128003001a00cc00a8029000e000c04187c304da0ce404187c30532011200ac01d0052000c0418017002a00ac4738d1c802b0054014801f005a00ac38282dd0e9a34943368d20803f00a40018017060e00ea00bc01d000600a40c78041001a33cc673802b002e337200ac01d0052000c0c78041001a025c00a801f19ba33cc673801782160be200ac01d0052000c0418015005601c468e4015802a005c0018083009600b40158b0b0e0a183c4238d21091e0522025c029060e000c01dc8dd0105005600e8029001a34f46ae802b1a36042c00a8c248053000c0148037000e00ec04187c30532011404780030052024c0414045831e010400e8ab71a12149c683403b81061f0c14c826d031e010412c803b0546023c625403b803a063c020808304b2096c151808f19e633dc0138e4b092633ec34f847c806f00a4001800d0067020c3e1826d031e0104675803181060964151808e80530034014802b1a2900b60018083001a1acc68840298052347c015c02d000500a6001802581061acc00180830f860a6400e8d2d05aa34d200bc0030412020a00ac00b0005001e0028003800600d425f8003001a199c00180a5000e176400d8d73002a33d400b8d5f0a5200dc3858d6e802f17e43a8878b1add005600185d9014a014a003c01d0b56000e00e8cc9197e00342b08003000e32fc00d82d5199e1d34661878d0e02026c2948084800f003465f8561000e006a001c017196e025c001804f11ce0134623400785aa333c14c869d091e0b5a001c041195a005c65b801d19922c0465f800d002a001c0018560800f0c1c6234003802a1754006812f0176000c0038b4d097e073c0e8825b03ce078c10b826f02f60974158873301f224cc4978448802f005c65f801d00521b9437c8657003602041468047002e330c0208097001a00ec015802515fe2bdc12b869c804b007400b80470036330c00a80250f1a3322015c62d044e0d02014c00d002e016c00e8017197e01d466440258186026a00bc01d008e00342ec8017004a35042d587ef0c1e35ba012c01d012e003402385d902c6007c00d862d0049005e00e8097001a011c2ec8163003e006c3168017004b0a34039823f0e3e00740bb85aa802f007400680470bb200d46a085ab097e2c646b780a5002a124c00b8d72803f339c0198cf0803319b46b9400d8032003400283e90fae333c014804515fa01046538025003600ac422801e805700940148045003200340028afd0082329c3168226804b00a40068005003200946404029801a006400284f3083a330c202800100d50096301800d808a0064020800d01061f0c0da8ead001609b4144800903c200c410a805507aa00942ea80290106012c0158b2b16120b7403c8b2c8097020c55b803f95c601e416e8ae48057007404188f904b2101415183cd011e123c6058edb1a0d00a600e8d2d00ee11946944025804a0a8c67a808f0105009612c8d1e801b006c00c800d005201ec0618edd19a601046568587004900a600c8cc3001a00a401f802b19a632dc060807a807f006402083b7007e328a015c0290056007c00c800d1902030c00d402b8096006401540298096003400c802919a601442c3802b19010146020802b194d013e0208cac801b011400c8b01003201040068cac8057)) (q (ReplayFast.packedGroup 4 0x440048003000e2c2a001c009002200140018af2800b0074008803500122bf40028a7b00c22c7458b87750016023c08f8af8801300d465f80070012018442480110eea003400981b51d5a16740c5824d002e015a004c01d002a002468e8d1b1a2200640a68d24803300740048d1b1a3a009c62985011019005600e8009000e347468d8853003a002468d8d1d004e038c6924011806a082465f4009800e00240098d1e801300746b380090be2001c690809d0f1d002600a80350012004400c844b198100660068061036a002c6ba8cf915a63bb46168bd9092e023c151802109ea0314092851902860472008c011003206d477684e7013a381a00cc035199e124c04e8cb8802300d465f800b1ca601ba004c009006a3114634806118d6000c5cd84970016394c5f84009803a00240088013000e3472008c0090206005400680110036006400f800700061c3c5de86010016008a00cc0110032001c68840198006004400480070e1e2ef430e8d248023004c004c035001200a400e8d67004a00642fa877e801300740168025076e005401a8003000e08f40988d1d196a2b04004898507aa06d40448e950f920042004c035000e002465a4025804a00ac016c0071a4100ae01280350053333c0308d75003a35a40068cf700ba39cc6bb401b806a) (ReplayFast.packedGroup 0 0x2000c041800e8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26360 : (runProg 6 (evenMask 217) (s26360,get4 s26360 0) p26360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [63] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h55 h57 h67 h99 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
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
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u186 := (R Z3842 u194 194)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s26360 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4979,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u118 Z1131 118),Z6450,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R (R Z1922 u69 69) u97 97),Z7330,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u118 Z2769 118)⟩,⟨⟨Z378,Z5225,Z378,Z378⟩,⟨Z1336,Z6736,Z1336,Z1336⟩,⟨Z2110,(R Z7492 u99 99),Z2110,Z2110⟩,(R Z3050 u115 115)⟩,⟨⟨Z617,Z5727,Z617,Z617⟩,⟨Z1479,(R (R Z6967 u55 55) u119 119),Z1479,Z1479⟩,⟨(R u48 Z2261 48),Z7664,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3394⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z6142,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1606 96),Z7156,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),(R (R Z7812 u55 55) u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3861⟩⟩,⟨⟨⟨(R u67 Z173 67),Z5067,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1185,Z6506,Z1185,Z1185⟩,⟨(R u118 Z1958 118),Z7359,(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5266,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1359,(R Z6784 u99 99),Z1359,Z1359⟩,⟨Z2166,(R (R Z7563 u55 55) u119 119),Z2166,Z2166⟩,Z3121⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5943,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1506,(R (R Z7012 u55 55) u119 119),Z1506,Z1506⟩,⟨Z2305,(R Z7702 u99 99),Z2305,Z2305⟩,Z3510⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6206,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1648 96),Z7200,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2436 112),Z4742⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5110,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1229 96),(R (R (R Z6586 u55 55) u99 99) u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2007,(R (R Z7407 u55 55) u119 119),Z2007,Z2007⟩,(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨⟨Z522,Z5368,Z522,Z522⟩,⟨Z1401,(R Z6830 u99 99),Z1401,Z1401⟩,⟨Z2185,(R Z7603 u99 99),Z2185,Z2185⟩,Z3158⟩,⟨⟨Z723,Z6018,Z723,Z723⟩,⟨(R u32 Z1530 32),Z7065,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2334,(R (R (R Z7737 u55 55) u99 99) u119 119),Z2334,Z2334⟩,Z3617⟩,⟨⟨Z1029,(R Z6314 u99 99),Z1029,Z1029⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R Z7244 u55 55) u119 119),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2479 112),Z4778⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5152,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1284,(R (R Z6639 u55 55) u119 119),Z1284,Z1284⟩,⟨(R u112 Z2058 112),Z7452,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u51 Z3004 51)⟩,⟨⟨Z567,Z5658,Z567,Z567⟩,⟨(R u96 Z1440 96),(R (R Z6878 u55 55) u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2231,(R (R Z7639 u55 55) u119 119),Z2231,Z2231⟩,Z3264⟩,⟨⟨Z773,Z6074,Z773,Z773⟩,⟨(R u32 Z1574 32),Z7130,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2352 48),(R Z7773 u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3759⟩,⟨⟨Z1095,(R (R Z6385 u55 55) u119 119),Z1095,Z1095⟩,⟨(R u116 Z1856 116),Z7275,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u116 Z2673 116),Z4863⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5014,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1138,Z6462,Z1138,Z1138⟩,⟨Z1929,Z7335,Z1929,Z1929⟩,(R u118 Z2776 118)⟩,⟨⟨Z391,Z5241,Z391,Z391⟩,⟨Z1341,Z6745,Z1341,Z1341⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7513 u99 99),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R Z3077 u52 52)⟩,⟨⟨Z628,Z5744,Z628,Z628⟩,⟨Z1484,(R (R Z6978 u55 55) u119 119),Z1484,Z1484⟩,⟨(R u112 Z2275 112),(R (R Z7682 u55 55) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3432⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z6160,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1628 32),(R (R Z7169 u55 55) u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2408 48),Z7816,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3873⟩⟩,⟨⟨⟨(R u67 Z177 67),Z5071,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R Z1197 u119 119),(R Z6534 u99 99),(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1963,(R (R (R Z7366 u55 55) u99 99) u119 119),Z1963,Z1963⟩,(R u113 Z2930 113)⟩,⟨⟨Z497,Z5277,Z497,Z497⟩,⟨Z1374,(R (R Z6802 u55 55) u119 119),Z1374,Z1374⟩,⟨Z2170,Z7570,Z2170,Z2170⟩,Z3139⟩,⟨⟨Z678,Z5962,Z678,Z678⟩,⟨Z1511,(R (R Z7031 u55 55) u119 119),Z1511,Z1511⟩,⟨Z2312,(R (R Z7708 u55 55) u119 119),Z2312,Z2312⟩,Z3533⟩,⟨⟨Z1001,Z6230,Z1001,Z1001⟩,⟨(R u96 Z1652 96),(R (R Z7223 u55 55) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u48 Z2462 48),Z4751⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5133,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1238 96),(R Z6594 u99 99),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2026 u99 99) u119 119),Z7424,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,Z2978⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5459,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1407,(R Z6839 u99 99),Z1407,Z1407⟩,⟨Z2189,(R (R Z7614 u55 55) u119 119),Z2189,Z2189⟩,Z3181⟩,⟨⟨Z737,Z6030,Z737,Z737⟩,⟨(R u32 Z1534 32),Z7080,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2339,Z7741,Z2339,Z2339⟩,Z3653⟩,⟨⟨Z1042,(R (R Z6334 u55 55) u119 119),Z1042,Z1042⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z7248 u99 99),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R u112 Z2483 112),Z4803⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5173,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R (R Z1305 u73 73) u81 81),Z6650,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2067 112),(R Z7458 u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u51 Z3016 51)⟩,⟨⟨Z588,Z5681,Z588,Z588⟩,⟨(R u96 Z1450 96),Z6882,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2239 u99 99),Z7644,(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6092,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1578 32),Z7136,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2362 48),(R Z7779 u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3763⟩,⟨⟨Z1101,Z6392,Z1101,Z1101⟩,⟨(R u116 Z1860 116),(R (R Z7289 u55 55) u119 119),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4904⟩⟩⟩,⟨⟨⟨⟨Z158,Z5057,Z158,Z158⟩,⟨Z1142,(R (R Z6479 u55 55) u119 119),Z1142,Z1142⟩,⟨(R Z1948 u54 54),Z7342,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u118 (R Z2783 u114 114) 118)⟩,⟨⟨Z403,Z5257,Z403,Z403⟩,⟨Z1348,(R Z6755 u99 99),Z1348,Z1348⟩,⟨Z2139,(R Z7532 u99 99),Z2139,Z2139⟩,(R u116 Z3087 116)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5825,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1497,Z6991,Z1497,Z1497⟩,⟨(R u112 Z2285 112),(R Z7688 u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3437⟩,⟨⟨(R u51 Z943 51),Z6178,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u32 Z1638 32),(R (R Z7184 u55 55) u119 119),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2428 112),(R (R Z7829 u55 55) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3877⟩⟩,⟨⟨⟨Z247,Z5091,Z247,Z247⟩,⟨(R u32 Z1203 32),Z6558,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u118 Z1969 118),(R (R Z7373 u55 55) u119 119),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5287,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1385,(R Z6820 u99 99),Z1385,Z1385⟩,⟨Z2177,Z7577,Z2177,Z2177⟩,Z3147⟩,⟨⟨Z695,Z5978,Z695,Z695⟩,⟨Z1515,Z7042,Z1515,Z1515⟩,⟨Z2319,Z7716,Z2319,Z2319⟩,Z3564⟩,⟨⟨Z1016,(R (R Z6280 u55 55) u119 119),Z1016,Z1016⟩,⟨(R u96 Z1656 96),Z7228,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u48 Z2471 48),Z4760⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5140,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1247 96),Z6604,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),Z7434,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2985⟩,⟨⟨(R u67 Z546 67),Z5560,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u32 Z1418 32),(R (R (R Z6852 u55 55) u99 99) u119 119),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2203,(R (R Z7628 u55 55) u119 119),Z2203,Z2203⟩,(R u118 Z3193 118)⟩,⟨⟨Z747,Z6046,Z747,Z747⟩,⟨(R u96 Z1548 96),Z7111,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2343,Z7752,Z2343,Z2343⟩,Z3672⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6346,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u51 Z1782 51),(R Z7257 u99 99),(R u51 Z1782 51),(R u51 Z1782 51)⟩,(R u113 Z2515 113),Z4817⟩⟩,⟨⟨⟨(R u67 Z345 67),Z5185,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1315,(R (R Z6696 u55 55) u119 119),Z1315,Z1315⟩,⟨(R u112 Z2074 112),Z7466,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3029⟩,⟨⟨Z594,Z5693,Z594,Z594⟩,⟨(R u96 Z1458 96),Z6898,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),(R Z7652 u99 99),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6110,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1582 32),(R Z7144 u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2376 112),(R (R (R Z7792 u55 55) u99 99) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3827⟩,⟨⟨(R Z1121 u54 54),Z6410,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7298 u99 99),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R u118 (R u113 Z2713 113) 118),Z4916⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z5063,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R Z1170 u55 55),Z6490,(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨Z1954,(R (R Z7349 u55 55) u119 119),Z1954,Z1954⟩,(R (R Z2865 u52 52) u55 55)⟩,⟨⟨Z471,Z5262,Z471,Z471⟩,⟨Z1353,Z6767,Z1353,Z1353⟩,⟨Z2156,(R (R Z7542 u55 55) u119 119),Z2156,Z2156⟩,Z3105⟩,⟨⟨Z660,Z5875,Z660,Z660⟩,⟨Z1502,(R (R (R Z7005 u55 55) u99 99) u119 119),Z1502,Z1502⟩,⟨Z2295,Z7696,Z2295,Z2295⟩,Z3455⟩,⟨⟨Z967,Z6190,Z967,Z967⟩,⟨(R u96 Z1644 96),Z7188,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2432 112),(R (R Z7850 u55 55) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3881⟩⟩,⟨⟨⟨Z267,Z5097,Z267,Z267⟩,⟨(R u32 Z1216 32),(R Z6570 u99 99),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1984,(R (R Z7394 u55 55) u119 119),Z1984,Z1984⟩,Z2959⟩,⟨⟨(R Z511 u66 66),Z5304,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1395,Z6826,Z1395,Z1395⟩,⟨Z2181,(R Z7588 u99 99),Z2181,Z2181⟩,Z3154⟩,⟨⟨Z714,(R Z5994 u99 99),Z714,Z714⟩,⟨(R u32 Z1520 32),(R (R Z7049 u55 55) u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2330,(R (R Z7729 u55 55) u119 119),Z2330,Z2330⟩,Z3589⟩,⟨⟨(R u116 Z1024 116),Z6298,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1723,Z7237,Z1723,Z1723⟩,(R u112 Z2475 112),Z4773⟩⟩,⟨⟨⟨Z310,Z5145,Z310,Z310⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6622,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2045 48),Z7442,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z2994 u114 114)⟩,⟨⟨Z557,Z5601,Z557,Z557⟩,⟨(R u32 Z1426 32),(R (R Z6859 u55 55) u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2218,Z7632,Z2218,Z2218⟩,(R Z3236 u55 55)⟩,⟨⟨Z763,Z6058,Z763,Z763⟩,⟨(R u96 Z1558 96),Z7117,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2347,Z7766,Z2347,Z2347⟩,Z3710⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z6358,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1833,(R Z7263 u99 99),Z1833,Z1833⟩,(R u51 (R u49 Z2591 49) 51),Z4854⟩⟩,⟨⟨⟨Z354,Z5211,Z354,Z354⟩,⟨Z1327,Z6719,Z1327,Z1327⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R Z7484 u55 55) u119 119),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,Z3044⟩,⟨⟨Z607,Z5706,Z607,Z607⟩,⟨Z1473,(R Z6923 u99 99),Z1473,Z1473⟩,⟨(R u48 Z2254 48),(R Z7658 u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3337⟩,⟨⟨Z883,Z6126,Z883,Z883⟩,⟨(R u96 Z1602 96),Z7150,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2386 112),(R Z7796 u99 99),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3831⟩,⟨⟨Z1126,(R (R Z6434 u55 55) u119 119),Z1126,Z1126⟩,⟨Z1905,(R (R Z7316 u55 55) u119 119),Z1905,Z1905⟩,(R u113 Z2726 113),Z4931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4985,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1133,Z6454,Z1133,Z1133⟩,⟨(R (R Z1923 u69 69) u97 97),Z7332,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u118 Z2770 118)⟩,⟨⟨Z379,Z5230,Z379,Z379⟩,⟨Z1337,Z6740,Z1337,Z1337⟩,⟨Z2115,(R (R Z7497 u55 55) u119 119),Z2115,Z2115⟩,(R Z3051 u115 115)⟩,⟨⟨Z618,Z5733,Z618,Z618⟩,⟨Z1480,Z6972,Z1480,Z1480⟩,⟨(R u112 Z2269 112),Z7665,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3395⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R Z6154 u55 55) u119 119),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1607 96),Z7157,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2404 48),(R (R Z7813 u55 55) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3862⟩⟩,⟨⟨⟨(R u67 Z174 67),Z5068,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1186,(R (R Z6520 u55 55) u119 119),Z1186,Z1186⟩,⟨Z1959,Z7361,Z1959,Z1959⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5267,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1360,(R (R Z6789 u55 55) u119 119),Z1360,Z1360⟩,⟨Z2167,Z7567,Z2167,Z2167⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5951,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1508,(R (R Z7018 u55 55) u119 119),Z1508,Z1508⟩,⟨Z2306,(R Z7703 u99 99),Z2306,Z2306⟩,Z3515⟩,⟨⟨Z989,Z6222,Z989,Z989⟩,⟨(R u96 Z1649 96),(R Z7206 u99 99),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u48 Z2456 48),Z4743⟩⟩,⟨⟨⟨Z287,Z5116,Z287,Z287⟩,⟨(R u96 Z1232 96),(R (R (R Z6588 u55 55) u99 99) u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2018,Z7409,Z2018,Z2018⟩,(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨⟨Z531,Z5375,Z531,Z531⟩,⟨Z1402,(R (R Z6835 u55 55) u119 119),Z1402,Z1402⟩,⟨Z2186,(R (R Z7608 u55 55) u119 119),Z2186,Z2186⟩,Z3165⟩,⟨⟨Z724,Z6020,Z724,Z724⟩,⟨(R u32 Z1531 32),Z7066,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2336,(R Z7738 u99 99),Z2336,Z2336⟩,Z3618⟩,⟨⟨(R u116 Z1030 116),Z6318,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1749,Z7245,Z1749,Z1749⟩,(R u112 Z2480 112),Z4779⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5157,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1287,(R (R Z6640 u55 55) u119 119),Z1287,Z1287⟩,⟨(R u112 Z2061 112),(R Z7453 u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3005⟩,⟨⟨Z568,Z5662,Z568,Z568⟩,⟨(R u96 Z1444 96),(R (R Z6879 u55 55) u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2236 u99 99),Z7640,(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z774,Z6076,Z774,Z774⟩,⟨(R u32 Z1575 32),(R (R Z7133 u55 55) u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2359 48),(R Z7774 u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3760⟩,⟨⟨Z1096,(R (R Z6387 u55 55) u119 119),Z1096,Z1096⟩,⟨Z1857,Z7276,Z1857,Z1857⟩,(R u116 Z2674 116),Z4868⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5024,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u118 Z1139 118),Z6463,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1931,(R (R Z7339 u55 55) u119 119),Z1931,Z1931⟩,(R u118 Z2780 118)⟩,⟨⟨Z392,Z5242,Z392,Z392⟩,⟨Z1342,Z6747,Z1342,Z1342⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z7518 u55 55) u119 119),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R Z3078 u52 52)⟩,⟨⟨Z634,Z5745,Z634,Z634⟩,⟨Z1485,(R Z6983 u99 99),Z1485,Z1485⟩,⟨(R u112 Z2279 112),(R (R Z7683 u55 55) u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3433⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6162,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1632 32),Z7170,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2409 48),Z7817,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3874⟩⟩,⟨⟨⟨Z186,Z5072,Z186,Z186⟩,⟨(R Z1198 u119 119),Z6538,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u118 Z1966 118),(R Z7367 u99 99),(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R u113 Z2933 113)⟩,⟨⟨Z498,Z5279,Z498,Z498⟩,⟨Z1375,(R (R Z6814 u55 55) u119 119),Z1375,Z1375⟩,⟨Z2171,Z7571,Z2171,Z2171⟩,Z3141⟩,⟨⟨Z679,Z5970,Z679,Z679⟩,⟨Z1512,(R (R Z7032 u55 55) u119 119),Z1512,Z1512⟩,⟨Z2313,Z7711,Z2313,Z2313⟩,Z3536⟩,⟨⟨Z1003,Z6254,Z1003,Z1003⟩,⟨(R u96 Z1653 96),Z7224,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u48 Z2465 48),Z4754⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5137,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1241 96),(R Z6597 u99 99),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2027 u119 119),(R Z7425 u99 99),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2979⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5464,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1409,(R (R Z6844 u55 55) u119 119),Z1409,Z1409⟩,⟨Z2191,Z7615,Z2191,Z2191⟩,(R Z3182 u54 54)⟩,⟨⟨Z738,Z6034,Z738,Z738⟩,⟨(R u32 Z1535 32),(R (R Z7091 u55 55) u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2340,(R (R Z7744 u55 55) u119 119),Z2340,Z2340⟩,Z3654⟩,⟨⟨Z1044,Z6338,Z1044,Z1044⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z7253 u55 55) u119 119),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R u112 Z2484 112),Z4805⟩⟩,⟨⟨⟨Z334,Z5178,Z334,Z334⟩,⟨(R (R Z1306 u73 73) u81 81),(R (R Z6692 u55 55) u119 119),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2070 112),(R Z7459 u99 99),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3018⟩,⟨⟨Z590,Z5684,Z590,Z590⟩,⟨(R u96 Z1451 96),Z6883,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2240 u99 99),(R (R Z7648 u55 55) u119 119),(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6094,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1579 32),(R Z7137 u99 99),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2363 48),(R Z7780 u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3764⟩,⟨⟨Z1107,Z6402,Z1107,Z1107⟩,⟨(R Z1866 u99 99),Z7290,(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4906⟩⟩⟩,⟨⟨⟨⟨Z159,Z5058,Z159,Z159⟩,⟨Z1148,Z6482,Z1148,Z1148⟩,⟨(R Z1950 u54 54),Z7343,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u118 (R Z2785 u114 114) 118)⟩,⟨⟨Z404,Z5258,Z404,Z404⟩,⟨Z1349,Z6757,Z1349,Z1349⟩,⟨Z2144,(R (R (R Z7535 u55 55) u99 99) u119 119),Z2144,Z2144⟩,(R u116 Z3092 116)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5826,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1498,Z6998,Z1498,Z1498⟩,⟨(R u112 Z2286 112),Z7690,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3439⟩,⟨⟨(R u51 Z945 51),Z6182,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u32 Z1640 32),Z7185,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2429 112),Z7831,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3878⟩⟩,⟨⟨⟨Z261,Z5092,Z261,Z261⟩,⟨(R u32 Z1209 32),Z6566,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u118 Z1970 118),(R (R Z7379 u55 55) u119 119),(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5293,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1388,Z6821,Z1388,Z1388⟩,⟨Z2178,Z7578,Z2178,Z2178⟩,Z3150⟩,⟨⟨Z697,Z5979,Z697,Z697⟩,⟨Z1516,Z7043,Z1516,Z1516⟩,⟨Z2326,Z7717,Z2326,Z2326⟩,Z3566⟩,⟨⟨Z1017,Z6286,Z1017,Z1017⟩,⟨(R u96 Z1657 96),(R Z7229 u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2472 112),Z4761⟩⟩,⟨⟨⟨Z300,Z5141,Z300,Z300⟩,⟨Z1250,(R (R Z6614 u55 55) u119 119),Z1250,Z1250⟩,⟨(R u48 Z2039 48),(R Z7435 u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2988⟩,⟨⟨(R u67 Z547 67),Z5561,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u32 Z1419 32),(R Z6854 u99 99),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2204,(R (R Z7629 u55 55) u119 119),Z2204,Z2204⟩,(R u118 Z3201 118)⟩,⟨⟨Z749,Z6048,Z749,Z749⟩,⟨(R u96 Z1549 96),(R (R Z7114 u55 55) u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2344,(R (R Z7763 u55 55) u119 119),Z2344,Z2344⟩,Z3675⟩,⟨⟨Z1070,Z6348,Z1070,Z1070⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z7258 u99 99),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z4818⟩⟩,⟨⟨⟨Z346,Z5186,Z346,Z346⟩,⟨Z1316,(R (R Z6700 u55 55) u119 119),Z1316,Z1316⟩,⟨(R u112 Z2076 112),(R (R Z7470 u55 55) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3031⟩,⟨⟨Z595,Z5697,Z595,Z595⟩,⟨Z1463,(R Z6908 u99 99),Z1463,Z1463⟩,⟨(R u48 Z2248 48),(R Z7653 u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3331⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6114,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1599 96),Z7145,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),(R (R (R Z7793 u55 55) u99 99) u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3828⟩,⟨⟨Z1122,(R Z6414 u99 99),Z1122,Z1122⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z7303 u55 55) u119 119),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R u118 (R u113 Z2714 113) 118),Z4924⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5064,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R Z1173 u55 55),Z6494,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1955,Z7350,Z1955,Z1955⟩,(R (R Z2866 u52 52) u54 54)⟩,⟨⟨Z472,Z5263,Z472,Z472⟩,⟨Z1354,Z6769,Z1354,Z1354⟩,⟨Z2159,(R (R Z7548 u55 55) u119 119),Z2159,Z2159⟩,Z3108⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5879,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1503,(R Z7006 u99 99),Z1503,Z1503⟩,⟨Z2301,(R Z7697 u99 99),Z2301,Z2301⟩,Z3456⟩,⟨⟨(R u67 Z968 67),Z6194,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u96 Z1645 96),(R Z7193 u99 99),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2433 112),(R (R Z7851 u55 55) u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3886⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5100,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1218 32),(R Z6571 u99 99),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1990,Z7396,Z1990,Z1990⟩,Z2965⟩,⟨⟨Z512,Z5305,Z512,Z512⟩,⟨Z1397,Z6827,Z1397,Z1397⟩,⟨Z2182,(R (R Z7593 u55 55) u119 119),Z2182,Z2182⟩,Z3155⟩,⟨⟨Z719,Z5998,Z719,Z719⟩,⟨(R u32 Z1521 32),Z7050,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2331,Z7731,Z2331,Z2331⟩,Z3614⟩,⟨⟨(R u116 Z1025 116),Z6302,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z7238,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,(R u112 Z2476 112),Z4774⟩⟩,⟨⟨⟨Z320,Z5146,Z320,Z320⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6626,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2047 48),Z7443,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z2996 u114 114)⟩,⟨⟨(R u67 Z558 67),Z5603,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u32 Z1430 32),Z6862,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2219,Z7633,Z2219,Z2219⟩,Z3249⟩,⟨⟨Z764,Z6062,Z764,Z764⟩,⟨(R u96 Z1559 96),(R (R Z7124 u55 55) u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),Z7767,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3715⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z6366 u99 99),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R Z1839 u52 52),(R (R Z7268 u55 55) u119 119),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R (R (R u51 Z2600 51) u52 52) u55 55),Z4859⟩⟩,⟨⟨⟨Z366,Z5213,Z366,Z366⟩,⟨Z1330,(R Z6722 u99 99),Z1330,Z1330⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z7485 u55 55) u119 119),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R Z3046 u115 115)⟩,⟨⟨Z612,Z5707,Z612,Z612⟩,⟨Z1474,Z6929,Z1474,Z1474⟩,⟨(R u48 Z2255 48),(R Z7659 u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3339⟩,⟨⟨Z894,Z6130,Z894,Z894⟩,⟨(R u96 Z1603 96),Z7151,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2387 112),(R (R Z7799 u55 55) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3832⟩,⟨⟨Z1127,(R (R Z6436 u55 55) u119 119),Z1127,Z1127⟩,⟨(R Z1918 u97 97),(R Z7323 u99 99),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u118 Z2763 118),Z4932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z5001,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u118 Z1134 118),(R Z6458 u99 99),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1924,Z7333,Z1924,Z1924⟩,(R u118 Z2774 118)⟩,⟨⟨Z382,Z5235,Z382,Z382⟩,⟨Z1338,Z6741,Z1338,Z1338⟩,⟨(R Z2130 u97 97),Z7501,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3052⟩,⟨⟨Z621,Z5738,Z621,Z621⟩,⟨Z1482,Z6974,Z1482,Z1482⟩,⟨(R u112 Z2273 112),Z7666,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3397⟩,⟨⟨Z920,(R (R Z6156 u55 55) u119 119),Z920,Z920⟩,⟨(R u96 Z1608 96),(R (R Z7167 u55 55) u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2405 48),(R (R Z7814 u55 55) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3863⟩⟩,⟨⟨⟨(R u67 Z175 67),Z5069,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1188,Z6524,Z1188,Z1188⟩,⟨(R u118 Z1960 118),(R Z7362 u99 99),(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5269,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1363,Z6790,Z1363,Z1363⟩,⟨Z2168,Z7568,Z2168,Z2168⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨Z671,Z5954,Z671,Z671⟩,⟨Z1509,Z7019,Z1509,Z1509⟩,⟨Z2309,(R Z7704 u99 99),Z2309,Z2309⟩,Z3528⟩,⟨⟨Z991,Z6224,Z991,Z991⟩,⟨(R u96 Z1650 96),Z7215,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u48 Z2457 48),Z4744⟩⟩,⟨⟨⟨Z289,Z5122,Z289,Z289⟩,⟨(R u96 Z1235 96),(R Z6590 u99 99),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z7414 u99 99),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,Z2975⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5422,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1404,Z6836,Z1404,Z1404⟩,⟨Z2187,Z7610,Z2187,Z2187⟩,(R Z3179 u54 54)⟩,⟨⟨Z735,Z6022,Z735,Z735⟩,⟨(R u32 Z1532 32),Z7075,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2337,(R Z7739 u99 99),Z2337,Z2337⟩,Z3619⟩,⟨⟨(R u116 Z1031 116),Z6322,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1759 u97 97) u114 114),Z7246,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R u112 Z2481 112),Z4792⟩⟩,⟨⟨⟨(R u67 Z331 67),Z5160,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R (R Z1301 u73 73) u81 81),Z6642,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),(R Z7454 u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3006⟩,⟨⟨Z569,Z5671,Z569,Z569⟩,⟨(R u96 Z1445 96),(R (R Z6880 u55 55) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2237 u99 99),Z7641,(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z775,(R (R Z6086 u55 55) u119 119),Z775,Z775⟩,⟨(R u32 Z1576 32),Z7134,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2360 48),(R Z7775 u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3761⟩,⟨⟨Z1098,(R (R Z6388 u55 55) u119 119),Z1098,Z1098⟩,⟨(R u116 Z1858 116),(R (R Z7287 u55 55) u119 119),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4877⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),Z5030,(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨(R u118 Z1140 118),(R (R Z6477 u55 55) u119 119),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1937,Z7340,Z1937,Z1937⟩,(R u118 (R Z2781 u114 114) 118)⟩,⟨⟨Z395,Z5247,Z395,Z395⟩,⟨Z1343,Z6753,Z1343,Z1343⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7527 u55 55) u119 119),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R u116 Z3080 116)⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5746,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1486,(R (R Z6988 u55 55) u119 119),Z1486,Z1486⟩,⟨(R u112 Z2280 112),(R (R Z7684 u55 55) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3434⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6166,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1633 32),Z7171,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2410 48),(R (R Z7827 u55 55) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3875⟩⟩,⟨⟨⟨Z187,Z5077,Z187,Z187⟩,⟨(R Z1199 u119 119),Z6542,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u118 Z1967 118),(R Z7368 u99 99),(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R u113 Z2934 113)⟩,⟨⟨Z501,Z5280,Z501,Z501⟩,⟨Z1376,Z6816,Z1376,Z1376⟩,⟨Z2172,(R (R Z7574 u55 55) u119 119),Z2172,Z2172⟩,Z3145⟩,⟨⟨Z680,Z5974,Z680,Z680⟩,⟨Z1513,(R (R Z7033 u55 55) u119 119),Z1513,Z1513⟩,⟨Z2314,(R (R Z7714 u55 55) u119 119),Z2314,Z2314⟩,Z3540⟩,⟨⟨(R Z1014 u52 52),(R Z6258 u99 99),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u96 Z1654 96),Z7225,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u48 Z2466 48),Z4757⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5138,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1242 96),(R Z6598 u99 99),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2028 u99 99) u119 119),(R (R Z7430 u55 55) u119 119),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,Z2982⟩,⟨⟨(R u67 Z543 67),Z5473,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1411,(R Z6848 u99 99),Z1411,Z1411⟩,⟨Z2193,Z7616,Z2193,Z2193⟩,(R Z3184 u54 54)⟩,⟨⟨Z739,Z6038,Z739,Z739⟩,⟨(R u96 Z1546 96),(R (R Z7103 u55 55) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2341,Z7747,Z2341,Z2341⟩,Z3656⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6340,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z7254,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R u112 Z2485 112),Z4808⟩⟩,⟨⟨⟨(R u67 Z343 67),Z5183,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1307,(R (R Z6693 u55 55) u119 119),Z1307,Z1307⟩,⟨(R u112 Z2071 112),(R Z7460 u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3026⟩,⟨⟨Z591,Z5686,Z591,Z591⟩,⟨(R u96 Z1452 96),Z6891,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2241 u99 99),Z7649,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6098,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1580 32),(R (R (R Z7141 u55 55) u99 99) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),(R Z7781 u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3789⟩,⟨⟨Z1112,Z6404,Z1112,Z1112⟩,⟨Z1871,Z7291,Z1871,Z1871⟩,(R u116 (R Z2679 u115 115) 116),Z4910⟩⟩⟩,⟨⟨⟨⟨Z160,Z5060,Z160,Z160⟩,⟨Z1160,Z6484,Z1160,Z1160⟩,⟨Z1951,(R Z7344 u99 99),Z1951,Z1951⟩,(R u118 (R Z2786 u114 114) 118)⟩,⟨⟨Z405,Z5259,Z405,Z405⟩,⟨Z1350,(R (R Z6760 u55 55) u119 119),Z1350,Z1350⟩,⟨Z2145,(R Z7536 u99 99),Z2145,Z2145⟩,(R u116 Z3093 116)⟩,⟨⟨Z647,Z5827,Z647,Z647⟩,⟨Z1499,Z6999,Z1499,Z1499⟩,⟨(R u112 Z2287 112),(R (R Z7693 u55 55) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3452⟩,⟨⟨(R u51 Z954 51),Z6186,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u32 Z1642 32),Z7186,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2430 112),Z7832,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3879⟩⟩,⟨⟨⟨Z262,Z5094,Z262,Z262⟩,⟨(R u32 Z1212 32),Z6567,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1972,(R (R Z7392 u55 55) u119 119),Z1972,Z1972⟩,Z2946⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5298,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1389,Z6822,Z1389,Z1389⟩,⟨Z2179,(R Z7579 u99 99),Z2179,Z2179⟩,Z3151⟩,⟨⟨Z702,Z5983,Z702,Z702⟩,⟨Z1517,Z7045,Z1517,Z1517⟩,⟨Z2327,(R (R Z7727 u55 55) u119 119),Z2327,Z2327⟩,Z3572⟩,⟨⟨(R u116 Z1019 116),Z6290,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u96 Z1658 96),(R (R Z7234 u55 55) u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2473 112),Z4763⟩⟩,⟨⟨⟨Z308,Z5143,Z308,Z308⟩,⟨Z1254,(R (R Z6616 u55 55) u119 119),Z1254,Z1254⟩,⟨(R u48 Z2041 48),Z7437,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2991⟩,⟨⟨(R u67 Z555 67),Z5592,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u32 Z1420 32),(R Z6855 u99 99),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2205,Z7630,Z2205,Z2205⟩,Z3207⟩,⟨⟨Z761,Z6050,Z761,Z761⟩,⟨(R u96 Z1556 96),Z7115,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2345,(R (R Z7764 u55 55) u119 119),Z2345,Z2345⟩,Z3677⟩,⟨⟨Z1077,Z6350,Z1077,Z1077⟩,⟨Z1818,(R (R (R Z7261 u55 55) u99 99) u119 119),Z1818,Z1818⟩,(R u51 (R u49 Z2589 49) 51),Z4821⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5197,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1317,Z6708,Z1317,Z1317⟩,⟨Z2083,Z7472,Z2083,Z2083⟩,Z3032⟩,⟨⟨Z605,Z5701,Z605,Z605⟩,⟨Z1466,Z6914,Z1466,Z1466⟩,⟨(R u48 Z2249 48),(R (R (R Z7656 u55 55) u99 99) u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3333⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6118,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1600 96),(R (R Z7148 u55 55) u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),(R Z7794 u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3829⟩,⟨⟨Z1124,Z6418,Z1124,Z1124⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z7304,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,(R u113 Z2724 113),Z4926⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5065,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1175,(R Z6498 u99 99),Z1175,Z1175⟩,⟨(R u118 Z1956 118),Z7351,(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R u118 (R u116 Z2878 116) 118)⟩,⟨⟨Z475,Z5264,Z475,Z475⟩,⟨Z1355,(R (R Z6775 u55 55) u119 119),Z1355,Z1355⟩,⟨Z2162,(R (R Z7561 u55 55) u119 119),Z2162,Z2162⟩,Z3109⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z5919 u99 99),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1504,(R Z7007 u99 99),Z1504,Z1504⟩,⟨Z2302,(R Z7698 u99 99),Z2302,Z2302⟩,Z3460⟩,⟨⟨(R u67 Z970 67),(R Z6198 u99 99),(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u96 Z1646 96),(R (R Z7198 u55 55) u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2434 112),Z7852,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4733⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5106,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1219 32),(R Z6574 u99 99),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1992,(R Z7402 u99 99),Z1992,Z1992⟩,(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨⟨Z518,Z5306,Z518,Z518⟩,⟨Z1399,Z6828,Z1399,Z1399⟩,⟨Z2183,(R Z7598 u99 99),Z2183,Z2183⟩,Z3156⟩,⟨⟨Z720,Z6002,Z720,Z720⟩,⟨(R u32 Z1522 32),Z7051,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2332,(R Z7733 u99 99),Z2332,Z2332⟩,Z3615⟩,⟨⟨Z1027,Z6306,Z1027,Z1027⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z7239 u99 99),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2477 112),Z4775⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5147,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R Z6637 u55 55) u119 119),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2048 48),(R Z7444 u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z2997 u114 114)⟩,⟨⟨(R Z561 u73 73),Z5627,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1431 32),(R (R Z6865 u55 55) u119 119),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2227,(R Z7634 u99 99),Z2227,Z2227⟩,(R Z3261 u119 119)⟩,⟨⟨Z765,(R Z6066 u99 99),Z765,Z765⟩,⟨(R u96 Z1560 96),Z7125,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),(R Z7769 u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3735⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z6370,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R Z1843 u52 52),Z7270,(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u116 Z2671 116),Z4860⟩⟩,⟨⟨⟨Z374,Z5214,Z374,Z374⟩,⟨Z1333,(R (R Z6727 u55 55) u119 119),Z1333,Z1333⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7486,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R Z3047 u115 115)⟩,⟨⟨Z614,Z5712,Z614,Z614⟩,⟨Z1476,(R Z6962 u99 99),Z1476,Z1476⟩,⟨(R u48 Z2259 48),Z7660,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3392⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R Z6134 u99 99),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1604 96),(R (R Z7154 u55 55) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2389 112),Z7801,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3859⟩,⟨⟨(R u118 Z1128 118),Z6442,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R (R Z1919 u69 69) u97 97),Z7325,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u118 Z2764 118),Z4945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z5007,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u118 Z1137 118),(R Z6459 u99 99),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1925,(R Z7334 u99 99),Z1925,Z1925⟩,(R u118 Z2775 118)⟩,⟨⟨Z383,Z5236,Z383,Z383⟩,⟨Z1339,(R (R Z6744 u55 55) u119 119),Z1339,Z1339⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7508 u55 55) u119 119),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3075⟩,⟨⟨Z622,Z5743,Z622,Z622⟩,⟨Z1483,Z6975,Z1483,Z1483⟩,⟨(R u112 Z2274 112),(R (R Z7669 u55 55) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3399⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6158,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1627 32),(R (R Z7168 u55 55) u119 119),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2407 48),Z7815,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3864⟩⟩,⟨⟨⟨(R u67 Z176 67),Z5070,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R Z1196 u119 119),Z6530,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u118 Z1962 118),(R Z7363 u99 99),(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5272,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1372,Z6791,Z1372,Z1372⟩,⟨Z2169,(R Z7569 u99 99),Z2169,Z2169⟩,Z3132⟩,⟨⟨Z676,Z5958,Z676,Z676⟩,⟨Z1510,Z7020,Z1510,Z1510⟩,⟨Z2311,Z7705,Z2311,Z2311⟩,Z3531⟩,⟨⟨Z992,Z6226,Z992,Z992⟩,⟨(R u96 Z1651 96),Z7220,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u48 Z2461 48),Z4745⟩⟩,⟨⟨⟨Z293,Z5127,Z293,Z293⟩,⟨(R u96 Z1236 96),(R Z6593 u99 99),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2025 u99 99),(R (R Z7419 u55 55) u119 119),(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z2976⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5453,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1406,Z6837,Z1406,Z1406⟩,⟨Z2188,Z7611,Z2188,Z2188⟩,(R Z3180 u54 54)⟩,⟨⟨Z736,Z6026,Z736,Z736⟩,⟨(R u32 Z1533 32),(R (R Z7078 u55 55) u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2338,(R Z7740 u99 99),Z2338,Z2338⟩,Z3620⟩,⟨⟨Z1036,Z6324,Z1036,Z1036⟩,⟨(R (R Z1760 u66 66) u97 97),Z7247,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u112 Z2482 112),Z4799⟩⟩,⟨⟨⟨(R u67 Z332 67),Z5167,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R (R Z1304 u73 73) u81 81),Z6646,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2065 112),(R (R (R Z7457 u55 55) u99 99) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3009⟩,⟨⟨Z586,Z5679,Z586,Z586⟩,⟨(R u96 Z1446 96),Z6881,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2238,(R Z7643 u99 99),Z2238,Z2238⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z777,Z6090,Z777,Z777⟩,⟨(R u32 Z1577 32),Z7135,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2361 48),(R (R (R Z7778 u55 55) u99 99) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3762⟩,⟨⟨Z1100,Z6390,Z1100,Z1100⟩,⟨Z1859,(R (R Z7288 u55 55) u119 119),Z1859,Z1859⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4878⟩⟩⟩,⟨⟨⟨⟨Z141,Z5042,Z141,Z141⟩,⟨(R u118 Z1141 118),(R (R Z6478 u55 55) u119 119),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1942,Z7341,Z1942,Z1942⟩,(R u118 (R Z2782 u114 114) 118)⟩,⟨⟨Z401,Z5253,Z401,Z401⟩,⟨Z1347,Z6754,Z1347,Z1347⟩,⟨Z2136,(R Z7531 u99 99),Z2136,Z2136⟩,(R u116 Z3086 116)⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5823,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1490,Z6989,Z1490,Z1490⟩,⟨(R u112 Z2281 112),Z7687,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3436⟩,⟨⟨Z936,Z6174,Z936,Z936⟩,⟨(R u32 Z1636 32),(R Z7179 u99 99),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),(R (R Z7828 u55 55) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3876⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5083,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1200 u119 119),(R (R Z6554 u55 55) u119 119),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z1968,(R Z7369 u99 99),Z1968,Z1968⟩,(R u113 Z2936 113)⟩,⟨⟨Z504,Z5286,Z504,Z504⟩,⟨Z1380,Z6819,Z1380,Z1380⟩,⟨Z2176,Z7576,Z2176,Z2176⟩,Z3146⟩,⟨⟨Z694,Z5977,Z694,Z694⟩,⟨Z1514,Z7035,Z1514,Z1514⟩,⟨Z2315,Z7715,Z2315,Z2315⟩,Z3543⟩,⟨⟨(R Z1015 u52 52),(R (R Z6278 u55 55) u119 119),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u96 Z1655 96),Z7227,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u48 Z2468 48),Z4758⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5139,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1244 96),Z6602,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2029 u99 99) u119 119),Z7432,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,Z2984⟩,⟨⟨Z544,Z5543,Z544,Z544⟩,⟨(R u32 Z1414 32),(R Z6849 u99 99),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2202,(R (R Z7627 u55 55) u119 119),Z2202,Z2202⟩,(R u118 Z3189 118)⟩,⟨⟨Z740,Z6042,Z740,Z740⟩,⟨(R u96 Z1547 96),Z7108,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2342,(R (R Z7750 u55 55) u119 119),Z2342,Z2342⟩,Z3658⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6342,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u51 Z1773 51),Z7255,(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u112 Z2487 112),Z4816⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5184,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1309,(R (R Z6695 u55 55) u119 119),Z1309,Z1309⟩,⟨(R u112 Z2073 112),(R (R Z7464 u55 55) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3028⟩,⟨⟨Z593,Z5692,Z593,Z593⟩,⟨(R u96 Z1456 96),(R (R Z6897 u55 55) u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),Z7651,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6102,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1581 32),(R Z7143 u99 99),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2375 112),(R (R (R Z7791 u55 55) u99 99) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3826⟩,⟨⟨(R Z1119 u54 54),Z6406,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1873,Z7293,Z1873,Z1873⟩,(R u118 (R u113 Z2712 113) 118),Z4912⟩⟩⟩,⟨⟨⟨⟨Z161,Z5062,Z161,Z161⟩,⟨Z1162,Z6486,Z1162,Z1162⟩,⟨(R u118 Z1953 118),Z7345,(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R (R Z2864 u54 54) u55 55)⟩,⟨⟨Z459,Z5261,Z459,Z459⟩,⟨Z1351,Z6761,Z1351,Z1351⟩,⟨Z2146,(R Z7537 u99 99),Z2146,Z2146⟩,Z3101⟩,⟨⟨Z654,Z5836,Z654,Z654⟩,⟨Z1500,(R Z7002 u99 99),Z1500,Z1500⟩,⟨Z2292,Z7694,Z2292,Z2292⟩,Z3454⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z6188,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R u96 Z1643 96),Z7187,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2431 112),(R (R Z7849 u55 55) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3880⟩⟩,⟨⟨⟨Z263,Z5095,Z263,Z263⟩,⟨(R u32 Z1215 32),(R Z6569 u99 99),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1977,(R (R Z7393 u55 55) u119 119),Z1977,Z1977⟩,Z2958⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5303,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1390,(R (R Z6825 u55 55) u119 119),Z1390,Z1390⟩,⟨Z2180,(R (R Z7584 u55 55) u119 119),Z2180,Z2180⟩,Z3153⟩,⟨⟨Z706,Z5986,Z706,Z706⟩,⟨Z1518,Z7046,Z1518,Z1518⟩,⟨Z2328,(R (R Z7728 u55 55) u119 119),Z2328,Z2328⟩,Z3579⟩,⟨⟨(R u116 Z1022 116),Z6294,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1712,Z7235,Z1712,Z1712⟩,(R u112 Z2474 112),Z4769⟩⟩,⟨⟨⟨Z309,Z5144,Z309,Z309⟩,⟨Z1255,Z6618,Z1255,Z1255⟩,⟨(R u48 Z2044 48),(R (R Z7440 u55 55) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z2993 u114 114)⟩,⟨⟨(R u67 Z556 67),Z5597,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u32 Z1425 32),Z6856,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2209,Z7631,Z2209,Z2209⟩,Z3234⟩,⟨⟨Z762,Z6054,Z762,Z762⟩,⟨(R u96 Z1557 96),Z7116,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2346,(R (R Z7765 u55 55) u119 119),Z2346,Z2346⟩,Z3708⟩,⟨⟨Z1083,Z6354,Z1083,Z1083⟩,⟨Z1822,(R Z7262 u99 99),Z1822,Z1822⟩,(R u51 (R u49 Z2590 49) 51),Z4848⟩⟩,⟨⟨⟨Z353,Z5203,Z353,Z353⟩,⟨Z1322,Z6710,Z1322,Z1322⟩,⟨Z2084,(R (R Z7483 u55 55) u119 119),Z2084,Z2084⟩,Z3035⟩,⟨⟨Z606,Z5704,Z606,Z606⟩,⟨Z1472,Z6919,Z1472,Z1472⟩,⟨(R u48 Z2253 48),(R Z7657 u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3335⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6122,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1601 96),Z7149,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),(R Z7795 u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3830⟩,⟨⟨(R u118 Z1125 118),Z6422,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1899,Z7305,Z1899,Z1899⟩,(R u113 Z2725 113),Z4929⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z5066,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1177,Z6502,Z1177,Z1177⟩,⟨Z1957,(R (R Z7358 u55 55) u119 119),Z1957,Z1957⟩,(R u118 (R u116 Z2879 116) 118)⟩,⟨⟨Z478,Z5265,Z478,Z478⟩,⟨Z1356,Z6779,Z1356,Z1356⟩,⟨Z2164,(R (R Z7562 u55 55) u119 119),Z2164,Z2164⟩,Z3115⟩,⟨⟨(R Z668 u69 69),Z5923,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1505,(R Z7008 u99 99),Z1505,Z1505⟩,⟨Z2304,(R (R (R Z7701 u55 55) u99 99) u119 119),Z2304,Z2304⟩,Z3465⟩,⟨⟨(R u67 Z979 67),Z6202,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u96 Z1647 96),Z7199,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2435 112),Z4736⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5107,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1221 32),(R (R (R Z6585 u55 55) u99 99) u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1995,Z7404,Z1995,Z1995⟩,(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨⟨Z519,Z5362,Z519,Z519⟩,⟨Z1400,Z6829,Z1400,Z1400⟩,⟨Z2184,(R (R (R Z7601 u55 55) u99 99) u119 119),Z2184,Z2184⟩,Z3157⟩,⟨⟨Z721,(R (R Z6014 u55 55) u119 119),Z721,Z721⟩,⟨(R u32 Z1523 32),(R (R Z7064 u55 55) u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2333,(R Z7734 u99 99),Z2333,Z2333⟩,Z3616⟩,⟨⟨(R u116 Z1028 116),Z6310,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z7241,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,(R u112 Z2478 112),Z4776⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5148,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1281,(R (R Z6638 u55 55) u119 119),Z1281,Z1281⟩,⟨(R u48 Z2050 48),(R (R Z7449 u55 55) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2999⟩,⟨⟨Z565,Z5638,Z565,Z565⟩,⟨(R u32 Z1432 32),Z6867,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2228,Z7636,Z2228,Z2228⟩,(R Z3262 u119 119)⟩,⟨⟨Z771,Z6070,Z771,Z771⟩,⟨(R u32 Z1573 32),Z7126,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2351 48),(R (R (R Z7772 u55 55) u99 99) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3758⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z6374,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R Z1844 u52 52),(R (R Z7274 u55 55) u119 119),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u116 Z2672 116),Z4861⟩⟩,⟨⟨⟨Z377,Z5217,Z377,Z377⟩,⟨Z1335,Z6728,Z1335,Z1335⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7488,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R Z3049 u115 115)⟩,⟨⟨Z616,Z5720,Z616,Z616⟩,⟨Z1478,Z6964,Z1478,Z1478⟩,⟨(R u48 Z2260 48),(R (R Z7663 u55 55) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3393⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z6138,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1605 96),Z7155,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2390 112),Z7802,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3860⟩,⟨⟨Z1129,Z6446,Z1129,Z1129⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7328 u55 55) u119 119),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u118 Z2768 118),Z4957⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26360 ok26360)
