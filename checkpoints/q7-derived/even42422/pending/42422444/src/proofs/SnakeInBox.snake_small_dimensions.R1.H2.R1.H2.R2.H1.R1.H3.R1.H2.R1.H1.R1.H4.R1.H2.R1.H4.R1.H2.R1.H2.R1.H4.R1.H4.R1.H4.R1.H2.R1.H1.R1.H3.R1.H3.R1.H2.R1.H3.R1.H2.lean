import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s24870 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 954870335869190202) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 1071945231530573838) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710789) (lf 882795691616272420) (lf 59928551710789) (lf 59928551710789)) (lf 16980484269)) (node (node (lf 6346382602072256233604) (lf 6641584554839210524696) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96218744414351) (lf 7748263089678137262088) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953392339) (lf 1071950177588068394) (lf 120410953392339) (lf 120410953392339)) (lf 8523849851)) (node (node (lf 47830836387863) (lf 7896044218846057807900) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622745) (lf 765688910251900940) (lf 12416622745) (lf 12416622745)) (lf 122610245066955) (lf 3326229)) (node (node (lf 121506572181645) (lf 8043699245025388494892) (lf 121506572181645) (lf 121506572181645)) (node (lf 1056817) (lf 1125981278890934292) (lf 1056817) (lf 1056817)) (lf 1810649) (lf 3457357))) (node (node (node (lf 319497) (lf 7600761199080276983824) (lf 319497) (lf 319497)) (node (lf 163831125213227) (lf 88520752939030) (lf 163831125213227) (lf 163831125213227)) (node (lf 121509793849485) (lf 765703203903062054) (lf 121509793849485) (lf 121509793849485)) (lf 140203773452463)) (node (node (lf 113811198828687) (lf 9371846792941266337816) (lf 113811198828687) (lf 113811198828687)) (node (lf 3288670225) (lf 747672309632122888) (lf 3288670225) (lf 3288670225)) (node (lf 117112149942421) (lf 1044946171204288582) (lf 117112149942421) (lf 117112149942421)) (lf 2072701)) (node (node (lf 13745439023113) (lf 9298140883638609985564) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325083) (lf 675618014128947214) (lf 12819325083) (lf 12819325083)) (lf 6241869853) (lf 3408159)) (node (node (lf 122606218076311) (lf 9150566947541339553850) (lf 122606218076311) (lf 122606218076311)) (node (lf 1613893) (lf 765694404723032086) (lf 1613893) (lf 1613893)) (lf 15638241445) (lf 3408225))) (node (node (node (lf 110511187435657) (lf 7379481334988652527632) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 747687708901818404) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197523471) (lf 7748542329347709157414) (lf 61028197523471) (lf 61028197523471)) (lf 1007699)) (node (node (lf 79724190736521) (lf 8043492070646436053020) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 1044909887320539144) (lf 1482805) (lf 1482805)) (node (lf 14430134423) (lf 137447141703750) (lf 14430134423) (lf 14430134423)) (lf 14093889002893577404478)) (node (node (lf 7969822190145161560200) (lf 6863008537417445982238) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685107357) (lf 9224137726864941989902) (lf 12685107357) (lf 12685107357)) (lf 6376087631) (lf 3391789)) (node (node (lf 1319057) (lf 747686057956655112) (lf 1319057) (lf 1319057)) (node (lf 44535120453701) (lf 9224317875248083648534) (lf 44535120453701) (lf 44535120453701)) (lf 15638257833) (lf 3252619))) (node (node (node (lf 13624500363) (lf 9298077826646756917264) (lf 13624500363) (lf 13624500363)) (node (lf 130303739076749) (lf 1125993376136511530) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465169) (lf 882798990151155754) (lf 5436465169) (lf 5436465169)) (lf 17114652855)) (node (node (lf 1243039678521868309) (lf 6862972507520915324956) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12819292311) (lf 693631313126834188) (lf 12819292311) (lf 12819292311)) (lf 16711884953) (lf 3514795)) (node (node (lf 837756402579759242) (lf 8043708244528061857822) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325103) (lf 7231871355800711905300) (lf 12819325103) (lf 12819325103)) (lf 17114587343) (lf 3522881)) (node (node (lf 1324087980348211239) (lf 88520081850380) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1044949476249731208) (lf 882790197145141274) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16846250187) (lf 3359103)))) (node (node (node (node (lf 9463472261) (lf 6346364587667236257808) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160357) (lf 725164212334313492) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535388872717) (lf 945846087204782116) (lf 44535388872717) (lf 44535388872717)) (lf 130307497500845)) (node (node (lf 7527046286980775231620) (lf 7379481339386699038744) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403384971407) (lf 639585918575034376) (lf 131403384971407) (lf 131403384971407)) (node (lf 119861130453186) (lf 1044942872669372484) (lf 119861130453186) (lf 119861130453186)) (lf 68727731871803)) (node (node (lf 5838725143) (lf 9371783744745506291740) (lf 5838725143) (lf 5838725143)) (node (lf 16711622809) (lf 882782500563746828) (lf 16711622809) (lf 16711622809)) (lf 138003407855819) (lf 3522841)) (node (node (lf 8117414157133615890572) (lf 7600959373956556062766) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564849) (lf 693636813771980822) (lf 1564849) (lf 1564849)) (lf 1777825) (lf 3293523))) (node (node (node (lf 581647) (lf 9371648630159615164432) (lf 581647) (lf 581647)) (node (lf 837765199746654346) (lf 88520753315862) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130306155323533) (lf 7748515307749944885286) (lf 130306155323533) (lf 130306155323533)) (lf 16040960177)) (node (node (lf 927837191354318991) (lf 9298113859841822457880) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1450159) (lf 8781397851398063046664) (lf 1450159) (lf 1450159)) (node (lf 990910679573217428) (lf 1044950569250865222) (lf 990910679573217428) (lf 990910679573217428)) (lf 68727732019261)) (node (node (lf 84628054252200188107210760) (lf 7379454321087469649950) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845856939) (lf 693632412638461966) (lf 16845856939) (lf 16845856939)) (lf 6241755165) (lf 3195173)) (node (node (lf 7010483411371519295630) (lf 8043744299713359953998) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 178126521466949) (lf 882787995034877974) (lf 178126521466949) (lf 178126521466949)) (lf 1062977070777794724) (lf 3514795))) (node (node (node (lf 900812294115631236) (lf 7822257235954015617040) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 97318390292621) (lf 1044925284308811812) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967695) (lf 8560235097389424853030) (lf 131405666967695) (lf 131405666967695)) (lf 8389566517)) (node (node (lf 114908697059465) (lf 6641584557038233780252) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685058213) (lf 1125974681821167624) (lf 12685058213) (lf 12685058213)) (lf 5973401625) (lf 17114816703)) (node (node (lf 50031738724379) (lf 7527109338470707314718) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091061) (lf 945833992576876558) (lf 16980091061) (lf 16980091061)) (lf 8523604055) (lf 3359023)) (node (node (lf 160532187643941) (lf 909815644542287880) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259970569) (lf 7748371185964799000602) (lf 57729259970569) (lf 57729259970569)) (lf 16712016073) (lf 3449251))) (node (node (node (lf 42333143965709) (lf 9298140877041540218896) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488486540) (lf 107762944999492) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448521) (lf 945849385739665450) (lf 14027448521) (lf 14027448521)) (lf 139654621610166)) (node (node (lf 117110136316053) (lf 6862999529118679597084) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499287) (lf 738667312487628812) (lf 1499287) (lf 1499287)) (lf 52232909840411) (lf 3244301)) (node (node (lf 981886983952621706) (lf 9298140884738121613342) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819292319) (lf 8781397857995132813332) (lf 12819292319) (lf 12819292319)) (lf 778329) (lf 3227973)) (node (node (lf 126456052383911) (lf 1125988426924900364) (lf 126456052383911) (lf 126456052383911)) (node (lf 1663051) (lf 84670180540442) (lf 1663051) (lf 1663051)) (lf 1941613) (lf 3539327)))) (node (node (node (node (lf 10000375941) (lf 7822104113566684741648) (lf 10000375941) (lf 10000375941)) (node (lf 8560118009301034123428) (lf 945844442366623764) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939109294114897932) (lf 1125990074983956516) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 201219084509262)) (node (node (lf 3154255887) (lf 9297969744653746339864) (lf 3154255887) (lf 3154255887)) (node (lf 8781505959783715651750) (lf 6124994647185017716744) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327135158293) (lf 1126007667170000964) (lf 64327135158293) (lf 64327135158293)) (lf 140204578791611)) (node (node (lf 118209782161559) (lf 8043699236229295472668) (lf 118209782161559) (lf 118209782161559)) (node (lf 67624193450011) (lf 1062926485121712140) (lf 67624193450011) (lf 67624193450011)) (lf 9224371956933029675210) (lf 3326235)) (node (node (lf 52228882915351) (lf 9298113875234985246772) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548449) (lf 7231871356900223533078) (lf 1548449) (lf 1548449)) (lf 1925349) (lf 3473751))) (node (node (node (lf 9666409167489918418952) (lf 8043492064049366286352) (lf 9666409167489918418952) (lf 9666409167489918418952)) (node (lf 1053944579064422538) (lf 882794047985975322) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8707854109071898132676) (lf 9224254833649393369126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906513073)) (node (node (lf 44531361898509) (lf 6641539521041959993372) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879653521) (lf 7748398197666958622728) (lf 11879653521) (lf 11879653521)) (node (lf 1761367) (lf 1126015363751493702) (lf 1761367) (lf 1761367)) (lf 114852675792886373586534460)) (node (node (lf 101715094462601) (lf 8043555122140730982430) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094124061) (lf 738668411999256590) (lf 4094124061) (lf 4094124061)) (lf 16980353243) (lf 3326245)) (node (node (lf 1318945) (lf 88521021857818) (lf 1318945) (lf 1318945)) (node (lf 7822338331541218279556) (lf 1044917583901933590) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1958119) (lf 3178861))) (node (node (node (lf 10403029131) (lf 7600959357463881646096) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125925) (lf 945847192018108454) (lf 130303739125925) (lf 130303739125925)) (node (lf 131406606491791) (lf 9224317884044176670758) (lf 131406606491791) (lf 131406606491791)) (lf 66528305913909)) (node (node (lf 114910844559497) (lf 6641602571436743295004) (lf 114910844559497) (lf 114910844559497)) (node (lf 103915996881045) (lf 639588117598289932) (lf 103915996881045) (lf 103915996881045)) (lf 14564384981) (lf 1056895)) (node (node (lf 1270064576834289691) (lf 8043618172535514284062) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228341807) (lf 78073110773774) (lf 4228341807) (lf 4228341807)) (lf 8523603999) (lf 3506491)) (node (node (lf 99517413499013) (lf 1125988426656464904) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455598217) (lf 7748380193164053757978) (lf 114912455598217) (lf 114912455598217)) (lf 9150634525732254580904) (lf 3219847))) (node (node (node (lf 1207006483456327693) (lf 6641530511643681980440) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 25841409253391) (lf 127554154201158) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712333) (lf 93466273562666) (lf 1712333) (lf 1712333)) (lf 13872528070710125068344)) (node (node (lf 117110136283269) (lf 6863008536317934354460) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825541145) (lf 7453232280287582666764) (lf 3825541145) (lf 3825541145)) (lf 67626072694811) (lf 3440913)) (node (node (lf 85837127663781805736280084) (lf 7822230227550390878248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325151) (lf 9224137730163476873236) (lf 17114325151) (lf 17114325151)) (lf 729169) (lf 3424585)) (node (node (lf 57727112241189) (lf 738678859104550926) (lf 57727112241189) (lf 57727112241189)) (node (lf 181425459019851) (lf 7453232293481722200100) (lf 181425459019851) (lf 181425459019851)) (lf 15906726093) (lf 878304192522305566)))) (node (node (node (node (lf 13221666949) (lf 6641530507245635469328) (lf 13221666949) (lf 13221666949)) (node (lf 8560118009301034107016) (lf 738678859641421846) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 121509793849541) (lf 7748398214159633039398) (lf 121509793849541) (lf 121509793849541)) (lf 17114718383)) (node (node (lf 5301985295) (lf 7822320290746845429784) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 675614718681071624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307530437) (lf 9224317900536851087428) (lf 119311307530437) (lf 119311307530437)) (lf 1144052860663447738)) (node (node (lf 963870386419859607) (lf 9150539909450900865052) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107355) (lf 8560235083095773691916) (lf 12685107355) (lf 12685107355)) (lf 1810525) (lf 3473693)) (node (node (lf 86441664369572614550798350) (lf 8043699252721969889338) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 855787295642878112) (lf 8707610882799672016918) (lf 855787295642878112) (lf 855787295642878112)) (lf 1925315) (lf 3473755))) (node (node (node (lf 4899151881) (lf 7822194185559232315408) (lf 4899151881) (lf 4899151881)) (node (lf 59926403964965) (lf 1062938033081122842) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 1062940778772873254) (lf 1695823) (lf 1695823)) (lf 130857454665904)) (node (node (lf 82208726765350394861289480) (lf 7526983236581629083676) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12483739828) (lf 7748515291257270468616) (lf 12483739828) (lf 12483739828)) (node (lf 14564384979) (lf 1071986461069115462) (lf 14564384979) (lf 14564384979)) (lf 139105000063164)) (node (node (lf 119309428007049) (lf 8043564129339985739806) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107757) (lf 9224119712466432475150) (lf 8389107757) (lf 8389107757)) (lf 14832803997) (lf 3162411)) (node (node (lf 270353) (lf 725160912994074632) (lf 270353) (lf 270353)) (node (lf 47834058006599) (lf 1125982378402562070) (lf 47834058006599) (lf 47834058006599)) (lf 66527500509225) (lf 3342701))) (node (node (node (lf 11476787339) (lf 9371846788543219826704) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577765) (lf 909820594022334506) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297806) (lf 9224434977634488516646) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17114800311)) (node (node (lf 1220629) (lf 8043555121041219354652) (lf 1220629) (lf 1220629)) (node (lf 12416639143) (lf 6124994649384040972300) (lf 12416639143) (lf 12416639143)) (lf 14564368585) (lf 3252619)) (node (node (lf 120409073885339) (lf 7600959365160463040542) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 675621312663830548) (lf 4228243487) (lf 4228243487)) (lf 14967070879) (lf 3408193)) (node (node (lf 1026919682631049348) (lf 725164211797442572) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128107132035209) (lf 8707628899397204787226) (lf 128107132035209) (lf 128107132035209)) (lf 15906726059) (lf 3441021))) (node (node (node (lf 95118293082253) (lf 8043483061248158040088) (lf 95118293082253) (lf 95118293082253)) (node (lf 91277957943850287122137102) (lf 1126029660020228204) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712273) (lf 9224281857446180896810) (lf 1712273) (lf 1712273)) (lf 16712016057)) (node (node (lf 954862087250813060) (lf 7379535384781250838556) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416639145) (lf 8781397853597086302220) (lf 12416639145) (lf 12416639145)) (lf 121510733439179) (lf 3178773)) (node (node (lf 121506572230805) (lf 7527109346167288709164) (lf 121506572230805) (lf 121506572230805)) (node (lf 516145) (lf 1044916484390305812) (lf 516145) (lf 516145)) (lf 1827037) (lf 3244363)) (node (node (lf 89464347826477860678582280) (lf 88520216068110) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8634004080183119200394) (lf 765702101304426532) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16980484325) (lf 981891932425502760))))) (node (node (node (node (node (lf 1597573) (lf 981891933633462330) (lf 1597573) (lf 1597573)) (node (lf 97318121808009) (lf 88520216444942) (lf 97318121808009) (lf 97318121808009)) (node (lf 42336231399437) (lf 7748515306650433257508) (lf 42336231399437) (lf 42336231399437)) (lf 15906480301)) (node (node (lf 7526974222789667537028) (lf 7379454317788934766616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384971431) (lf 8707493781512778776584) (lf 131403384971431) (lf 131403384971431)) (node (lf 981902380739748034) (lf 9224443987032766529578) (lf 981902380739748034) (lf 981902380739748034)) (lf 69827377979483)) (node (node (lf 3691192343) (lf 8043618171436002656284) (lf 3691192343) (lf 3691192343)) (node (lf 16711622837) (lf 9224137725765430362124) (lf 16711622837) (lf 16711622837)) (lf 138003676356819) (lf 3408153)) (node (node (lf 8117288054694580748428) (lf 9298077842039919706156) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788214909369626001440) (lf 6125012669280108625942) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1810641) (lf 3490125))) (node (node (node (lf 581641) (lf 7822122127965194256400) (lf 581641) (lf 581641)) (node (lf 163831125229611) (lf 909815645481811990) (lf 163831125229611) (lf 163831125229611)) (node (lf 130305886871693) (lf 9224137740059081523238) (lf 130305886871693) (lf 130305886871693)) (lf 140203773255855)) (node (node (lf 783713206245908618) (lf 7822338305145354944536) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11879702701) (lf 7748380183268449107976) (lf 11879702701) (lf 11879702701)) (node (lf 119311307415701) (lf 1071967769371164742) (lf 119311307415701) (lf 119311307415701)) (lf 68727732084845)) (node (node (lf 48929945346069) (lf 9371927859933582409756) (lf 48929945346069) (lf 48929945346069)) (node (lf 16845889723) (lf 7453160223793056235534) (lf 16845889723) (lf 16845889723)) (lf 8389369941) (lf 3440927)) (node (node (lf 105014032031887) (lf 9298140900131284402234) (lf 105014032031887) (lf 105014032031887)) (node (lf 1459212463857270853) (lf 7748398205363540017174) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 15906676933) (lf 3440993))) (node (node (node (lf 110512261177481) (lf 7822230214356251344912) (lf 110512261177481) (lf 110512261177481)) (node (lf 90673421238059478307651596) (lf 882795697723179044) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929432590) (lf 8781559997477323096102) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8389599349)) (node (node (lf 97316511015053) (lf 9150296715071022415900) (lf 97316511015053) (lf 97316511015053)) (node (lf 64324987297813) (lf 1062924286098456584) (lf 64324987297813) (lf 64324987297813)) (node (lf 14967038103) (lf 1126010965705261130) (lf 14967038103) (lf 14967038103)) (lf 14093889002893577273406)) (node (node (lf 1269787) (lf 7379517371482252951582) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 882783596988366862) (lf 16980091067) (lf 16980091067)) (lf 8523604059) (lf 3457325)) (node (node (lf 1351717) (lf 765700456466169864) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1044917584707518486) (lf 57729259987013) (lf 57729259987013)) (lf 128108608430249) (lf 3375481))) (node (node (node (lf 7453250302387237781643) (lf 8043708236831480463376) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 107762944622660) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436448785) (lf 882798993238163498) (lf 5436448785) (lf 5436448785)) (lf 17114521783)) (node (node (lf 1243039680132481045) (lf 7379481341585722294300) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1564855) (lf 6125057699778824273932) (lf 1564855) (lf 1564855)) (lf 9150562459341049888920) (lf 3547567)) (node (node (lf 981871590655615114) (lf 9298086841542593069086) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819325087) (lf 747678906701889556) (lf 12819325087) (lf 12819325087)) (lf 14966972575) (lf 3547567)) (node (node (lf 100617059377319) (lf 909815644810723340) (lf 100617059377319) (lf 100617059377319)) (node (lf 1044953874296242312) (lf 909811792090808346) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16846250155) (lf 3383707)))) (node (node (node (node (lf 10000343173) (lf 6862873421732043227152) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 765700457271476244) (lf 128104447385737) (lf 128104447385737)) (node (lf 51132458639373) (lf 1062939679261245476) (lf 51132458639373) (lf 51132458639373)) (lf 139104127393965)) (node (node (lf 7527046286980976582788) (lf 7379508360984463310872) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 131403384938639) (lf 7748272096877392019464) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 1062957271447289924) (lf 1744981) (lf 1744981)) (lf 8523833403)) (node (node (lf 47832447049751) (lf 8043681221830785957916) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 909804095509413900) (lf 1531963) (lf 1531963)) (lf 120410684874907) (lf 3162395)) (node (node (lf 1302559) (lf 8043618184630142189620) (lf 1302559) (lf 1302559)) (node (lf 1564833) (lf 6125057705276382412822) (lf 1564833) (lf 1564833)) (lf 1712289) (lf 3424597))) (node (node (node (lf 319511) (lf 6346391609265000529936) (lf 319511) (lf 319511)) (node (lf 1053944579064430763) (lf 1125988427595989014) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 121509793800333) (lf 8707745999584586399782) (lf 121509793800333) (lf 121509793800333)) (lf 16040927441)) (node (node (lf 1187857) (lf 6198817663272125448220) (lf 1187857) (lf 1187857)) (node (lf 11879686313) (lf 747672312719130632) (lf 11879686313) (lf 11879686313)) (node (lf 972894631594852500) (lf 1062964968028782662) (lf 972894631594852500) (lf 972894631594852500)) (lf 68727329366077)) (node (node (lf 84628054252200188107194376) (lf 8043537107742221467678) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16845856923) (lf 6125057700878335901710) (lf 16845856923) (lf 16845856923)) (lf 8389369885) (lf 3227941)) (node (node (lf 8191210140627843104918) (lf 88519813898248) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 7748515298953851863062) (lf 117111747322053) (lf 117111747322053)) (lf 16040927463) (lf 3539297))) (node (node (node (lf 900812294652502148) (lf 8043618164838932889616) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130304007577771) (lf 882796797234806822) (lf 130304007577771) (lf 130304007577771)) (node (lf 131406606491851) (lf 8707809049979369701414) (lf 131406606491851) (lf 131406606491851)) (lf 7852433461)) (node (node (lf 114910844559503) (lf 6862945485923151052828) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685058197) (lf 7748542312855034740744) (lf 12685058197) (lf 12685058197)) (lf 5973385241) (lf 140204578824383)) (node (node (lf 50031738740763) (lf 7600896314765679738910) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 1044913185855422478) (lf 12684992669) (lf 12684992669)) (lf 6376054815) (lf 3359031)) (node (node (lf 160532187676709) (lf 1044923633363648520) (lf 160532187676709) (lf 160532187676709)) (node (lf 99135754527527676485877768) (lf 6272640667264605274138) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16712016041) (lf 3506553))) (node (node (node (lf 42334217707533) (lf 9372080975723843518480) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488437388) (lf 1126007669787672644) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712335) (lf 1044928579018211370) (lf 1712335) (lf 1712335)) (lf 139654621479094)) (node (node (lf 99516339626117) (lf 7822230220953321111580) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819292311) (lf 6272640659568023879692) (lf 12819292311) (lf 12819292311)) (lf 67626341195803) (lf 3293453)) (node (node (lf 1286173) (lf 9371927861033094037534) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 747678909788897300) (lf 17114325175) (lf 17114325175)) (lf 778321) (lf 3293509)) (node (node (lf 126456052433063) (lf 725160913396727822) (lf 126456052433063) (lf 126456052433063)) (node (lf 50033081294923) (lf 1125984577425817626) (lf 50033081294923) (lf 50033081294923)) (lf 68726792233005) (lf 954870333587488792)))) (node (node (node (node (lf 11074117765) (lf 9297843639466133225488) (lf 11074117765) (lf 11074117765)) (node (lf 8560081976655523119240) (lf 1044923634168954900) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912724082885) (lf 1062939679798427684) (lf 114912724082885) (lf 114912724082885)) (lf 16040943791)) (node (node (lf 25840603766799) (lf 7379517368183718068248) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781442908838841073806) (lf 675614715594063880) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327672045637) (lf 7748542345840383574084) (lf 64327672045637) (lf 64327672045637)) (lf 140204578660539)) (node (node (lf 118209782210711) (lf 9150503880653881835548) (lf 118209782210711) (lf 118209782210711)) (node (lf 67623924883483) (lf 1071933684510670860) (lf 67623924883483) (lf 67623924883483)) (lf 8191345281055680184474) (lf 3375389)) (node (node (lf 52228882915343) (lf 9371900851529957670964) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515697) (lf 747680006213517334) (lf 1515697) (lf 1515697)) (lf 1876163) (lf 3539287))) (node (node (node (lf 1122313) (lf 9297870661063897497616) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 88521021374490) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 909818389160575014) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 130857723298000)) (node (node (lf 26939175854089) (lf 6715326497336932417564) (lf 26939175854089) (lf 26939175854089)) (node (lf 1450153) (lf 8560054936911655288840) (lf 1450153) (lf 1450153)) (node (lf 47834326425623) (lf 1062977062656868422) (lf 47834326425623) (lf 47834326425623)) (lf 139105067180253)) (node (node (lf 119307280507017) (lf 6862972508620426952734) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107771) (lf 747675608167006222) (lf 8389107771) (lf 8389107771)) (lf 14832853149) (lf 3162407)) (node (node (lf 270367) (lf 137449759055994) (lf 270367) (lf 270367)) (node (lf 8412634141899923931268) (lf 1062931982679851030) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040911015) (lf 3195245))) (node (node (node (lf 11476770955) (lf 7822320286348798918672) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884139) (lf 1044926383820439590) (lf 130304812884139) (lf 130304812884139)) (node (lf 1071978771065200842) (lf 1044926380800540710) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 68727329169461)) (node (node (lf 7674638256168252850316) (lf 6862963500321660567580) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 846777897163456660) (lf 7748272099076415275020) (lf 846777897163456660) (lf 846777897163456660)) (lf 14564384969) (lf 1056893)) (node (node (lf 102815008792731) (lf 9150422816960100646942) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 1125977980356050958) (lf 4228341791) (lf 4228341791)) (lf 14967070935) (lf 3522875)) (node (node (lf 810742502202318980) (lf 725157614727577612) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 128107668906181) (lf 8707610884998695272474) (lf 128107668906181) (lf 128107668906181)) (lf 16040960235) (lf 3375485))) (node (node (node (lf 1207006484530069517) (lf 6862891440528599253016) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 61026049810471) (lf 10805477446) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027432081) (lf 1125993373518839850) (lf 14027432081) (lf 14027432081)) (lf 13872528070709319761976)) (node (node (lf 810733705035423876) (lf 7379517370382741323804) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8120639529) (lf 7748380185467472363532) (lf 8120639529) (lf 8120639529)) (lf 67626072629275) (lf 3457297)) (node (node (lf 85837127663781805736280076) (lf 7379535391378320605224) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9371806279240076607646) (lf 882786895523250196) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1056857) (lf 3490121)) (node (node (lf 57727112241161) (lf 747686058359308302) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 7748380198661611896868) (lf 120410416455883) (lf 120410416455883)) (lf 15906726061) (lf 981891931754414110)))) (node (node (node (node (lf 13221798021) (lf 6862891436130552741904) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 747686058896179222) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 8560054953404329705510) (lf 130305886871749) (lf 130305886871749)) (lf 16040714415)) (node (node (lf 43433863667727) (lf 7896107267041817853976) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288719401) (lf 738665110377365512) (lf 3288719401) (lf 3288719401)) (node (lf 119311307530389) (lf 1062957271984472132) (lf 119311307530389) (lf 119311307530389)) (lf 1144052860663316666)) (node (node (lf 117659959230615) (lf 9298113862040845713436) (lf 117659959230615) (lf 117659959230615)) (node (lf 16845873339) (lf 8707809035685718540300) (lf 16845873339) (lf 16845873339)) (lf 6241869909) (lf 3490077)) (node (node (lf 86441664369572614550765582) (lf 8043708259921224646714) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1614019) (lf 8781397859094644441110) (lf 1614019) (lf 1614019)) (lf 128658297356482) (lf 3539291))) (node (node (node (lf 22541666230281) (lf 8043555114444149587984) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538124898317) (lf 1071945232335880218) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028197556295) (lf 1071947978161831974) (lf 61028197556295) (lf 61028197556295)) (lf 129757943038128)) (node (node (lf 82209907429036952849072140) (lf 7600770212876601507868) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1491124) (lf 882780301540491272) (lf 1491124) (lf 1491124)) (node (lf 119311441748119) (lf 129750157590598) (lf 119311441748119) (lf 119311441748119)) (lf 139104999932092)) (node (node (lf 6789122479188201341064) (lf 9297942726354516951070) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389107741) (lf 765690006676520974) (lf 8389107741) (lf 8389107741)) (lf 14832738461) (lf 3244331)) (node (node (lf 1319071) (lf 725162012505718792) (lf 1319071) (lf 1319071)) (node (lf 5302198343) (lf 7748542320551616135190) (lf 5302198343) (lf 5302198343)) (lf 197919140020264) (lf 3211631))) (node (node (node (lf 13624270987) (lf 7600977371862391160848) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577741) (lf 945849391041364010) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978771065200782) (lf 1071947978564812838) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 16711999671)) (node (node (lf 29139004497941) (lf 9297933718055750565916) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639127) (lf 675616914617319436) (lf 12416639127) (lf 12416639127)) (lf 16711885013) (lf 3350935)) (node (node (lf 102815008776331) (lf 7822320294045380313118) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341871) (lf 693635711173345300) (lf 8523341871) (lf 8523341871)) (lf 14967038159) (lf 3440961)) (node (node (lf 1368103) (lf 738678858970333196) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 765696606833295386) (lf 128107668906121) (lf 128107668906121)) (lf 16846282987) (lf 3473789))) (node (node (node (lf 112711552868493) (lf 6862900447727854010392) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524510351) (lf 5534653800828964536328) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 945849388021465130) (lf 1728595) (lf 1728595)) (lf 16711884985)) (node (node (lf 954862087519248516) (lf 7527109337371195686940) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12416639129) (lf 747674511742386188) (lf 12416639129) (lf 12416639129)) (lf 138003542139091) (lf 3227925)) (node (node (lf 103914386186381) (lf 8043618180232095678508) (lf 103914386186381) (lf 103914386186381)) (node (lf 499769) (lf 1062930883168223252) (lf 499769) (lf 499769)) (lf 1827033) (lf 3260747)) (node (node (lf 89464347826477860678565896) (lf 909815644944941070) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8634058123378647646346) (lf 7748398213060121411620) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 15906676941) (lf 954870334929666092))))) (node (node (node (node (node (lf 1597579) (lf 981901280086278228) (lf 1597579) (lf 1597579)) (node (lf 128104984289445) (lf 1125988427059118094) (lf 128104984289445) (lf 128104984289445)) (node (lf 59929625469003) (lf 882795694703280164) (lf 59929625469003) (lf 59929625469003)) (lf 139104127590605)) (node (node (lf 7527046280383705464964) (lf 7379472332187444281368) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015105904783) (lf 5534662808028219293704) (lf 105015105904783) (lf 105015105904783)) (node (lf 117661972979906) (lf 1125993373519216682) (lf 117661972979906) (lf 117661972979906)) (lf 69827377979451)) (node (node (lf 47832447000599) (lf 9150422815860589019164) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416524441) (lf 882782497476739084) (lf 12416524441) (lf 12416524441)) (lf 122610245066907) (lf 3424537)) (node (node (lf 8117414157133615939732) (lf 7379508373079091216430) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564861) (lf 6272586621870053474326) (lf 1564861) (lf 1564861)) (lf 1810593) (lf 3539277))) (node (node (node (lf 188431) (lf 8043483056850111528976) (lf 188431) (lf 188431)) (node (lf 102816082665643) (lf 945844442500841494) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323589) (lf 882796791127900198) (lf 130306155323589) (lf 130306155323589)) (lf 9372022478413690945710)) (node (node (lf 927828394321764490) (lf 8043699234030272217112) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11879702697) (lf 8560036922513145774088) (lf 11879702697) (lf 11879702697)) (node (lf 990910679573217476) (lf 111058459639878) (lf 990910679573217476) (lf 990910679573217476)) (lf 68727732084829)) (node (node (lf 48932092846101) (lf 9298275991627431346204) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001528610971) (lf 7748308128972945932302) (lf 138001528610971) (lf 138001528610971)) (lf 6241820701) (lf 3490079)) (node (node (lf 122606218076303) (lf 9371927876426256826426) (lf 122606218076303) (lf 122606218076303)) (node (lf 178125984563269) (lf 8560054944608236683286) (lf 178125984563269) (lf 178125984563269)) (lf 15906676901) (lf 3473761))) (node (node (node (lf 756688309946753156) (lf 7527109330774125920272) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 90673421238059478307602444) (lf 90170758578212) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131405666967755) (lf 909818391979180070) (lf 131405666967755) (lf 131405666967755)) (lf 8121131061)) (node (node (lf 114908697059469) (lf 9297870667660967264284) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416622757) (lf 1071931485487415304) (lf 12416622757) (lf 12416622757)) (lf 999917878962176150) (lf 115457138711704186097745982)) (node (node (lf 32437673631771) (lf 8043600158137004769310) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058221) (lf 7748515294555805351950) (lf 12685058221) (lf 12685058221)) (lf 6376087583) (lf 3506477)) (node (node (lf 1315079681447624741) (lf 882794046778015752) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 40136939708425) (lf 1062931983217033238) (lf 40136939708425) (lf 40136939708425)) (lf 15638241481) (lf 3408249))) (node (node (node (lf 1155085) (lf 9298086833846011674640) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 909834887673495620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436416017) (lf 9224254835848416624682) (lf 5436416017) (lf 5436416017)) (lf 15503909047)) (node (node (lf 1243039680132513813) (lf 7822203199355556839452) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12282290327) (lf 738667309400621068) (lf 12282290327) (lf 12282290327)) (lf 1794139) (lf 3358983)) (node (node (lf 981886983952629915) (lf 8043744273325080887326) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325179) (lf 7748380189865518874644) (lf 17114325179) (lf 17114325179)) (lf 17114587295) (lf 3178821)) (node (node (lf 100067236446375) (lf 1044923633632083980) (lf 100067236446375) (lf 100067236446375)) (node (lf 1044953874766045320) (lf 945840589646643226) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 15772246187) (lf 3441023)))) (node (node (node (node (lf 11074084997) (lf 7379382255796850196496) (lf 11074084997) (lf 11074084997)) (node (lf 128104984289417) (lf 882794047583322132) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551661581) (lf 1071946878650204196) (lf 59928551661581) (lf 59928551661581)) (lf 9298226494919463764140)) (node (node (lf 1171471) (lf 7822230218754297856024) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 639585921662042120) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327135158341) (lf 1071964470836248644) (lf 64327135158341) (lf 64327135158341)) (lf 69827243499579)) (node (node (lf 100615985504407) (lf 7600977378459460927516) (lf 100615985504407) (lf 100615985504407)) (node (lf 67624059232283) (lf 945832893065248780) (lf 67624059232283) (lf 67624059232283)) (lf 138003407855771) (lf 3277083)) (node (node (lf 17044242358287) (lf 7822338320538517733428) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548473) (lf 738672806958759958) (lf 1548473) (lf 1548473)) (lf 999920078052524192) (lf 3359063))) (node (node (node (lf 581655) (lf 6862900443329807499280) (lf 581655) (lf 581655)) (node (lf 1053937981860438154) (lf 738678859909857306) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 130305886822541) (lf 8781532975879558823974) (lf 130305886822541) (lf 130305886822541)) (lf 16040927409)) (node (node (lf 9346855575561) (lf 6346391615862070296604) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879686289) (lf 9224119709167897591816) (lf 11879686289) (lf 11879686289)) (node (lf 990909030104334484) (lf 1071972167417741382) (lf 990909030104334484) (lf 990909030104334484)) (lf 114852675792889672658288700)) (node (node (lf 84122774184073) (lf 6862963501421172195358) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150619963546) (lf 738668408912248846) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 14832853205) (lf 3260709)) (node (node (lf 8191210140627843104910) (lf 88520082333708) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377247941) (lf 909809593067552790) (lf 125908377247941) (lf 125908377247941)) (lf 1908967) (lf 3211625))) (node (node (node (lf 900812294652559497) (lf 9297996761853464100880) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 103915460059301) (lf 91270270205990) (lf 103915460059301) (lf 103915460059301)) (node (lf 122609439694991) (lf 8781596026274342125606) (lf 122609439694991) (lf 122609439694991)) (lf 68727597867093)) (node (node (lf 97316510998665) (lf 7379454319987958022172) (lf 97316510998665) (lf 97316510998665)) (node (lf 12148056213) (lf 909801899304763400) (lf 12148056213) (lf 12148056213)) (lf 5973286937) (lf 17114718399)) (node (node (lf 1270064574955225115) (lf 7822257243650597011486) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16980091037) (lf 1062927584633339918) (lf 16980091037) (lf 16980091037)) (lf 8523604047) (lf 3359035)) (node (node (lf 99517413531813) (lf 1071945231127920648) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527527676485861384) (lf 747682205236772890) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15638012073) (lf 3539321))) (node (node (node (lf 42334217805837) (lf 5829873772398985314328) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 111061479538758) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 1062942977796128810) (lf 14027448465) (lf 14027448465)) (lf 136354878636214)) (node (node (lf 117108525670533) (lf 9150395794262824747036) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 7231871351402665394188) (lf 1515577) (lf 1515577)) (lf 67626072694859) (lf 3326221)) (node (node (lf 15944730714125) (lf 9372080983420424912926) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819226783) (lf 9224119715764967358484) (lf 12819226783) (lf 12819226783)) (lf 761945) (lf 3342661)) (node (node (lf 1384489) (lf 725162012908371982) (lf 1384489) (lf 1384489)) (node (lf 181424653697099) (lf 6272640672762163413028) (lf 181424653697099) (lf 181424653697099)) (lf 200118431744044) (lf 878288799225069596)))) (node (node (node (node (lf 13221601413) (lf 5829873768000938803216) (lf 13221601413) (lf 13221601413)) (node (lf 8560118005452542083208) (lf 1125988427461771284) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306155323595) (lf 7231889380094826070054) (lf 130306155323595) (lf 130306155323595)) (lf 16040911023)) (node (node (lf 43432789811215) (lf 7379535382582227583000) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959783715651726) (lf 7748308125674411048968) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327135043605) (lf 909834884653596740) (lf 64327135043605) (lf 64327135043605)) (lf 138004481663163)) (node (node (lf 100066162573463) (lf 8043708243428550230044) (lf 100066162573463) (lf 100066162573463)) (node (lf 11585104751533025091610) (lf 76973599145996) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 9224371956933029675162) (lf 3391773)) (node (node (lf 52231030431771) (lf 8043618185729653817398) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515681) (lf 7453232285785140805654) (lf 1515681) (lf 1515681)) (lf 1925351) (lf 3359067))) (node (node (node (lf 1677860873) (lf 6862963493724590800912) (lf 1677860873) (lf 1677860873)) (node (lf 26941055131661) (lf 909815645750247450) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 945847186716409894) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 130857723297968)) (node (node (lf 26939175837705) (lf 6862900449926877265948) (lf 26939175837705) (lf 26939175837705)) (node (lf 1450129) (lf 765686711228645384) (lf 1450129) (lf 1450129)) (node (lf 12617996333166656897046) (lf 1071984262045827142) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 139105067180221)) (node (node (lf 101715094446217) (lf 7379481342685233922078) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107765) (lf 7748380186566983991310) (lf 8389107765) (lf 8389107765)) (lf 14832804045) (lf 3227943)) (node (node (lf 270365) (lf 725156514947497992) (lf 270365) (lf 270365)) (node (lf 8412670170696942895236) (lf 1071939182068809750) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1892519) (lf 3244397))) (node (node (node (lf 13624254603) (lf 7896107262643771342864) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125901) (lf 882798996258062378) (lf 130303739125901) (lf 130303739125901)) (node (lf 999913480378728590) (lf 8781713119864653971494) (lf 999913480378728590) (lf 999913480378728590)) (lf 17114800359)) (node (node (lf 7674638256168252850312) (lf 7527046286976412385308) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1499191) (lf 6124985642184786214924) (lf 1499191) (lf 1499191)) (lf 16711885015) (lf 1056889)) (node (node (lf 102814874558603) (lf 9297996769550045495326) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341883) (lf 8707809036785230168078) (lf 8523341883) (lf 8523341883)) (lf 14967070927) (lf 3350935)) (node (node (lf 1026915284316102788) (lf 725160913262510092) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 119310502109321) (lf 747682208323780634) (lf 119310502109321) (lf 119310502109321)) (lf 16846266603) (lf 3391869))) (node (node (node (lf 1207006484530167821) (lf 7379400274593406222360) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 61026049810447) (lf 127554154299496) (lf 61026049810447) (lf 61026049810447)) (node (lf 1712329) (lf 7748542331546732412970) (lf 1712329) (lf 1712329)) (lf 113643749955257345633878072)) (node (node (lf 954848893111279748) (lf 7822239228152575868956) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 8120639513) (lf 8560036924712169029644) (lf 8120639513) (lf 8120639513)) (lf 104576584825608357357961242) (lf 3490065)) (node (node (lf 85837127663781805736230924) (lf 8043618178033072422952) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516157) (lf 909808493555925012) (lf 516157) (lf 516157)) (lf 1056849) (lf 3162443)) (node (node (lf 57727112224777) (lf 765700456868823054) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634058124478226456770) (lf 747687705881919524) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 139104127639725) (lf 900827139132686376)))) (node (node (node (node (lf 122889) (lf 7379400270195359711248) (lf 122889) (lf 122889)) (node (lf 32438747504683) (lf 765700457405693974) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713566560397) (lf 8707628905994274553894) (lf 112713566560397) (lf 112713566560397)) (lf 140203773485263)) (node (node (lf 96216999387275) (lf 8043681219631762702360) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288719377) (lf 6272640657369000624136) (lf 3288719377) (lf 3288719377)) (node (lf 121510330785989) (lf 1126007667170377796) (lf 121510330785989) (lf 121510330785989)) (lf 1135045110511911098)) (node (node (lf 117659959279767) (lf 8043744272225569259548) (lf 117659959279767) (lf 117659959279767)) (node (lf 138001394393243) (lf 1062926485658894348) (lf 138001394393243) (lf 138001394393243)) (lf 6241869901) (lf 3522845)) (node (node (lf 87421577519247) (lf 8043735281518988918842) (lf 87421577519247) (lf 87421577519247)) (node (lf 1663171) (lf 747680009300525078) (lf 1663171) (lf 1663171)) (lf 15906709733) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 9297933711458680799248) (lf 40133852274697) (lf 40133852274697)) (node (lf 59927477723179) (lf 88521021751322) (lf 59927477723179) (lf 59927477723179)) (node (lf 43435743043599) (lf 91267250307110) (lf 43435743043599) (lf 43435743043599)) (lf 1007733)) (node (node (lf 82209907429036952849072136) (lf 7822131141761518780444) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1523892) (lf 909801896486158344) (lf 1523892) (lf 1523892)) (node (lf 14967038163) (lf 1126029657402867782) (lf 14967038163) (lf 14967038163)) (lf 1139548160517701820)) (node (node (lf 7969822190145161576596) (lf 7379508364282998194206) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107381) (lf 7748398200965493506062) (lf 12685107381) (lf 12685107381)) (lf 16980353181) (lf 3309867)) (node (node (lf 1319069) (lf 725164211529007112) (lf 1319069) (lf 1319069)) (node (lf 1468220762757857351) (lf 909809595886157846) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1621361843598065704) (lf 3285391))) (node (node (node (lf 11476885643) (lf 7822338300747308433424) (lf 11476885643) (lf 11476885643)) (node (lf 103915460010125) (lf 1044928582843695146) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978770998050958) (lf 9224443984833743274022) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16711868599)) (node (node (lf 46731190542357) (lf 9371720694350722990108) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515703) (lf 8559964867118130970636) (lf 1515703) (lf 1515703)) (lf 14564368537) (lf 3449251)) (node (node (lf 120407194820747) (lf 8043681222930297585694) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341855) (lf 738671707447132180) (lf 8523341855) (lf 8523341855)) (lf 17114587351) (lf 3473729)) (node (node (lf 3154452519) (lf 747686058225090572) (lf 3154452519) (lf 3154452519)) (node (lf 1044953874766045380) (lf 9224137733462011756570) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 16040943819) (lf 3506557))) (node (node (node (lf 112710479093893) (lf 7379409281792660979736) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403519221931) (lf 6124949611188743929864) (lf 131403519221931) (lf 131403519221931)) (node (lf 6107603027) (lf 9224317886243199926314) (lf 6107603027) (lf 6107603027)) (lf 136904768684216)) (node (node (lf 2080579607) (lf 7600896313666168111132) (lf 2080579607) (lf 2080579607)) (node (lf 16711622839) (lf 9224119711366920847372) (lf 16711622839) (lf 16711622839)) (lf 121510733439131) (lf 3277077)) (node (node (lf 121506572230797) (lf 7600977387255553949740) (lf 121506572230797) (lf 121506572230797)) (node (lf 499761) (lf 1071938082557181972) (lf 499761) (lf 499761)) (lf 1827025) (lf 3293515)) (node (node (lf 92919941079177) (lf 945844441963970574) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634058124478159274122) (lf 765702104391434276) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 15906676909) (lf 927848737299611694))))) (node (node (node (node (node (lf 13020250244) (lf 1117009268907638868) (lf 13020250244) (lf 13020250244)) (node (lf 101716168319113) (lf 725162013311025172) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551710733) (lf 909817289648947236) (lf 59928551710733) (lf 59928551710733)) (lf 139104127590573)) (node (node (lf 7527046286980976582794) (lf 7527046284777389129752) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131404458746027) (lf 6124958618387998687240) (lf 131404458746027) (lf 131404458746027)) (node (lf 119860996235458) (lf 945863679390826564) (lf 119860996235458) (lf 119860996235458)) (lf 8389615675)) (node (node (lf 3691241495) (lf 9297996768450533867548) (lf 3691241495) (lf 3691241495)) (node (lf 16711622825) (lf 7748515293456293724172) (lf 16711622825) (lf 16711622825)) (lf 138003676356763) (lf 3490073)) (node (node (lf 8117414157133615939724) (lf 8043618181331607306286) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564857) (lf 693636810684973078) (lf 1564857) (lf 1564857)) (lf 1777873) (lf 3457359))) (node (node (node (lf 319503) (lf 9297861653864642740240) (lf 319503) (lf 319503)) (node (lf 102815948431499) (lf 1062938032812687382) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912724033677) (lf 7453367402570055188518) (lf 114912724033677) (lf 114912724033677)) (lf 16040960233)) (node (node (lf 927837190414786698) (lf 9150539907251877609496) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 11879702673) (lf 8707610875103090622472) (lf 11879702673) (lf 11879702673)) (node (lf 8117540287063797563540) (lf 1126010965704917062) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727732019293)) (node (node (lf 84628054252200188107210772) (lf 6862945487022662680606) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12550758555) (lf 675618017215954958) (lf 12550758555) (lf 12550758555)) (lf 8389369933) (lf 3178789)) (node (node (lf 105014031999119) (lf 9298077857433082495048) (lf 105014031999119) (lf 105014031999119)) (node (lf 178126521434181) (lf 765694407810039830) (lf 178126521434181) (lf 178126521434181)) (lf 15369543845) (lf 3490145))) (node (node (node (lf 900803498022609028) (lf 7600896307069098344464) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 97318390292645) (lf 909817295487451172) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300559) (lf 9224281855247157641254) (lf 114912858300559) (lf 114912858300559)) (lf 8389566549)) (node (node (lf 97316511015049) (lf 9371657643955939688476) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416622741) (lf 74774575890440) (lf 12416622741) (lf 12416622741)) (lf 5973401673) (lf 17114816751)) (node (node (lf 50029859676187) (lf 7379535385880762466334) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058205) (lf 882783600075374606) (lf 12685058205) (lf 12685058205)) (lf 6376054863) (lf 3522861)) (node (node (lf 160531650773029) (lf 88519813414920) (lf 160531650773029) (lf 160531650773029)) (node (lf 57729259986953) (lf 1125982378402938902) (lf 57729259986953) (lf 57729259986953)) (lf 128108474212521) (lf 3424633))) (node (node (node (lf 24740957921293) (lf 9298113855443775946768) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486564) (lf 1044942876494856260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448525) (lf 909820588183830570) (lf 14027448525) (lf 14027448525)) (lf 139654621610198)) (node (node (lf 99516339658901) (lf 8043564128240474112028) (lf 99516339658901) (lf 99516339658901)) (node (lf 1499303) (lf 8707601870102859120652) (lf 1499303) (lf 1499303)) (lf 67626206978075) (lf 3178765)) (node (node (lf 981886983818403978) (lf 9150566932148176764958) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819292335) (lf 8707610881700160389140) (lf 12819292335) (lf 12819292335)) (lf 778333) (lf 3195205)) (node (node (lf 126455515512999) (lf 88520082227212) (lf 126455515512999) (lf 126455515512999)) (node (lf 8560262142083443753096) (lf 1071941381092065306) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9224444023324234301610) (lf 3506559)))) (node (node (node (node (lf 13221568645) (lf 7600743184681767469072) (lf 13221568645) (lf 13221568645)) (node (lf 6789194545579406164104) (lf 88520618721300) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100344827939109294114947084) (lf 90167738679332) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1957999)) (node (node (lf 2080514063) (lf 9150395792063801491480) (lf 2080514063) (lf 2080514063)) (node (lf 7010555477762724118670) (lf 666607516339306504) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 46734814781461) (lf 107759924723780) (lf 46734814781461) (lf 46734814781461)) (lf 139105067032763)) (node (node (lf 118208171548823) (lf 7822338307344378200092) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638576050203) (lf 1044912086343794700) (lf 34638576050203) (lf 34638576050203)) (lf 138003407790235) (lf 3293467)) (node (node (lf 34636696870935) (lf 9150539922645040398388) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548465) (lf 6272640665065582018582) (lf 1548465) (lf 1548465)) (lf 1892581) (lf 3424599))) (node (node (node (lf 581671) (lf 7379409277394614468624) (lf 581671) (lf 581671)) (node (lf 1053944578930204810) (lf 765700457674129434) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 130306960629901) (lf 882796794214907942) (lf 130306960629901) (lf 130306960629901)) (lf 16040730801)) (node (node (lf 26939175854093) (lf 6420178592157042720796) (lf 26939175854093) (lf 26939175854093)) (node (lf 1450157) (lf 765686708141637640) (lf 1450157) (lf 1450157)) (node (lf 990910679573102740) (lf 115456506216518) (lf 990910679573102740) (lf 990910679573102740)) (lf 114852675792889672121417788)) (node (node (lf 119307280507029) (lf 7527046288075924013086) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094124077) (lf 7748371179367729233934) (lf 4094124077) (lf 4094124077)) (lf 14832853197) (lf 3309861)) (node (node (lf 8191210140627843072142) (lf 88520216551438) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377182341) (lf 945838390623387670) (lf 125908377182341) (lf 125908377182341)) (lf 15638257831) (lf 3309929))) (node (node (node (lf 9597722763) (lf 9371783738148436525072) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 909818394999078950) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532717199) (lf 945847188998209574) (lf 131405532717199) (lf 131405532717199)) (lf 68727597867061)) (node (node (lf 114908697043081) (lf 8043537106642709839900) (lf 114908697043081) (lf 114908697043081)) (node (lf 101716973625493) (lf 8707809033486695284744) (lf 101716973625493) (lf 101716973625493)) (lf 8120901657) (lf 1148555359906676926)) (node (node (lf 1270064576834273307) (lf 7896044219945569435678) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228341815) (lf 1071934784022298638) (lf 4228341815) (lf 4228341815)) (lf 6375989279) (lf 3391803)) (node (node (lf 125906229469349) (lf 88519813791752) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035269) (lf 7453232287984164061210) (lf 128107132035269) (lf 128107132035269)) (lf 136904835670185) (lf 3187075))) (node (node (node (lf 1206988891270283277) (lf 6346382606463792283672) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 34637770743847) (lf 115459526115398) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027432137) (lf 1071950177185087530) (lf 14027432137) (lf 14027432137)) (lf 139653413519542)) (node (node (lf 117110136348821) (lf 9297969746852769595420) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825655833) (lf 747674508655378444) (lf 3825655833) (lf 3825655833)) (lf 50033349713947) (lf 3375377)) (node (node (lf 85837127537679366701088780) (lf 7379508369780556333096) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 17114325167) (lf 765693305211404308) (lf 17114325167) (lf 17114325167)) (lf 761937) (lf 3211591)) (node (node (lf 22542605918217) (lf 725164211931660302) (lf 22542605918217) (lf 22542605918217)) (node (lf 181425459003467) (lf 747687702794911780) (lf 181425459003467) (lf 181425459003467)) (lf 1639378441399271468) (lf 981891931620196380)))) (node (node (node (node (lf 11074183301) (lf 6346382602065745772560) (lf 11074183301) (lf 11074183301)) (node (lf 8560118009301034123400) (lf 725164212468531222) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912724082829) (lf 765703200816054310) (lf 114912724082829) (lf 114912724082829)) (lf 17114718415)) (node (node (lf 43433863553039) (lf 8043618169236979400728) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715618958) (lf 8781325793804024987656) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400632852) (lf 945863681672626244) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1144052860663447770)) (node (node (lf 117658348617879) (lf 8043735265026314502172) (lf 117658348617879) (lf 117658348617879)) (node (lf 12685107371) (lf 1125976880844423180) (lf 12685107371) (lf 12685107371)) (lf 9224371956933029609626) (lf 3440925)) (node (node (lf 86441664369572614550798358) (lf 8043681238323460374586) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1450145) (lf 7748380190965030502422) (lf 1450145) (lf 1450145)) (lf 1892547) (lf 3391835))) (node (node (node (lf 4899086345) (lf 7527046280379342618640) (lf 4899086345) (lf 4899086345)) (node (lf 24741897609229) (lf 945844442769276954) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 1044926379994955814) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 130857723101360)) (node (node (lf 44533509398537) (lf 7379409283991684235292) (lf 44533509398537) (lf 44533509398537)) (node (lf 12550856885) (lf 882780298453483528) (lf 12550856885) (lf 12550856885)) (node (lf 12617996333166656798742) (lf 127551134302278) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 139105000063196)) (node (node (lf 119307280490633) (lf 7600842271570151194654) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094009373) (lf 747675611254013966) (lf 4094009373) (lf 4094009373)) (lf 16980353237) (lf 3506473)) (node (node (lf 270361) (lf 725157614459142152) (lf 270361) (lf 270361)) (node (lf 8412670172895966150788) (lf 82471157284886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1908841) (lf 3309933))) (node (node (node (lf 10403045515) (lf 8043681215233716191248) (lf 10403045515) (lf 10403045515)) (node (lf 97318390243469) (lf 93469293461546) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074416656526) (lf 1062940779310055462) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 17114800343)) (node (node (lf 7674638256168252833928) (lf 7822194192156302082076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1396149973103861782) (lf 666609715362562060) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14564384921) (lf 3187075)) (node (node (lf 120407060603019) (lf 9371783745845017919518) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228309023) (lf 6124994653782087483412) (lf 4228309023) (lf 4228309023)) (lf 17114587355) (lf 3375425)) (node (node (lf 1026919682362613892) (lf 725162012774154252) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 128106595131529) (lf 9224119719063502241818) (lf 128106595131529) (lf 128106595131529)) (lf 15906726091) (lf 3416479))) (node (node (node (lf 112711552835723) (lf 7822122132363240767512) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026049777679) (lf 129753177555052) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399313) (lf 909820591002435626) (lf 14027399313) (lf 14027399313)) (lf 16712016089)) (node (node (lf 954862087519273109) (lf 8043600157037493141532) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416639157) (lf 8707610877302113878028) (lf 12416639157) (lf 12416639157)) (lf 104576584825608357357895706) (lf 3522833)) (node (node (lf 86322065875085) (lf 9150485872852442087464) (lf 86322065875085) (lf 86322065875085)) (node (lf 516153) (lf 945837291111759892) (lf 516153) (lf 516153)) (lf 106390194915959185433296928) (lf 3195211)) (node (node (lf 89462576903014139050622984) (lf 882794047180668942) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8043708269824413548682) (lf 9224119724561060380708) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 130307900154029) (lf 954870334661230632)))) (node (node (node (node (lf 188425) (lf 7526974222785304559632) (lf 188425) (lf 188425)) (node (lf 163830319906859) (lf 882794047717539862) (lf 163830319906859) (lf 163830319906859)) (node (lf 130306960629963) (lf 8781415882289246978086) (lf 130306960629963) (lf 130306960629963)) (lf 140203773452495)) (node (node (lf 113810124972175) (lf 9298059816646293913624) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288702993) (lf 7231871349203642138632) (lf 3288702993) (lf 3288702993)) (node (lf 121510330785941) (lf 945866977925742662) (lf 121510330785941) (lf 121510330785941)) (lf 1144052309766652090)) (node (node (lf 1253401) (lf 9150566931048665137180) (lf 1253401) (lf 1253401)) (node (lf 12819325099) (lf 6124994650483552600078) (lf 12819325099) (lf 12819325099)) (lf 8389369947) (lf 3359007)) (node (node (lf 105014032031895) (lf 8043744288718243676218) (lf 105014032031895) (lf 105014032031895)) (node (lf 1728707) (lf 9224119716864478986262) (lf 1728707) (lf 1728707)) (lf 15638241477) (lf 3375457))) (node (node (node (lf 40134926082057) (lf 9371720687753653223440) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403964941) (lf 1125988427864424474) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556239) (lf 1125991174495584294) (lf 61028197556239) (lf 61028197556239)) (lf 958547)) (node (node (lf 82209907429036952849055752) (lf 7895918118056491204636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1523894) (lf 945830694041993224) (lf 1523894) (lf 1523894)) (node (lf 122609976631447) (lf 130849669234758) (lf 122609976631447) (lf 122609976631447)) (lf 139104060407996)) (node (node (lf 7969822190145161576584) (lf 7822230222052832739358) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107373) (lf 765690009763528718) (lf 12685107373) (lf 12685107373)) (lf 6376087639) (lf 3326251)) (node (node (lf 1319065) (lf 738678858701897736) (lf 1319065) (lf 1319065)) (node (lf 1646665) (lf 945838392905187350) (lf 1646665) (lf 1646665)) (lf 15638257865) (lf 3482023))) (node (node (node (lf 13624369291) (lf 8043699229632225706000) (lf 13624369291) (lf 13624369291)) (node (lf 130304812884133) (lf 93469293838378) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465225) (lf 1125991174495961126) (lf 5436465225) (lf 5436465225)) (lf 17114652887)) (node (node (lf 46732801187861) (lf 6715398554930970476572) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639127) (lf 8707538819708075819020) (lf 12416639127) (lf 12416639127)) (lf 14564270233) (lf 3482023)) (node (node (lf 120409073901723) (lf 8043699237328807100446) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 6272640663966070390804) (lf 12819325111) (lf 12819325111)) (lf 14967038111) (lf 3506497)) (node (node (lf 3691372583) (lf 765700456734605324) (lf 3691372583) (lf 3691372583)) (node (lf 972891882211803272) (lf 882790194058133530) (lf 972891882211803272) (lf 972891882211803272)) (lf 16040943787) (lf 3539325))) (node (node (node (lf 112711552835717) (lf 8043492068447412797464) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403519221903) (lf 630578719320277000) (lf 131403519221903) (lf 131403519221903)) (node (lf 1522266157846528083) (lf 1062942978333311018) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 2056315)) (node (node (lf 30238650343447) (lf 7822257242551085383708) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622761) (lf 765688907164893196) (lf 12416622761) (lf 12416622761)) (lf 138003542139035) (lf 3293461)) (node (node (lf 103914386137229) (lf 7822338316140471222316) (lf 103914386137229) (lf 103914386137229)) (node (lf 466993) (lf 81371645657108) (lf 466993) (lf 466993)) (lf 1826977) (lf 3342667)) (node (node (lf 128104447402149) (lf 1044923633766301710) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 9224137738959569895460) (lf 1679437) (lf 1679437)) (lf 16980484301) (lf 954870335063883822))))))
set_option maxRecDepth 524288 in
private def p24870 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1efc3c347818f7e1e023a1c7bf0e851e3e3e4878e8f171f243c547718f921dc23cbc7d70f2d1d3e3eb874e80631f8c01847958fc61e52386c7bd0e191bf63de86fc8f4b1f043da46e98f821ba23d1c7d10f5915de3d585768f431e942bb479f8f4615da3afc7a10aed1d763cf857687071d7c1c146e58eba0e0a018c6e5006106ce1cd8cd2832f06cc0cb41998366066205ec1b90179066e0d9819a9b63157c6d840d38382034a491c0151245369e1cd8da69b3b0e746ce4d33867e34ca6cdc00d1b3534c626c8d309a8f06f46a34cf3802633ca68fc39b1a3d035e0e080d681ab070406a4185837a06121d9c39b0765060e0de8182830f06f40c343f9873a0fe20d7c1bb035d06ae0dd81aa87630e6c1d843b787360eda242c39f0909120e1cf8482890f0e7c2434489873e12221fac39d07e90ff61ce83fc828306fc0a0413d837e04f21fbc39d07ed0fee1ce83fa835b06ec0d64d7b80a63732682c39b1af51f1e0308d048ec30e0c2bb87c70ec11d5e3ab83829ba30e0c3b187609aa30674052445d809e03040424457833a354214cc45d0afa115a149c29307120a6249bc18d126d1d263f187489b9f017419382309b9b176412a822e91bb0e7446e4dcb801234ba3c8c7870f7e1e426e4c4f307e1371e0ce811c8f771f443dd4dc580260752340c6811345370e203823f19e137061e183a49b7f07f40ea4cf199e208826dec5b5052d36ee04a8097127121464ac88509b7306d406e82f1025536de01e829f00ce36226dac13501f10f8e17082bf06c604521f0c3e10b0e0f8a6d9c46f0a5e16326d8c1bf021e06ba069c47701a536be29b86ba831306f40c44d33844a34ca6d6c2ad04d136ae1cc82c504c936a619d86ae9af7003c2cf8d7a9b4f168c1d94da589a6156c234858c9b4717242e5804882b7002c2c2857906c606ac0ad80069a6b005c69a4da1837201a429481749b3f06d419b806702e9367602a83f69b37031c10180489b33006400343b587620ed42d184349b2f0b9415d4d759aea0e9a6b7c0111a5d26960088d6e85e70bcc0fd4923883a0154041490981ba14946bf46f58f521bd238dc7a90e3523762f2859a918f237449189090296231a46ec8dd12ae051c4d248dd829205144b5483f86260882414c8dd105201b441f48dd80d201ac46e4d958016001a3e2c33b0a561ab43e286709b2712042534d918b42363e2d6859a9b1b06dc29580db1b0135fe0db8d7e8e0b1f24382475b8eb60e0a6c5c013000d36260db812b017e361e38287c90de11d2e3f1874a8e0f1ea43834d8580b6001a6c1c111027d360619d8174866b193c19a46f38aee1c143e487a28dbf1b7c379471f8fc61c7a6bfc12b0e2a05d26bec12d023535ee1eb83b29af30ea4676cced03911bde02c80068dc71b8c37b4d77874a35d667681c68e2b1c543eb87029ae700240034d71801a001a6b7c053000d35b61d08d609ad7082c0ea4d698022001a6b3c055000d359603f80069ac7017c0034d6181b212ba19ac3350d61357e19d852b0cea1ac43e2c7c50fab1f5c3ea4d5d8752356e3b68d598e4e072a676c72f0ed71e743b547318e6233b41d447098dc61c226abc1cd0421355619382be9aa70cac15f4d5180ae05a26a7c32b02c135360ce81629a97015c0034d498586072a6a3c53302ae061a6a2c5cb0cf90ce619c8333065e236a19cc8d30672241a698c46f1a61349e693817482ab05540034d4386020aea302c6050b35350602880849a7f05dc1694d3d8aee1b0c3f0879e8aab06f429985549a7706f41a08d3986be0e6269bc30105f60aea69ac5a103ad34ce15182689a630eac1ef4d2f80a2001a2aac5550b19171e2bf83988b87170c2e3859a8eb31d641c14d2d86ce0afa4c4c25d03b125664ac8097012a24d24acc95901262622695c39b0769348669083828ea30da41b182be8dc31c6c18a86e10ea134a602880808f8f1b8c3d546dd8dba1f1a693c5770e2a1f5c3d047418fae1d02692c2ff05f20aea691c5dd0b351e9e37087a70aed17ae19c85ea8f0715ec22a45eb8a4e17ac12284110e8a1ea43c14d218eae1f863f187e09a3f167c1da4d1d859207622e7c5cf0cf9276e4ed83989a370cfc15e4d198bc6166a68bc59d0b3534561a282ab0731344e2d285a7086104ee0df813a9a2317542cd4d0f89ba04fa686c2cd01e5282e505839899ab0fb466a8220827f06fc09f41a983760d8c0d44d0b8bb6342267dc33b19f534262d8859a9a0f0b3415d4d05873a17941fe4d038d8e16c43374cff8bc633fa680c32d05791d363f1874c99eb0e7c67a4cff865208c267ec5db0b3533ee369852b070605d43ac8cf98fae1c5267bc26103b133d6250848699e7014c12780808f1b1f8c3c647cf8e721ec63e787b099e333541f74cef84e2088a39fccdb0e651b6e36d873e99db1b6c3b64ceb87e233a666a82228ef300340ea473b8f821de236cc73b038e1b6439547278db61cc236bc6d70e4e072a673c1cb19cb336c39c4ce382da053c07286f98e161f3c37c4ce182da053a078c0f1000d1e263ce878899bf09cc10f4cdd82da039266dc7cf0e4d1b9e3e786e699b3030402780a699af333c1d24cd58e7a1df63ce877c99a700546654cd187de0ea4667c7750ecb1f3c3b24ccd82da01d2665c04f000d332620083a88edf1f443b74cc78f821cea662c2730445) (q (ReplayFast.packedGroup 6 0xe641268ebd045d3be602b819d08ae3bde0b08ef58a660622779c2bb067a0afa714c59d1c513bc61c9838d05ee075c0e985a504d13bbe025804509a611dc2c64eed800a0ac415280a69b0f0bd426781291b0e02f2775c39b0b02160c1ee4ee9873615f42bd83dc9dcf0be415281e3042d06b62b281ae83533ba415f81a906c606b425f8ee69dd30da475a81ad1dcf1564244425f84be09641cc425784ae09741cc4ee58b6a166a771c5dd089e0fe2770c7010ed937161278dc49dbf16842d68d189b8b08b41178e951b893b761278251086d3b6e2f2836f06ca39a276cc5e506ce0d7c7344ed38c4a0aa431d4db38aa636ca763c40307493716009824f1b8a3b1c0ec833d1da53b5e2ef822c9bb337641d44ed58bca39b411683611da70a941cc4ed18a760622767c53903113b360ec82ff03a93b2e006820703a93b26006820703ad3b1e12780131b8a0bfc0ec4ec58abe06b2388c7110efd3b0e23a86389d8307541a281d69d7f01841fc4ebd867a07626dfcdbf03fa163c0f44dd7801a375a75dc6690cde135433e45618ac21b3a75cc3c507493ade28484889b67134c6d942fd85fa19f273dc52f0865021e12a8d7b010e39ec1a081590022061275ac3690226157c0d74e6d8bca39b2759c2ab067e0e62758ca1913763aae0e081bf1d553abe4ee8e6513ad3aae0068eaa9ccb06ec0df8e649d5b06ec0de832702c13aae0fe80449a1b005c0de81bf1a190a0614080a29b5f006407a490980360d242ff8daf12113aa6235861b055218e2319c4750c653a9e2688ea58ab61632751c5b10d8e199a750c50907f53a7e20083ec9d3b013c060800908ba020c74dc34b03093a6602d85e107f5196e17e867d0cb6345a2e7c4c109090c1e18385ce8e8314ac3ea8cf90e821abc0b983130485392620d8e4889c300d4038414189c20c240a045c5856a035a2dfc5c50c26166c2df86150c71184e2f986130c6d17162fe85c50c7525c600880f28e2b1c5409348c989c219f2440c88112e203744644e978a12121a6fdc42d1bf53a56029822d06c208ba749c52f0a6a121a748c08901060ab406a4e8f81f603d4180813e9a2f175468b49918c7218cc154824b045923be74089689123264444880dd11dd241e0a3890699db33b41d34e8d9222257c0a28998926325e446a8145125d24b64568931029224b2745c095012637aa744c0c1008d3a1e21c873b07d93a1600d81d49d07015c6a84e8193460514490416980ba05a273fc185011539f63d887749cf7014c042445d8012117273cc77d0e5d39de36e879e99d709b46754e7580a205dc0444e73802205dc07d4e718f4a17b2737c94f1282041443d49578d06255a736c061045d39ae009801105a539a603082309ccf015420e83f89b8b093c6e24dbf801a36fa732c2e50229398e16181c89cc308dc6a44e5f874a1d9439c4e5d84aa10ca675c43919d5396e16082ba9bd737ac1f64e598bb2166a72bc5d91c95356e6ad83a49cab176412a80530459394e36c82209ca31f543af41e783fa079a727ccc7044539362eb805508460fe2725c5a50b3539262eb83f88307060c0c3834701f1391e29c8341030d391629685169c87006c1d94e41869609a271fc9f70b1938f628684869c77008455f4e39804200ac5494e3788760fb271ac7d50eb138ce2008e31875238be1f78e2d891613942434e2b859a0af2714c5ab0b35389e28684889c4b0e7c6974e23873e352a710c34505460e62701c69f0d3214c47014a37946e0e6270fc4710c7538762468b6a9c37101c2008aec9c330b246e94e17855e18da690cd210ce136de1e48db69c2b0b3c0eb4e1382d601d2708c0131995383e24a8cc89c1b08fc0394deb9bd61dfa6f3c3d71bcd382e27284889c130ea424584869c0f09b4111408b811600040434e058d3e1a5c1a186be9c070d2435f4e018e56331c1104dff893e121a6fec4fb0a0616326fdc015076537e606180809bef05ec0b04df58dd601d26f9c32b0f9137c60b181bd02fa16326f7c6ed0ed937b666b83ec9bd71b6c10f4de985ea1d826f3c00f1a3d37960118a909bc710ec1de47258e4a0e0a6f0c59f002a347c1d984d10a6a16326efcce5043d37761cd859f0b35376e005804a9bb3333c1f64dd783fa074a6eac19d0145374e18d82bc864b0c7419283989b9b10ac1db4db986d206ba6dbc401074936d605680729b57100424783a89b5307d40e34d818442072c3e0c30b0f81357e09682d29a4f1da43d285ee9a2b014400a8cfb8736001a669c7a70fcd24262d383b68fc708fc20385ee8faf0cac15e47d1803607623e4c05102ee059a3e2c40707d91f0616082bc8f7f0d146d541b5836a349a3dec4651b6d0ed61cd83b48f6b1b4c3e247ad8da6357a3d5c4cb12111ea60da8cfa8f3b132c6dc4773801636d23b1c6d31b510cd636a83348d8b06d46c046c385fe345233ac6d50ce919ce36a867282e706d40b94171836a05c20b7c1b502dd05d60da81748d831b4436146718da21b120dcc6d10d8102e60dc80b8836f1b5433840bf837202fa05dc1b9017504ae0db812a824f06dc0934129836e04a2356c6d30d591ac636986b08d5f1b4c35747538ec61d4a3a3c7630e8d1c763b1871c8eab1ea43b947258f521c92388c7550e211c063aa87008ddb1d54376470f8f3a1c3a37fc79d0dfd1bae3ce86ea8f0f) (ReplayFast.packedGroup 6 0x3c160e081bb036206f40df89511096268c481889713421b4c29582f5099e19cc3e586171336153c23087a69e07162c1cb85cb0c751a060dd81bd0d02231a75fc0bd0dbe1b92340c585072219fc35e8ea71d361a02392c0ff05de1c940cd4ea7837606f4346868511dd3a6e0dd81bd0d06241e48389549c7f15fc2c5805900c211626e6ca3513b2101c51c4dbd85ce0aec17386c70b6619a41818dbd0b6607a26dec5b305ce1b1c3348d0309aa35126d4c58b08a9364e17382be9a9b0dbc3108dbc9a3f14cc0c24ce78a663a6a50ac3190579284618b82bc941b08dc0e349fd805600bc0108a9293b7179475f49d5860619f206bc2ad01ad261626e84a492e7106c1fd495b99ce08824a1c5d50d3d24f61fd846707f91e8e35d83430e530b2415e45bb879207d46d485bb0f461ca249ac46b0c71242613085a519ee10b4484860c92530c9c71548f3891603ea471c0011a99138627080e0919b003437b48a18a16122244fc28504f60e6244ec0151b99226e15e82f7057d22662f08e04912b119c74984891d4e121a449c4991a3d222e2ee83fc91130c8c442c2e3057d220e11b8cdd039621f637e872c90eb002466548598b5a377242bc08b04ce21560e081bd0026020a429c5850b1615fc2c48e3f00ca00241f389b7079200c240ec58b0b0a37742cd859d086d20360e081bb01491e2e2c481c10b1606fc022804d001e0f7238aca050c7a280a362ca3f0c7a28f22b8c6a31479132e34385ee877b28cc1e289bc86f70f140184109937607bc50c4103838206ec05140878b1215fc2c585851c7e123c4fe40318b1207040de8585037e220c081801100622074406808701ba276a043c1c1037600c40df880d037a207408180090022220c00089b9010e0ef46c9810910a6281c29284cb022a125c1bd81c1037620bc33188590aa200740cd45158e0a1d6a1bdc7210e4633e4382817506f6049a24bc37506ee1c540ba43bd838206ec41781bd103a058c42b81471411042601881c1037620bc0df80fd1019021e0e081bb105e06fc406811710aa04045034031820600440048031137200d40818011110600c400489b9037606f40df887510fa04240a3889d077a149404343bd837606fc44c8d93022e007c5034087820600440188883141a04240a181bf037621f40de8875028e051444a83bd113a004c44580870d1e224c44f87dd0e361b12043c103002600440188883141a06fc0de8875037621f40848147113a050c0a28895077a222c000888907220e2c2bf85850a2a0cb423d80870d7a227c36287170e321e2c36f84970ae20894442829f011e02ea444c1bf037621f40e080a31112024c4f5408783821614211808691170e541c88585037e12341698a111116142432986bb113d0ef60df889d037621f40de88750afe161428b867f0d261a3c450889f0aa20d74362871302df1f843604109837e06f443a8103002200c44418001037628240b181090a4a05ba084c1bf037621f444c8d93022e226c0848a0682df06ec0de8001020600440188a0902c60ef42868013072a0e442c281bf02de0b4c35d888b0ca6227a0b7c031037e06f443a816f0e321b7c38b878b0e261c7c1de847b037621f424b85690ae223340cc8379017523360dd81bf011e21f21dec001037a06ec0818011006228240b08163037e21d44418a0d0b1215fc2c28a11094e2264292848d02de1c6c3ee8893077a1442449c67f0d1e227c3b3c33b0d590ef601881bd020600445088001037628240b1850f0c822852018c0311106040c0098011037e06f443a85890b0a0ef406f84af11310ef61ca8391037e0b4c4454031820600244418031138a048450f8e65041f292c0178a628063000408180130012083c44980dd074e1d9c3b788e3037e06ec01d8103001226ec08b80010062009c73289c0806312c401d82a1038206ec4db80b9014a1bbc21c88cd077a00c2471c1030022224c06e88830b1206ec2c280fd095e256a449c0010206004c004820f007606ec0de88b7112639944e088cd805e271a449c0fd1375083e4498395037606f41cb81bf1d5e22dc466820f11c6078c08a88f301fe00d44dd48e3837a06ec45b81c10146238c04989b7024239944f64893872a07040dd81bd072e06fc4df81210076286408a8893116e233410781e3014624a44714893837e06ec4df81211432045401d839503820e5c06d889312de24f410781e301462614494c09313e1224e0df81bb022a0e540de83971cca0adc107816112e624a40a28a2c820707040dd8f03105e2754081894311263c0449481e3126a0004051809113a53c0e44980fd13ae39944ea4f01838206fc0f6803b009a26d2449c9d5020606fc1738892820706ec0df82d5022a040c4eb41078b6a07a2081c1bb037e041c081887c9d5f037406d8cec9b2716242c28d9293b712bc42949d593ba00bc4f04883801e00544da838b072e0e541c8801b13b6220c0f681ef1e022772441c00f002a26d400c89d51106048400a800f136a00847574883801e00544da801b072a0e5c0df8883041e399400f89d69e0300541c58397072a0e4400d89db0032076c78081f513ca16bc17381e89e0327540df888302423aba77fc3c90786271a77ec31b0d313bee17f82f703d100e637f876b01c600e41d34cf7802633da69ac2cd1a6909362ca858f040e))) (q (ReplayFast.packedGroup 6 0xa7417a8d20836f041405b81c1037606c40de83910b1616141cb86a705ae22d441686ab0dba241c17a81b70ad611844a586370fca186c35f860f118e24cc46f835b053a0cec69041b7820a1a9c36e8907099e0bd435581bb037a0b5c45a8521038220b405b81b10b160e5c0db88c70a861e9c2bb87e70dc61c2431b860f0ce20de43ae8757128e00ec3c68926836f041435386dd120e133c17a86ab037606f416b88b50a4206c41c8858512021e9c3e581b70d7e190c46f47578e121b8c3ab4901820a06ec16b85410fca252a470c3910b0a1afc34e47e58b160e5c30b86368dbb1aac0dd82d7020a06f43f288e10dba14fc2a1894f0cae231a355c1bb05ae0e442c286d30d5523860dd82d7020a1a9c26689470f6b162c1cb87b48fcb06ec0e0882d0b160e5c23289470f6b172431d46dd820a06ec0de82d7116a14840e0882d0d4e06c42c583970aee1b8c384863b1e061724493894705420bc43ae46ab8d7e25522a6c5db0d3d0b5e0dd81bd0f6a231c368854d038204140a3881b0a8a1a9c05b858b072e06fc31b863b0c1e16dc3c7867111be1a6c3f287e70fd2147c53c86dd0d56241c78185c905ae232a355c1c1037a206c0d882f5099e19d43d386ab08c2374447e829d0c3623823dac1c1037a04140a3881b016e06ec2c583970c6e184c30b88e10152024c3638a048a9b06f4082814703760d741ac88c70c262382082c1bb037a04144a8854d06ba0d644638613130d15360de8105120606ec4a8858b072e18dc3c78e81067614ac30781bf112e15344d084cf05ea24040e0884b016e06c43da88c70aa219c43f387e90f4e3744230829d1336186c4c347b58b160e5c31b81c1109606ec4a881b10c26185c4c3899b053a153c23087608a9b240408281bf112e1ed4178854c920304140dd8951037a0e442c286d312011ed60828357123e1ed40df8897037a240c0e0884b0b120e540d883830f86265c2e4867c86af06ec4a881bd06ba0d5c46386591329247e0de8105120606ec4a883910b0a0cec480c6bf1d011f0e38386f5099a1d723dac1c110960a842a6cf0312e9041605b81c1037606c40de887f020a051419888310a9a15a42b984c9099a133c4b2895d12ce19cc32b88c70d521e4c6e882a10f1a24aa3c9c58903760bc4183892a8d531fa43604673837606f41a78355128a1964463454d837604140a281c110620cc443f80b7037a1534495803b05420bc43398793118d139e17882a100760e0c27386f50d511e4e0e081bb106206c42c583970c6e185c3098961015224e42308dbb06a226bc75f467390fe0bc40e081bb028a20c4150803b066206c42c583970da20d542738dd1070605b43f486f5017e15ac338860f0c6d15360dd8105028a21fc2a682f50ce515360828145037602dc0de854d069e0d544a288c70f1e25a40dd865912ce190c3da475b8afe0e5c1c5875a8f1f0e442c286be8eb71b3c14886818bc61a72309c58b072e186431b454d820a051434081c1037620c405b81b1037a0e442c58585072e1d6c14f829d125a24e430986370f1a183c30d861912ba2584463869f08ca153435e86711e0e334a3adc105028a06ec43f81c1106206c434083310eb61c141c186f50eba25743c6c58b072e173431d475d807a11943abc12b0d5305b405f468183761b54339cf0312cd14562f0859a820b06f41c88585020a1afc49044e780760a8428a812a837300cc1f24105837606f4460835310fe0ccc082891f05ea133c36981bd0382209405b81bb0362162c27385b70ce61f0c3e687e11ba20a7c14e88d911ce385c30c860f0372231a273c58b072e18ea25ac2bf0cc61222082c6a110fe16241ca81050d3619f405b81bd038220940df8f030b92233c16bc04d00762742085c5db0d3904160dd81bd118221fc05b858b072e06fc32c865711ee046407f8a2b0d8e18da05bc1bb037a0e442c281bf0cfe1af434082d70cb2195c08c80b709ce21fc08281451d02247408588f6820b06ec0df81190b0a0e4433f86bd12d225144b281050969139e0dd81bf023216141c8867f0d7a25444d1899f132a042e08584b5944e1a8c51440b78cfe15fc1c586cf0b0a0e4435e81bb036206fc27384f109d60c3435388df0da602dc0a3874b1cde253c264879f0f1e12d205bc6d3037606fc08c81c1036206f445a881b11e2240407f82ef06ae132425a8a270f261e3435487090eae1d7405b8128861b06ec0de8a7685af1a042c283910cfe1af40dd81bd05ae0c3453bc14b02921a24462430d8cfe15fc1c586cf038206f4483830d0e96051c40d84610c2e23f2186c30d0d4d241e0dd81bd12a6051c48248df837606f448348738c3223823a5c1c1037620b4230861712951a9e0dd81bd037e21cc0a3887a861b13ac27381b10b160e5c73b85b70c750b5e2c583970c7619fc2bf838b0d021b3c2c283910d7a06ec0de85b71e0a0c3418886a705ae152e48f814512cd0b5e43f81c1036206f436a82f5099e19cc3e187cd0e96374453b8e771e1205142a7854b0322209448a891d05ae0a74311866311bd3c260e081bb10620a7430c893894ef07040dd8a77028a20c4230861712c129de0e081bd104a118430b89148d4f16141c8867f0d7a06ec0de8f0712421a943538a769e0f0514295896890ff06ec0de81bf10fe051443c4e778daa0bd42678e770ce5) (q (ReplayFast.packedGroup 6 0x28bc11c8a2d0026020402a8d13009e15c42bf81990a9a06f40588435038206ec0b280b7147219c4517823d00ca02bc04b81bf10c6211c410880f0a8a0d4c29081730e261c7c07e8196833306ec0de8165016e10d40588233038228e43388a2f047228b40098081009e27bc02a8405146902c621a80af0ce206ec0de8165016e07041c883970162099c0cc83ff10aa01540278a3513de0fac1de861f10c6101621e8a3287d706641ff867107220e5c0588267016e06ec0de8165147210d442a8055146a100451885a7000a02bc2bf81c10b0a0e2c1f584050cfe1af432186cf147a16c4351859b0c3a2192202c0b7037606f40b284350ce20e441cb80b104ce06641ff885500aa28d41f58a39080a01940578097038228fc30f88210d02211a30fc67107220e5c0588267016e06ec0de8165033228e421a83ff10aa015451a84011462169c02780050afe162c2a6c4590bb6187c2a6468186a61c720ccc0af016e06ec0de816503820664422885f0d02207c3a98a3e833319c41c883970162099c05780b7037606f40b281c10b0a066427bc6bd147e0ef427b86438c861a24341884e8c872134346886a89ef02dc0dd81bd02ca28fc2c283910d7a13da2b8c58b0b0a0e741cd843089ef02bc05b81bb037a059451c8589038216140df8a3d0d46209c4098d0d096a282425480dd10cd0ef605b81bb037a059451f858507221af40578a39038215c44344199833217844704199833202c421a80770ce206ec0de8165016e28bc51a83ef0efe1b6c10f83bd09ee28ea30fc61f0b3513de2ed88e0877b09b40e081bb0c26028c4f74199816210d43388391072e099c03280af037606f40b280b7145e025c0cc81c1037a206c33f8a3904421ce43d883bd067617ba1dec1c1037a206c29081bf101615142c4858502e61c4c3ca84f508f6343450480dd095221220ccc0970a8a19fc21a8065015e02dc0cc83bd0a420cc40b984f70f2a1c4a1dec3530a8a19fc39083bd038206f41c885850c85066605787530e420662321c51f0c851c860e081bd0722161419986438d7e209a0ccc0970a8a025c1a9867f016e0664390874f0629066605b81bb037a05943388a2f012e190c0cc4753812e0d4c33f843500ca02dc290871d86621b840b946dd8e9a0c52058c43500ca02bc05b81bb037a05943388a2f012e070404588351076205c1ff83530a8a02c4290833102e619fc389871f0f2a066427b86438c2628ec2b0c6c70a9910d605780b7037606f40b28671145e28e40e083910b1616141cb89d904d208fc2b084351b9a20da2b0c1bb037a059405b80af0ce20e5c1c88269147228bc4ec823f038220d441d80b10cfe205c1988521012e15141a983e9077b13dc3cd8753062902c60e083910b0a1af451f8689107902be05b81bb037a05943388097015e02c451a856100b60ef22b0c3ff038206f41c88585072e0e2c1fd83f70bc2177435e8a3f0ac2215c5178a39038206f41c8839713b209a4034823f1052236434188da81630ffc51c81c1037a0fa42008dcd146200540588082815f06ec0de8165016e28e43388a2f012e07040578233047208fc51689d900260204058c04f077902be05b81bb037a05943388a2f012e07042c58585015e02c451a84351d16190c4f746a19ce21da2058c1bb037a059405b8a390ce2025c51783bd01621e321dec08f13dd049651885890b160ef4085c3df006102c602d81c103760b5a057c0b7037606f40b28671145e025c51c89b103620e441cb81bf0d42276413488d5110e26044bc85210a8a0d4c198810b146a1b7433f8e9909ee27bc3cd8797015e02c438e8dd10ebe04940b846dd8722161435e8a3f0d12260a085c6dd02161e3610f86ab8d561ce236ec3ed0eea1aae3d885ec8d4328bc0e081bd07220e5c045826710aa013c02a89ef1d1628d2340c1c10722161433f86890d7a2182338c1bd0b0a06ec0b280b707221afc51e86810c7a28fa321c04f101a10e416b8dea8c2710fc13a8dea836f06dc344868512d506de4ab8950821709b40e081bb087206da04bc0b7037606f40b281c10722162c2c28397012e1af451f8637021625a44aa88330d1a25b430986170d4206dc49d410b8376025c05b81bd02ca28fc2b88a38812f190c04b867102161a860dd86170f1e258a338c58b072e18da321c58b072e19c204bc0b7037606f40b2858b072e190c04b86718a9a18da04bc439038206ec30980a913de1e3c4198097127506de05481b68c87162c1cb810b0c6d0bce027880c82171a8408542d784da028a0dbc09713dd04160d88d3c816f04140db8149029606ec0de858b072e18dc05b85430a82231c30b88ba816f04140db814b0292190c16b81bb037a162c1cb86370c761e3c46283330a3e1b4c2db81c1102a06fc43680b703621e9c2bb879f0fba1cdc38487710d5a0bcc45b803d079a0e8433888c31e06013408589d08ce306ec0df81bd10da16242c282f50c9a04ac6b088bc85e7190c0dd81bd0b160e5c31d878f118a16dc0e08815037e21b41ca83910f6a1e3446188ab05ea193c01d82a105e622c409581c301b20b4a321c1bb037e06f443684cd099e22dc3da88c285af06dc0dd8105029605240de858b072e18dc3c788c506661b4c30781c1102a06fc43680b7036215ac2308465117622dc3f2861b0f6a231c45788c306aa) (ReplayFast.packedGroup 6 0x20940cc80970bd216240d885750ade118c2308e8d122a180c2ff85b3067202ec35787df1ba20bc417782f5119e23dc2a585cb05f902ee0cc857f037606f41c5867f0d0a02e646386170d9d02c60cc80970bd207040dd80b110fe0514418817303a202ec1bb83110ce6152c26782450b663c1c3b187d90fb61c1436f826f025604a40b68025017109be0cc80b1028a06ec0e0883110fe05cc0e880bb06ee025c2f48311048a3c1c2d987630fba1f0c4ae835112720d3c4a28033007624ac2e68ee6848b0664058814502e6074405d81bb037a0d54463835112720c3c04b81bb0fe60704418857f037a162c1cb838b0bfe17e430c860112be022c31c86cf00d216b468c89de83a307040dd8199016205144188097037a1b4c4b485ff0c02257c0458069135905ce0e081bb033202c40a28831012e15fc0de838b053e0a7449689390be618040b981b78c321a743674173838206ec0cc80b1028a20c404b81bd053e24b4301895f00d218042d985fd0be60a7449c87f30d3606dc4f48d7b02e6166a05dc1bb033202c40a2833110fe06c40de83910b0a02ec2b484c9099e13344b2854b12ba195c3c988c71ba21aa433f86bb1d4d02ee0dd81990162051443f80970bd206f405d82ef05ea25142a58659118e06d42d98f071d4e1d8c3e987e10d82152432e8964836b025c1c88585032b250c35d40bb838206ec0cc80b1028a20c4198887f012e06c40de86e51ba21d641c187430f021f7c67c87c3032a139c05d81b50ec23c1c29485ff1d1906d60cc80b1028a06ec495895d038220c419880970bd2162c1cb85670b9a18e40da85b30d5e06dc30b86191b7625820dac1c103760664058814510620cc443f80970bd206f430085ff125a257c03382451b3e3abc20840bb836202c41988759032a1b9436f81c1037606640a28831012e06f405d806700d224b43018e8c832b07040dd8199016205144188331012e17a40de84631d1a17fc30185b3125a019c3a040b1837625444018199012e15fc0de858b072e0e2c058835d06b2231c4c386190c721b3c093c5ad1a2d02c60df8897036a152c26786d5032a049c19d81c11096025c2f481b1037a162c1cb81d10b6e18e41378dd101621f7c4bd806713ce022c2ff85b30a561ac2137c1bf112e06d42a584cf0daa049c19d81c1109606ec4a88199012e17a40d881bd053e0a744bd89870c3e180c30c85b31332231c29586b108c6154472841d18daa17a43d6867513461f343008dd1053e25ea0dac1270382212c0df88970b120e5433e8d450b9225d4026803b139d06560df889705ea152c17889750b120e546a24127837e225c40180970b120e442c2819513461aec09382ef05ea13dc32d854a824f025c1c88585032a268c35d85d5037e225c4018589024e036406e899d095e12a42d182bf091205d6332859a824f0704425817512f60a7c19d81bf112e06640d881270ae615b42678d9f0a961c6c1ab8382824f025c1c88585032a268c35d85d50382212c0ba897b00ce0a7c0df8897100606642c481bb037a162c3de8997024e15bc29485251b123a344ce803300760eac4ba85c307cd049e0e0884b037e225c0ba897b0f7a265c033829f067606ec4a881990b1206c46cf8d7f0e2e1c6c01d870512ea049c183818f0a961b541c141958382212c0ba897b00ce0a7c0df8897037625440cc852b036a152c26782f5032a03643d4818f092d06560da854b0c9a2674327898b037e225c17a81950382212c0ba897b00ce0a7c19d8199012e17a42c483950722161416984af03860eac12289970f861d120dac1c1109605d44bd829f0da60cec0df8897033216241ca81b10cfa0d5c6a285c912ea265c17887c3070506560e0884b02ea25ec03381bf112e16241ca81bd1332022c0ca854b0cfa35142e48f0112e906560e0884b08c605d44bd8067053e0cec0df8897037625440cc8589072a0e442c2864f0c9a133c17a898b133a065406c82d3095e070c1d085ea832b14ac36987a9032a06d20bac33b0382212c0df8897037625440cc80970b120e541c8861f0b661b4c29580b106fe0a844ba8d450c06152c4cc864f099e118c034898b039a0b4c06c8175036a1c5c0c88705024d02c630f85b30a56070442581bb12a2025c2f4857f0b16180c4cc846300d202c436f87810176103c0468093012a0fa44c3899b0c361162058c1c11096025c30f85b30c06266403485f30bfa1b4c19d81bf112e200c2c4839503620e442c58585072e1c646d08d8d01b203744c582d3133a09440e681d104c212bc25489df12ea0ecc05882f10b7e2774372826f130d187e30080968677025c19b833b12f618044d1461d837a07044128097053e180446c46058ba634222a5c1990a9626822d9c199037606f4477454d84a208aa2a5c1bb037a152a27bc199037606f44ca8941028e23c225ac3dd008d10d604b85d50d3a16d4202c5d50c090fae2d58ddc833306ec0de8165012e066451e85d5072a0e441cb838b0c7e1a7c25a8a36877b174c714423d889e222a0ccc1bb037a05943624197872e0e2c14785b3052905ce2c583970716185431c85af052102de2678de881630e7c77240af8bae015421183fa812f06ec0de816503820e442c280b7147219c451780af016208e451684f70b1616140de8435038202c4119808b0376059405b8a390ce2)))) (q (q (ReplayFast.packedGroup 6 0x23ec2ff88df0c060ce401d82a10bd202dc357818f0fb21c140944173837a147c28e88df0bfe23ea05ac03b054202d4080c5770dc602f205bc1c1037a206c2f481b10ade118c47d86030bfe0ce446f8dd10fbe1aba059c095033202c435382f5099e025c2c481c1037606f42c2882d116a14840598927007602dc4638173028a118c4a486030bfe24b434d833700ce27a43d58d7f085a35844a640b7837602cc49381c1105a02540588199012e15fc1c580b708c61d2c4a486cf0be217fc34e40b78d4e06ec0e0882d00760a840de88b50a421fc417a84cf0daa17a40d883910b0a1d5c3ef857709d615043b1894b11be1aec09380ba816706ec3f881c1105a066404b81bd0b160e5c05b829f053a24b449986031292118c0b980b30c3218e205bc0b1037606f445a8521038220b404a81990d4e0bd426786d5012e17a40d880b7118e150c08089470b9a05140b9846308c225244a586030bfe3aa449688df12660cdc357835b1c6905ce0cc80b1037606f446381450a8622d429080950d4e133c36a80970bd206c41c885850f4e1f743b1819511bd05161c885850cfe1aec74d4101807a11943ab8576816f02c40dd81bd116a14843f8809503321a9c17a84cf0daa025c05b80b3037606f445a81c1105a16240d8858b072e18e43a585770dc61c243ab875d020102de0dd80b1012e15044a580b7017504060dc89468177162c1cb86170c7102de0dd87f1016715fc1c586270b82345c3674095816206642c48395037602540a3814912a635140588199012a051c0dd8149124e06640588095029206fc0dd814710f60704416803b0542254c3f880970b120e540de867d0b5a02cc05b80bf00ca019c034892d129217dc40e40b78376070441683950b1219f405985b7037e21ec01d82f10b0a1bc438287710f3a25342e48947099a0f346b6812a816711942e48946812b02c40cc80970b120e540e081bd016e19f405980bb0d4e206c04a810108ca172447c4101838206f440d88cb00760a8408080bc812b07040de881b037622d41ca85890cfa023404a88fd0afe162c313845a820307040de881b119600ec17881bb116a15141ca85890cfa16dc0d88585037e1bc437187050ee2172402688f9135613341e6857702560e8428d80d9095e23fa05dc3950b1202c433e85b70332025c0e081bb037a0e440df814b102a21b445582f1054200ec2e48627009a22dc4e689cf099a119405d873703f607e40e18101017a1bc4382812b01b20b0c16988b08203076c0dd81bd072e0e2c0468277052e22ba05dc1bd038206ec40a8465037e21b4266857f0b161bd43aa80bd07960234220845b117502de0dd81bd120e052c46140b38b120e540de80b31a8a2412059c0b1033216241ca81bb037a052c6a288c2816316241ca81c1037a02c441280b70542233c0598d450a9502ce04b80b1016e06f40e0882501660a7c46c85fd0be60dfc0dd88c1037e21e43f784cf017604a407f810111ee05d448e40bb816202dc30e85b3037a0704412829f11b2025c30189110a4e118c1be8381037623042f481b10e061c143ea879f0d5e153c05d8914816b06340c986f3025102ce0de81c1104a0a84467829d11ce0a7c46c81bf10f20e542c58397006600f405a80b31216173410c82170c72098414589d2816f025c0de80b10fde02dc0a2808d037623040e088250126239c04a8915036a15fc2c583970716188c6a686cf052a116420285d51c7e0fea0a2c0b7072216140a2867f0d7505160df81bd016221e405b81c1104a051401d88cf007a242c01987ef012e16242c5816f0baa170c1f2416f8722161435d4145837a07040588825028a02f437787e10dea240c0dd88c106a606fc43c819902de152c6c380ff0202064447b891d0d82198c463416f816e06f40588903037623041a987ef012e06c40b781d107060cbc46c85f50c0e05cc0da41d1837a02c43f78199012e06ec36889b3118e17542fc81738caa166a0b7c1bf037a02c443c82ef11ee19640da40b7828a06f40588903033206ec46083530382209405b856702e60744463824504de02f40b786ee84df06fc0de8879038200d44124245837a02c40dd88c10382209404988e7011a06640e888c7016e05cc2b389030b660ccc3698353037e21e43f780970b120e540d8839707161b043f48dd105e20bbc17a88cf11ee152c0f1867d077a0a5a0e8c1bd037606642d980b70a4e3a3405888c1038220943f7857f0716091448a81d10126239c311875b086a1b3a0e8c0b1037a16cc05b8523122e06ec0cc85271d1a159c48183330da605144608353037e21e40e0882503620742122c1bd016216cc05b8523122e06ec0cc85271d1a159c48183330da605144608353037e21e40e08825036202540e8c72511ee19642a582f50dca1b7c05e8033007a34c448541738b6606ec0de80b1118207044128903033215fc1c5867f06261a1435280bb118e245436780951406297c14480a8816f06f405889030b660ccc3698145037623041a981bf10f207044128199036205cc34288c70176245404a854f0e4a02dc47b86590a9502ee0de85b3016202ec4814173837a02c448183330da606ec4608353037e21e40cc80970bd206c435787d30fbe1f846e882ef05ea23dc2a58659118e15443604145837a02c448181bb11820d4c0df88790382) (q (ReplayFast.packedGroup 6 0x199a303c3ff08b9180606084e68bff2f142ce8bc28bf3315c2ce8c528bef1034274c4e919b917d6375872e8be3304c2d18c048bd708fc03a45cb847e08822e4cdef00e9171e1208d588b8b158c0d545c183e228322dfc2c3110516ce1208d488aef0abc31d457595ea167457b4573881a37022b7cc1d04822baa2b6c21703a515ae0168b8a8ad300bc2b3c0231545153e11c895a8a9b030404042cf840e0b3c0e9454b823e038a2a4c1ed0089151631f8bf486fb0df42f6445988f611622a1c63f16fd14fe31f8bb68a5732dc2ce8cba8a5318fc56345278c7e303a292c63f1949148631f8bbc8a3f0ca4117451d8c7e2a6228dc63f17f904ae095804889ef15e42c1845289d70b0c24a80e309d33b841d444e782760112266ccb10c7a32ba264c2a7073112b6173866c895718fc64744a7891a123c5bf449786da06aa231cb470c7e2d1222ccb310c7e2cba21acb350c7e2cda09dc13b027a137c024442f89a2129a210c5790b02131220bc081010a14ec0c244118732171c2c484c4881f10bc2c6440582ee03d21fec591063e0afc1b3823087a70c5c1a2822e879b0d1413343cb8602135c09f43ab837a0704040438389a212ba1c0c34505a50dfe0e585ef06fb1e94395437985d2354a1bbc3671c410dd63638e0283030604044415982b20dd2177c41705dd0dd61a0818486871a3c1a186ba86b70ff449e8ea486b315e42bd84ae86af160c2c384ae86ab1b1c34b435385f604f21a5c0830696021219dc485067612221a7c1bf037a03ca19dc52d095d0ce629886b684c7098c12d8398866f0b9c15d43358a5a14d41fd432f80aa111420b83f886230ca415e430f8b2635ca186c509036e0c2644a83fc860f0c9c15e42f1895a160425542ef88421632150c0f31a1e03ea14fc7a50ed10a56124827d04590936006824c850301446f84277802a214a137c0611da9091617c8ef082070154081424380123a2210ac5d90a99084e295876683f7175c4b941f9842a0e4c10941d187a6224a0dcc0111ce906de2f08ea0836b08fc10f41ad80b20a020b4c32702d102fe2f280be81671694059409786ca025a0ccc4db13a906562d28cf683270dc40d6418f80ba3ab20bac309119105ce23c85c482df168c6fd414b8bca39a20a3c5a71c8505161e483a682570c1409e40bf80c20fea05dc317113d02e617482ba816f14c435d40b585460a3a059c01304c20752058c5950b1e104c1d9846907f1025e34985570d9d02562da866c807b15fc0dd81bd0716025c0cc80b1007a05240a580b7118e02d405985411176025430b86cf0baa1a7204ac1bb037a066405b88c7016200f40a58149012e02d4059853f117e197c274856b0ace02540df886d05ea070440a87ed0daa17a40d8816f0baa10142cd88b90c0e24b4045806b13c6103c736878513be0c3c05f40b58722161433f86bb061902ce0dd81bd033202dc4638095016200f40a481bf029621b426781c1102a1b5404b85e90afe06c41c580b306ea0d3c1a888b3115e02e405a88c50d5e1f743d38463117217c40db40b5812e025436a8199016200f40a4814b037606fc0de886d099e02cc1ba80b7118e0d3c4598351115e02e405a8747061e0de40e088150bd217fc45c80bb0c0224b205dc06b048502e60dd81bd0fda0e442c2851f0a3a231445c80b90c42101435d40b98afe0e2c3678661080902ce0dd81bd03320254058803d029206fc0a5886d099e1b5404b80bb017224b419780b50a3e147405988c4816b1f7c2f481bb036206f42bb86af016a231205cc1bd038206ec40a81b1025602e42bb412b837606f409540bb812a0664058803d029206ec0df81bd029621b417a81c1102a1b5404b81b1017e24b405d812b8a3e1474462860b117102ee0cc81bd037602c401e814b0362025436a8149038220540df886d05ea02fc49680970176180446241058b6a084205fc32f053e374205dc095033202c401e8149037606fc0de814b10da0bd426781c1102a1b5404b85e903620ccc3578dd10fba0a7c3d3892d0173118c30188b8816f02540cc80b1007a05240dd81bf037a052c43682f5099e070440a86d5012e17a40d8868d0a860d5405b88c50a3e0ccc35787dd0fbe1e9c6e88463053e22e4301892c816f00f40588199029206ec0de814b012e02dc28e80b2816f025c0cc80b1007a05240a580b506aa150c3468095037606fc0de886d099e1b5408240b5837a07040dd881508c602ce2ff88b8807b07040de80b1033202cc0a3881b0a8a025435382f5099e1b5404b85e90afe06ec0d8838b02e602d446580b70aee1e843d386e30e121e043ee803d11a60a7c05d88fb0bfe02e446f83390cfe1a0c3b088c706b221cc367403d82e607040de881b0d4e0bd426785e9072a0e441cb860111be0cd447481cd05a603640958033007a08642e688f8817707040de881b0b12162c14f806b017e1044019803d074223e42e683e6817305cc2f481bd0c0617fc19c86af11bd02de05881990166051c0de80b51196070440d80950d4e0bd436a80970376118c230846511f623f447c86030b9a234c05d829f118e0d740a280b6816b025c0cc80b1028e05cc0e081bd1036151404a86a705ea133c36a857f037606c41c580b508c6118447d88fd0bfe237c0ba867f0d0602e20bac147037a070440d81b10d4e15140b980b508c6) (ReplayFast.packedGroup 6 0x7040de81bf0c1227fc3e380f50916083c2a4872f008e1dac1e283a68f8f29d42c48395038206ec1c88585095e0b4c50986bd8586125449f808f108518261198397072209940e282670b3a000402781ef0b120e540e081bd0b1606fc304848b01ea0b4c35e87c707ce01140f681c70e561d9e663876704411f1e1ca839105a6162433e81c1072e06fc02382190e6200744e74731892a26e40fa83c912de19444bb46bd940612544f5460984660e5c1c88265038a099c2ce8001009e07bc0e081bf0a92011c30489b703ea0f246ba4609800208cc0e283970722099c2ce8265009e18240f745498b1207042c581bf077e0f9c2a48d748c1316240e0858b037e0f7402383c51aea07d43f641ef93e2009c0f78e65148107be0128a18838b01dc1cb839104ca071402781ef13ed083e2c4858503961f8425741ef804e292c0128e65143d07160e081bd010600244e2802314c501fe2bf85850a2e0a0203bc39707220994133823307fe07cc03f8077085a290c10789c50c12292c0f78a650d7a0c2c01e82bd09ca0b041f78e7903891af65318a5514ca07040dd8cd5087210f405289f68c1307cc1cb839104ce0994216807f041e27147328608841f16240e0858b037e083c0238201808a08041ee460983e60e441cb826704ca10b400f8a1e861f009c0128a1a844f352424a873083e707cc3ee87c70bca0e74113859a83e70e842c585850fba3b740f987c700c20e441cb8609061e09aa113c22703e60e842c585850fba3b741ca83970b5a08443c542278742162c2c287dd1dba0e441cb81f30f8e0e740308007001209ac3048391072e0e740308007001209ac2da8e5883e71f743e3839d0742162c2c28edd04660ffc0e081bb07220e5c3f3826b0c12089c0f981ad0fd207040dd81ad1cb216bc1e28d77074a07d43b486e90fdd07ce0f98021148107ce11981f30d7a008452941f3879207cc6bb47ef93ca36d44ff42278f8e089c1f987dd0f8e01840e081bb0fde06b43f689b68fdf07040dd89c1004e02944db47ed8052271a3f4c01d13e11f9e3e387dd00c20e746b247e593f2009451047e185820d3a3e3c7dd0742162c2c28e5d0861089e3ee803d044e0e746b287dd007a089c11283a10b16161476e8391072e09ac30487c683e707d40f98a408f8f1f1c1ce81bb0afe07042c580a30c0a116a3efc57f0b1616ac22d47dd8ae20e5c1c8860304d1026e0e081bb01350a0601e85890afe06ec1c8858b07160a023ecca51005628922b8c7d900ee09842b88d64878b3bfc4e583c514e10a06140832c813725643ee8841013620ba3eec1c1037621423ecc391072e180c133428b8afe07040dd858b0146029414584528dcb168437247d586ca0cb2254c53509511f3616282ba8f1f169c00d82030f1e01323e5c40319a104f63da813c8d731ae435f84fb0a6e121a3e1c4db09091ef60f482a503d51ed626b84dd09090a1e26e82868f5b13544ea47ab89a60f723d4c5a11ad51e9e26885370b191e9602880550a2d1e861ce8d628f3f0ee4221479d8b4a07523cdc2a5008913261b384c88dbb1b743e947978b4e075237cc1551c8d053637c814c8f271ba437d478f855a0752077c2b70912121c077816502ce015c75a475f868e3b3a177c2fb0ebd060602a83ab0b1a0bbc0c0478585ee34e21bbc2f70a3e0ddc67f43d38b22014c1e98a108f030b7416382ba8ee30aec15e82f91a75061e07980f90a72061a3b3c30b05791d8e31f8cc28ec3097c699475f89ae360a143c0e9027909f6143827c8ebb0e0c243475b897a1222352c2b303a913c62788c5117a213cc62044f18d4a13c42768bce8d4b1a945eb435b866a0d6a3acc0610bca08b23abc2c50eab0b7415d475385d219ba3a7c4c105d204723a5c2e70b6a19ba248c74b185230bc2488b608e971d2c70e8b648e9712542478c4e8e8f0b6c18081148e8b05841b482be8b8b028c2e280a68c7311e431c47438a720612114c32700ba08a2184c59506120fea1adc4d106b50d562ed83548e3f1c7c695474188060fba392c17701051c860bb81628e3f0edc6d9848684e309c413a8c4c8e3b167428a471b841634d2075c07d01d63b42126c203049914561ce8514861b178418642778b6e09da167c017059d147e2f1851e852b014c14a463380be18ca197c5dd065d1c6600480c100911c5e0bb816084fb09f41cc4713800a3462384c43707ed1c0e3818b5d001a2a3a381c01700162a6a37ac0610b220a24227822d13b60abc70f46f380a63712378c13f0b02061a372c20b001a075a371c059045d1b561ce8d848da7009c59046d184661832319c5e10c651b163b58daa8d831344336463788e20acc31b46bd8b5a2372358c20b01651aa627783f081ab0ac406a41ff88062bda0c6c1ff03a905460c681508d4f098422e46a589de311a1bec37d038d1a4e0e381dd043d1a3631f8c768d1315743674685849e0762341cefb1c411a0663e863d18f519d65e0863d177d19ce654859d195519c660785a1196d196e27786598802334232bc63f1739195603488ea885315f4218440f8852103a321c2c3092a13a620184e88c7708dc4ad46338a1e0fea311c63f17d11726120840d02da17241d446218d420ea230fc0c1010518761b3828e8c3711a41ee46198b02161c2188e9c8c2f18d431982b505660122305c66f05fa))) (q (q (ReplayFast.packedGroup 6 0x287c0e081bd1446100c20089d7144e022c0ca8255006100ee2a480dd13da03dc01a85890376162c2c2803b06ba281c257880f01b610c4219819514320b0c047893e86bb03742a4830f861e27b201dc54901ba27b401d830f869e002c40a403b81ee152401a8a1f0b1216140df8a07095e203c06d83a903e61db4393830f13ae01541d58077001228644dd82c31cc600ec446430f8a92281c07b85890b0a00d4257880f01ba27b40dd80ad061e023c3ce8eb081bb03dc2a480350b12162c2c280dd00ca0d7450384af06fe036c2198a2109c2154432740db837a06fc4c6890f01b6228a327c5490a3f18fc51244e18a9200d450f80f701ba0dfc1d4876d0e021da4374835d140e285c66e816d005e0b0c270864c86ff152401a8a1f01ee03741ae8a070b121614257880f037a0e441c58403081a01a40358a23144e23ac46b82c31432094431f8a250aa23a5c680435d8a920d3c00589bb0a92008c51040f78a9200d450f81bd037e122c24a80f7140d03762a48035143e07040de89d7009e288406e81c58106037e0f983aa81bb15244eb8a1f00120dec4dd4077838206f40098cf307bd00d62a481c1037a2034503881113da00d44eb8923002a013c06f8083075628641ff842d00ee08cc1618a2705ea28ac351837e806b0af403281c5061615241ae8a2300ca147c4068a0701ba122c0e081bd037e285c66e816d19c61bf440c887109e61cb4515803506222874730820f0c9b3ac450d435d80ca147c2a4880d140e20444f6863f144a0e6c0e081bd037e016c2a88a1702da2064438803506ba001a2a8c50b078d147e2a4881113da18fc512880d140e0e441cb838b0586286415e81c50b4e006c0ec851f065a026c134850908363a6228fc39b0ded07162a489d70c7e289415e830b101a281c1c88397031e28740cd8a190b4e006c0ec809b04d2142c02f81fa8337398411b8e0081bf00540de81c11246169c0ec8cf3013503762a4863f144a2034503819b037a0af415d8485090e19740e280dd0ca2037c329892481bb06f40df88910c9a03721aec00f13750bd602c851e833715244068a070c9e06fc44681bb127e2044407863f144a0aec24286630cba264c4c7855106ba0bd4267819b0e461c1401a81288c9f152431f8a25101a281c0de8585037e0b0c50c82bd05761214243865d0f46205c06d88a70c9e22a240bc9190c9e246a3d1c68f0f45205600e89ba9027142c02f8162902315240148a20901f07040de81bf1086208c06d8810901b00641a747ef9d620c3a3f4c011069d1e76161893e8f1709443ce420f8a92083a28fc51f0fde07040dd81ad072a0e5c3c582110fd2165c46647e98a3e1fbc0e081bb035a16241ca858b072e06fc3c587e90422346400685a70969147e3f785e307220e5c3f485ad1dbe345c01f800904d6147a01fc1c1007d1fbe0e081bb0fde06b42a4880d003e286a406c0210fdd1fa61ce87e89017128424248038a9216242bf8585098a120432f88988fe70ca415f47f18a92007c51047e98afe07040dd858b014a1fa405147ef8a9226ec0e081bb035a00ac4e0410b80ca16242c5801502151fb60e081bd0012020a3f4c28908a50f1e0dd81bd078d1f9e24785c88fc3283c0b689e08fbb16ac67e47c791ae01a441c47318b4618322b8c3ff19a10dee2c4858b06f50f7e0e081bd075615c4041437b87be0dea0c6c5a103191af604d808a840316240e0858b037e08041ef46bb837a06fc2508dae8c1316bc6ee40dd91da03744474549837606fc2a441cd8a22058a04dc3e70b6a026c17381e9039a0cda1e3c05702c50f161e383c514c517ce1ff8cf0878f0f1453383c71389170e195850d007916ee00f89c68b7300bc4f943e7837606fc1f3854985d204521f3c20f149a00b450d420f805e00ac51041c58722161434786ba828b15fc1c88585071605120cbc057014505161968517007904162ea8e4a813707040de8391072e099c1328077006200540b7808300a201fc04d85a30baa0e6c2c4858b1b1e0f9204dc1c1037a0054041839b00a201fc2ea85a30b3605bc1ca8397037e0f5c08280448063071403b83970722099413382330b1207040de858b037e05140188083000a0144027807f0baa166c10784b5032e16242bf858b07ce0f1422a809b13e226dc2dd89fe841f0e5c1c8826500ee07040de803101060014133805100fe17540a28d8e83df10ec21f89f8807f06fc02385c3008900c60a28003072e0e4401882670b5a17cc2cd4031872e0e4413280110012071403282330b12162c1f3803103de00fc1e489bf139226e410782c3139d083e00081c10376072c397872b0efa331c110821f061609b401e80a309ca09dc04c83f0807f0e541cb82191396284c5248589072a06f41c88585037e12bc169803f14e905160e28077072e0e44132806504ce16241ca81c1037a162c2c281bf0b3a19f40a280830012004410c83e7095e0b4c018820f149229d44e58a13007f0b0c24a888d007e2202107c39507220b4c0de81bf079226fc4e789b90e620b0c4c785b9110107be52e83c9138505161cb839104ce07141328233072a07040dd81bd071606fc000804f03de182452f89f5028a03d450582d30d7905162ce8a5d038206fc245820f0a921cbc023876b028a270a304c233072e0e4413281c504ce1674000804f03de) (ReplayFast.packedGroup 6 0x1a601c803b0f4200e403481bb037a00ec02f816307e600c41ca81c10722029401f800d05a600ac012833713e500fe034803907e6070401d805f0376029401f403b807201a40cb81f3006216242bf858b0b0a037c21b806500aa01fc01d83ab00ee00b450789c7011e291206fc0df04ca00c42dd819700d207cc2c481c10b1606fc080800d0969037e0cb803900d2108c13289e101fa07cc1ca81c1037a0e441cb81bf148a041c084810b01be084402381030016295c50787e114e60b4c11b82c311a1042e1ca839701be0862084c10704ca00c40e081bf009a16ea083c5890b16037c1ee41038a9207040dd81ad0fc9040600687a881ff16742eb839d1b1d03f607e803081bf00e403484230bae0e742d6881c811f065c03483ff006204841bd84eb14e501fe00881808073065c04780390b0a162c034843307fe00c403f84950752007c01f876913923a1c179407f80fe00e4018801f1371023e01c8031003e273a03fc0390b0a162c0348433032e0044047804f007f051401840398b1616240e0858500d210cc00481bf032e00ec023805300a207cc01c843100fe175401f83dc80d3065c0e28068810f0e2c1c88395072e28dc31f8a3c80d3037c03486330062021c07ec02d1465021e08180fd01be01a401881c1037606c40de8397071606fc083800100b626bc0848087021603d407f89eb051e05b44118877117a243c472812302420644204840b053a0402085c5890b0a129207fc031037606f40df80f513d605b443b88bd01fe0b9c47a4087837a06fc245808701ea27aa084c5e10afe162c28483f5021236f422d410986fe00c2083c03101be01a40db8107005a29ba083c031005a18fc539410381be01a42bf858b00c2276c17a81c519fe116c4fc82830b7103f607e8281006103f603480df00aa1fb407e81c5072e015403b81c1037a022c1c8826701be17841fc808f0fda0e2c0838103078e0a4408583c50b5e1c72083c27713fe16743ef851481fb00c417a814481ef16d4082406981be0c3c17a80f7038206f404d808b0062007c01581bf14b2278c4e48a4f1d56291c11b806901fa094207bc3e7061e0a2c018801f005a03dc75589c681ef07040de80df061e0bd404d808b0062007c07b89b5138626fc201823706b903de00081c1037e080402340df806215fc0e081bb037a161406f82d701ee04240a184e1020e145c01e81250116014c01d82250146051600f8025136d049601881c1037600944e981ad00562772084c0df0212132c07b82d701be27645178053011e00ec092410981ee0b5c06f8031020e063c4ec80530076007c4de4107838206f435e89de81ef1384083814505ae03dc0e081bb035a0f9a07bc03101ee100c08440f7806204242bf85850a2e00c40dd81bf01ee07144f784f312be03f445240f781ee00c2083c4e1020e015c14583e6820f037c0c7810689c3037c1ef84cb831e00d4530864114b50f7e18783e7038206ec1c8838b035a0cb46c943c780b63b8a1a7c00b0da90c3e0188025005a27e216bca6b0c7a29a2128c30f101101a60e081bb037a24bc45680691055037e06f8197806200b453140df81be094416b81c5032e00c40168a6c832f086c0a2809b08060d741e383ed069e1dfc0cb86db1c0d0f1e0e081bb08720f7c1e380a909ca09b4674874087bf08dc01889f1003e26dc755837f805627ca1aec031037606fc44380fd125d0d3e0e081bd10b625f4033890c832f086c0a281c10376065c2bf8da8861f06f40df886f00d2221a16bc031004a1c5412880df038206ec02d82d70062088c39c8cdb04ca007c1f389c71d56291411b81cb05ce396a128c03104a20a0601689e084cb00b401842518afe086c14085850f4a00ec10fc031005a1fc44e3420f801603d20e2c0250061065636b8774821300944fd4107806200944fa40f7804a281206fc30b01b7364c1f340ad8e7a1edc2658220812708dc10f408f838206f40e2403b8012037c3f640318a9200c45144039800a000c1d540318a920e540e081bd072200c401d89d7015a00e40298cf301060eac16981f3011e287a01cc0310a9200ec4eb80ad058207040de81bf07be0154511809b01160ffc04980f5091618fc51286bb143e343450c8d7919a207b42728045007a042415b80388127152401d89d7006202b41ef804f13da0e541c882d30386024a056c395072239aa01dc5490076288c056881113da019401882c1037606f41c8858b0b0a0e5c31e863f1456289417a8d0d0d76170c50e82651432287c2198a17046e100c06e89308077152440889ed00620b0406d8a190c7a18fc5158a2505ea142450e803b00790376185895a81b73434056c031072a0e4416981c30a92288410780230c99024e2a4801d0fdd023e35d851e80770c2c31d4039820e286a01ac1bb037a204a018c5490b1206ec0de8585072e0e2c01a8a1f01ee03744f6803b0062275c2068a270072070c2d2808f03b209441a784af01b601a405688bd1d62024c14788e481b715242c48585140e12bc407408f8a9216242c28017001a281c25789bb015a203a01cc549143200e406e830e8073152401889d7007603dc01a8589037a161450384af058619544074031806a00ec01883ff0a9203dc50f81c1037a1fa402a808b140e01dc3f68233143226ec1618d4900721cba018c3ff0a92)) (q (ReplayFast.packedGroup 6 0x18e615a86388fdb0e3c14847e9824a12223f2c449020d1f861b081468b6b14bc2a98106866f1dfc36d877519b608e46c042e785d2026c26080970fbd07ae19b82e70b6a07aa3efc2bb0912121438e866f0b5a06623ecc7f303e707cc18847d180ba0c9c6e7837f045d0f2e1e584848f9b002c71147c38bc214241fa42d7907e0c4c16b407b9a0a379c1eb81010dca082c03d804d050f0c0414347bf8cae21d458f80291725120e092848280ab01546c547bd8eae1ea608181b70f4f080c0e94657873e195c5cb47a3864e13aa047c28900b208b404780a68f43013c06085c48f3f0a941b381e30521021e10583d7010d1e760bb8d288f2f04b43c14497814a125c05347858dce1d9403a83a902d623ca3c1c001008d0c7618e8698813f0e7404f845481d70da40814091868e03aa01bc037053a024405e476185ca1c523a5c57d0b0e1312396c7690e7638da391c5e107e9051600a81448e3f104c08346bb8d7638aa17ec39f1d46181417e8d028e3b0afc336866b0b62025a38ac1eb05751c3e10c82808e1314042be857907e612242eb855b0e110bf62ce865d0f860bf2344c66d0cd20d9434447058b3e0a0237ec2cb1ba51bce0bb89708daf10341208d270751036e21d80da8d87016c0de46c1893a041a35ec0190b4e1aee166857f8afe0aea34ac08319ce0212341cab10cfb18fc55a45658cda15944ea4655897604cc08d465389a61212328c37b08ae0d040c441418c5e046c0a0866c8c9f0d1c6e9464d9d8209a230ec5db0c4a0aa430e462f859a02e2304c35f06d2058212fc08b0c1a350412f45ef809e37e22e6c103036e08140ea45c3873e1f722ddc5bb193a190464b45bb8c7a18fc64c45b9992218f4647458d98d2162e31f8c7085b30b643e645898b0e1e0a091c04f033a162408181231bed1626027827f0186028a0e2c33d0389161602a81bc8aff0d7c0ec81d705f206022b2c4db0d81154609e84dd06a6350a2a4c385071e0a3a29ec40d047e17ba28fc32909d70af426482be89c3121c24284f90972041a265c40d1d71132617b814b1cda3b640a344b58d8e176c769862f1c3d12ce03081bc895b012c022847707b90e2e0b1838b02cd10ce2c784c10cd910462728cd0881f1394704440b83e207221e4c3c307922afa10cc50b04321222204c0c50105060e0c180f487970f2c07a42198b22142c02f821887e7122410cc219090d0fc60af81a90e9d0dfe15e889b028d0c1e02e8d5303e60c1a1b8c37106fd0f9e08681ae87bf0acc17c810286bb117c1ae43c586461a7c1b582be87571c440a743a7893a121a1ccc35f03010e5e0028d50872b0acc2e68ec287230044665438b86c606ba1bfc56503550dee4718d4a86ef14d42378106811f11cc047435d8a8e1e7a1adc35d06b631b41208afe86bb302c572823f17f10d6e11c8237162109c659a8271183107ae0f587bd1df60afc1a6c33d06c2040a192c241080e0df2187c499020d0c362348106861308e46f542f588ce0212179c63f17f50b7e64a84ef17c10b5e39e870f029d0a2e11b8af685072c2431f8b0685030064250803084fb14346a980ef0fad057e3a784c10136057c2444277846e072a137c5590abe1222132c5e30bbe1b3a131c12d022d097e29e834d030909661e783b284af0e7c68b41458b3e0ecc2138144806300c424242518006166a018c0310e3d09360188682847b00c42644225806209f210fc0310f4d0866018835a840300c418441f380620dda0f7c0310ec107160188784838300c420741bf80621bca0dec031061906ee0188262817700c405d41b78062095a0d8c031049906b6018825e832f00c477741918062227a0c7c0311b650636018826e830300c47594147806238820a2c0311bc104960188dfc824700c4192412180623692085c0310f7d042601886c2820f00c42c6410380620e6207ece030579037e31e8bfc81b70f0c1d38ccf07e1035e26d81750cfa0b7c08d409b85d20afa04ac05b0479023e03d80d6810f006c3cb8603028d00d612c82b30f2d00c6018802d006900e62d38e84806b00c40128039006a0e6c10f89f9001e352a03fc5a30836392400083b280ef003c36a403d887a0fb201cc3df00ee00d435d83950722021c01c82d3007a1a5406d403d80ee00d4243808707be00f4348807f0bc6026c2c8859500361f4415b8669033206341f3408780ee00d435d839b072a0e4401c82d30b4e3b941f3407f8afe162c28485e11d6e121c04a807f07ea3a6422d407f806a0eb420d88030a2901de04383df0a9216242bf858500ee01fc289803d011e1f6203fc07707be00d42f0839b0a9201fc77287d880ff15241cb839507160e4420880350bc2216401885890b1e19f4256802b14a101de1ef807f0bc200d442c8589072a19f403b854907220e5c1c58411095a0f9a03fc3df0afe1614289807f012b00d41cd83910b0a342c1aa85a30d7d01fe01e80310a9216242bf807f0056023c527407f8afe162c229803d065215242c4857f038206ec1cb838b00fe02a4148808f898a0b9c01a8589072a02543a586910c1219f203fc03109de00942a4839507220e5c1c58a01082207bc4fc84b3135101de2da83e680d310ec6e4403f8b62348a01dc4ed07dd00e615d82e707cd00d62c28039037606f401d805f02c600d42c481bf00d2129407a800b007d) (ReplayFast.packedGroup 6 0x1f560138b288f8308e420087d48e271f0411141f38e2607ca3eac3371c5e06c23c8c2bb057e037616080dc8e9f03542e989088deb0c2c04d46bd8d7a38aa132c8590b5a1bd41ca82648deb19e416946bb802e1aea04bc489090a0afc3ef8557012e1b1c72243a78912121417382e90e9e340c1d341fd8ab2098a0f2c1fd1b7e1f840f2469183d61a42371c5330a2d0d961cf83650b351a465f1802f179d17f602c87d886cb3bcc15f82658cd20d9434882650fa9151e1ac8e44883317f437a43d587aa1062263c6e30d8112de2d886c71d46136c305412b8256011a217c481085d0d76263835c8773155c33742f385e62ff20d2c1a501490d762a383b906ba1e4425b480b880e08fc0e3872f1ca61bac3be807502920fba35bc64118f10e9e1378e4486731adc19c83a68fdb0a8c148838504cd1cc62eb87308d9f202c30644e189c21404243444b86c21fb4196444586ca1b3a1fac5dd07ea1114225480b8b3a3aa2226c0191016128409083b0888f111c226407f926a01fc31a465389b2194a282c4f9074d0fee2ee83f907f61114295430f89121214282830e90af003c7114855893214aa428c01901f5212e0b682d69083003c67d46c189a21b020c6c18d09d520f6083833509c106366928317063e06040c64833820e2044215859f07c910ae00a849d0855208e1c782ab1cfd204624e889c8f4f33345bb441987a2041a186c419093a1f0c18683b28f1b116c3e147838e7a1bac666471f84e61e321bec1f106f9106620c871e8ecf154c2ad83f4884b10941e8800f1b4d1b8e1e883b28d43127427d84868c8b041c09284bf091110462e784c10916104424445bd8efe20ca2dac641168116a631f8641190912a620684a88aeb103435083a48a571404408441f883e105408344a99cbe06d2126c24d0169123659e863f167d0a5e157826884232edc2468bae83630ea46ae876905821d9a036cd2b09520eca035c2f91dce0a941b3879f04220a5c02c81b080cf019c411806b121d019e033806d10b90d4e18f810285fb164419182bf057a0dac70142a78d6616a2142c27b050a051c1a686e283df003412387a683d3043405141e7862e040a069c2391bbe072a025c52b01b6034c57b85b515be2b9c17e863f1636012c00f8a8280970b642da858f054e079c0fe804b03d21ed41a982cd1c5607bc6eb452b8b26163c2c88e4b01b614ac0f58ae2813b173c26080d7013914ae2c9858f0b22392c06d802f15c90bf606d85930b22163c58e8e4b15d1083e096820e83bf19142de40db83d614ac0ef8af715de2bec31f8af30c7a2bf406d84c1046300b456c40db8b462bb4242848905fa3adc24584e515f2036c57841df8a56077c0178575162a07c42db8591005607844258adb04da02e43c18aff10a2016415b82308f0709cc31e8b13106a2c5a2bac1f10e66336c0e482c1017215960158ada81a31e0c6ed80d1042114ae2ba80d30b3a2104587443380c20fca0efc1df0aea034c16a82bb0b1e1674219852b0aca1212295c59d098200ac56e44338a5620f20efc2d503be0aec57d843310a718fc579443395de008c53e802d15b216dc32a89d50865077e16a81df005e214658a82bf0652213e31e8b1683bf07c416a802f03be2bfc426c2bf05760c2c16081c91c9e1caa153c5931ae1012e0f381fd0095034e0178b10813b0ba4219404b8002012c022809d054e034a425c027005e2b42424c2bf0cc61a6a319c6b90692374a287c56106aa0c6c35c409180020cac3eb86330a1e02440b3475f85962852077c487057e0af40b380ef0ebd211e10c803e8a5718fc29546f98002164c16680f9057a1be407948458b26352a421c30b1c5517f62c88059051217f41164841805e00b457a85b515b920f658c859d163520ee1dd83ec8bff0c2c27545f9801220ba295c52b0bfe00bc2fc45ff8a5616d401685fe8b6b0b942da48398b2201741fe87d0906f08dc6c048358b1e209e05c82e9104d20ce3b68e328e2b005421383b08b6b163c38a44d789ae16d2418c2ff0699134e1808146898b134c262481b8712206a38bc0510e2d20be1ce8d668be7020404182330be520b618f8781020520ae11f878c9053164470248278d8e340c3d6c7ad0cd117ae203816d0bd5209637e8103058e0b6c15d4821927a0fec20f8106889b1134083444b8896041a40fc63f17a9206e15885c49033206c01588189037206c58f80211509206e01380251035207601580271645206e00e8a909033009400f8a86885710ac1d848178c7e30a240acc290c7e30ba2f8c5f10b4a326a409cc930c7e32521b1c363014518de76d86ce80f30ab403c8e408ba318dc2e843cb879603ea408c4f9020d203e2ad8454901b0a8c15384168aff15fc15e4399802e16841668e2b1a6a0aec1cc81d88f5707d40e4408f8bbe023a25ac5b109691d161558d5688cb0c843a241ef86c207ba02ac39d00a9027e2b1809e806f119401b479d80221e721f3c36907cd00d600d8034807f0e7401f474b88d21eaa394c3170e510e6617c839886ef13641bb43438a620d0a14ac5df05290e56336855d0cd103560b783950165010e23b804301a9157e08181b7040a00e226ac39b1b311086337866908421d2c2af84d5020d20262ad855d0c4911e623c87e4900711ac31247f18d8e3aea3f7c55b08a51f9605284510fc9))))) (q (q (q (ReplayFast.packedGroup 6 0x129c435888f801604b41f18825041a031c0224265805e0994253c02b0a7d09962538264910f08e406e426584ca12aa368c0211579129e44384a7005e1b44435488b80562eca368c0910f56222c277877f0b6e1b44446c02b16b1222e01780910a4b00ac5d644a781221eac44385b70a4a00bc43584ef0efe129c368c48f19a20ffc3688695809e002406088751d3a1a5404185391009129e277877f15ae013c00480c110ea0e8423d809b06160c6c17884a70be6347c402477f8e821dd43bf8cdb0db620da292c02f01221492443c5b70bfa00bc2c54881995a1c145be45b7812216dc3d5832b10fe009c0158881012216dc3d5832b0c7e026c593488181362c9239fc1f103921cfc0f043758bb60cac1ba87d690ff389c28687d71aa60cac13e884905ee0b4c35a863290f310ec354487788721aa22dbc02f0b6d218e00785a3084a1a8401884990c8916de01385b70122050c01583a71641200e2ed86c70b62200a06bc4c10b9e035c751481981220e9a3b3c46b08a9158636385db0ac21c0e34c85310d7d188e31f8cbe861310e4200830887d7176c1f545b7805e16da06ec0b901ba026a2dbc027169218fc5a840d181262c32048c0910d86034222cc5090a1d034601780d10ecd024622c80d10c4616dc0488bc888b3034431184590f2e2f22068c70301221c0c36180d10c46218a3f3c5090fab13042444703805e1e5c06887d480fb352c03e837a8c471e5c31144e3874a0ea41df848b09c5188e01787030c4502461ce80911a951f0e1838ba08f2f017c1ce8091000d1c0e23d85b6811f113c04783c68b6f00bc22c80d10b6e300406880770ce116de2db80d1073a21d4338c021153516de0688c090b6e0344338839d181a00ac3c68b8c8ce30344338802b171919c6068867100b60e740038ae5013602e418582c1198a1cf401086ff0e06123c66e46718a3e2fe22dbc0d1181203442f085b7073a363c31f86708f1b20d46854767804e2cb222cc0d108b2009c597445981a2009c22c413787b604dc121472b86460afa36cc50919e9197e3cb8d948abb157444c40d1805e147c06842a780422a2206dc011105d034643f881901b603441ad88790c7e31c4153865f00ee217a32fcc890db21d9a153c2a70b830f1c22784b4854f0e7402d8021054e170432f8ac48b83016c36c8b130f8632e2153cb0f19661f9c3c640db90f2034406d839d10ed036e1538879103203442f4851501b6168c31f8cb718e2323c11b85c100421cbc3958ac70ed6331c1a78cdf094e32fc1d483ff078d21e643c80d09033206443fc39d01a221dc43cc63f0d1d21de43a886b8c7e217e0108ac690330e7415380d10c7e345c58a8cbb0482147c638879105d21bd60158bb68d1f009c5a842a7854e1a3c28f85ad0b6231bc5898cb5046e07c40158e530dea2ed23e1c39d00ee365464687e716f91d9e02d876716091e365608d9516f11d9e1ce8c8d18c232241e382370b820ffc010872f156e1bac6ca8ccd16e51b5e0158ba88da318fc58a43f580560fd234bc021156d1a3e28f82a701a216b431f802b18e22c541fac62b046e0b0436c80b917610a9e15383f5073a21d42d8867380422b121fac3f5054f03442d685e1054e147c2c7839d10ea162c015802115262b0432f809b0db202bc211868f0da1197e561886b15810a9e01080270bf22a22068c0d1054e19cc586865f0b5a32a428f8c69046e009c2e08b490e560f1c6638cdf1959197e0688673161a0e741ff86971952197c28f8c69046e170439786eb199a2ddc6ca8e3a8d2f16b4153467381a20e7471d88750c91197e02d8649804e2d2229bc65f0d2d12ce749878c81a3034415343f58b620fd2068c5ad01a10a1e2848489090e13442f083f30002106c3b3830c81a3076c28485e107e61b0c244848709a200042c7875b0cca197c1f8830d05763bcc34b82870a6e087c35c84af083e1e043e1846901a22062153c5e1073a166c43b839d004e2d2442f82a7096616dc43b86730b3e321c65788790c56192c32486d690ef178443b84b290f71b5c3248d5c89670a9c2598ca910f20e7401386d9169208dc42fc87f161918ae11b885f039512ce25985850d8618ac0138b3a8c57009c5a58ad1046e1b62153c2a710f632b40138b49012a0f1c297839d0bc2166c2cf859d0c5621fe43a8e3a8c5718ac21b487b8bc20a9c43bc2571bba3a5c24584b30b0a1b0c1ad802715a22cec5a18b4d081a06c2153c2a710ee32b243cc51f18d121de2f0839d0b36009c5a483c7089e17ec25a42a78d860a9c1fac027169d0a9e28485151d2e3adc268887706aa1d6c1538633083e0fd243bc3ad093a0fd2439c027169521c602c82891dad21be1a482d290db08dc20181b0903f10b422e47af87fe35e2396c72d1b811eae0f5881e83bf07d439787af03be1eaa433c4fb1bfd207e433886d103e2f42436c867074e2e0c0168bcc8e8f1d1c16946e38032128467a85cf090a0f2c25e86e28aaf155c30544b7896e1212435c2390db103f619480fc8767109c1d942658172026c1748ef304c90ff6029829507a60ff4081486997d618f45f446d983e21b6466f486790ce18fc0178be890cf219c43147ad81720ba43d6875290cf0e9c432c02b005e2e1a1d3c4c1074d218e0178be490c32124244485f99ca337a42ec39b0b46344242dc0531ae5) (q (ReplayFast.packedGroup 6 0x24c65481f10b6e02440ed814704222c340d98391190e09b40fc83e107921fd2136c011025a03041f18045056620920a3c143195207c40ed8021157e0844586804f03660024060864f0466394c18582bd057e0bdc17087450376051c38c86190c363362108c23701b904de04881370f5621fc04881370f560234049826b04e61f5c6a982c105aa1cfc6544137842207c409b826d0b6e02440a185fd061109b610881f1026e09ae04685b70bfa31a2108c093012208440a183a717610846049808d1951078604881e10286024444a808d0122327a0f0c7ab011a024443f8c9e826f09cc42682d503c21ccc39a8cdb198e1c4c0e4408d8056023208fc05709aa129a046c02f0b6e17f404640e395b621d4549408d811a162c29f839b012616dc0d9809b05d21e3418580e303e221347298273046e2c4a071c093161e0fd465a40d980ae2102046c4ab026e0844071811f091e024c2db8091011a2b6c5d881f100422a4c06c87d70582152a06cc48f01b21eac2778892811b038c08f848f01b2024c2db808d01220de417480b904d61eac1608cd100420ffc13681f108162134676872f04e61df43c486a906ba11fa136cb0f0d2a2b02071c48f012616dc0488ca1175a07c41bc80b90f560b04010888319da2af40718b0a842302446338211091e024c2db8ba118d62bfc05c81f100420b042a58aae84d7139427787ab0656115a108c48f01b2024c2db809100ca100c1d48cd10eda13bc39387ab0fae09ac160840b1749038e1df80e2826f12ac1bd85550b16008408f847b012616dc13687d706f20b0456d8a931762084409b81f10f5d09b608f87810dfa2224081847b012616dc04887ab09de09b456d8a9317621e8400880c110ea07c415280490ff23bac774851284db047c3c086fd1112040c17480b9058215940f8840b109a18fc397826d158e2c543be887719b115965608b0f0016031c0968d7d009e35a412180450e963bb22aacb6f004216dc5ac8379023e2b5c5478b59009e030400482e90c9e08cc3c8411f8806095c3bf876b023d0dee049809118ce32845d6837b03e20ba4139884c86f72eb465185b1104d034e566863f1595024e0498307012621fc06940ed9a9603b41bd447d86f614e4328446f9a162ed2069c0d308de024c2db805709a911be069847d08dd13fe0158a94894f06cc135447d812634542db809300ae21042cf839b0fae1f7413582c1004211f40158a7a88fb18ac0158a9688df16dc049805701a621042378021156111be01080d30b6e024c02b88410cf90f6e23281bb0bde040a1cbc02f1c7509965868baf04ca32b20f6c02f0d2d034e01780d30126354c010802b05d22a4a09bc00b00ae05dc30f411f88fa0ea2071c2430e32047c0f680e310fa0722091c2370656100c2aa40d3805e034c04985b70246223c1cb856500161f5c02b8df302ee04dc06084ff0a0e11946948083020e04241ed439780ae0cac1cb8c8718d2100c2d543978fae223c16080331122100c2df82370efe11f46ae412381a6024c2db846f072e16dc049812300562eba1cbc5b70126048c36b85b70126048c3eb82c1094e123c0158adb1b960e5c0f6854b839233b439783bf0dfe152c12145bf80562e82253c5b701262234091cd530fae0bdc02b819d05c209ac0918dcb01820e5c3cf80a288df0194135846f094e00ac5d544a780ca09ac19580570806129c2d5c2370aab1dfc12b84e50dd6384c0b344a780562e8a237c46f00ca09ac36b446f80ca09ac3eb82c1080622342478d5d005608dc3e140d38126024401780d287b711bc38c4397818200246a987d705ee0cac02b871909ce0f6c1ec819d08ae0e5c2aa8d4e84d70cac3eb8057033a3be41a38d4e81a7034c6a942659aa61f5c17b82e10245034e174852481a321d458640938b6e17f401780d10b3e09ac2e18281012209943d585b701a607743398273004206cc5478a7f01261ce466d8e61158d034e2cf85c30736379c43a848b094e034c4408b130b7e32fa069cd0507fe0e6c43a8273005616ac2fa8b1515b60b0c43180d3162117d611b8783012516ae2cf8281074e2d62253c02b06130e9c5d0426b805e02443d585b704ca034471d859f0736341443a8c6907fe2c3411b8875161a1f746568cdf00561cf45d786eb111e1e9a12bc73d0e5e20da0e3c62d04d5034601780d10122071c1d38e3883bb008455741c781a2099471d40d181a2225c13285b7190e071c2fe8c60838f16dc1cf8875160a00cc1cf85b7038e32341de8c8b080e0cdc1f784e50a1d071e11b802b19be21ac39c8b7319b6352464740d18b6e17f404887ab112e09942db802b061216ac068839f04ae21d41ad8643038e16f44368b1081a300ac6348baf111e2ddc06880c10012129a0e3c7270db61a4a068cb0d01a2100c11b81dd199a17d40e34309812216dc44b802b06121fb41cf887510da0e9c56d47ed873e21d43d5864395fe22643218c70861316dc04887ab04ca076c6348cad175e09cc4478b7701a2013c06080090c9e08cc3c882e105b606ec3f68cab06123362327c0810c9e105a068cb0d01a2100c11b878290db21b4716877e91332e844478b6e912f02441328c9f005622561d38bac912733441ff86948cd309fc08144a78d8e16ac1748da30cd109962db84a704c92246015886b956e223c5d444a7805e) (ReplayFast.packedGroup 6 0x16944148663057510761f28e3083e31b2c0f8440f8806103c3a04413865238aa204c7810f510f96200840300950f2e0db81d4876b16c43f843b1900615da10bc6c7100618942c484550ab6182a0f8c7030d3d055e14681a70145006600c81570502169c36c81f0839312e40e441f1811a02dc33941c9824a112423a84b50761055e00c808d02ae1af429341838b4e09840598ecd006a085a06ac62701a9055e00c808d0d7a02da07dc04f084e102200cc77f08660062020c021159100661cd8041072201043bf8183003203ec371839b1a9503ee33380190efe12840c1848700821f3424285530a2e14cc07d82c104da1eac0ab802f0f4e18ec189818f80562ee20abc1c901eb00bc399404183061dfc140859f0942121424385530032055c07a8653031e01041f2858308ee145c3d2872480831dfc2508487090a060c0ab804101eb154c250801907621c5421584d7080a145a020c1570efe0a042d184a1090a167c243855300320f440c783d50a6603d402085770115055e0c1877f039207c437184a1090a057c25c815683e3060c3bf84a1090a121c2a981c900320e6c0f884fd07aa0ec41da84730cbe1b4a0f8c4a1090a121c2a985170b06104a0c1c77f03061414389841c83071dfc38785050942121c00c81830f6a14ac0f883ca883b10742268e6682af128400c8e8f09aa018c0ab8486882712842428cf5097212f408384fd00c613521e5c70f0a0a128400c85cf09c233d41e5858709aa20bc0c1846f1a8d07c61e884130761072600c839b0dee1dfc2508487090a154c14088390b3e168c272856b0bb2145c299885105821c44017878910e607c43d381c90e5e1df41f78407004e2d323d3cb170c7a2c523c4c3f110391b4e017802b0da519d601586748f07190431f802b178d1d8e3208762854f009c153477f805e1de626686978c821a5a3b0c6410c7e00bc66046818b521a02153c02f054d03f62f180fc83ff0e840ff419983320aea30fc04f0c3d1d1604887aa81e303c41364105873e0412076c58301d9101600884048e7f07ac5f941418b060502056c23f015915ae39f81eb0ad62cb21fdc1b50f9e14f21d6c39f0bba16c42cd83ad09c2161c20983fa875b12641d683fa8e7f07ac014802717dd115e42e84568d172d4c31e8b50833312140cc8308862b1a2c18a454f8a9e0aea39ac3f117711cce63987318c7a31c238ec0cd0f39153e15f82c10616153a2aec36f1d75132e2ac81ae861b12742848eb70aba0c3214fc4cb053e14f2389c59105011c461cf89a484bf10f46e440438086097a37fc40d0dfd0c762ea831c8dff09d4415417f82fe040a2e3c5c70b7919f6279867c8d9f0ffc6f640c38186105a35fc0b717f11aa62f68e7d1c6d1a6e21d87c4863b1ad418e421d843a1fea34bc63f1981181e30383ee8d2b14bc288469381820024273468581820024022467d846e212a33bc743090d190e32180b70cce07ac5f780910ce700ac1368b8c8ccf02dc30c4651871e0b4a327c1eb17d9190e05b85278a4e3022319c4f30e821c44670461d89b6199a1e7c39f1b0909662138258828b12f41e781448bb3018426a42558bb209522d7c5af0ec101f61cf8d8500fa1872315c39f1add01f61cf850b00fa238a30ec39f0a16024c243407d80fa05f44508d9d0976111a2a2c3211a590f3e1e786c0861f12f418740b78a8a02dc0f5826d04d5174625e81068a8b15140f5802f17e515160f5802f0a8915ae014802f165501b62d6859f001e0f5c68285d10cee01b2135c02f0ad502de1f481eb083d01fe03f82af071e02dc135447f88fe0afa211c4990fd1095612a8d7a81e30e741f885cf0172016c07842559c9a108c72a80af04aa186e1a186ce8937126c27040df81be2ffa2fac6411821107e2fa841f005e301a20fc5f5083e024430ccc110c7a303a20fc02f0be90fe62eb805b088e107c1fc45f597e217d430d86c30c310b9e26082e70911186e2a28bf28c332fdc31e8bf48beb2fbc0148b2a82f3002c0bc80fa8b572fd42d28c5683ff386c0ff458b86ae121a2b2c3930521155627983131b85152e11f824117d9125e06484968a8f004c342453f84061de2205c7410806335a082c1050b2a102a298c50b00be0fca289cc790c7a31da263ce93020d129e15f8eb502c911fe15d8ef308fb0b4c1c3832c88f312242a3848488df0e3409f44578d7e1a6a219c5a7050110be12781868837318c31e8c6482d30c9c02e892902d21ca477b440b8a1a389c1958d530cc61a7a082c87f1c4e04141f043f59c4e0f86286832b0c6621221e4c00f098d0c3624c830c826f1b1c09b42b18562208a1d3c31710590dee152881a86730e3c40640ed8af203b2143c5a3050d078e319833880d7078c035407f9d8601fa1aec5d710410c2638e848885ab14b4217426d82be0e9a135c41b0e6109961cf800683f3179421941e188d2203a0acc2a51061027e236809e828f14cc0ac408d838602320a0c58708f104de2d8861c82470ba40a0411f9aaa1f441b38dce81db14c410f848681c700ac0178b8c811b00ac046409381da11f2046c02f03c204dc046809110fe1eac2db85fd073e024c08f8bb1174207c4091802101c5048e1cf886d10162ea45d985a308dd047e43f8818811b04dc0f0826b011a16dc0488baf028e1eac02b811f04ca048c6434147811a))) (q (ReplayFast.packedGroup 6 0x13942a087690912121c1f28cc706ae134428c80ed1d2621a433f884909ea0c2c3cc87950442172c67782230f0e1f4c119823b04e6110c08086af08be0f744d340718082003401c8063005e01c46478b7f162a038466082a1194a1b0c34742a1801a018c5bf8039162a03846608e1900562edc12e8235054232ea11ac5bd0dda17aa070c3130c66329436a868e80e3018c017804105fa38641fa8071001a018c015805516b101c6038802b004e003407086c300aa2c82070c055175901c6170849500c600cc1e4816d080613a43e580270752376401582c109ca1da43b682bb09120f9437487010cba3a4c666807101c2244c11a84611b0d0f2600680390056015456d42fd805e018c17e83618c7a2e0217ec041005e0b8417e8027001a0d8436a868a86c318f465342fd892a003417e87cb09e600ac02a8bb885fb00e442742e1801a00ac02a8ba8854316942bf82c5049f040c0d6853e832f06642d282fd1c3200343ab80d7096e12f42878103027a13ec101819683330e7c685412395861ba42f54041808200bc010812283070b9c5ac4123873e048c06a839f0f1a38e2091c02b05ce2a4a06ac5a10fb90106017885f0c7a010203dc2e7098216c4091405584da0f3c1f840398026389400980390b4e15fc16282c900620e7c1508875072206a403d8054819f0c8c430407b85c2047425f83c880ab00e415085a7002615fc16482c5072200c403d819880a7004c06a8182807301540098063054200e41e9824f00a60b243ec841707ea11e40678089097212f4263403984da00e401785be84bb0b843954039802620bc01c41cf86c20e4201cc2a10072018c3ab826d027a09743ab80131c3222243d483910206115c0e780cd08de194c026446f80261ea41c881cf095909761cf825d0541115e00985a10afe0b142e643f59a3e19da16ac2d50c3a12ba186c02b06190f963ae848887af0c8444240c3809e004c0db80c302050516136830c8073004c2d38031102215fc24c82c9058a05141eb803907220c8c15f836b07660f142ca845687672044281812507aa0eca1ebc0130b4e15fc16282c9006212642af80d504b20c8c35c812510921fa201cc145111205140ed801303060fd42d3857f05920b1401884991022018c08181b700720ac421381250eb620ca0a2c0130b4e15fc16282c900620514150839103330b8c0cc84bd07930f2421386c08723040c0db853e869f16c417186cd1d750c365dc863d176d0a861cf82a0828b1d3c00985a70afe0b1416480310436157c42c81450bcd0b3e653863d194905160a282e30d9a1f7a150ce11054d0a1e006820b0c9a0402131c23f080e1c7a0f7c00d0da9021e04381ee8277003410581010dca3b042318dad060204ea0f7c00d041604041eb8ec11b5a0122036c08700d9079e1ff8ccc837b0a1c1868e9682ab0a3433440f3800206f2031ce2b059a0aec1af80f300c624a40f782cf03cd018e07983e500c60e7c0aa825d90ea00bc0fec0270d15055607983e50d761694031839f005e1e9c39980270d160d3c6ca87cd0df221a4096818f0c7a32942aa8cba81e738ac16682bb002e055449483d301e5055671582cd05760d7c35d85a100c6076c0aa825d0721055603183e50d7638ac16682bb06be076c00b85a1048a07f4196839f0172055415041fd871e0cfc2b64079880601e20aec39f1b2a1f5426081fd02ba098a231c1d51d8236b402241fd8faa173c26081fd1c8910be1cf8d08885718f463c441d88022c42209c4030821061e017864881e70c5c0c382fb05d203ca1e9c547049e014c1e985910b42074c74a822d05760be43d48ee681e703cc0c342cf802e0e3409a842f059d10262bd85530aad0f96031862f0f06018c317867487230a0c196425d802e0e3c1c682d104ba15b216fc02f0da10a0e2c980171a5d034e00b82d1131101e618984f319e1018e03180790a1210ac75b407980c6147c031802f00f20a0c1a78e3b0042034a141c079004e38ac19186fd00420a0a03cc01700c61b5400b86bb0b4a0b341c88027005e01e4715830b16a218fc5698b55081a0b7a1c8c06300421a0c1a782ef804e1232141c2cd002e0a0c2048a8a85070b3400b863f08122a32079c6f1054101e603186bb0b26005c00c8027000e016c2314063882600bc35d85a5002e018c16686fd05fa00843de86bb004e164c1c88a8880c7018c141802f0d76169400b82cd0dfa38ac13e82fd0576061c18582450206008403c812d0406074c11985250b7e088439e876b0efa107203ccabd14fe2b0c55782ef1c16370a031c02f0d76169400b801900c60b3437e8e2b064600840698abf0f520b3c69b82070ee603cc29c8079094a136402640d3859a38ac19186fd002e18fc2048ac680c70a0c01786bb0b4a164c00b82cd0dfa38ac15d87d7030e0c2c19182450206008406983e50056001c031846f025a080c6cd81d3077e08cc1d28769198e1cec11083ef174613bc5c2446f8a522b3c5588a8105bf08fc2e587850e71034e00b82cd0fae008437e818701a604b4015852117750a0e0178019050609b436b4283802e006416686fd1c560c8c141802105be18fc2048ab885bf0b3400b840915750a0e00c86bb102638ac18582cd0fae00bc0e18283190e18fc16f8c631b8617c2207c76b0efa103a226c5d10fd110ae43386bb059a) (q (ReplayFast.packedGroup 6 0x40c0dd871c816302c40178027000615ac046868a83db023434b41a5811a1d8a09ec5f302d6053c16b870d04661dec30340b1816204f40f681a483f73bcc15f811d1b8e069c19641f384ce0f3468d41ed811a16ea0d2c13d0162000c601863f0006301209ec13d00ee000c0488019043627f40cbc0b90136065c0f6407f8736168c0fd80ff0c0a01fa0ccc641197904f60d980190436000c0cc813d011a069405c809b03db0cf423e41a5811a0064017802b10ca063c5d68adb0cfa2d620ccc019000603644fe81978172026c0ce833d0e8d064602d83f909f20d72064c10701921f92071c00301c502c60c881970332069417380b0834b000c02d839f1b2a024410d884708fe0ba40584199832207b40cbc05b032e003c132419780b60eb417389fc8323065c0b7c08d027b000c32140bf93b602fc27c8446827706dc29f8290821701440608451034903be666879319b903562d381bc80a70e7c708404380a6169c00980b304c21d3c216816f0baa010a029c261103e014a035c04f0a99000e0358003004208a2068c5a500f6097470c81f280730b1412282ba8043169403d8e19111207ca001c021073a01ac2f08d910452003430b806b000600841ce878d0b821b4a010c06b00420ca404d85fd0da500860108039027901b600983ca80c7082c2d086930275008606a82a700c601ac068802101de000c01c806d020208cc37282c90b4201ec105800d01aa042c04d825d06160e441108dad0e7a012437583bf005e0644139863f191e2c542548cba83232c4c5f38b7d0bd632e2085c5a100f6082c00680630da6180409d40ef8dca0b242d0807b06f222241c8813a8043008406ac06b111203bc06886e50202168403d81b7055e042a001c5a101aa176c3638003047a380c0388e19064618b408141878d1a31d2068c03901a204f6017858c81a3034415380d100c604f40178542827b082409e822901a2061c2d3802f0056188c13984ab0322026c18582230c7e1cf43628cba8323123c31f8b890cb62f120c3c00d00d60de442286d281a300e41238229027a08242c98039005e061c11580d08043008410a413d80d638642b0832303320aec16e8103027a080c00681d305460ec209ec06b0412164c3c6819100d608242c9878d007204f20f8c32303e108261048229001a15fa0c8c021032108f6001857e841301ac16482c504520a8410441f18bb607c2104c263041208f411482c5059201ac12781030a7e08cc346863f1602320463f8c7105bf101c3544263841208f413182a78c7e00bc65242638c7e00bc58a8cbf04c632ea0ccc2c5033108f611482c5059201ac11e82a18722093e19182e30d923aec2ca8e02847b00e411e802f18d108f61048039047a091e0178c9e847b00e40178b0d045732b41318caa845300840778215805e14a2104c2c5059201ac0ccc561056e0ed20c8c02b0a39052e39487590296091c1a940eb864e355444d80ea80bb0c9c02e8166831f00bc0c74169805e009c5a9413d804213fa091c6870b9503be01c8396816300bc36b406b8ec201aa03dc2c51d9101c62d082c50412075a035c03900d600bc658406b807218f40178cae80831adc63a403980c600e4035807100be0104193816911361d441378103048e08a40c8815f035d017e1958e3d0a1a389c0778ecf02450106035803900c600bc09e80410a62142c02f85d7090e1c2405881991c710106017804100d601ec2d28071001a15fc16283d703e71694127404180d6057c0318039005e04f42dc82cf0082121c27281f30dea12541b0404180c600e4017813d008216e4167806b091607cc272819980e20f5c3ab81030406154400681990b4204ea0f9ccd10f9610720ccc48909a212b209ec5a7003601ac0318031005e057c2a88e3900e2169c00d857f058a0f5c0818031093a1e3c1e8830f07a9048e02b84a68163142c24385310bba017c03e83e506ae3a4c22d83f680e30b2450a406b873e01c42d3801b0afe0b2416280b100d601c400d85a7016206f40178123005609b45c3412380e202c401a803900e2006c2d380b1037a00bc031819902462dbc56b8b7516f6098c5be4123805e01c400d80390b4e02c40de857f058200c424580630246006c2d3857f058a0b24018849d111209b4081813d0f1e0f54281875a833301c42d381990161048e10a8cdd00420b7c37d8123155d02c601780710036169c0f980b101f907ce01780710036169c2bf82c10062122c01c806303e62fa46388cc116fe2c541898ce3004e13cc5a886d5194907ce01780710b4e065c01f82e7005618f45dc4197805e03f6136830c816302c4018406b86521fcc0f9819700d6198407e40358036169c2bf82c50592222401a8102816301840fc88dd01622152043c5a7010d01c6038839f00c60a8470c85e30fb20ca43f985fd06220004162819700d603f41b58103048e08ac152823d00aa139c15342a1805e01c41cf8041001a1bdc347839f001a1bdc013863d16a50896279840a80f701ec71c4215804229fa035ce570f160854112806a847718544c84197873e3b7a076c63d17b901c60388041001a00bc02a85be81c318f45814071808200341cf806300e200bc07086910daa21a42848e9707ca0d5c1ac8e930e46116c06a819681c32f7c5f4806316b6125401c8ae108f6100c3e583a91bb2) (ReplayFast.packedGroup 6 0x1b4c06081950b8a020402c86bf011a03040ca81eb000a1e7c148844b0d0a0e3c15182ff057902062cc828501760af2020c0fd01f201ac064808100820afc77982bb000a0b941bd83890d0a1e8426982fe81030afc77982bb000a1664004831f020603341248417010208b4073879a81fb01ac0648755051e0c0c17b82c705fa11fc15f856b073a165c34480fd034903e606480f9022a0b6c14782ba81f3026c035819701920e7c07c810917f631a404682e901723bcc1968389055600a459e4109819203e403581970d7e01ac0cb81da81f300142cc8009063e0c5c08180cd0492105c116812d0f3501ae1ce81eb00d60c440be82a1073a03243d5817b00d607ac18880f9022a0e6c085817d09de0c2c0f58005001200a40a783ff080230e40848b63091e051c04481bb04ba190461f41478682051c3a1880482130014004812d07c604220a7c4ef03d60fbc668877b0916123c3868b63029e05ac10741098376021404480cd02fd03e6132831080d705ec185839d01921eac0f5800905ca0e240ac8109056e03e434281e90546117403583ff02d60a8427783ab07dd03e61c9838901820014004824f06f60a940c08eed025a028c22e856304860ddc07c410982f60b941c78389018203241cd800500120aec17c8109049e0dec776820d05fe35f43a5824285f30e4c1c78389000a1a1417f87e11abe1e820acc17b05ca0e4c1c7838901920e7c0f5839b000a0e746148c410e7e0564342871905f20efc15d82c105fe08cc0dd8d5b0603100462542ff8182002403580e7082d05661cf81eb073a31041cd8c2907260e240c08eed041a117421c81590d9d0be61cf81eb073a310461a839b18520e243428719077e07a4151827f08ba31341ff843b1bd907a6060800503d21e82172c2ab05760b9417d82f90d090b961af80091a76040c19f806a85570304002833d051e0d341b18102851f0c0417f868484e30d1c035417d873e07ac0148c3482f705f40bd4195800a06520bec1eb02f9072e05b8bee832b0d9c1b480a282fb026c0168656821700a461240c9873e07ac08580c9026105ee1cf817983d604c20a9c39f073a0a6413887fc819303240f5810b027300a4188411f85ba040a020c19705fa0102085c0c9032e0bf42cc811f00830e7c340403b85fa065c119804102720e7c085843d18e6072c73c803a8217065c17e810b008104e617e839f0b6a2cf2020c39f073a0102085c233032a0fb2064c0c90b32047c0f5839b000a0e7400480c11baa336405184390ac6068c085839302720c2c0a9861f0bde0ffc2338233055606ec22980490d2610c41df837702f20b0402c817b19aa30546ad864e82f72fc46ad8c268273042c1c9838f0192001406080a30346336415e8d3f027105666148c350786312209cc393073600141ce800902ce187c2f7852f08ce06ec218410b8192001406080a30346002408582bd1136040c0bd834500d5042e06480050182028c0d18cd90ac637542cc811f073e165c004831902a6040c30f806b04ce070409c824305ba19ec262866c8193166408f81eb001215141728393071a0a3c0ac82670192180c30f40c98a8a07ac2cc811f07260a3c148810b113600140be80c882b315140f58599023e0e4c14782910216030444d800500120214694853b0193054c06481390d0a05643b842e58a8a166408f81eb00120aa41478103063205ec1bf806a85b30094015831083cb0b641728d9703ca0afa187c68b061e2d22188c3110869085610a81eb06210856187821486230c3c59c863d166d0c3e17e81eb166600b458f87e704d90c3611f86a8861308fc2068620837b142474b8eb70eb6087c1ab838306aa12ca079c0f303790bf600185b68513169435d422b8512305a0e3c64509760a9a098c1c71869046e180830503ad005e00b8e1481ab03cc06a4115870e0b6c098811b1d8a04520c6c3f30a5608ac33d82dd061101360c686530f6a013208cc4bb05b60462170c2db0ca90b7e3ac80bb1cd90b5e62b824115f502460018090859f00b41328b32843f162c10f41178976045a10fc48709120d6410f406780ce1f1c4bf42a78846121201dc03b007a31a2150c63f1889079e11b81cb11061cbc24586eb03ce0eda144c00317f20234639400b8052008c59b8aab00161bda139c63f0e7d099601480251725098e270849b093e041c295875a84c3165c1c383670ab9093e1c782ab082d091e1c982a50d25091612082de83db365455641c78c7e30f207ac1ed01e906960d280f58bbe02342d880f5007e018401781c7065e0ff416e82bb060619b41ca822b0ef1071e017808d099a000c01f84eb062e071c0fe422b897220f20e3c871038e1062114c08d059d03d6046802f059d016602c808d032e03d2110c08d083507b601781ec81fb01641f4808d005e03f43bc41db811a16a20e3c627038d038e001851a80b3065c07180030ad6076c144805919fe00bc2fa41db800600bc5fc40e38006076c20f83e9000600bc071826d181104f60608009009e13cc189813c832f00bc0cb821b843602343bc421b8006149a0cbc02f032e08820fec3f10da5065e04681fd011a0c34078808d0436000c0cb4221805e000c30c809104da038a104c13502ee00440dc8083019a07ca09ac209058e04d43794199833232aa10ac02f0d1508263af817708ca)))) (q (q (ReplayFast.packedGroup 6 0xf0c014831100a62bec11f857480ef30f40348bf5017e2aac0068e23027101be61e806f015630f403b8bd510ae04e203bc09d00ee01aa04ec09d0157313c0348bf50b4e0e6c0248c5b0c82342c62f409d87d2027462b800b184202ac62f831309e6155457d80bb0ef61c34060831102a209b45ce40c180d2014c5fa40bb80d22fd40058c21013a315c0558c5f0aaa2bec61e825f00a60c42055c06917ea10cc5b58c3d0b4e012462d8143013a315c00d800b184215fc0188e1905820b1424581f101de2bec0618138813b01a45fa85a7073601243028c5a80d301a404e8c4f0c82317c61e804918b61b1c2d88069005a2e7431387ac813b012462d85d3073e10bc1de8c3d005a02745ce4069987a002c6108c57110e0132024cc3d011e313c034804917ea002c6108023155602ac035887900521df4188804104ae2bea055c39d011e02ac0248bf50742002c610806900520c44020805b15f636545b5849111060b0405c804c815730bc1cd800b184201245fa802d0052008c5ce83111556003c66582e915f608dc3c840a3808204e2047c60f01460b9c5ce4073866e1a6a034c0bb00d2317c30782e7018101a61bc8bd4809b00b45ce4049817e2aac61e800d009201a403540498192023c0698c2f01f201241ff84030d4e2bea024c0f9187a10ec00680d3185e01341f687770eea1dbc37387651b82314c10581010d6208cc57d80730156011402484df077e0f646f183a3005a12c42458b9d090604b424840f9987a10ec04780d3185e013462b84011d3e1dd43b28dc118a60404372834518ae1004006800b00e21c6c031825d1bda040c1df8d9a81a730f40118aab0036169c026800b18421af45b580d3189e03542bf8105006201ac1608bd50916008462b81e3019e2bec077c23f080e03ba067c01b0b4e00c424c8e1900f60ecc067839081a7008c55580d317aa036409c40d38b4e008c555807b009a002c61080d300d613bc0168b9d01a2026c12e8c5706160c6c1c88dc315f5034e00d806980521b54188404d98be013418880b5189e30f406985a700de002c610807700d630f442b8bd500d20c4c279877b0e1a0a045b58ce1027a2bea069c04d062230bc069806b0daa03e461e40d3987a034c07cc00d00dd034e1f480b5189e30f4026831118be034c5b58023155600b40ae8b9c81a7002c6108c3d00462aac7118bd5062604f43198afa8017002c05dcb9d014700b461e400b987a002c6278029062219042fe8c5e801702ec617800b00d6028c2098afa814730f401480a2817702ec064c0bf155502ee007839b017502fe0118c3c81771bdc047c311009b00a461e400b987a002c5fa875709d6052c05d8138801730f4047804d173a009400580a386220104037408f817e313a026c00b011e0b9a005c5e50a622f540518afb05ae002c0268b6a811f13ac18b831f0bca01841f98531073a216c1978295011e14ac08181a90f6a0462060c641189d02fe28f80b58c82317a051c25515f601842f2800b0a620fcc2758c3d16d62f54280804d046600a4011802d0eb20c445558b9d01760b840c8406f80462aaa005cc3d073a002a026c5ff00c2179461e816d07e61394670870b0052008c37383111556333403783ff0156013405f4077987a00a4011831100ee2aaa050c56f04720a2a04fc2c303cd02260028dca80d7311431f806b188101b6009805102ee0b3414181d70de6076418281b70642182415c406b986600b41368b94808f005412c881103a21132020c00510e9005e0b384cb02c100261808c40800b002401985970b32164c1cd839f03d601040e18003037e00141c382ed040e046c00b8ecb1d921a141788491060609343ff87eb0fee201c14d84cf03ee1cdc38382d9025100160368047000a027c06080890146068c0354089813e0304036819500820e742cb828d06de0984044866f041613dc0908718813f07ac0208003008e0b643df406d8b26010400481b71a3a0e42023c005008e030403681570082164c00481b7072209c40ec406d808e03040208593000a022404f80a301fa069c036409f873a011c04480c10b26166402081bf03d6002404f80a1032a047423587ee8143164c2cc8041037e07ac09d40898182164c2cc8041037e001466c80a501f20db4036c0d30721011e2c98599008206fc00181eb073a0c44064804705320a4c06681530ffa1904611827518b9011e0648041073e164c002839d0b2e002405a810900da06dc1c880a1041607641a3804708121a5404441098b320e742cb82eb0d9a19bc31288090ecd02860208593001206dc75e8390808f02d4064804100060e7c0f58593000a0e740048047036e0e440ec82d1068e0282023c5990b2e0bac366866f06e618940cf8046816b02d404d40c98082164c70c825d072102d62c98599008206fc0f58549039d0286064816709e1011e002839d0012130c0f084550b0611b4233804701060d2c0968184813f00141ce836d013e02842b180b505ea115207ec39d0532030427b80050012028c2b184530b0e119c2348e9d1baa04aa07cc1eb000a00240608cd9014a0db414883391d06091a073c0050e4103360668c33087e30ea066c441087a310a064c39f07361244178880481030e1c2b2406b873e00142cb80c10f42028c0ca83710841010600280c900d6065c07c80fd0082) (q (ReplayFast.packedGroup 6 0x30fc02d8138825f30fc01185f9155904b65fb802300522ab40f783108257100c3b5877d10763b1a074c0e9009104a60168c3e82431684143411d80261ea208dc6d3059d04660028374822f0e140f84115870e0d3a086c02704c9042e17e816881f7005407d410980061d1207ec00300d503e60078aac81d701dc62840e981d23164075806b0bae0e740168023005218fc5cf8aad062231442e787d500b601f4245833509ca14046ca8bd707f22db40b68133022e0b0c072818b029903ae201863f18a2104407540e9881a09041138b6d01d2008c31f8aad18a20574075c02d173d03a62068241044e2db41ce802300520c4402d81ec81cf0e4c1c682691d99036e001808d016d034e046868081a300b461240c1838a132205dc63f0c7a3142045c13100de2ccc012803f172501be03786c300bd01be037806a80f3007c550406f80822a841f4801f04da2e4a033c2d509c1017e61f863d1879010e0218aa102be015e00f8b928087215c0218b32809718f461f404382be099200bc63f00dd001600281eb00850016183832b002e38ac13e8067002e09f40f58049102e012c00b827d03d601243cb806b000a100c429404b802e09f41958e2b03d6001402485d503d60c1c3cb806b0fae0b04195804b09ca1a7c02b816b0c7e1cfc02f8af280cf065c04682f280bf18fc60c82371bea095a025c1eb07de1dd466d807904e609dc42940178fae354c17b85d5002e1694169886f068e0d1477e804b0b3a17ec04586c70c71012e3eb8d5305ee005c2d2886f0baa0b4c77e8345068e017c0f582f10b3a17a402585fb0d8e18e4321808d0922019a00bc5d50fae354c17b8797002e02ec43780c10702032630684711cf503066a985d506561f5c17b801710de1a641b587d71aa60bdc00b80c10d8e0c7416940c18656026c3eb8d5305ee06ec2ea805f002e07ac1838643011a1244060829102060d2417880b50b3600443ff821d1001030617b8650802f030470c87d71aa60bdc3cb832b07ae026c08181ad0176141c77a862905660aa415a863103aa114c00080a7002d03060598e191aa60f5c1ef40bb8baa1f5c6a982f706561a7c34e83c50d661ad4169805703120f7c05940578656059c0b280570136064a02fc32b0a1a087c34e40438b4602ec140887f1c32010c02f40bb82de0cac04d8049017601dc05fc02d172d02ee31f8c34816b198434c4089800601da041cb63007e01b60168b5680bb101c18640518036169c1648103040a0abc0ea404d8902072201dc9fd005a379200ec06b032e319a00cc02314f900460558c16800b18ac00280db00b9001600281eb01b601ac0cb8186800b004400286f302ee01443af846505760bec0814011802238941f4805d000a39cc041853507260e243eb805109aa35a405a80e70a2215f405f400582ee014416382cb08ca040c04183890c5600641f4817700a2004400285810b0e15ec097801d035e17bc12d8d15086100762bd85811a9e0732002c01901d205dc0288011003a058c0028041033a3a3a002c01901d20fa400e8df300a205dc0b187c9056e34541c48db1000a06846b48597007618b42228752807705d4336400580a205dc0b187c900223a3c1c5800502b604d4214401d9a2a0fa400c862b003a156438b82b70aa615f429780e902ee01440088431026a0474747401d8a5e041c28881c1084e03046a940198c5610141f4801d0112006200ec05d05960b1c036817700a214d40dc808308ca06ec1334019880a0b2c16383e902ee014400880191a2a0f6c16582c702ee014425284650b0e040c21880828033101400c8d15094900660f5801906220fa4202817700a200442c384a31d220ffc21885e90076007454f403b880a136c268801903d60c44245806509c633443b4873b007a013461a401987d205dc02880190c561d7c23280bb058e040c041803b080a14d42528587017f10c40dd82b50f3900ee315819707d2017405d801102ee1d7c0288465058e040c01d85ef05dd00ee07480190ebe01440bb8465058e040c04183ff05820174036825b0182354c05f85790b0214bc01d40bf87fe01440bb801908ca017403684310afa161c288803b82c602fc0ce856b007635a205fc011017e06ba060c0e902ee004415b87c90e2e14bc2ac810d086236e42c380bf80823a3a041c17700a2004404182ad037102ee02881770032017405a81631ce614b44c286f2816b0aec37982fb1ce6137415e806d00a2043409f80050082056c104813508520f9a02ec177060e0c9c02e87170ab21444296852f1ce606e4165824901d502be03b8c1901e202ae0168b8e813b18f4024403f8b9e0b9c02a826d075e00fa03cc63f183101de31f804880d3040c12482de809b13945778c391be602bc61f84ed00d501260058c4f016a30f40348bf51c32012462d85db0b622224026859b04a208f4162810300520c4413f88030c5218b42bb86a4809b01a45fa804918b6168441a804c8017027403b8bd5187a01bc617806917ea012462d800b184202ac62985c318be00a401183111556014c006810115f61b54119807900d502ae61e804d187a01bc61783c3013a002c610807717aa01a45fa802900460c445558053001a2bec36a806b044a3b1c62f87690dd21aec0688b6b0bd6315a04ecc3d00de30bc0348bf5001630842d585a118a6) (ReplayFast.packedGroup 6 0x1402ac02d05ce2e6201ec1eb006e015401e806105ce03fa030c037000a00bc0158c1d00aa00f405b886d005200b4030821500fa2e6201ec00500562f640cb8bd2806f01542068037007a08fc31e8621047e10343238493092a0fec29e87b70f721bac36d80750b960cc41a886e102e100f601e80670a1a142c272803703d604b4001802b0a26037c32c864b0b8d019e01b80550056019a01ec03700aa00ac01e806783d62f2c08480ec807b121c032839f081a122c1d487690e7601b401e8215012607ac07f840d07521da439d803d042a0e84033406d80da00dc206848b000a00ac24483e10856086435d80b7048221ea040c63d190501b6206848b07521db43938037091200141f081eb0c7a00ac6118b71000616cc3214037881a015401580370102122c1d487690e762f6c04887d500d9024601584e50a161d0463b4081806e00ac2e7806d805a2e9a01bc40d00aa08fc184803700ea1bac3db853d0a461cf40da85cb06a20ccc05686dd0d5900de2068055006e0a7c1fd853d0f661edc3dc87bb0dd61dac36d8e0d074a172c14e83c106620d44014802f017a0eec37787490e9a09e418a8610806f08fc036857504261f6c36f840d047e00dc70686eb0f6e17b201bc23f0d5600dc0da406d847e10342f687b90db6048a02ac1eb0122020402a8197074201b401680f10262019c09582350e7a2d5c42185ca80db01b402a409184da020402a81970fce001a02ac02f03d6004401581eb005e02bc5af8023153a015460d8005183a103404880b70a9604ea048c6e501220b042fb4055800a00bc01581eb183a10342b98769015e1ba45af8023199a00b454e854b171e003402a4091805602442d781e51565024601580af009212545af40818cfe0204045c02b07e20ba426081fa810307ac040802b005e02aa040c313032e01b42e587390f6214f4351804880db065c002802d1731017e0d980f0800b017c00281eb01f1017e017805f0056065c002873280bf07ac002805e806b00ac398822a800b00d403685a301e61a8442e82810baa0014015839f111202d41fa80b30726226c185803f1dca049c2d8816f05ba02443218081012e022c09c84bd0972041c21280fb02e624d405440b1874200ac5fc80b117dd022e046806d0b460a0433f802b009208ac5b1808b03362bba05ac5d506361ad405a8ef2816701b42d18281006a222442e82d302060aec332806d0c620a9a01ac03500db0e7c06580f70196000c02480cb0eae38644448103035a17541cf8e4b0b620b9c144814b029e000c002815107d2054c27284fb00da03241a182bf0cca121424580b314fa007c56c40b3820602cc2b882b08193169406482b30165054e244821f0a6d054633f806b026206f20a7c021019501b63e5849500da2d8a0a5c0cb02960e7c07b414b819600840018c25028f008c54f40cb819607ac0a3867f005602dc0cb822a828f052c065c0cb011a07ac06b86c301e102be01580af182d035e0a2806a8197032c046814703d6173c3ea87e7091613943e5806a81970e7c065814f077a035a0a7c2e7019707ac04680ca829b00b45c84147828e05342b580b715ca0104338414d828e052e0f581ca828f07ac0a386c30fce03c20a3c08d03d601ac136814581e2019c03f4143809204fe31e8130826b04e4098c06b0d86001a08fc02b18c2065c612410d832e1f0409a80c082172bd40208023154903fe01d80f1001a388a07ac19717221f045cc40f1821a1b4c188401180560042068c197019703445c840c1832e21b43e08af6812309bc0d5407f80562fbc60b806f184a21b45774067805600bc135803b005a01045c78b9110da2b62030c02f00d500ae04d802f0056026c033808d00c20fa40a2406980520852015c02b0135019e04d8003029a15ac2fe861880c3026c01780610136000c1148c0680c301a403f806700c101fe04880f100fe2edc0128214812301fc10a809b0122009431e873480ff13ac1d380cb04c501a604d809100061862033c0f501350186034809b00c2024403f8069021603fc04d80910efe026c03085e501220e741f985010c6e06442c384b900ce138472c84db026219ac12582530182047a085c09b03fa026c048877e80d30534034809b01221de2034c13f029a026c00186430216052c0a7809b01220b9c034863d031d01a60fc850109f2050c030809b00d2161c0a389fc80d307e428084eb00c21794270818d0916215464780690b922c520a7c09b029e0b9c445414f813602440cc414b8296053431e87a317d1052e04d814d01221e8c5f5410b8136042c04d814d012218f4320830f0ef20b9c0128bb680d30c5c18f80688197161c0fc84f90196052a0a6c02f0135052e030827b088e029a0a3c447092d04fe04d80030c860234017802b03062e043208b76827b1d6c25e83b882531ed419d409b83d604f40948077009202ec194809b026700945cb412982660c44086812904d904f618881338266012209dc227009104d60208aa6826717f4096411f89d60c7c08f82ba826301842f2822d040204c420a823a8263276c03085e5045a186c117406789f2163c2c3849b00cd04b631e8006825307ac28f80f9813a001a074caef081a30e2003c0eb000e04a41368b9e800f30fc096812f15fa30fc00380e91861001e0988c3f073a008c07c80068263))) (q (q (ReplayFast.packedGroup 6 0x1ac00a800b000e085c67581368017000c0054015800607ac0078049000a139400a4019801e07ac002845902590046001802b03d6305c0008138801707ac31e800a8003004c0f58005000230e401283e9005a09b45cc400183d6012409f81eb009204b41f48027000a0044007811707d600c4281826d003200740d5800102820492018c00f000a143a013c1eb009204140964011802200c4013803507d207ac13680d0806b07ac0088027006201ac361808b01a1009e01a802703d600dc03f8142806b004401881eb004e003c002802b15da2bbc57180c1014201ac04a83c700b6113c27c83ff086e11cc2a781b1005a122c56c848502260292018c1eb005600d460b4027804e003436a8011000a00ac01885a10242082c07380c71a6a09b42734031807607ac013800d00920044002802b0072169c07386bb059200c424e803d0206031c1018d9b09ce0f440e3812c807b07ac024800f000a045c0964039801e009c006803b002200ac01c82cd0592055401e8115020500f600680c70406366c02284e702521d2c08780a8807707ac0078027001a01240088005005600ec01c81171c32040c101829703a500ee0f5812c8067169c0f58049001e0e7c685812c804f07ac0a181eb07d209b401d83e904da07ac02b8aa08023003c00883e900560164012c1eb028500461cf8e1100210056287812c802300440f58013009200542be84bd054e04b200ac01d00820054419401d897212642424015802a013c0078005005611240628427010a07cc13f80a68033003c002850f009a12da009c00f00560162008c1eb04da00440cb80d6802307ac007802b00b20042007c1eb0026009c2d6813d057e00941918d531de60aec007859f05020d9433c805105a5003e173800f00260aec01380050056006400e85a10d760b140318068803b0074007802501b601ac173814480330014007802501b600740358013057e0c8c7798027007e006422b80b7005a03d200cc00f004a036c00c803c804b00cc07c401d806603e400786c300d1004e007802f03d6027400983e903d604d40074013803a003c0f580250066051c0f5803300d60094002800f002602dc01f87c100cd00fe007802b00462a72019c02f001d0096007802f003a003c0f5802503d6007401e81eb00d600cc0078013016e00140868068804b028c01a401d801e00bc01f81eb004e167c00e800701e601ac08287ab00920a04023800f002602dc0f58005005602840128d490e5e00b43758b8f15b217ac5cc402583d6003c00980b7000a00ac5af8b6916ce01cc56a401d83d60272009c0270b42004c00d80710afe0b8c0284013804e168400e80130afe0b241718456803b07ac00e8003001e009c03585a10d7600140158025006a00f40ff801904160404006807b0466184c188806308c60444094403d811a003a00cc00f000a008c00c8037154d00d6002802b183a305401b8aea804b003c0028c55185a00dc57c401d804e168400181eb0b5a145407c400f83d600d40cb8049032e0b9c5c98005004e00ac029800f17de0e643ab8025042a018c03c400f800a065c61c8aef047e00ac007811f018203a400e81b109163a5c025400f832e167c382804316c62f3400f809f001e2a82013c005005600f401381e300aa065c02f801b0b4e1af42bf80310582122c0f58c3b1872023c5b1863d000e041406a82e7179a00745c980ef003e2bbc0678aa080bf01540cb803d00be07ac61b405f80be01540cb803d004e07ac05881f51542009c00780050c2d017e02a8197000a00f402f81eb1871017e02a8197007a009c03081eb011e02c431e82e7172601b402f8aee80db065c19281310235018602a8197007a07ac61d4055807a00ac63881eb0c7a08aa013c1eb004e065c01e80050056047c61d8c3900a62bbc07486ff047e0c242f6821509161edc3dc8487081e1b6c00e8131107e142c5e64053832e01bc0cb8c3b042a09d4047802b052618f461f81050b0a0b9c0d48bcd0532033449b8b92804f00f40158053042a07ac0138c1680a700f4015805315fe010402a81eb182d015601581dc80a700f40158c6118d600146368065081a07ac60b800317f20d6c1be403d83d60204030806d007a001403e80530c7a001c098808d00aa10cc00d85a7010600c4245803f0afe0b141608e19020a00b45c180ef1112030c56c408d85ce0532040c06d02710186036808100a600f4002807d027202dc0308c2b00462a9c02080d915ee1eac0488b67094200b40464091800a0b0c441802d091602362e78b9880c301b4040806b007a014c030806d016e091417380d100be08c2040c07d00da04e41f4813e80fb0124036c19700a50186029819703d60b9c0168b9a80a7014c05b8003005607ac17380aa80a700f40f58053005e002a029c02b00c2014c017813880c3307c046808080a700ac02982211829014e002802b0366014c0178c1d048a04fa029caeb011a038201ec02b00a600f40f5802f183500f60cb805303d600f4014810b0429014e029803d005a07ac030819705ce2b62030c02b005e07ac575405380a607ac017804880a7018402980b700fa07ac017806d00d501f61e1840100523704396876b03be00bc03e804103d62aa203ec1eb0621014e0f5805300eb000c09c406d8b0a18f4097406780462a9a030c1eb005e) (ReplayFast.packedGroup 4 0x8c3b4876d198e1cec38083ef07da0044248802505820b140138119189a10ec00740278002004c0018b6517a2030c18880e50132052411140258002000c70c888900221f5c15d80b905ba2e5c06182d88023000400182cd0f0218bc08e8010804700040018e0f16ca0b341cc8781189204746db8aa2803f000400980031896012400f87650f62332432387e2803f004c0008003189608fc39c85cb061638ac2488620801b004c000800301d617841ce801f001a1b5418885f915e600846c88c4b0dfe31343c68132803f00040018aa30046003a00ec64300060272009c0130033026c00bc02f001d004e00b801301c607ac03b80178002004c5fd800303d6306200ac003002d004e00081eb01a6001e03b800f000202fc000800f000e000404d82111831001e0038af280232e5c00f8aa2801f000410d800102f1002e164855e800f00040518568800b342c0754001802607ac0008311005207ac0028c39000e00ac60b8239000203740784007800215ac00181eb000e0044005815101f1001e0f580010ad6000c024863d000e003c0f5800100e9003e000856b000607ac00780490022002c0028c39184a2d8c24a850f09ca1962008c0010ad6000c019400b800215ac00785b1000607ac0248011000200ac71586bb1a0e0e6418585910032)) (q (ReplayFast.packedGroup 3 0x3457980050036169c2bf82c500160124444812c801b00640008643001207ac0028065010e0042002c0010c86000c00481eb003a312c007800d01fa169c1cd8049003e2bcc009863d0009007e0008643000600240f580490b4e0e6c00f8d0b0175007e00081eb0c86000c00785670c86002400e85a7003615fc16482c507220e2431a401380ba004a00ec0010c86000c0f5800f009218f407580210ad100160028c4c801b190c00181eb001e04e4004864300361b52004c1eb0012190c000800310290026321801d0112000400180eb001a002401080118ad2003a004c001000601ac02488891c32312c004801f15e6) (ReplayFast.packedGroup 0 0x1703d6001c0008643001207ac00a40018002190c001800903d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24870 : (runProg 6 (evenMask 217) (s24870,get4 s24870 0) p24870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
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
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h73 h89 h99 h120 h122 h123
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u56 := (R u120 Z2840 120)
  have u121 := (R u57 Z2893 57)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u120 (R u112 (R u96 Z3310 96) 112) 120)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s24870 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4528,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,Z6154,Z1025,Z1025⟩,⟨Z1930,(R Z7522 u99 99),Z1930,Z1930⟩,(R u120 Z2775 120)⟩,⟨⟨Z294,Z4939,Z294,Z294⟩,⟨Z1186,Z6724,Z1186,Z1186⟩,⟨Z2110,(R Z7682 u122 122),Z2110,Z2110⟩,(R u57 Z3106 57)⟩,⟨⟨Z519,Z5142,Z519,Z519⟩,⟨(R u96 Z1451 96),(R Z6979 u122 122),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2332,Z3420⟩,⟨⟨Z715,Z5476,Z715,Z715⟩,⟨(R u32 Z1640 32),(R Z7264 u99 99),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u112 Z2477 112),Z3675⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4760,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6258 u99 99),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1959,(R Z7575 u122 122),Z1959,Z1959⟩,Z2831⟩,⟨⟨Z346,Z5020,Z346,Z346⟩,⟨(R u32 Z1218 32),(R Z6809 u99 99),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2171,(R Z7770 u99 99),Z2171,Z2171⟩,Z3158⟩,⟨⟨Z567,Z5185,Z567,Z567⟩,⟨(R u89 Z1504 89),(R Z7059 u99 99),(R u89 Z1504 89),(R u89 Z1504 89)⟩,(R u48 Z2352 48),Z3462⟩,⟨⟨Z763,Z5744,Z763,Z763⟩,⟨Z1712,(R Z7334 u99 99),Z1712,Z1712⟩,(R u113 Z2552 113),Z3759⟩⟩,⟨⟨⟨Z185,Z4816,Z185,Z185⟩,⟨Z1114,Z6350,Z1114,Z1114⟩,⟨Z1996,Z7605,Z1996,Z1996⟩,(R u57 (R u49 Z2910 49) 57)⟩,⟨⟨Z380,Z5068,Z380,Z380⟩,⟨Z1307,(R Z6850 u99 99),Z1307,Z1307⟩,⟨(R u123 Z2231 123),(R (R Z7795 u99 99) u122 122),(R u123 Z2231 123),(R u123 Z2231 123)⟩,(R Z3233 u59 59)⟩,⟨⟨Z617,Z5247,Z617,Z617⟩,⟨(R u96 Z1548 96),Z7117,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2403 48),Z3528⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5978,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1819,Z7382,Z1819,Z1819⟩,(R u120 Z2661 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4874,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1140,Z6490,Z1140,Z1140⟩,⟨(R u48 Z2039 48),(R Z7643 u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u123 Z3043 123)⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5104,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1398 89),(R Z6937 u99 99),(R u89 Z1398 89),(R u89 Z1398 89)⟩,(R u112 Z2287 112),Z3337⟩,⟨⟨(R Z665 u73 73),Z5287,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1600 96),Z7217,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2435 112),Z3619⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6066 u99 99),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1867 u99 99),(R Z7450 u122 122),(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u113 Z2724 113),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4736,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1030,Z6174,Z1030,Z1030⟩,⟨Z1937,(R Z7532 u99 99),Z1937,Z1937⟩,Z2779⟩,⟨⟨Z298,Z4969,Z298,Z298⟩,⟨Z1190,(R Z6739 u99 99),Z1190,Z1190⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7735 u99 99),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3115⟩,⟨⟨(R u3 Z530 3),Z5147,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1458 96),(R Z6998 u122 122),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2338,Z3439⟩,⟨⟨Z723,Z5543,Z723,Z723⟩,⟨(R u96 Z1645 96),(R Z7304 u122 122),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2483 112),Z3704⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4767,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R Z1089 u81 81),(R Z6282 u122 122),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1966,Z7590,Z1966,Z1966⟩,(R u120 Z2870 120)⟩,⟨⟨(R Z351 u67 67),Z5040,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u120 (R u96 Z1236 96) 120),Z6814,(R u120 (R u96 Z1236 96) 120),(R u120 (R u96 Z1236 96) 120)⟩,⟨(R Z2185 u122 122),(R Z7776 u99 99),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3167⟩,⟨⟨Z590,Z5198,Z590,Z590⟩,⟨(R u89 Z1510 89),(R Z7073 u99 99),(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R u48 Z2363 48),Z3489⟩,⟨⟨Z771,Z5823,Z771,Z771⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7353 u99 99),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R Z2574 u122 122),Z3763⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4852,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1124,Z6378,Z1124,Z1124⟩,⟨Z2013,Z7612,Z2013,Z2013⟩,(R u57 Z2953 57)⟩,⟨⟨Z386,Z5075,Z386,Z386⟩,⟨(R u89 Z1338 89),(R Z6855 u99 99),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u48 Z2249 48),(R u123 Z3250 123)⟩,⟨⟨Z628,Z5259,Z628,Z628⟩,⟨(R u96 Z1558 96),(R Z7138 u99 99),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2407 48),Z3536⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5998,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1834,Z7404,Z1834,Z1834⟩,(R u120 Z2671 120),Z3861⟩⟩,⟨⟨⟨Z262,Z4896,Z262,Z262⟩,⟨Z1145,(R Z6558 u122 122),Z1145,Z1145⟩,⟨(R u112 Z2061 112),(R Z7653 u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u123 (R Z3047 u121 121) 123)⟩,⟨⟨Z501,Z5116,Z501,Z501⟩,⟨(R u123 (R u89 Z1402 89) 123),(R Z6956 u122 122),(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,Z2310,Z3375⟩,⟨⟨(R Z670 u73 73),Z5305,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1604 96),Z7223,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2457 48),Z3635⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z6098,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1871,(R (R Z7458 u99 99) u122 122),Z1871,Z1871⟩,Z2734,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4744,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1037,Z6206,Z1037,Z1037⟩,⟨Z1950,(R Z7538 u99 99),Z1950,Z1950⟩,(R (R (R Z2808 u51 51) u53 53) u56 56)⟩,⟨⟨(R u3 Z306 3),Z4989,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨Z1196,Z6766,Z1196,Z1196⟩,⟨Z2146,(R Z7740 u99 99),Z2146,Z2146⟩,Z3146⟩,⟨⟨Z548,Z5160,Z548,Z548⟩,⟨Z1482,(R Z7004 u99 99),Z1482,Z1482⟩,Z2342,Z3449⟩,⟨⟨Z737,Z5636,Z737,Z737⟩,⟨(R u96 Z1650 96),Z7322,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2507 113),Z3721⟩⟩,⟨⟨⟨(R u3 Z113 3),Z4779,(R u3 Z113 3),(R u3 Z113 3)⟩,⟨(R Z1094 u81 81),Z6310,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1971,Z7596,Z1971,Z1971⟩,(R u120 Z2882 120)⟩,⟨⟨Z357,Z5060,Z357,Z357⟩,⟨(R u96 Z1244 96),Z6822,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2189,(R Z7781 u99 99),Z2189,Z2189⟩,Z3184⟩,⟨⟨Z599,Z5217,Z599,Z599⟩,⟨(R u32 Z1522 32),(R Z7092 u122 122),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2377 112),Z3496⟩,⟨⟨Z777,Z5895,Z777,Z777⟩,⟨Z1760,(R Z7364 u99 99),Z1760,Z1760⟩,(R u123 (R u113 Z2612 113) 123),Z3810⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4860,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1128,Z6422,Z1128,Z1128⟩,⟨Z2023,Z7617,Z2023,Z2023⟩,Z2962⟩,⟨⟨Z398,Z5089,Z398,Z398⟩,⟨Z1350,(R Z6892 u99 99),Z1350,Z1350⟩,(R u112 Z2269 112),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5263,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),(R (R Z7142 u99 99) u122 122),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2411 48),Z3595⟩,⟨⟨Z926,Z6026,Z926,Z926⟩,⟨Z1857,Z7416,Z1857,Z1857⟩,Z2678,Z3868⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4908,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1160,(R Z6578 u99 99),Z1160,Z1160⟩,⟨(R u120 (R u112 Z2070 112) 120),(R (R Z7657 u99 99) u122 122),(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,(R Z3075 u59 59)⟩,⟨⟨Z505,Z5127,Z505,Z505⟩,⟨(R u32 Z1430 32),Z6963,(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2314,Z3394⟩,⟨⟨Z694,Z5345,Z694,Z694⟩,⟨(R u96 Z1608 96),Z7237,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u48 Z2465 48),Z3654⟩,⟨⟨Z993,Z6114,Z993,Z993⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7493,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u120 Z2763 120),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4755,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1041,Z6238,Z1041,Z1041⟩,⟨Z1955,Z7571,Z1955,Z1955⟩,(R u120 Z2822 120)⟩,⟨⟨(R u3 Z319 3),Z5014,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨Z1200,(R Z6776 u122 122),Z1200,Z1200⟩,⟨Z2164,Z7753,Z2164,Z2164⟩,(R Z3153 u121 121)⟩,⟨⟨(R Z561 u73 73),Z5175,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u89 Z1498 89),Z7016,(R u89 Z1498 89),(R u89 Z1498 89)⟩,Z2348,Z3455⟩,⟨⟨Z748,Z5720,Z748,Z748⟩,⟨(R (R u96 Z1658 96) u128 128),Z7327,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u113 Z2516 113),Z3738⟩⟩,⟨⟨⟨(R u3 Z150 3),Z4806,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1102,Z6330,Z1102,Z1102⟩,⟨Z1977,(R Z7600 u99 99),Z1977,Z1977⟩,(R (R u120 Z2891 120) u128 128)⟩,⟨⟨Z374,Z5064,Z374,Z374⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6841,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u123 Z2218 123),(R Z7787 u99 99),(R u123 Z2218 123),(R u123 Z2218 123)⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z611,Z5230,Z611,Z611⟩,⟨(R u32 Z1534 32),Z7106,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2387 112),Z3517⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5962,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,(R Z7369 u99 99),Z1770,Z1770⟩,Z2648,Z3817⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4867,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1134,Z6462,Z1134,Z1134⟩,⟨Z2027,Z7626,Z2027,Z2027⟩,(R u123 Z3032 123)⟩,⟨⟨Z459,Z5097,Z459,Z459⟩,⟨(R u89 Z1388 89),Z6919,(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u112 Z2279 112),Z3322⟩,⟨⟨Z654,Z5269,Z654,Z654⟩,⟨(R u32 Z1580 32),(R Z7179 u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2431 112),Z3615⟩,⟨⟨(R Z934 u81 81),Z6042,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1863,Z7429,Z1863,Z1863⟩,(R u113 Z2714 113),Z3876⟩⟩,⟨⟨⟨Z287,Z4916,Z287,Z287⟩,⟨Z1173,Z6686,Z1173,Z1173⟩,⟨(R u120 (R u112 Z2076 112) 120),Z7666,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,(R u123 Z3087 123)⟩,⟨⟨(R Z509 u73 73),Z5138,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1444 96),Z6967,(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2326,Z3412⟩,⟨⟨Z704,Z5455,Z704,Z704⟩,⟨(R u32 Z1629 32),(R Z7259 u99 99),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2472 112),Z3665⟩,⟨⟨Z1014,(R Z6134 u99 99),Z1014,Z1014⟩,⟨Z1920,(R Z7503 u99 99),Z1920,Z1920⟩,(R u120 Z2771 120),Z4296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4536,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1027,(R Z6158 u122 122),Z1027,Z1027⟩,⟨Z1931,Z7524,Z1931,Z1931⟩,(R u120 Z2776 120)⟩,⟨⟨Z295,Z4942,Z295,Z295⟩,⟨Z1187,Z6726,Z1187,Z1187⟩,⟨(R Z2130 u121 121),Z7684,(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3108⟩,⟨⟨(R u3 Z520 3),Z5143,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1452 96),Z6981,(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2333,Z3433⟩,⟨⟨Z719,Z5479,Z719,Z719⟩,⟨(R u32 Z1642 32),Z7294,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2478 112),Z3677⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4761,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z6262,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1960,Z7577,Z1960,Z1960⟩,Z2833⟩,⟨⟨(R Z347 u67 67),Z5022,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1229 96),Z6811,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2177,(R Z7772 u99 99),Z2177,Z2177⟩,Z3163⟩,⟨⟨Z569,Z5186,Z569,Z569⟩,⟨(R u89 Z1505 89),Z7060,(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u48 Z2360 48),Z3463⟩,⟨⟨Z764,Z5745,Z764,Z764⟩,⟨(R (R Z1734 u2 2) u33 33),Z7336,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R u113 Z2554 113),Z3760⟩⟩,⟨⟨⟨Z186,Z4831,Z186,Z186⟩,⟨Z1119,Z6362,Z1119,Z1119⟩,⟨Z2002,Z7608,Z2002,Z2002⟩,(R u57 Z2947 57)⟩,⟨⟨Z382,Z5070,Z382,Z382⟩,⟨Z1327,(R Z6851 u99 99),Z1327,Z1327⟩,⟨(R u123 Z2234 123),(R Z7816 u122 122),(R u123 Z2234 123),(R u123 Z2234 123)⟩,(R Z3234 u59 59)⟩,⟨⟨Z618,Z5248,Z618,Z618⟩,⟨(R u96 Z1549 96),(R Z7128 u99 99),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2404 48),Z3531⟩,⟨⟨Z883,Z5982,Z883,Z883⟩,⟨Z1821,(R Z7385 u122 122),Z1821,Z1821⟩,Z2664,Z3858⟩⟩,⟨⟨⟨Z244,Z4878,Z244,Z244⟩,⟨Z1141,(R Z6534 u99 99),Z1141,Z1141⟩,⟨(R u48 Z2045 48),(R Z7649 u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u123 Z3044 123)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5105,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u123 (R u89 Z1399 89) 123),Z6946,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,Z2292,Z3339⟩,⟨⟨(R Z666 u73 73),Z5290,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1601 96),(R Z7218 u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2436 112),Z3620⟩,⟨⟨Z967,Z6070,Z967,Z967⟩,⟨(R Z1868 u99 99),(R Z7453 u99 99),(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u113 Z2725 113),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4740,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,Z6186,Z1031,Z1031⟩,⟨Z1942,(R Z7534 u99 99),Z1942,Z1942⟩,Z2780⟩,⟨⟨Z299,Z4981,Z299,Z299⟩,⟨Z1193,Z6741,Z1193,Z1193⟩,⟨Z2136,(R Z7736 u99 99),Z2136,Z2136⟩,(R u57 Z3118 57)⟩,⟨⟨Z531,Z5152,Z531,Z531⟩,⟨Z1466,(R Z7001 u99 99),Z1466,Z1466⟩,Z2339,Z3441⟩,⟨⟨Z724,Z5603,Z724,Z724⟩,⟨(R u96 Z1646 96),Z7307,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2485 112),Z3710⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4769,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R Z1090 u81 81),Z6290,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1968,Z7592,Z1968,Z1968⟩,(R u120 Z2872 120)⟩,⟨⟨Z353,Z5057,Z353,Z353⟩,⟨(R u96 Z1238 96),(R Z6815 u122 122),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2186 u122 122),(R Z7777 u99 99),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3176⟩,⟨⟨Z591,Z5203,Z591,Z591⟩,⟨(R u89 Z1511 89),Z7082,(R u89 Z1511 89),(R u89 Z1511 89)⟩,(R u48 Z2364 48),Z3491⟩,⟨⟨Z773,Z5875,Z773,Z773⟩,⟨Z1749,Z7355,Z1749,Z1749⟩,(R u113 Z2602 113),Z3764⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4854,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1125,Z6410,Z1125,Z1125⟩,⟨Z2017,Z7613,Z2017,Z2017⟩,(R u57 Z2956 57)⟩,⟨⟨Z389,Z5077,Z389,Z389⟩,⟨(R u89 Z1339 89),Z6856,(R u89 Z1339 89),(R u89 Z1339 89)⟩,(R u48 Z2255 48),Z3252⟩,⟨⟨Z634,Z5260,Z634,Z634⟩,⟨(R u96 Z1559 96),(R Z7139 u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2408 48),Z3572⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6006,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1843,Z7411,Z1843,Z1843⟩,(R u120 Z2672 120),Z3863⟩⟩,⟨⟨⟨Z263,Z4903,Z263,Z263⟩,⟨Z1147,Z6566,Z1147,Z1147⟩,⟨(R u120 (R u112 Z2064 112) 120),(R Z7654 u99 99),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,(R u123 (R Z3048 u121 121) 123)⟩,⟨⟨Z502,Z5120,Z502,Z502⟩,⟨(R u123 Z1405 123),Z6959,(R u123 Z1405 123),(R u123 Z1405 123)⟩,Z2311,Z3378⟩,⟨⟨Z671,Z5306,Z671,Z671⟩,⟨(R u96 Z1605 96),(R Z7224 u122 122),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2458 48),Z3639⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z6102,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1873,(R Z7460 u99 99),Z1873,Z1873⟩,Z2754,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4749,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,Z6210,Z1038,Z1038⟩,⟨Z1951,(R Z7558 u122 122),Z1951,Z1951⟩,(R u120 Z2817 120)⟩,⟨⟨Z308,Z4992,Z308,Z308⟩,⟨Z1197,(R Z6770 u99 99),Z1197,Z1197⟩,⟨Z2153,Z7741,Z2153,Z2153⟩,Z3147⟩,⟨⟨Z557,Z5162,Z557,Z557⟩,⟨Z1486,(R Z7005 u99 99),Z1486,Z1486⟩,Z2343,Z3451⟩,⟨⟨Z739,Z5637,Z739,Z739⟩,⟨(R u96 Z1652 96),(R Z7323 u99 99),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2509 113),Z3724⟩⟩,⟨⟨⟨Z141,Z4782,Z141,Z141⟩,⟨Z1095,(R Z6314 u99 99),Z1095,Z1095⟩,⟨Z1972,(R Z7597 u99 99),Z1972,Z1972⟩,(R (R u120 Z2887 120) u128 128)⟩,⟨⟨Z359,Z5061,Z359,Z359⟩,⟨(R u120 (R u96 Z1245 96) 120),Z6823,(R u120 (R u96 Z1245 96) 120),(R u120 (R u96 Z1245 96) 120)⟩,⟨Z2204,(R Z7782 u99 99),Z2204,Z2204⟩,Z3192⟩,⟨⟨Z600,Z5224,Z600,Z600⟩,⟨(R u32 Z1523 32),(R Z7098 u99 99),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2378 112),Z3498⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5951,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1761,(R Z7365 u99 99),Z1761,Z1761⟩,(R u113 Z2614 113),Z3811⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1130,Z6426,Z1130,Z1130⟩,⟨(R Z2024 u99 99),(R Z7620 u122 122),(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z2965⟩,⟨⟨Z403,Z5091,Z403,Z403⟩,⟨(R Z1359 u122 122),Z6894,(R Z1359 u122 122),(R Z1359 u122 122)⟩,(R u112 Z2273 112),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z647,Z5265,Z647,Z647⟩,⟨(R u32 Z1575 32),(R Z7144 u99 99),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2428 112),Z3596⟩,⟨⟨(R Z930 u81 81),Z6030,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1858,Z7418,Z1858,Z1858⟩,(R u113 Z2708 113),Z3873⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4910,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1161,(R (R Z6590 u99 99) u122 122),Z1161,Z1161⟩,⟨(R u112 Z2071 112),(R Z7659 u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3077 u59 59)⟩,⟨⟨(R Z506 u73 73),Z5128,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u32 Z1431 32),Z6964,(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2315,Z3395⟩,⟨⟨Z695,Z5363,Z695,Z695⟩,⟨Z1624,(R Z7248 u99 99),Z1624,Z1624⟩,(R u48 Z2466 48),Z3658⟩,⟨⟨Z999,Z6118,Z999,Z999⟩,⟨Z1899,Z7494,Z1899,Z1899⟩,(R u120 Z2764 120),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4757,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,Z6242,Z1042,Z1042⟩,⟨Z1956,Z7572,Z1956,Z1956⟩,(R u120 Z2823 120)⟩,⟨⟨Z320,Z5015,Z320,Z320⟩,⟨(R u32 Z1206 32),(R Z6797 u99 99),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2166,(R Z7760 u122 122),Z2166,Z2166⟩,(R Z3154 u121 121)⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5176,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u89 Z1499 89),Z7017,(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u48 Z2349 48),Z3456⟩,⟨⟨Z749,Z5727,Z749,Z749⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7328,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R u113 (R Z2521 u81 81) 113) u121 121),Z3741⟩⟩,⟨⟨⟨Z158,Z4808,Z158,Z158⟩,⟨Z1103,Z6334,Z1103,Z1103⟩,⟨Z1989,(R Z7601 u99 99),Z1989,Z1989⟩,(R (R u120 Z2892 120) u128 128)⟩,⟨⟨Z377,Z5065,Z377,Z377⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z6845 u122 122),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2219,(R (R Z7788 u99 99) u122 122),Z2219,Z2219⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z612,Z5233,Z612,Z612⟩,⟨(R u32 Z1535 32),(R Z7109 u99 99),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2389 112),Z3521⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5966,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u3 Z1772 3),Z7370,(R u3 Z1772 3),(R u3 Z1772 3)⟩,(R (R (R Z2651 u50 50) u51 51) u56 56),Z3820⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1137,Z6466,Z1137,Z1137⟩,⟨(R Z2028 u99 99),(R Z7627 u122 122),(R Z2028 u99 99),(R Z2028 u99 99)⟩,(R u123 Z3034 123)⟩,⟨⟨Z471,Z5100,Z471,Z471⟩,⟨(R u89 Z1389 89),(R Z6923 u99 99),(R u89 Z1389 89),(R u89 Z1389 89)⟩,(R u112 Z2280 112),Z3328⟩,⟨⟨Z658,Z5270,Z658,Z658⟩,⟨(R u32 Z1581 32),(R Z7193 u99 99),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2432 112),Z3616⟩,⟨⟨Z936,Z6046,Z936,Z936⟩,⟨Z1864,(R Z7431 u122 122),Z1864,Z1864⟩,(R u113 Z2718 113),Z3877⟩⟩,⟨⟨⟨Z289,Z4926,Z289,Z289⟩,⟨Z1177,Z6715,Z1177,Z1177⟩,⟨Z2083,(R Z7670 u122 122),Z2083,Z2083⟩,(R u123 Z3088 123)⟩,⟨⟨(R Z510 u73 73),Z5139,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1445 96),(R Z6968 u122 122),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2327,Z3415⟩,⟨⟨Z705,Z5459,Z705,Z705⟩,⟨(R u32 Z1632 32),(R Z7260 u99 99),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u112 Z2473 112),Z3666⟩,⟨⟨Z1015,Z6138,Z1015,Z1015⟩,⟨Z1922,Z7505,Z1922,Z1922⟩,(R u120 Z2772 120),Z4344⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1028,Z6166,Z1028,Z1028⟩,⟨Z1932,(R Z7528 u122 122),Z1932,Z1932⟩,Z2777⟩,⟨⟨Z296,Z4956,Z296,Z296⟩,⟨Z1188,Z6732,Z1188,Z1188⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7686 u122 122),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3109⟩,⟨⟨Z522,Z5145,Z522,Z522⟩,⟨(R u96 Z1456 96),(R Z6992 u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2334,Z3434⟩,⟨⟨Z720,Z5511,Z720,Z720⟩,⟨(R u96 Z1643 96),Z7295,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2480 112),Z3679⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4763,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1070,Z6266,Z1070,Z1070⟩,⟨Z1962,(R Z7588 u99 99),Z1962,Z1962⟩,Z2839⟩,⟨⟨(R Z348 u67 67),Z5024,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1232 96),Z6812,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2183 u122 122),(R (R Z7773 u99 99) u122 122),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3164⟩,⟨⟨Z581,Z5190,Z581,Z581⟩,⟨Z1508,Z7061,Z1508,Z1508⟩,(R u48 Z2361 48),Z3465⟩,⟨⟨Z765,Z5746,Z765,Z765⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7337,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u113 Z2555 113),Z3761⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4850,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1121,(R Z6366 u99 99),Z1121,Z1121⟩,⟨Z2006,(R Z7609 u122 122),Z2006,Z2006⟩,(R u57 Z2950 57)⟩,⟨⟨Z383,Z5071,Z383,Z383⟩,⟨(R u89 Z1335 89),(R Z6852 u99 99),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R Z2237 u99 99),Z3235⟩,⟨⟨Z621,Z5253,Z621,Z621⟩,⟨(R u96 Z1556 96),Z7130,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2405 48),Z3533⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5990,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1822,(R Z7389 u122 122),Z1822,Z1822⟩,(R u120 Z2666 120),Z3859⟩⟩,⟨⟨⟨Z247,Z4881,Z247,Z247⟩,⟨Z1142,Z6538,Z1142,Z1142⟩,⟨(R u48 Z2048 48),Z7651,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u123 Z3045 123)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5108,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 Z1400 89),(R Z6950 u99 99),(R u89 Z1400 89),(R u89 Z1400 89)⟩,Z2295,Z3340⟩,⟨⟨(R Z667 u73 73),Z5298,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1602 96),Z7220,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2437 112),Z3632⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6078,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R Z1869 u99 99),(R Z7454 u99 99),(R Z1869 u99 99),(R Z1869 u99 99)⟩,(R u113 Z2726 113),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4741,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1034,Z6194,Z1034,Z1034⟩,⟨Z1943,(R Z7535 u99 99),Z1943,Z1943⟩,Z2785⟩,⟨⟨Z300,Z4984,Z300,Z300⟩,⟨Z1194,(R Z6745 u122 122),Z1194,Z1194⟩,⟨Z2144,(R Z7737 u99 99),Z2144,Z2144⟩,Z3121⟩,⟨⟨Z544,Z5157,Z544,Z544⟩,⟨Z1476,(R Z7002 u99 99),Z1476,Z1476⟩,Z2340,Z3446⟩,⟨⟨Z735,Z5618,Z735,Z735⟩,⟨(R u96 Z1648 96),(R Z7311 u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R u112 Z2487 112) u128 128),Z3716⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4773,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R Z1091 u81 81),Z6294,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1969,Z7593,Z1969,Z1969⟩,(R u120 Z2873 120)⟩,⟨⟨Z354,Z5058,Z354,Z354⟩,⟨(R u96 Z1241 96),Z6817,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2187 u122 122),(R Z7778 u99 99),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3181⟩,⟨⟨Z593,Z5211,Z593,Z593⟩,⟨Z1516,(R Z7086 u99 99),Z1516,Z1516⟩,(R u112 Z2375 112),Z3493⟩,⟨⟨Z774,Z5879,Z774,Z774⟩,⟨Z1755,(R Z7362 u99 99),Z1755,Z1755⟩,(R u123 (R u113 Z2603 113) 123),Z3794⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4857,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1126,(R Z6414 u99 99),Z1126,Z1126⟩,⟨Z2018,Z7614,Z2018,Z2018⟩,Z2958⟩,⟨⟨Z391,Z5078,Z391,Z391⟩,⟨(R u89 Z1341 89),(R Z6860 u122 122),(R u89 Z1341 89),(R u89 Z1341 89)⟩,(R u48 Z2260 48),(R u123 Z3255 123)⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5261,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),(R Z7140 u99 99),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2409 48),Z3589⟩,⟨⟨Z920,Z6014,Z920,Z920⟩,⟨Z1844,(R Z7414 u99 99),Z1844,Z1844⟩,(R u120 Z2673 120),Z3864⟩⟩,⟨⟨⟨Z267,Z4904,Z267,Z267⟩,⟨Z1148,(R Z6570 u99 99),Z1148,Z1148⟩,⟨(R u112 Z2065 112),(R Z7655 u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u123 (R Z3049 u121 121) 123)⟩,⟨⟨Z503,Z5124,Z503,Z503⟩,⟨Z1413,Z6961,Z1413,Z1413⟩,Z2312,Z3380⟩,⟨⟨Z676,Z5312,Z676,Z676⟩,⟨(R u96 Z1606 96),Z7226,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2461 48),Z3641⟩,⟨⟨Z989,Z6106,Z989,Z989⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7489,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R (R (R Z2757 u50 50) u53 53) u56 56),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4751,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1039,Z6230,Z1039,Z1039⟩,⟨Z1953,Z7568,Z1953,Z1953⟩,(R u120 Z2820 120)⟩,⟨⟨Z309,Z5002,Z309,Z309⟩,⟨Z1198,Z6772,Z1198,Z1198⟩,⟨Z2156,(R Z7745 u122 122),Z2156,Z2156⟩,Z3151⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5167,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R Z1489 u25 25),(R (R Z7006 u99 99) u122 122),(R Z1489 u25 25),(R Z1489 u25 25)⟩,Z2344,Z3452⟩,⟨⟨Z740,Z5658,Z740,Z740⟩,⟨(R u96 Z1653 96),Z7324,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2511 113),Z3733⟩⟩,⟨⟨⟨(R u3 Z146 3),Z4802,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1098,Z6318,Z1098,Z1098⟩,⟨Z1974,(R Z7598 u99 99),Z1974,Z1974⟩,(R (R u120 Z2888 120) u128 128)⟩,⟨⟨Z365,Z5062,Z365,Z365⟩,⟨(R u120 (R u96 Z1247 96) 120),(R Z6826 u122 122),(R u120 (R u96 Z1247 96) 120),(R u120 (R u96 Z1247 96) 120)⟩,⟨(R Z2212 u59 59),(R Z7783 u99 99),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3193⟩,⟨⟨Z605,Z5225,Z605,Z605⟩,⟨(R u32 Z1532 32),Z7100,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2385 112),Z3501⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5954,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1762,(R Z7366 u99 99),Z1762,Z1762⟩,(R u123 (R u113 Z2616 113) 123),Z3813⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4862,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1131,Z6454,Z1131,Z1131⟩,⟨(R Z2025 u99 99),Z7623,(R Z2025 u99 99),(R Z2025 u99 99)⟩,(R u123 Z3030 123)⟩,⟨⟨Z404,Z5093,Z404,Z404⟩,⟨Z1360,Z6904,Z1360,Z1360⟩,(R u112 Z2274 112),(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z652,Z5266,Z652,Z652⟩,⟨(R u32 Z1576 32),Z7153,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2429 112),Z3613⟩,⟨⟨(R Z932 u81 81),Z6034,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1859,(R Z7420 u122 122),Z1859,Z1859⟩,(R u113 Z2712 113),Z3874⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4911,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1164,(R Z6662 u122 122),Z1164,Z1164⟩,⟨(R u120 (R u112 Z2073 112) 120),Z7660,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,Z3078⟩,⟨⟨(R Z507 u73 73),Z5131,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u32 Z1432 32),Z6965,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2318,Z3397⟩,⟨⟨Z697,Z5368,Z697,Z697⟩,⟨(R u32 Z1627 32),(R Z7257 u99 99),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u48 Z2468 48),Z3661⟩,⟨⟨Z1005,Z6122,Z1005,Z1005⟩,⟨Z1918,(R Z7498 u122 122),Z1918,Z1918⟩,Z2769,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4758,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1044,Z6246,Z1044,Z1044⟩,⟨Z1957,Z7573,Z1957,Z1957⟩,Z2827⟩,⟨⟨Z329,Z5016,Z329,Z329⟩,⟨(R u32 Z1209 32),Z6806,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2167,(R Z7767 u122 122),Z2167,Z2167⟩,(R Z3156 u121 121)⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5178,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1502,(R Z7028 u122 122),Z1502,Z1502⟩,(R u48 Z2350 48),Z3458⟩,⟨⟨Z761,Z5733,Z761,Z761⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7329 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2549 113),Z3756⟩⟩,⟨⟨⟨Z159,Z4811,Z159,Z159⟩,⟨Z1104,(R Z6338 u122 122),Z1104,Z1104⟩,⟨Z1990,(R (R Z7602 u99 99) u122 122),Z1990,Z1990⟩,(R u57 (R u49 Z2898 49) 57)⟩,⟨⟨Z378,Z5066,Z378,Z378⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6848 u99 99),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u123 Z2227 123),(R Z7790 u99 99),(R u123 Z2227 123),(R u123 Z2227 123)⟩,(R Z3208 u128 128)⟩,⟨⟨Z614,Z5237,Z614,Z614⟩,⟨(R u96 Z1546 96),Z7111,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2390 112),Z3524⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5970,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7374 u122 122),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R (R Z2652 u50 50) u51 51),Z3823⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4869,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1138,Z6470,Z1138,Z1138⟩,⟨(R Z2029 u99 99),Z7629,(R Z2029 u99 99),(R Z2029 u99 99)⟩,(R u123 Z3035 123)⟩,⟨⟨Z472,Z5101,Z472,Z472⟩,⟨(R u123 (R u89 Z1390 89) 123),Z6926,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,(R u112 Z2281 112),Z3333⟩,⟨⟨Z659,Z5272,Z659,Z659⟩,⟨(R u32 Z1582 32),(R Z7206 u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2433 112),Z3617⟩,⟨⟨(R u3 Z942 3),Z6050,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R Z1865 u99 99),Z7433,(R Z1865 u99 99),(R Z1865 u99 99)⟩,(R u113 Z2719 113),Z3878⟩⟩,⟨⟨⟨Z291,Z4927,Z291,Z291⟩,⟨Z1178,Z6718,Z1178,Z1178⟩,⟨(R u57 Z2089 57),Z7672,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u3 Z517 3),Z5140,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u96 Z1446 96),Z6970,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2328,Z3417⟩,⟨⟨Z706,Z5473,Z706,Z706⟩,⟨(R u32 Z1633 32),(R Z7261 u99 99),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u112 Z2474 112),Z3668⟩,⟨⟨Z1018,Z6142,Z1018,Z1018⟩,⟨Z1923,(R Z7509 u122 122),Z1923,Z1923⟩,(R u120 Z2773 120),Z4392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z4664,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨Z1029,Z6170,Z1029,Z1029⟩,⟨Z1934,(R Z7531 u99 99),Z1934,Z1934⟩,Z2778⟩,⟨⟨Z297,Z4957,Z297,Z297⟩,⟨Z1189,Z6735,Z1189,Z1189⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7734 u99 99),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u3 Z529 3),Z5146,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1457 96),Z6994,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2337,Z3437⟩,⟨⟨Z721,Z5537,Z721,Z721⟩,⟨(R u96 Z1644 96),(R Z7298 u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2481 112),Z3684⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4766,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1076,Z6274,Z1076,Z1076⟩,⟨Z1963,Z7589,Z1963,Z1963⟩,(R u120 Z2867 120)⟩,⟨⟨(R Z349 u67 67),Z5039,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1235 96),Z6813,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2184,(R Z7775 u99 99),Z2184,Z2184⟩,Z3166⟩,⟨⟨Z588,Z5197,Z588,Z588⟩,⟨(R u89 Z1509 89),(R Z7065 u122 122),(R u89 Z1509 89),(R u89 Z1509 89)⟩,(R u48 Z2362 48),Z3488⟩,⟨⟨Z767,Z5759,Z767,Z767⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7340 u122 122),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u113 Z2558 113),Z3762⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4851,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1122,Z6370,Z1122,Z1122⟩,⟨Z2007,Z7611,Z2007,Z2007⟩,(R u57 Z2952 57)⟩,⟨⟨Z385,Z5072,Z385,Z385⟩,⟨(R u89 Z1336 89),(R (R Z6853 u99 99) u122 122),(R u89 Z1336 89),(R u89 Z1336 89)⟩,(R u48 Z2247 48),(R u123 Z3248 123)⟩,⟨⟨Z622,Z5258,Z622,Z622⟩,⟨(R u96 Z1557 96),(R Z7134 u122 122),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2406 48),Z3534⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z5994 u99 99),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1828,(R Z7396 u122 122),Z1828,Z1828⟩,Z2670,Z3860⟩⟩,⟨⟨⟨Z261,Z4887,Z261,Z261⟩,⟨Z1143,Z6546,Z1143,Z1143⟩,⟨(R u112 Z2058 112),(R Z7652 u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u123 (R Z3046 u121 121) 123)⟩,⟨⟨Z497,Z5110,Z497,Z497⟩,⟨(R u123 (R u89 Z1401 89) 123),Z6954,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,Z2305,Z3372⟩,⟨⟨(R Z669 u73 73),Z5304,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1603 96),Z7222,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2456 48),Z3633⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z6090 u122 122),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1870,(R Z7457 u99 99),Z1870,Z1870⟩,Z2731,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4743,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1036,(R Z6198 u99 99),Z1036,Z1036⟩,⟨Z1948,(R (R Z7536 u99 99) u122 122),Z1948,Z1948⟩,Z2787⟩,⟨⟨(R u3 Z305 3),Z4988,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1195,(R Z6755 u99 99),Z1195,Z1195⟩,⟨Z2145,(R (R Z7738 u99 99) u122 122),Z2145,Z2145⟩,Z3141⟩,⟨⟨Z545,Z5158,Z545,Z545⟩,⟨Z1480,(R Z7003 u99 99),Z1480,Z1480⟩,Z2341,Z3447⟩,⟨⟨Z736,Z5635,Z736,Z736⟩,⟨(R u96 Z1649 96),Z7320,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2506 113),Z3719⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4774,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R Z1093 u81 81),Z6302,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1970,(R Z7594 u122 122),Z1970,Z1970⟩,(R u120 Z2876 120)⟩,⟨⟨Z356,Z5059,Z356,Z356⟩,⟨(R u120 (R u96 Z1242 96) 120),(R Z6820 u99 99),(R u120 (R u96 Z1242 96) 120),(R u120 (R u96 Z1242 96) 120)⟩,⟨(R Z2188 u122 122),(R (R Z7779 u99 99) u122 122),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3182⟩,⟨⟨Z595,Z5213,Z595,Z595⟩,⟨(R u32 Z1521 32),Z7088,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2376 112),Z3495⟩,⟨⟨Z775,Z5883,Z775,Z775⟩,⟨Z1758,(R Z7363 u99 99),Z1758,Z1758⟩,(R u113 Z2605 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4858,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1127,Z6418,Z1127,Z1127⟩,⟨Z2019,(R Z7615 u122 122),Z2019,Z2019⟩,Z2959⟩,⟨⟨Z392,Z5083,Z392,Z392⟩,⟨Z1347,Z6864,Z1347,Z1347⟩,(R u48 Z2261 48),(R Z3261 u128 128)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5262,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),(R Z7141 u99 99),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2410 48),Z3591⟩,⟨⟨Z924,(R Z6018 u122 122),Z924,Z924⟩,⟨Z1856,Z7415,Z1856,Z1856⟩,Z2674,Z3866⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4906,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1159,(R Z6574 u99 99),Z1159,Z1159⟩,⟨(R u112 Z2067 112),(R Z7656 u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u123 (R Z3051 u121 121) 123)⟩,⟨⟨Z504,Z5125,Z504,Z504⟩,⟨(R u32 Z1419 32),(R Z6962 u99 99),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2313,Z3392⟩,⟨⟨Z693,Z5342,Z693,Z693⟩,⟨(R u96 Z1607 96),(R Z7229 u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u48 Z2462 48),Z3644⟩,⟨⟨Z992,Z6110,Z992,Z992⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7492 u99 99),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R (R Z2759 u50 50) u53 53),Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4753,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1040,Z6234,Z1040,Z1040⟩,⟨Z1954,(R Z7569 u99 99),Z1954,Z1954⟩,(R u120 Z2821 120)⟩,⟨⟨Z310,Z5007,Z310,Z310⟩,⟨Z1199,Z6775,Z1199,Z1199⟩,⟨Z2159,(R Z7751 u122 122),Z2159,Z2159⟩,(R Z3152 u121 121)⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5173,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u89 Z1497 89),(R Z7008 u99 99),(R u89 Z1497 89),(R u89 Z1497 89)⟩,Z2345,Z3454⟩,⟨⟨Z747,Z5712,Z747,Z747⟩,⟨(R u96 Z1655 96),Z7325,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2513 113),Z3735⟩⟩,⟨⟨⟨(R u3 Z148 3),Z4804,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨Z1101,Z6322,Z1101,Z1101⟩,⟨Z1976,(R Z7599 u99 99),Z1976,Z1976⟩,(R (R u120 Z2890 120) u128 128)⟩,⟨⟨Z372,Z5063,Z372,Z372⟩,⟨(R u89 Z1281 89),(R Z6839 u99 99),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2214 u59 59),(R (R Z7784 u99 99) u122 122),(R Z2214 u59 59),(R Z2214 u59 59)⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z606,Z5227,Z606,Z606⟩,⟨(R u32 Z1533 32),(R Z7104 u122 122),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2386 112),Z3514⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5958,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1763,(R (R Z7367 u99 99) u122 122),Z1763,Z1763⟩,Z2628,Z3816⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4863,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1133,(R Z6458 u99 99),Z1133,Z1133⟩,⟨(R Z2026 u99 99),(R Z7624 u122 122),(R Z2026 u99 99),(R Z2026 u99 99)⟩,(R u123 Z3031 123)⟩,⟨⟨Z405,Z5095,Z405,Z405⟩,⟨(R (R Z1383 u25 25) u59 59),(R Z6908 u99 99),(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,(R u112 Z2275 112),Z3318⟩,⟨⟨Z653,Z5267,Z653,Z653⟩,⟨(R u32 Z1578 32),Z7175,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2430 112),Z3614⟩,⟨⟨(R Z933 u81 81),Z6038,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1860,Z7422,Z1860,Z1860⟩,(R u113 Z2713 113),Z3875⟩⟩,⟨⟨⟨Z283,Z4914,Z283,Z283⟩,⟨Z1167,(R Z6678 u122 122),Z1167,Z1167⟩,⟨(R u112 Z2074 112),(R Z7664 u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u123 Z3086 123)⟩,⟨⟨(R Z508 u73 73),Z5133,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1440 96),Z6966,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2319,Z3399⟩,⟨⟨Z702,Z5379,Z702,Z702⟩,⟨(R u32 Z1628 32),(R Z7258 u99 99),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u48 Z2471 48),Z3663⟩,⟨⟨Z1010,Z6130,Z1010,Z1010⟩,⟨Z1919,Z7500,Z1919,Z1919⟩,Z2770,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4759,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z6254,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1958,Z7574,Z1958,Z1958⟩,Z2830⟩,⟨⟨Z335,Z5019,Z335,Z335⟩,⟨(R u32 Z1215 32),Z6808,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2169,(R Z7769 u99 99),Z2169,Z2169⟩,(R Z3157 u121 121)⟩,⟨⟨Z565,Z5184,Z565,Z565⟩,⟨(R u89 Z1503 89),Z7055,(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u48 Z2351 48),Z3460⟩,⟨⟨Z762,Z5738,Z762,Z762⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7331,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2551 113),Z3758⟩⟩,⟨⟨⟨Z161,Z4812,Z161,Z161⟩,⟨Z1105,Z6346,Z1105,Z1105⟩,⟨Z1993,(R Z7604 u99 99),Z1993,Z1993⟩,(R u57 (R u49 Z2901 49) 57)⟩,⟨⟨Z379,Z5067,Z379,Z379⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z6849 u99 99),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2228,(R (R Z7791 u99 99) u122 122),Z2228,Z2228⟩,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z616,Z5240,Z616,Z616⟩,⟨(R u96 Z1547 96),(R Z7115 u122 122),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2402 48),Z3525⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5974,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1818,(R Z7380 u122 122),Z1818,Z1818⟩,(R u120 Z2660 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4871,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1139,(R Z6482 u122 122),Z1139,Z1139⟩,⟨(R u48 Z2035 48),(R Z7631 u122 122),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u123 Z3042 123)⟩,⟨⟨Z478,Z5103,Z478,Z478⟩,⟨(R u123 Z1396 123),Z6927,(R u123 Z1396 123),(R u123 Z1396 123)⟩,(R u112 Z2286 112),Z3335⟩,⟨⟨Z660,Z5280,Z660,Z660⟩,⟨(R u96 Z1599 96),Z7215,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2434 112),Z3618⟩,⟨⟨(R u3 Z953 3),Z6054,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R Z1866 u99 99),(R Z7444 u99 99),(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u113 Z2720 113),Z3879⟩⟩,⟨⟨⟨Z292,Z4932,Z292,Z292⟩,⟨Z1184,(R Z6722 u99 99),Z1184,Z1184⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7679 u122 122),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3105⟩,⟨⟨Z518,Z5141,Z518,Z518⟩,⟨(R u96 Z1450 96),(R Z6973 u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2331,Z3418⟩,⟨⟨Z714,Z5474,Z714,Z714⟩,⟨(R u32 Z1636 32),(R (R Z7262 u99 99) u122 122),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2476 112),Z3670⟩,⟨⟨Z1019,Z6146,Z1019,Z1019⟩,⟨Z1924,Z7511,Z1924,Z1924⟩,(R u120 Z2774 120),Z4396⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24870 ok24870)
