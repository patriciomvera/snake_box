import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s34561 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3490145) (lf 1125982378402938902) (lf 1138821)) (node (lf 11879686309) (lf 6715398556030482104350) (lf 11879686309) (lf 11879686309)) (node (lf 61028197556295) (lf 7896134315027861192776) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639378441399271468) (lf 1044926383820439590) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 43433863667727) (lf 981902379597906006) (lf 9224263843047671382058) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 7379508369780556333096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8117540287063797563540) (lf 9372026971011221946454) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 974965) (lf 1044946175029739594) (lf 974965) (lf 974965))) (node (node (lf 87421711769739) (lf 9371864802941729341456) (lf 87421711769739) (lf 87421711769739)) (node (lf 8523341879) (lf 9371873825534146887724) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029675162) (lf 1157506477624295438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 90167872618504) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 99517145063557) (lf 6420178592157042720796) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023060679) (lf 8855392017465150701620) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925349) (lf 1157540563022135318) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 747675611254013966) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581647) (lf 3408241) (lf 8781541981979301953572) (lf 581647)) (node (lf 131403519221903) (lf 9150404802561591132190) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532717199) (lf 9372081006510169096264) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007368016167084) (lf 1157536166317735978) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11879456911) (lf 7379400270195359711248) (lf 945863681806843972) (lf 11879456911)) (node (lf 12416639129) (lf 7896107275837910876200) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631447) (lf 141296773898254) (lf 122609976631447) (lf 122609976631447)) (node (lf 13724936103172250435636) (lf 1157554862176436328) (lf 13724936103172250435636) (lf 13724936103172250435636))) (node (node (lf 10478164982626875818004) (lf 6420178589958019465240) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 516145) (lf 7896026214343152943150) (lf 516145) (lf 516145)) (node (lf 14832804045) (lf 1157536164438687758) (lf 14832804045) (lf 14832804045)) (node (lf 1153061708313116862) (lf 1044942872669356040) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 100067236446375) (lf 7379454319987958022172) (lf 100067236446375) (lf 100067236446375)) (node (lf 119310502125765) (lf 9150512902146787754038) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 882794047985975322) (lf 16040911047) (lf 16040911047)) (node (lf 3506477) (lf 909805197973864462) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13624270987) (lf 3219847) (lf 7453367402570055188518) (lf 13624270987)) (node (lf 3288702993) (lf 8043699237328807100446) (lf 3288702993) (lf 3288702993)) (node (lf 7583965257) (lf 9150666036628746534988) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735783) (lf 891820489163980868) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 810733705035423876) (lf 8855193839290336739344) (lf 1062958371630317638) (lf 810733705035423876)) (node (lf 138001394393243) (lf 9371909852132142661672) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 88521021014024) (lf 16711885015) (lf 16711885015)) (node (lf 140754200232120) (lf 141303217045614) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 52231030431771) (lf 7600842268271616311320) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105529) (lf 9150503890549486485550) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 1157509776561881108) (lf 14967070879) (lf 14967070879)) (node (lf 3449251) (lf 1062964968028782600) (lf 3449251) (lf 3449251))) (node (node (lf 8560118009301034123428) (lf 8043600157037493141532) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 181425459003467) (lf 9150485882748046737466) (lf 181425459003467) (lf 181425459003467)) (node (lf 132506789388489) (lf 1125988427864424474) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178821) (lf 7305604289999667413014) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13758603397) (lf 878304192388087836) (lf 1044926380934758438) (lf 13758603397)) (node (lf 1523892) (lf 9150666011339979096094) (lf 1523892) (lf 1523892)) (node (lf 119861130453186) (lf 9298239990318203011150) (lf 119861130453186) (lf 119861130453186)) (node (lf 9372026984762365821102) (lf 909835987185123398) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117659959230615) (lf 7527109330774125920272) (lf 1126015363751788626) (lf 117659959230615)) (node (lf 8389107757) (lf 7822230229749414133804) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357895706) (lf 115459526115336) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204578660539) (lf 738672804676943880) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 270365) (lf 8043681219631762702360) (lf 270365) (lf 270365)) (node (lf 112713432342661) (lf 9298122879135705120814) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827037) (lf 141297177231380) (lf 1827037) (lf 1827037)) (node (lf 3473689) (lf 6124994650483552600078) (lf 3473689) (lf 3473689))) (node (node (lf 837765199746654346) (lf 8043735265026314502172) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912724082885) (lf 8855419042361449857082) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726059) (lf 1071946882073083940) (lf 15906726059) (lf 15906726059)) (node (lf 3342667) (lf 7305793441184017317910) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1220741) (lf 3211625) (lf 747682208323780634) (lf 1220741)) (node (lf 130304812884133) (lf 7895990176750040891422) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197556239) (lf 8043744296414825070664) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127639725) (lf 1071947981584711718) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113811198697611) (lf 5756068777307456864272) (lf 1062942978467528746) (lf 113811198697611)) (node (lf 12819292311) (lf 8855256902879259574312) (lf 12819292311) (lf 12819292311)) (node (lf 990910679573102740) (lf 9150666044325327929434) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 974931) (lf 1157555959674814538) (lf 974931) (lf 974931))) (node (node (lf 120407194820747) (lf 9371873810140984098832) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819325111) (lf 9150548925446248644652) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 1157509776159227918) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513899808129212) (lf 1062940778772611080) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 810742502202318980) (lf 7379409283991684235292) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1035941177416278210) (lf 9150666023434607001652) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1925315) (lf 1071945232067444758) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 7453250295785603809294) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9666409167489918418952) (lf 3506545) (lf 909817292601770020) (lf 9666409167489918418952)) (node (lf 131403384971407) (lf 7600896314765679738910) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125297862) (lf 8043735291414593568844) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007367613317292) (lf 1157552658992398378) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 29139004497941) (lf 8043483056850111528976) (lf 107760059318340) (lf 29139004497941)) (node (lf 16711622837) (lf 9298059825442386935848) (lf 16711622837) (lf 16711622837)) (node (lf 972895731106496662) (lf 141303082745889) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 69827109511223) (lf 141302814376040) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10537361557) (lf 8043492068447412797464) (lf 10537361557) (lf 10537361557)) (node (lf 96718788214909369626001440) (lf 7527109347266800336942) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 1157552657113350158) (lf 6376087639) (lf 6376087639)) (node (lf 1056889) (lf 107760058925064) (lf 1056889) (lf 1056889))) (node (node (lf 1384489) (lf 9297933718055750565916) (lf 1384489) (lf 1384489)) (node (lf 128107132035269) (lf 8855401025763917086774) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 909815645750247450) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 945833994992893966) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10537279627) (lf 3441021) (lf 7748524314949199642662) (lf 10537279627)) (node (lf 7583703057) (lf 8043708244528061857822) (lf 7583703057) (lf 7583703057)) (node (lf 14027448521) (lf 9372062994310682837068) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735727) (lf 945863684692525124) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2080579607) (lf 7895981161854204739600) (lf 1126008766682005574) (lf 2080579607)) (node (lf 138001528610971) (lf 9371927866530652176424) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368537) (lf 141298384551944) (lf 14564368537) (lf 14564368537)) (node (lf 8523849851) (lf 137449758998644) (lf 8523849851) (lf 8523849851))) (node (node (lf 86441664234464075638292494) (lf 7822230218754297856024) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 9445588753034933305504) (lf 7896134300734210031662) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587343) (lf 882794047583322132) (lf 17114587343) (lf 17114587343)) (node (lf 3358983) (lf 1062977062656868360) (lf 3358983) (lf 3358983))) (node (node (lf 1044936280432255140) (lf 7600896313666168111132) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 120410416439435) (lf 7896134307331279798330) (lf 120410416439435) (lf 120410416439435)) (node (lf 136905372803241) (lf 765702107411333156) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342661) (lf 738672810045767702) (lf 3342661) (lf 3342661)))) (node (node (node (lf 918820095555354756) (lf 981891931754414110) (lf 91267384901670) (lf 918820095555354756)) (node (lf 64324987297813) (lf 9372080983420424912926) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158293) (lf 9372081009808703979598) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129856946281) (lf 1044943976006484038) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84628054252200188107210772) (lf 9297996761853464100880) (lf 137447141720180) (lf 84628054252200188107210772)) (node (lf 12685107357) (lf 8043618180232095678508) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139083) (lf 141302814277640) (lf 138003542139083) (lf 138003542139083)) (node (lf 1144052860663316666) (lf 891795194289242120) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1319069) (lf 8855355973274968883224) (lf 1319069) (lf 1319069)) (node (lf 125908377247941) (lf 9150666020136072118318) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826977) (lf 1157562553120800788) (lf 1826977) (lf 1826977)) (node (lf 3293467) (lf 7453160223793056235534) (lf 3293467) (lf 3293467))) (node (node (lf 1053944579064422538) (lf 9298140883638609985564) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 130305886871749) (lf 9150666026733141884986) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250187) (lf 1125990077601628196) (lf 16846250187) (lf 16846250187)) (node (lf 3359055) (lf 891795197376643094) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 13221666949) (lf 3244397) (lf 891797396534116378) (lf 13221666949)) (node (lf 1433647) (lf 9371729702649489375262) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 9371909869724328706120) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091597) (lf 141298385207334) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 927837190414786698) (lf 7526956208386795044880) (lf 8707755023276515573828) (lf 927837190414786698)) (node (lf 8120639543) (lf 8043618178033072422952) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003799) (lf 9372063002007264231514) (lf 65426781003799) (lf 65426781003799)) (node (lf 8121131061) (lf 1126010968322555978) (lf 8121131061) (lf 8121131061))) (node (node (lf 981871590655615114) (lf 9298275985030361579536) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819292335) (lf 9298239971626505338924) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 1157516373229092878) (lf 6241820701) (lf 6241820701)) (node (lf 69827243663423) (lf 891806189405683720) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1026919682631049348) (lf 7895918118056491204636) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259987013) (lf 8043618185729653817398) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 88520753332246) (lf 15638241445) (lf 15638241445)) (node (lf 3506473) (lf 8781415869095107444750) (lf 3506473) (lf 3506473)))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 1125990074984333348) (lf 40134926016521)) (node (lf 8781442908838841073806) (lf 8855274911780210950174) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125265038) (lf 9371900864724097204300) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856700463) (lf 93466273333281) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1243039680132481045) (lf 6862900443329807499280) (lf 909835984299442246) (lf 1243039680132481045)) (node (lf 34638576050203) (lf 9298077839840896450600) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385289) (lf 88520215609352) (lf 5973385289) (lf 5973385289)) (node (lf 69826975031351) (lf 1157562558757945448) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14832345237) (lf 6715371531134182948888) (lf 14832345237) (lf 14832345237)) (node (lf 1564833) (lf 9297996778346138517550) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 1157555955648282638) (lf 8523604055) (lf 8523604055)) (node (lf 2105593) (lf 108859436351496) (lf 2105593) (lf 2105593))) (node (node (lf 57727112224777) (lf 8855220867485170778140) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249747652) (lf 9371927874227233570870) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500509225) (lf 1062938033081122842) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506491) (lf 1125977980356427790) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13758603403) (lf 3359103) (lf 909818391979180070) (lf 13758603403)) (node (lf 11879686313) (lf 8043735266125826129950) (lf 11879686313) (lf 11879686313)) (node (lf 14027432081) (lf 9150548944137946316878) (lf 14027432081) (lf 14027432081)) (node (lf 131407411798191) (lf 1157554859760517188) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 5838725143) (lf 7600842263873569800208) (lf 111058594201674) (lf 5838725143)) (node (lf 138001260044443) (lf 9298275998224501112872) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398278219) (lf 141300398063624) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 747675606019325960) (lf 8389615675) (lf 8389615675))) (node (node (lf 87421577519247) (lf 7896026202248525037592) (lf 87421577519247) (lf 87421577519247)) (node (lf 1728707) (lf 9298086850338686091310) (lf 1728707) (lf 1728707)) (node (lf 778329) (lf 1157536164841340948) (lf 778329) (lf 778329)) (node (lf 3440913) (lf 129750157590536) (lf 3440913) (lf 3440913))) (node (node (lf 163830319906859) (lf 9150422815860589019164) (lf 163830319906859) (lf 163830319906859)) (node (lf 8634058123378647646346) (lf 9371873833230728282170) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9150666052579048063144) (lf 891802896977936420) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424585) (lf 7305658333195195957270) (lf 3424585) (lf 3424585)))) (node (node (node (lf 918828892453732484) (lf 927851487487967304) (lf 7748515309948968140842) (lf 918828892453732484)) (node (lf 12416622741) (lf 7379481348182792060968) (lf 12416622741) (lf 12416622741)) (node (lf 102762974726248130400632852) (lf 9372026969911710318676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111225898279994892218925104) (lf 1157555959406379078) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 972878685320454294) (lf 7896107262643771342864) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16980091061) (lf 8855355984270085161004) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356811) (lf 141303216979976) (lf 138003676356811) (lf 138003676356811)) (node (lf 68727732084845) (lf 82471156891656) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1315079681447624741) (lf 8855401009271242670104) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8412634141899923931268) (lf 9372062977818008420398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1810593) (lf 765700457405693974) (lf 1810593) (lf 1810593)) (node (lf 3473693) (lf 7748326143371455447054) (lf 3473693) (lf 3473693))) (node (node (lf 59927477723179) (lf 6715371534432717832222) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306155323589) (lf 9372062984415078187066) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 882796797234806822) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 909809596020375574) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 319497) (lf 3211631) (lf 7453232293481722200100) (lf 319497)) (node (lf 61026049777679) (lf 8043591150937750011934) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439695047) (lf 9298239987019668127816) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104127590573) (lf 1157532867782803498) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10035244966473436872712) (lf 8043465042451602014224) (lf 9224281871739832057924) (lf 10035244966473436872712)) (node (lf 8120639529) (lf 9371783751342576058408) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748167) (lf 9372081028500401651824) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867093) (lf 1157555960211685458) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1286173) (lf 6862891440528599253016) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 7379508373079091216430) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 1157532865903755278) (lf 14832853205) (lf 14832853205)) (node (lf 115457138711704186097745982) (lf 93466273333256) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 100617059377319) (lf 9297870667660967264284) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135754527527676485877828) (lf 9371846809433940754486) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1062977070777794724) (lf 747686059164614682) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3309867) (lf 882783600209592334) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1400971) (lf 3449251) (lf 7748398214159633039398) (lf 1400971)) (node (lf 3288719405) (lf 7600959365160463040542) (lf 3288719405) (lf 3288719405)) (node (lf 5436465169) (lf 8855419052257054507084) (lf 5436465169) (lf 5436465169)) (node (lf 1648379043718479918) (lf 93469293854762) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 117108257235077) (lf 9297870661063897497616) (lf 1044943973120802886) (lf 117108257235077)) (node (lf 11585104751533025091610) (lf 9150512894450206359592) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973286937) (lf 82465586855944) (lf 5973286937) (lf 5973286937)) (node (lf 66528440393785) (lf 1126029660020228204) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 34636696870935) (lf 7895963151853741735960) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548449) (lf 9150485876150976970798) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 141296774594574) (lf 8523603999) (lf 8523603999)) (node (lf 3252619) (lf 1044946171204288520) (lf 3252619) (lf 3252619))) (node (node (lf 128104447402149) (lf 9150395794262824747036) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 9372080996614564446262) (lf 1663051) (lf 1663051)) (node (lf 1621361843598065704) (lf 88521021751322) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3473729) (lf 747678909788897300) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13758505093) (lf 3506559) (lf 945847188998209574) (lf 13758505093)) (node (lf 16174686377) (lf 8855419026968287068190) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 9150566958536455831630) (lf 1728595) (lf 1728595)) (node (lf 140203773255855) (lf 141300398456900) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 118209782210711) (lf 7822230214356251344912) (lf 1044950570190569554) (lf 118209782210711)) (node (lf 8389107771) (lf 7600842279266732589100) (lf 8389107771) (lf 8389107771)) (node (lf 50033349713947) (lf 141300532297736) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243499579) (lf 78073110315016) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8191210140627843104910) (lf 7379535382582227583000) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178126521434181) (lf 9371900848231422787630) (lf 178126521434181) (lf 178126521434181)) (node (lf 729169) (lf 1157552657516003348) (lf 729169) (lf 729169)) (node (lf 3326229) (lf 130849803452424) (lf 3326229) (lf 3326229))) (node (node (lf 102815948431499) (lf 8043681221830785957916) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928551710789) (lf 8855401027962940342330) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052578913616040) (lf 1157540563961659428) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3162443) (lf 9224119716864478986262) (lf 3162443) (lf 3162443)))) (node (node (node (lf 43432789811215) (lf 1144026468625399884) (lf 9224254835848416624682) (lf 43432789811215)) (node (lf 846777897163456660) (lf 8855220874082240544808) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 117112149942421) (lf 9298140915524447191126) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057660081) (lf 141300532691014) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50029859676187) (lf 9371846788543219826704) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341807) (lf 7896134299634698403884) (lf 4228341807) (lf 4228341807)) (node (lf 138003407855771) (lf 17247944712) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658419772) (lf 84670180179976) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 160532187676709) (lf 9298275989428408090648) (lf 160532187676709) (lf 160532187676709)) (node (lf 47834058006599) (lf 7527172400960118521908) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105553) (lf 891801246972297238) (lf 2105553) (lf 2105553)) (node (lf 3440927) (lf 738668412133474318) (lf 3440927) (lf 3440927))) (node (node (lf 130304007577771) (lf 8043537107742221467678) (lf 130304007577771) (lf 130304007577771)) (node (lf 15906611405) (lf 8855355999663247949896) (lf 15906611405) (lf 15906611405)) (node (lf 68726792233005) (lf 909818394999078950) (lf 68726792233005) (lf 68726792233005)) (node (lf 3375457) (lf 1044917584841736214) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 1597573) (lf 3514795) (lf 1125982378402955286) (lf 1597573)) (node (lf 130304007577765) (lf 6862972508620426952734) (lf 130304007577765) (lf 130304007577765)) (node (lf 43435743043599) (lf 8855365006862502707272) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057873101) (lf 1157552658723962918) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 113810124972175) (lf 1144034165206794330) (lf 7748542331546732412970) (lf 113810124972175)) (node (lf 12416639143) (lf 7822230227550390878248) (lf 12416639143) (lf 12416639143)) (node (lf 990910679573217428) (lf 9298276023513268551766) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1007733) (lf 1157552661139882058) (lf 1007733) (lf 1007733))) (node (node (lf 102815008792731) (lf 7896134284241535614992) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228243487) (lf 7896161321232462676012) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029609626) (lf 725162012908371982) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180221) (lf 765703198936973320) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 125906229469349) (lf 6641539521041959993372) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023109831) (lf 9150539922645040398388) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876163) (lf 1044923634303172630) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 747675611388231694) (lf 3309861) (lf 3309861)))) (node (node (node (lf 319511) (lf 3441009) (lf 891802893958037540) (lf 319511)) (node (lf 105015105904807) (lf 9371765731446508404766) (lf 105015105904807) (lf 105015105904807)) (node (lf 131406606491847) (lf 8855365009061525962828) (lf 131406606491847) (lf 131406606491847)) (node (lf 8855504637150434525356) (lf 945849391041364010) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14026940559) (lf 7526974222785304559632) (lf 1062957271984472132) (lf 14026940559)) (node (lf 16711622839) (lf 8043681228427855724584) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 88520216551438) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523817079) (lf 1071984265468428392) (lf 8523817079) (lf 8523817079))) (node (node (lf 85837127663781805736280084) (lf 6862900447727854010392) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499769) (lf 8855256906177794457646) (lf 499769) (lf 499769)) (node (lf 16980353237) (lf 945844441963970574) (lf 16980353237) (lf 16980353237)) (node (lf 2105473) (lf 1062957271447273480) (lf 2105473) (lf 2105473))) (node (node (lf 126455515512999) (lf 8043537106642709839900) (lf 126455515512999) (lf 126455515512999)) (node (lf 128106595147973) (lf 9371873831031705026614) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 1157532866709061658) (lf 16040911015) (lf 16040911015)) (node (lf 3522861) (lf 8707809036785230168078) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11476885643) (lf 3375485) (lf 7748515307749944885286) (lf 11476885643)) (node (lf 7583703085) (lf 9298077834343338311710) (lf 7583703085) (lf 7583703085)) (node (lf 5436416017) (lf 9298239989218691383372) (lf 5436416017) (lf 5436416017)) (node (lf 132507192058063) (lf 1157533969039278148) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 954848893111279748) (lf 9150341744470226436112) (lf 1071965570885075014) (lf 954848893111279748)) (node (lf 12819325099) (lf 8855419032465845207080) (lf 12819325099) (lf 12819325099)) (node (lf 14564384921) (lf 90170758299656) (lf 14564384921) (lf 14564384921)) (node (lf 1153058409375531192) (lf 1126030759531855982) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 34636696838159) (lf 7895990173451506008088) (lf 34636696838159) (lf 34636696838159)) (node (lf 1450145) (lf 9298077843139431333934) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 1157516373631746068) (lf 14967038159) (lf 14967038159)) (node (lf 3482023) (lf 1071972167417741320) (lf 3482023) (lf 3482023))) (node (node (lf 1044931881915957412) (lf 9371765730346996776988) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 181425459019851) (lf 8043699252721969889338) (lf 181425459019851) (lf 181425459019851)) (node (lf 132506789388457) (lf 1157562553523453978) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195205) (lf 693636813771980822) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13758734469) (lf 981891931620196380) (lf 8781713119864653971494) (lf 13758734469)) (node (lf 1523894) (lf 9298239963929923944478) (lf 1523894) (lf 1523894)) (node (lf 1744981) (lf 9372026966613175435342) (lf 1744981) (lf 1744981)) (node (lf 9372026984762097385646) (lf 1157536168196784198) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117659959279767) (lf 7600896307069098344464) (lf 130849803501678) (lf 117659959279767)) (node (lf 8389107741) (lf 9297969755648862617644) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439179) (lf 115457378631688) (lf 121510733439179) (lf 121510733439179)) (node (lf 138004481663163) (lf 747680004065902600) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 270361) (lf 9150485864056349065240) (lf 270361) (lf 270361)) (node (lf 125908377215173) (lf 9371909855430677545006) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827033) (lf 88520619114516) (lf 1827033) (lf 1827033)) (node (lf 3490073) (lf 6272568603073497448462) (lf 3490073) (lf 3490073))) (node (node (lf 1053944579064430763) (lf 8043744272225569259548) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 130306155323595) (lf 9150566947541339553850) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846282987) (lf 1157555957124677668) (lf 16846282987) (lf 16846282987)) (node (lf 3391821) (lf 8781532967083465801750) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1351813) (lf 3228009) (lf 747682208457998362) (lf 1351813)) (node (lf 15906218149) (lf 8043564129339985739806) (lf 15906218149) (lf 15906218149)) (node (lf 61028197523471) (lf 8855401035659521736776) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307900154029) (lf 1157555957258895398) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113811198828687) (lf 6346364587667236257808) (lf 93466408157226) (lf 113811198828687)) (node (lf 12282290327) (lf 9150404808059149271080) (lf 12282290327) (lf 12282290327)) (node (lf 1761367) (lf 9298239996915272777818) (lf 1761367) (lf 1761367)) (node (lf 1007699) (lf 141300801110090) (lf 1007699) (lf 1007699))) (node (node (lf 120409073901723) (lf 9371900831738748370960) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325103) (lf 8855419034664868462636) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 738678859104550926) (lf 6241869853) (lf 6241869853)) (node (lf 1153060608667254972) (lf 91267250044936) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1026919682631073957) (lf 7526983236581629083676) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1035945575462789314) (lf 9298239976024551850036) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128658297356482) (lf 1157555956185153558) (lf 128658297356482) (lf 128658297356482)) (node (lf 3227943) (lf 7748398200965493506062) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1677860873) (lf 3539313) (lf 945846089486581796) (lf 1677860873)) (node (lf 131403384938639) (lf 7822257243650597011486) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191291231262545068174) (lf 8855392030659290234956) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 1157554858015686698) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 9297861653864642740240) (lf 8560199086184591867974) (lf 46731190542357)) (node (lf 12416524441) (lf 9371846801737359360040) (lf 12416524441) (lf 12416524441)) (node (lf 999917878962077846) (lf 17247928353) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 66528440148023) (lf 127554154315880) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12684861595) (lf 8855148807692109463576) (lf 12684861595) (lf 12684861595)) (node (lf 1564861) (lf 7600896323561772761134) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 1062938032275816462) (lf 6376087631) (lf 6376087631)) (node (lf 1056881) (lf 909835981346619400) (lf 1056881) (lf 1056881))) (node (node (lf 22542605918217) (lf 6862972507520915324956) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 9150548930943806783542) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 1157536165243994138) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522871) (lf 1062927585170522126) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11611021451) (lf 3473789) (lf 891803993469665318) (lf 11611021451)) (node (lf 11879702701) (lf 8855364983772758523934) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 9372081008709192351820) (lf 16174948559) (lf 16174948559)) (node (lf 132507191861423) (lf 1157540566109143108) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 30238650343447) (lf 8043555114444149587984) (lf 1126008766682021958) (lf 30238650343447)) (node (lf 12550758555) (lf 9150666016837537234984) (lf 12550758555) (lf 12550758555)) (node (lf 16711885001) (lf 93469293232136) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979483) (lf 141304022384756) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 86441664369572614550798358) (lf 9150395792063801491480) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1614019) (lf 8043708253324154880046) (lf 1614019) (lf 1614019)) (node (lf 14966972575) (lf 1157532866306408468) (lf 14966972575) (lf 14966972575)) (node (lf 3383707) (lf 127551134302216) (lf 3383707) (lf 3383707))) (node (node (lf 1400875) (lf 7822257242551085383708) (lf 1400875) (lf 1400875)) (node (lf 8634058124478226456770) (lf 8043708259921224646714) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132506789159081) (lf 1157518573728776228) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211591) (lf 738672810179985430) (lf 3211591) (lf 3211591)))) (node (node (node (lf 918828891648376964) (lf 1144021519950659638) (lf 1125991174495961126) (lf 918828891648376964)) (node (lf 11363716799950966136852) (lf 6420241649148895789096) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327403610181) (lf 9150566961834990714964) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695729) (lf 1157552660871446598) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 84628054252200188107210760) (lf 9371783738148436525072) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091067) (lf 7527172396562072010796) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139035) (lf 129753177489416) (lf 138003542139035) (lf 138003542139035)) (node (lf 1135045110511911098) (lf 909809593067159560) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1319065) (lf 9298077831044803428376) (lf 1319065) (lf 1319065)) (node (lf 125907840311429) (lf 9298239972726016966702) (lf 125907840311429) (lf 125907840311429)) (node (lf 1810649) (lf 1157509776696098838) (lf 1810649) (lf 1810649)) (node (lf 3375389) (lf 8707538820807587446798) (lf 3375389) (lf 3375389))) (node (node (lf 1417261) (lf 9371927859933582409756) (lf 1417261) (lf 1417261)) (node (lf 13758980293) (lf 9298239979323086733370) (lf 13758980293) (lf 13758980293)) (node (lf 16846250155) (lf 1157562554194542628) (lf 16846250155) (lf 16846250155)) (node (lf 3391829) (lf 891795197510860822) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 13221798021) (lf 3309933) (lf 945840591928442906) (lf 13221798021)) (node (lf 25841409253391) (lf 6862999530218191224862) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300559) (lf 8855419050058031251528) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091565) (lf 1125991177113255974) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 927837191354318991) (lf 7600743184681767469072) (lf 8781541999571487998020) (lf 927837191354318991)) (node (lf 3825639465) (lf 8855274917277769089064) (lf 3825639465) (lf 3825639465)) (node (lf 65426780905495) (lf 9372081016405773746266) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566549) (lf 1157562556744679498) (lf 8389566549) (lf 8389566549))) (node (node (lf 981886983952629915) (lf 9372062961325334003728) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292319) (lf 9372026947921477763116) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 765700456868823054) (lf 8389369933) (lf 8389369933)) (node (lf 69826975227967) (lf 945849385739436040) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1368103) (lf 8043492070646436053020) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 8855274924974350483510) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 141297311465494) (lf 15906676933) (lf 15906676933)) (node (lf 3162411) (lf 765690009763528718) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 1125990074984349732) (lf 40134926082057)) (node (lf 8781505959783715651726) (lf 9150422816960100646942) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092016033906830) (lf 8855401037858544992332) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438094895) (lf 93469293838378) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 99516339658901) (lf 7379409277394614468624) (lf 9224281872839343685702) (lf 99516339658901)) (node (lf 67624193450011) (lf 9371864816135868874792) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901717) (lf 141296773742600) (lf 8120901717) (lf 8120901717)) (node (lf 13798732086666477617206) (lf 1157555961956515948) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 8117414157133615939732) (lf 7379454317788934766616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 2105535) (lf 9371783754641110941742) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 88520216444942) (lf 6376054815) (lf 6376054815)) (node (lf 2105585) (lf 108859570569224) (lf 2105585) (lf 2105585))) (node (node (lf 89464347826477860678565896) (lf 9371729701549977747484) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1044953874296258756) (lf 9150666024534118629430) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1621361844068098120) (lf 1157554856941944858) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3350935) (lf 1125977980356444174) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13758734475) (lf 3383707) (lf 909818392113397798) (lf 13758734475)) (node (lf 11879686289) (lf 8043744273325080887326) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 9298122896727891165262) (lf 16174948553) (lf 16174948553)) (node (lf 140203773452495) (lf 1071964474259128388) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 47832447049751) (lf 8043564121643404345360) (lf 1126010965705261130) (lf 47832447049751)) (node (lf 9224227824150619963546) (lf 9372062974519473537064) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909840411) (lf 108856349040648) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727731871803) (lf 765690004797243400) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7010483411371519295630) (lf 8855256894083166552088) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1613893) (lf 9371873826633658515502) (lf 1613893) (lf 1613893)) (node (lf 778321) (lf 945844442366623764) (lf 778321) (lf 778321)) (node (lf 3457297) (lf 129750291808264) (lf 3457297) (lf 3457297))) (node (node (lf 163831125213227) (lf 9297996768450533867548) (lf 163831125213227) (lf 163831125213227)) (node (lf 8634058124478159274122) (lf 7896161328929044070458) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855486620552901755048) (lf 1157533966891794468) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457353) (lf 7748380190965030502422) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1171471) (lf 981894683016511560) (lf 8781532978078582079530) (lf 1171471)) (node (lf 12685058213) (lf 7527055300772736909352) (lf 12685058213) (lf 12685058213)) (node (lf 119311307530437) (lf 9372081013107238862932) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192107241) (lf 108862456627270) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972878685320454292) (lf 8043681215233716191248) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12684992669) (lf 9150503889449974857772) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356763) (lf 10805477384) (lf 138003676356763) (lf 138003676356763)) (node (lf 68727329366109) (lf 82471291109384) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1315079681447624741) (lf 9371909843336049639448) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8412670170696942895236) (lf 9372080992216517935150) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1777873) (lf 1157518572789252118) (lf 1777873) (lf 1777873)) (node (lf 3490077) (lf 693632415725469710) (lf 3490077) (lf 3490077))) (node (node (lf 11068532865974057410602) (lf 6862945487022662680606) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14027432133) (lf 9372080998813587701818) (lf 14027432133) (lf 14027432133)) (node (lf 68727060930637) (lf 1157532867514368038) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490139) (lf 8707809041183276679190) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 581641) (lf 3244399) (lf 7748380198661611896868) (lf 581641)) (node (lf 97318524510375) (lf 6863008537417445982238) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532717255) (lf 9372026963314640552008) (lf 131405532717255) (lf 131405532717255)) (node (lf 130307497500845) (lf 891806195512819754) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10035389090458612408334) (lf 5829873768000938803216) (lf 8707809066472044118084) (lf 10035389090458612408334)) (node (lf 8120639513) (lf 7527172394363048755240) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748119) (lf 9372081032898448162936) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727597867061) (lf 141301337981010) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 33537051025429) (lf 7379400274593406222360) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325151) (lf 7600869301964008489006) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 891801246435426318) (lf 14832853197) (lf 14832853197)) (node (lf 1153061709118554334) (lf 93466407550984) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 127005338443943) (lf 9371657643955939688476) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754527527676485877768) (lf 9298077847537477845046) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 1157516374034399258) (lf 16040927463) (lf 16040927463)) (node (lf 3326251) (lf 891790799330131982) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1663115) (lf 3506553) (lf 8707628905994274553894) (lf 1663115)) (node (lf 3288719401) (lf 7822320294045380313118) (lf 3288719401) (lf 3288719401)) (node (lf 5436448841) (lf 9150566957436944203852) (lf 5436448841) (lf 5436448841)) (node (lf 13503584177088541343790) (lf 141298653642794) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 117110136316053) (lf 7379454313390888255504) (lf 9224416980828165046342) (lf 117110136316053)) (node (lf 12685107371) (lf 8855392010868080934952) (lf 12685107371) (lf 12685107371)) (node (lf 8120901657) (lf 88520752545800) (lf 8120901657) (lf 8120901657)) (node (lf 66528306077753) (lf 1157562559026380908) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 52228882915351) (lf 7379472332187444281368) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105533) (lf 9371846805035894243374) (lf 2105533) (lf 2105533)) (node (lf 14967070935) (lf 1157562552718147598) (lf 14967070935) (lf 14967070935)) (node (lf 3318163) (lf 1062960569982205960) (lf 3318163) (lf 3318163))) (node (node (lf 128104984289447) (lf 9297969746852769595420) (lf 128104984289447) (lf 128104984289447)) (node (lf 50033081294923) (lf 7896107285733515526202) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506789404873) (lf 141297579884570) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506497) (lf 747678909923115028) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11611119761) (lf 3539327) (lf 945847189132427302) (lf 11611119761)) (node (lf 16174686353) (lf 9150566932148176764958) (lf 16174686353) (lf 16174686353)) (node (lf 120410953392339) (lf 9298140911126400680014) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372026984762366017742) (lf 107762945015876) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 100066162573463) (lf 9371756716550672252944) (lf 8781713144053909782610) (lf 100066162573463)) (node (lf 4094074909) (lf 8855220876281263800364) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694811) (lf 111061479538696) (lf 67626072694811) (lf 67626072694811)) (node (lf 8255135803) (lf 78073244532744) (lf 8255135803) (lf 8255135803))) (node (node (lf 8191210140627843072142) (lf 8043618169236979400728) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 178126521466949) (lf 8043744282121173909550) (lf 178126521466949) (lf 178126521466949)) (node (lf 1056857) (lf 1157554856539291668) (lf 1056857) (lf 1056857)) (node (lf 3375385) (lf 7919796232) (lf 3375385) (lf 3375385))) (node (node (lf 129205167038635) (lf 8043699236229295472668) (lf 129205167038635) (lf 129205167038635)) (node (lf 59929625469003) (lf 9150548933142830039098) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040960235) (lf 1044925284308811812) (lf 16040960235) (lf 16040960235)) (node (lf 3195211) (lf 7305676347593705472022) (lf 3195211) (lf 3195211)))) (node (node (node (lf 43433863553039) (lf 963883583041880142) (lf 8781541985277836836906) (lf 43433863553039)) (node (lf 1499191) (lf 9150368779262130241576) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 9371927891819419615318) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818464107209818288) (lf 1126008769299300422) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 50031738724379) (lf 8043699229632225706000) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341791) (lf 8043708252224643252268) (lf 4228341791) (lf 4228341791)) (node (lf 138003407790235) (lf 137449758998536) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658288700) (lf 84670314397704) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99517413531813) (lf 9372080980121890029592) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757857351) (lf 7822338320538517733428) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1712289) (lf 1157533965952270358) (lf 1712289) (lf 1712289)) (node (lf 3490079) (lf 7453232281387094294542) (lf 3490079) (lf 3490079))) (node (node (lf 11611234469) (lf 9150341752166807830558) (lf 11611234469) (lf 11611234469)) (node (lf 8707854109071898132676) (lf 9150503904843137646664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639378441600868428) (lf 1157536166049300518) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3408225) (lf 9224416954439885979670) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 1597579) (lf 3539297) (lf 7748371185964799000602) (lf 1597579)) (node (lf 15906250925) (lf 7379481342685233922078) (lf 15906250925) (lf 15906250925)) (node (lf 61029271330891) (lf 9150512912042392404040) (lf 61029271330891) (lf 61029271330891)) (node (lf 132507057873069) (lf 1062940782329954342) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113811198713999) (lf 1144046259834699888) (lf 8781596028473365381162) (lf 113811198713999)) (node (lf 12416639127) (lf 7379517376979811090472) (lf 12416639127) (lf 12416639127)) (node (lf 972894631594852500) (lf 9372062999808240975958) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 958547) (lf 1157554860163170378) (lf 958547) (lf 958547))) (node (node (lf 120409073885339) (lf 8043708236831480463376) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341871) (lf 8855392013067104190508) (lf 8523341871) (lf 8523341871)) (node (lf 6241869909) (lf 1157507577135939598) (lf 6241869909) (lf 6241869909)) (node (lf 1153060609606910140) (lf 882796790993436680) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 125905424130181) (lf 6715326497336932417564) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486466157489772093634) (lf 9298113875234985246772) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925351) (lf 1157552657650221078) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 7231889366900686536718) (lf 3326245) (lf 3326245)))) (node (node (node (lf 581655) (lf 3457393) (lf 891802894092255268) (lf 581655)) (node (lf 96218744414351) (lf 7379535385880762466334) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439662223) (lf 9298086866831360507980) (lf 122609439662223) (lf 122609439662223)) (node (lf 9298240007368015970476) (lf 1157540564364312618) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 936845490254913678) (lf 7600761199080276983824) (lf 1071964471239229508) (lf 936845490254913678)) (node (lf 12416622761) (lf 8855337967672552390696) (lf 12416622761) (lf 12416622761)) (node (lf 999917878962176198) (lf 88521021857818) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8121147479) (lf 1157555961688080488) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478164998020239958042) (lf 7379409281792660979736) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 499761) (lf 9150404811357684154414) (lf 499761) (lf 499761)) (node (lf 14832803997) (lf 1157540562485264398) (lf 14832803997) (lf 14832803997)) (node (lf 1056895) (lf 1071964470836232200) (lf 1056895) (lf 1056895))) (node (node (lf 126456052383911) (lf 6862963500321660567580) (lf 126456052383911) (lf 126456052383911)) (node (lf 128107132035271) (lf 9371900852629469298742) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 891801247240732698) (lf 15503777959) (lf 15503777959)) (node (lf 3391797) (lf 8781596013080202592270) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13624369291) (lf 3391869) (lf 882796794214907942) (lf 13624369291)) (node (lf 3288670225) (lf 9371864810638310735902) (lf 3288670225) (lf 3288670225)) (node (lf 7583965201) (lf 9372026965513663807564) (lf 7583965201) (lf 7583965201)) (node (lf 132507192058031) (lf 909834887673495620) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954862087519248516) (lf 6862963493724590800912) (lf 9224444002425929318470) (lf 954862087519248516)) (node (lf 12819325083) (lf 9150566937645734903848) (lf 12819325083) (lf 12819325083)) (node (lf 14564368585) (lf 141298250317832) (lf 14564368585) (lf 14564368585)) (node (lf 1153058409375531192) (lf 1157562559160598638) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 52228882882575) (lf 9371729699350954491928) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105521) (lf 9371864819434403758126) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 765700457271476244) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 115456506216456) (lf 3514795) (lf 3514795))) (node (node (lf 1044936279962468516) (lf 7379535384781250838556) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 120410416455883) (lf 9298077849736501100602) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108474212521) (lf 747687708901818404) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227973) (lf 693636813906198550) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13758734493) (lf 878304192522305566) (lf 1062940779444273190) (lf 13758734493)) (node (lf 1482805) (lf 9372026940224896368670) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 9298276019115222040654) (lf 64327135158341) (lf 64327135158341)) (node (lf 9372022478413690945710) (lf 945864784204152902) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 13745439023113) (lf 7822257235954015617040) (lf 1126030756914561134) (lf 13745439023113)) (node (lf 12685107381) (lf 7896026213243641315372) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139091) (lf 141301337702408) (lf 138003542139091) (lf 138003542139091)) (node (lf 1144052860663447770) (lf 765694402843820040) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 270353) (lf 9298059816646293913624) (lf 270353) (lf 270353)) (node (lf 117111478853765) (lf 8855419035764380090414) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827025) (lf 141297177247764) (lf 1827025) (lf 1827025)) (node (lf 3522841) (lf 7231799294908138962958) (lf 3522841) (lf 3522841))) (node (node (lf 1053937981860438154) (lf 8855419025868775440412) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14027432139) (lf 9298140900131284402234) (lf 14027432139) (lf 14027432139)) (node (lf 16040943819) (lf 141298250973220) (lf 16040943819) (lf 16040943819)) (node (lf 3457357) (lf 7453376400973216923670) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1613957) (lf 3309929) (lf 882790197145141274) (lf 1613957)) (node (lf 15906349229) (lf 8855220868584682405918) (lf 15906349229) (lf 15906349229)) (node (lf 61029271330831) (lf 9150548940839411433544) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507057823949) (lf 91270270582822) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 783713206245908618) (lf 6862873421732043227152) (lf 1125993373519216682) (lf 783713206245908618)) (node (lf 855785096552431766) (lf 9371765736944066543656) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65426781003847) (lf 9372026973210245202010) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389599349) (lf 111061479899210) (lf 8389599349) (lf 8389599349))) (node (node (lf 120409073868939) (lf 9298140877041540218896) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325087) (lf 9298140892434703007788) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 1157515273717448718) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 91267384262664) (lf 2089087) (lf 2089087))) (node (node (lf 1026915284316102788) (lf 7600770212876601507868) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1035945575865442498) (lf 9372026952319524274228) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906709733) (lf 88520753315862) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 8560054940210190172174) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666230281) (lf 3178869) (lf 945846089620799524) (lf 22541666230281)) (node (lf 7010555477762724118670) (lf 7896044219945569435678) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781587041621250719886) (lf 9150539935839179931724) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 69826572574799) (lf 1071950180607967274) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46732801155093) (lf 9371648630159615164432) (lf 8781560015069509140550) (lf 46732801155093)) (node (lf 16711622825) (lf 8855355982071061905448) (lf 16711622825) (lf 16711622825)) (node (lf 999917328870719638) (lf 10805583988) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8523800663) (lf 141302814392424) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832345243) (lf 9371657641756916432920) (lf 14832345243) (lf 14832345243)) (node (lf 1564857) (lf 8043618181331607306286) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 1157554856136638478) (lf 8523604059) (lf 8523604059)) (node (lf 2105599) (lf 945864778902454280) (lf 2105599) (lf 2105599))) (node (node (lf 57727112241189) (lf 7379481341585722294300) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 9298122883533751631926) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 1157540563290570778) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 1062927585304739854) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13758505099) (lf 3506557) (lf 891803993603883046) (lf 13758505099)) (node (lf 11879702697) (lf 9298086841542593069086) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 8043744299713359953998) (lf 14027432137) (lf 14027432137)) (node (lf 140203773485263) (lf 1044942876494856260) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 47830836387863) (lf 9297933711458680799248) (lf 945866980207509578) (lf 47830836387863)) (node (lf 16845856939) (lf 9298239969427482083368) (lf 16845856939) (lf 16845856939)) (node (lf 14564270233) (lf 141298653020168) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979451) (lf 141304022384758) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 86441664369572614550798350) (lf 9297969744653746339864) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630403) (lf 8855364992568851546158) (lf 1630403) (lf 1630403)) (node (lf 17114587295) (lf 891801246838079508) (lf 17114587295) (lf 17114587295)) (node (lf 3375377) (lf 127551268519944) (lf 3375377) (lf 3375377))) (node (node (lf 32438747504683) (lf 8043618171436002656284) (lf 32438747504683) (lf 32438747504683)) (node (lf 8043708269824413548682) (lf 8855364999165921312826) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835670185) (lf 882795697723179044) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293511) (lf 6272640665065582018582) (lf 3293511) (lf 3293511)))) (node (node (node (lf 918828892453732490) (lf 981891933633462330) (lf 1125991174495977510) (lf 918828892453732490)) (node (lf 93091568025198314593222676) (lf 8855211866882985787432) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327672045637) (lf 9150666041026793046100) (lf 64327672045637) (lf 64327672045637)) (node (lf 111225898279995991998988336) (lf 1157554859894734918) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 84628054252200188107194376) (lf 7600959357463881646096) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685058221) (lf 7600977387255553949740) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066955) (lf 141303082745864) (lf 122610245066955) (lf 122610245066955)) (node (lf 1144052309766652090) (lf 1062931982679457800) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1319057) (lf 9371864807339775852568) (lf 1319057) (lf 1319057)) (node (lf 8412670172896167502018) (lf 9372026949020989390894) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810641) (lf 738678859641421846) (lf 1810641) (lf 1810641)) (node (lf 3391773) (lf 675618017215954958) (lf 3391773) (lf 3391773))) (node (node (lf 59926672416811) (lf 9372026939125384740892) (lf 59926672416811) (lf 59926672416811)) (node (lf 14832738507) (lf 9372026955618059157562) (lf 14832738507) (lf 14832738507)) (node (lf 15772246187) (lf 765703206922960934) (lf 15772246187) (lf 15772246187)) (node (lf 3424597) (lf 9224263832052555104278) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 122889) (lf 3342701) (lf 945840592062660634) (lf 122889)) (node (lf 61026049810471) (lf 7379508364282998194206) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967751) (lf 9150566955237920948296) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057627309) (lf 1157562554328760358) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 927837191354310794) (lf 7822104113566684741648) (lf 891820486278299716) (lf 927837191354310794)) (node (lf 8120639541) (lf 9150422822457658785832) (lf 8120639541) (lf 8120639541)) (node (lf 103366625961301253300994070) (lf 9298276037806919712880) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566517) (lf 1157552661676752978) (lf 8389566517) (lf 8389566517))) (node (node (lf 981886983818403978) (lf 9372080975723843518480) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 17114325175) (lf 9298276000423524368428) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 1157518572252381198) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634747998) (lf 1044928579017981960) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 30239724216359) (lf 8855148809891132719132) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 8855337975369133785142) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 1157562553255018518) (lf 15906676901) (lf 15906676901)) (node (lf 3195179) (lf 7748515294555805351950) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1171595) (lf 3408249) (lf 7231889380094826070054) (lf 1171595)) (node (lf 8781505959783715618958) (lf 9297996769550045495326) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465225) (lf 9150548943038434689100) (lf 5436465225) (lf 5436465225)) (node (lf 1648386740367253582) (lf 141298653626410) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 117108525703317) (lf 8043492064049366286352) (lf 945864781184254022) (lf 117108525703317)) (node (lf 67623924883483) (lf 7896134297435675148328) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973385241) (lf 88520618311688) (lf 5973385241) (lf 5973385241)) (node (lf 66528440393833) (lf 141303082811500) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1302559) (lf 7527028270378879615000) (lf 1302559) (lf 1302559)) (node (lf 1548473) (lf 7600959373956556062766) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 141296774578190) (lf 8523604047) (lf 8523604047)) (node (lf 3187075) (lf 1126008766681628680) (lf 3187075) (lf 3187075))) (node (node (lf 97318121824421) (lf 6862999529118679597084) (lf 97318121824421) (lf 97318121824421)) (node (lf 1044953874766045382) (lf 9372026953419035902006) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1621361844068098088) (lf 1071945232335880218) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3375425) (lf 7231871355800711905300) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10537279621) (lf 3441023) (lf 9224281855247157641254) (lf 10537279621)) (node (lf 16174686381) (lf 8855401012569777553438) (lf 16174686381) (lf 16174686381)) (node (lf 14027399313) (lf 9371909873022863589454) (lf 14027399313) (lf 14027399313)) (node (lf 140203773452463) (lf 1157555959272161348) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118208171548823) (lf 8855220860888101011472) (lf 1126010965705277514) (lf 118208171548823)) (node (lf 4094124077) (lf 9372080988917983051816) (lf 4094124077) (lf 4094124077)) (node (lf 67626341195803) (lf 108862456250376) (lf 67626341195803) (lf 67626341195803)) (node (lf 8523833435) (lf 891790796242665480) (lf 8523833435) (lf 8523833435))) (node (node (lf 8191075032088930599054) (lf 9150404799263056248856) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 46734412161093) (lf 7896161322331974303790) (lf 46734412161093) (lf 46734412161093)) (node (lf 761945) (lf 1157540562887917588) (lf 761945) (lf 761945)) (node (lf 3490065) (lf 1126029657402867720) (lf 3490065) (lf 3490065))) (node (node (lf 163831125229611) (lf 9371783744745506291740) (lf 163831125229611) (lf 163831125229611)) (node (lf 1679437) (lf 8043735281518988918842) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 909817295487451172) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490121) (lf 747680009300525078) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2080514063) (lf 1080973874818842696) (lf 882798993238163498) (lf 2080514063)) (node (lf 12685058197) (lf 7600842277067709333544) (lf 12685058197) (lf 12685058197)) (node (lf 121510330785989) (lf 8855419057754612645974) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192107217) (lf 141300532674630) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1269787) (lf 9150485859658302554128) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 9298077842039919706156) (lf 16980091053) (lf 16980091053)) (node (lf 138003407855819) (lf 17247928328) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366077) (lf 1125982378402168840) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 160531650773029) (lf 9150666008041444212760) (lf 160531650773029) (lf 160531650773029)) (node (lf 8412670172895966150788) (lf 9371765743541136310324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2105561) (lf 882794047717539862) (lf 2105561) (lf 2105561)) (node (lf 3359007) (lf 7453223274187839537166) (lf 3359007) (lf 3359007))) (node (node (lf 11068532865974057410596) (lf 7379454321087469649950) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 15906513101) (lf 7600977402648716738632) (lf 15906513101) (lf 15906513101)) (node (lf 68727060930605) (lf 891803996489564198) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539291) (lf 945838392905187350) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 188431) (lf 3309935) (lf 747687705881919524) (lf 188431)) (node (lf 97318524477583) (lf 8043600158137004769310) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813078204559) (lf 9298276015816687157320) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127393965) (lf 1157533967294447658) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 82209907429036952849072136) (lf 6346382602065745772560) (lf 8781596042767016542276) (lf 82209907429036952849072136)) (node (lf 12416639157) (lf 7600959370658021179432) (lf 12416639157) (lf 12416639157)) (node (lf 119311441649815) (lf 17247248392) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528305913909) (lf 141301337997394) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 51129237069845) (lf 8043483061248158040088) (lf 51129237069845) (lf 51129237069845)) (node (lf 516157) (lf 9371756733043346669614) (lf 516157) (lf 516157)) (node (lf 16980353243) (lf 1157533965415399438) (lf 16980353243) (lf 16980353243)) (node (lf 1153061709118423230) (lf 891820483057057800) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 127005875314855) (lf 6641584557038233780252) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485861384) (lf 9371864823832450269238) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 765700457674129434) (lf 15638257863) (lf 15638257863)) (node (lf 3391789) (lf 891790799464349710) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10403045515) (lf 3539321) (lf 765703203903062054) (lf 10403045515)) (node (lf 3288719377) (lf 8043681222930297585694) (lf 3288719377) (lf 3288719377)) (node (lf 7583965261) (lf 9298140910026889052236) (lf 7583965261) (lf 7583965261)) (node (lf 1648386740299874350) (lf 1125993376136511530) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 117110136348821) (lf 7527028265980833103888) (lf 8781713137456840015942) (lf 117110136348821)) (node (lf 12685107355) (lf 8855401018067335692328) (lf 12685107355) (lf 12685107355)) (node (lf 14564384981) (lf 82472029306888) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955258445145505848) (lf 141303217029230) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 34636696870927) (lf 7527046284777389129752) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515697) (lf 7600977388355065577518) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 725162013311025172) (lf 14967070927) (lf 14967070927)) (node (lf 3350935) (lf 111058459639816) (lf 3350935) (lf 3350935))) (node (node (lf 128104984289445) (lf 6863008536317934354460) (lf 128104984289445) (lf 128104984289445)) (node (lf 1486237360290627659) (lf 8043681238323460374586) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 132506789404841) (lf 88521021767706) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522881) (lf 7748398204264028389396) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13758734481) (lf 900827137522073616) (lf 8707908129171172032550) (lf 13758734481)) (node (lf 12550856885) (lf 9298140884738121613342) (lf 12550856885) (lf 12550856885)) (node (lf 117661972979906) (lf 9371927887421373104206) (lf 117661972979906) (lf 117661972979906)) (node (lf 9372026984762366017710) (lf 141300398473284) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117658348617879) (lf 9371765723749927010320) (lf 115456640712786) (lf 117658348617879)) (node (lf 8389107765) (lf 9297942734051098345516) (lf 8389107765) (lf 8389107765)) (node (lf 67626072629275) (lf 141300800765960) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204713140459) (lf 675621309442588680) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1318945) (lf 7822320290746845429784) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 8855401021365870575662) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056849) (lf 1157555956050935828) (lf 1056849) (lf 1056849)) (node (lf 3408153) (lf 137447141703688) (lf 3408153) (lf 3408153))) (node (node (lf 102816082649227) (lf 9371864809538799108124) (lf 102816082649227) (lf 102816082649227)) (node (lf 12249124504285802504266) (lf 9298122885732774887482) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846266603) (lf 1157552658589745188) (lf 16846266603) (lf 16846266603)) (node (lf 3244363) (lf 7748398205363540017174) (lf 3244363) (lf 3244363)))) (node (node (node (lf 5301854223) (lf 981897981551394894) (lf 891806192492920874) (lf 5301854223)) (node (lf 65424633159703) (lf 9297942731852075089960) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 9150666042126304673878) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818464106941382832) (lf 1157562556476244038) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 50031738740763) (lf 8855355968876922372112) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341883) (lf 8855364991469339918380) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029675210) (lf 141304022384648) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672121417788) (lf 909817289648668680) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 95119098552453) (lf 6198817663272125448220) (lf 95119098552453) (lf 95119098552453)) (node (lf 118211393167559) (lf 8855355988668131672116) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 909815645481811990) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3178789) (lf 7748380186566983991310) (lf 3178789) (lf 3178789))) (node (node (lf 130303739125925) (lf 6862963501421172195358) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 9298077857433082495048) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868396) (lf 945847192018108454) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3440993) (lf 1062931983351250966) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 13020250244) (lf 3178857) (lf 738675009069023258) (lf 13020250244)) (node (lf 12684992677) (lf 7600842271570151194654) (lf 12684992677) (lf 12684992677)) (node (lf 52232104534031) (lf 9371873840927309676616) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104127639757) (lf 1157554857747251238) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 113810124955787) (lf 1144052856904466556) (lf 945849388021465130) (lf 113810124955787)) (node (lf 12819292327) (lf 7896026211044618059816) (lf 12819292327) (lf 12819292327)) (node (lf 990909030104334484) (lf 9372081014206750490710) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007735) (lf 1071967772794011722) (lf 1007735) (lf 1007735))) (node (node (lf 102815008776331) (lf 8855364976076177129488) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341855) (lf 8043744281021662281772) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 725164211931660302) (lf 6241869901) (lf 6241869901)) (node (lf 1153060609606779068) (lf 909818389160312840) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 125906229502117) (lf 6862900449926877265948) (lf 125906229502117) (lf 125906229502117)) (node (lf 963883583378350274) (lf 9371900851529957670964) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1892547) (lf 1157554856673509398) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 7305676343195658960910) (lf 3162407) (lf 3162407)))) (node (node (node (lf 581671) (lf 3482023) (lf 909817292467552292) (lf 581671)) (node (lf 131403384971431) (lf 7527109338470707314718) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532684431) (lf 9371873843126332932172) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298226494919463764140) (lf 1044928582843695146) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 7895909104260166680592) (lf 1071964471373447236) (lf 1220629)) (node (lf 12416622745) (lf 9150485872852442087464) (lf 12416622745) (lf 12416622745)) (node (lf 999917878962176150) (lf 141302814277665) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 69827109511255) (lf 127554154299496) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10478164998020239958036) (lf 7895918115857467949080) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 466993) (lf 9371765740242601426990) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 1044923633766301710) (lf 16980353229) (lf 16980353229)) (node (lf 1056893) (lf 107759924707336) (lf 1056893) (lf 1056893))) (node (node (lf 126456052433063) (lf 8043555121041219354652) (lf 126456052433063) (lf 126456052433063)) (node (lf 128107668906183) (lf 8043744286519220420662) (lf 128107668906183) (lf 128107668906183)) (node (lf 1071984270166769830) (lf 1157533966220705818) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3424565) (lf 945833994858676238) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13624500363) (lf 3416479) (lf 882796794349125670) (lf 13624500363)) (node (lf 7583703081) (lf 7896134291938117009438) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 9298276018015710412876) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735759) (lf 1157536168062566468) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1237015) (lf 7527046280379342618640) (lf 108859570946118) (lf 1237015)) (node (lf 16845889723) (lf 9298140890235679752232) (lf 16845889723) (lf 16845889723)) (node (lf 16711885013) (lf 91270269943816) (lf 16711885013) (lf 16711885013)) (node (lf 2056315) (lf 17247944820) (lf 2056315) (lf 2056315))) (node (node (lf 52231030431767) (lf 7379508360984463310872) (lf 52231030431767) (lf 52231030431767)) (node (lf 2105505) (lf 7822347324439237607470) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 1157518572655034388) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 115456640434184) (lf 3547567) (lf 3547567))) (node (node (lf 1044936280432255142) (lf 7527109337371195686940) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 129206509478091) (lf 9371864826031473524794) (lf 129206509478091) (lf 129206509478091)) (node (lf 136905372803273) (lf 1157516374705487908) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293509) (lf 7453223278585886048278) (lf 3293509) (lf 3293509)))) (node (node (node (lf 774704907479498884) (lf 900827138461597726) (lf 1071947978699030566) (lf 774704907479498884)) (node (lf 64325524299813) (lf 9298275992726942973982) (lf 64325524299813) (lf 64325524299813)) (node (lf 46734814781461) (lf 9372062995410194464846) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974385) (lf 1157540566243360838) (lf 1974385) (lf 1974385))) (node (node (lf 48929945346057) (lf 8043618164838932889616) (lf 1126030756914577518) (lf 48929945346057)) (node (lf 12685107373) (lf 9371765739143089799212) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439131) (lf 127554154201096) (lf 121510733439131) (lf 121510733439131)) (node (lf 1144052860663447738) (lf 882787994900283400) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1319071) (lf 9371846792941266337816) (lf 1319071) (lf 1319071)) (node (lf 125907571875973) (lf 9371927869829187059758) (lf 125907571875973) (lf 125907571875973)) (node (lf 2105567) (lf 1125988427461771284) (lf 2105567) (lf 2105567)) (node (lf 3244315) (lf 7305586271203111387150) (lf 3244315) (lf 3244315))) (node (node (lf 1053944578930204810) (lf 9150566931048665137180) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 121509793849541) (lf 9371927876426256826426) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943787) (lf 141298250989604) (lf 16040943787) (lf 16040943787)) (node (lf 3490125) (lf 8781541974282720559126) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 11074183301) (lf 3178861) (lf 891797396399898650) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 9297942726354516951070) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929432590) (lf 9298122893429356281928) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823917) (lf 141298385190950) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927828394321764490) (lf 7379382255796850196496) (lf 1125993373519233066) (lf 927828394321764490)) (node (lf 3825655833) (lf 7379535391378320605224) (lf 3825655833) (lf 3825655833)) (node (lf 47834326425623) (lf 9298276025712291807322) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121131093) (lf 141300801126474) (lf 8121131093) (lf 8121131093))) (node (node (lf 837756402579759242) (lf 9372026932528314974224) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 17114325179) (lf 9150666019036560490540) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 747686058359308302) (lf 8389369941) (lf 8389369941)) (node (lf 69827243729007) (lf 1125991174495322120) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1026919682362613892) (lf 7822131141761518780444) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1646665) (lf 9372080995515052818484) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 141297311449110) (lf 15638241477) (lf 15638241477)) (node (lf 3424553) (lf 8707628892800135020558) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40133852274697) (lf 3211639) (lf 90167873273892) (lf 40133852274697)) (node (lf 8781505959783715651750) (lf 8043618172535514284062) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297806) (lf 9298113888429124780108) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574767) (lf 1157555957527330858) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801187861) (lf 6198817656675055681552) (lf 909835984165224518) (lf 46732801187861)) (node (lf 1531963) (lf 9150503887250951602216) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 141304022384673) (lf 8120901719) (lf 8120901719)) (node (lf 8523800631) (lf 1126027460996972648) (lf 8523800631) (lf 8523800631))) (node (node (lf 121508719730843) (lf 6641584554839210524696) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564849) (lf 8855274920576303972398) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 1071945231530573838) (lf 6376087583) (lf 6376087583)) (node (lf 2105597) (lf 1062958370958917640) (lf 2105597) (lf 2105597))) (node (node (lf 57727112241161) (lf 8043564128240474112028) (lf 57727112241161) (lf 57727112241161)) (node (lf 972891882211819716) (lf 9371909859828724056118) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 62129453998121) (lf 1157552657918656538) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391803) (lf 78073245368334) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11611119755) (lf 3539325) (lf 8560199068592405823526) (lf 11611119755)) (node (lf 16174686383) (lf 9371873817837565493278) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 8855401038958056620110) (lf 16174948557) (lf 16174948557)) (node (lf 140203773485231) (lf 1157552660737228868) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47832447000599) (lf 7379481334988652527632) (lf 945866980341727306) (lf 47832447000599)) (node (lf 16845856923) (lf 9372026945722454507560) (lf 16845856923) (lf 16845856923)) (node (lf 1794139) (lf 107762944606216) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 675618010907656200) (lf 8389615707) (lf 8389615707))) (node (node (lf 86441664369572614550765582) (lf 7379517368183718068248) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1663171) (lf 9150512897748741242926) (lf 1663171) (lf 1663171)) (node (lf 778333) (lf 1157533965818052628) (lf 778333) (lf 778333)) (node (lf 3408145) (lf 1071986461069115400) (lf 3408145) (lf 3408145))) (node (node (lf 1342104577880981547) (lf 8855274910680699322396) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8634004080183119200394) (lf 9298086856935755857978) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063176) (lf 1157532867380150308) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408201) (lf 7231871356900223533078) (lf 3408201) (lf 3408201)))) (node (node (node (lf 918828892453683332) (lf 918844288233209928) (lf 7305793452179133595690) (lf 918828892453683332)) (node (lf 12416622757) (lf 9150359772062875484200) (lf 12416622757) (lf 12416622757)) (node (lf 64327135043605) (lf 9298239993616737894484) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225898279995991730552880) (lf 1071965573770756166) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 972865490711134356) (lf 7822320286348798918672) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12685058205) (lf 8043699245025388494892) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356819) (lf 130852689133576) (lf 138003676356819) (lf 138003676356819)) (node (lf 2072701) (lf 1071939182068416520) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 7896134288639582126104) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 9298276001523035996206) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2105565) (lf 747686058896179222) (lf 2105565) (lf 2105565)) (node (lf 3440925) (lf 675618017350172686) (lf 3440925) (lf 3440925))) (node (node (lf 59926403964965) (lf 9372080982320913285148) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906480331) (lf 9298276008120105762874) (lf 15906480331) (lf 15906480331)) (node (lf 9224444023324234301610) (lf 1157518573862993958) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359063) (lf 909809595886157846) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 188425) (lf 3162479) (lf 84670315135002) (lf 188425)) (node (lf 61026049810447) (lf 7822230222052832739358) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858267791) (lf 9150666034429723279432) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127590605) (lf 882798996258062378) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1187857) (lf 7895891089861657165840) (lf 9224263857341322543172) (lf 1187857)) (node (lf 3825541145) (lf 9297996775047603634216) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215052822) (lf 9372063014101892137072) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852433461) (lf 1157554860700041298) (lf 7852433461) (lf 7852433461))) (node (node (lf 981886983952621706) (lf 5829873772398985314328) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819226783) (lf 9372080991117006307372) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 882794047180668942) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186634616894) (lf 1062942977795899400) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1324087980348211239) (lf 9150296715071022415900) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259970569) (lf 9150485880549023481910) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 738678859909857306) (lf 15369543845) (lf 15369543845)) (node (lf 3244331) (lf 882783600075374606) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1269899) (lf 3424633) (lf 7305676356389798494246) (lf 1269899)) (node (lf 8781505959233624260750) (lf 9371783745845017919518) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965263) (lf 9298122895628379537484) (lf 7583965263) (lf 7583965263)) (node (lf 1648386740367253550) (lf 93466407551009) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 99516071190661) (lf 8855148803294062952464) (lf 945864781318471750) (lf 99516071190661)) (node (lf 11585104751533025091626) (lf 8855364989270316662824) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8120901705) (lf 141297176444936) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393817) (lf 141303082827884) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 17044242358287) (lf 7822176175558769311768) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548465) (lf 8855337970971087274030) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 88520216461326) (lf 6375989279) (lf 6375989279)) (node (lf 3219847) (lf 945866977925742600) (lf 3219847) (lf 3219847))) (node (node (lf 101716168335525) (lf 7379508363183486566428) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044953874766045380) (lf 9372062982216054931510) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1621357445551554600) (lf 1157555956453589018) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3408193) (lf 7748380189865518874644) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11611021445) (lf 3473791) (lf 8781596026274342125606) (lf 11611021445)) (node (lf 11879653521) (lf 9371909846634584522782) (lf 11879653521) (lf 11879653521)) (node (lf 16174948497) (lf 8855419053356566134862) (lf 16174948497) (lf 16174948497)) (node (lf 131407143362735) (lf 107762944999492) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 118209782161559) (lf 9371729694952907980816) (lf 1044950570056351826) (lf 118209782161559)) (node (lf 4094124061) (lf 7527055302971760164908) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694859) (lf 108860308766728) (lf 67626072694859) (lf 67626072694859)) (node (lf 8523833403) (lf 945833992576417800) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843104918) (lf 9371765728147973521432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 178125984563269) (lf 8855392014166615818286) (lf 178125984563269) (lf 178125984563269)) (node (lf 761937) (lf 1044923634168954900) (lf 761937) (lf 761937)) (node (lf 3522833) (lf 130849669234696) (lf 3522833) (lf 3522833))) (node (node (lf 102816082665643) (lf 7822320292945868685340) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928820162635) (lf 8043744288718243676218) (lf 59928820162635) (lf 59928820162635)) (node (lf 9150666052579047833768) (lf 1157536165915082788) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3539273) (lf 747680009434742806) (lf 3539273) (lf 3539273)))) (node (node (node (lf 25840603766799) (lf 1117004870861127756) (lf 882798993372381226) (lf 25840603766799)) (node (lf 12148056213) (lf 7895990182247599030312) (lf 12148056213) (lf 12148056213)) (node (lf 121510330785941) (lf 9150566962934502342742) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507057856721) (lf 108862456643654) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 32437673631771) (lf 9298059812248247402512) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341815) (lf 9371864818334892130348) (lf 4228341815) (lf 4228341815)) (node (lf 120410684874907) (lf 10805493768) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329235005) (lf 945840589646282760) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 160532187643941) (lf 9372026936926361485336) (lf 160532187643941) (lf 160532187643941)) (node (lf 1630279) (lf 8043618184630142189620) (lf 1630279) (lf 1630279)) (node (lf 1777825) (lf 1157532866440626198) (lf 1777825) (lf 1777825)) (node (lf 3408159) (lf 738668411999256590) (lf 3408159) (lf 3408159))) (node (node (lf 97318390292645) (lf 7895963155152276619294) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906480325) (lf 7822338331533634011208) (lf 15906480325) (lf 15906480325)) (node (lf 62129722466349) (lf 1157533967026012198) (lf 62129722466349) (lf 62129722466349)) (node (lf 3318163) (lf 945838393039405078) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 319503) (lf 3342703) (lf 747687706016137252) (lf 319503)) (node (lf 131403519221927) (lf 8855256897381701435422) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439694991) (lf 9372062992111659581512) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298240007368016167116) (lf 909820594022334506) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10035389090458612408328) (lf 6862891436130552741904) (lf 945863681672626244) (lf 10035389090458612408328)) (node (lf 12416639145) (lf 7822320299542938452008) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 10805583880) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727329169461) (lf 1157562557281550418) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478020867438799962132) (lf 6198817661073102192664) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 516153) (lf 7600878309163263246382) (lf 516153) (lf 516153)) (node (lf 14832853149) (lf 909815644944941070) (lf 14832853149) (lf 14832853149)) (node (lf 9445881521099197104318) (lf 945863679390810120) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127005875364007) (lf 6862945485923151052828) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 7896134305132256542774) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 1157518573057687578) (lf 15638257831) (lf 15638257831)) (node (lf 3457325) (lf 909805197839646734) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11476787339) (lf 3187075) (lf 765703204037279782) (lf 11476787339)) (node (lf 7583703087) (lf 9150485867354883948574) (lf 7583703087) (lf 7583703087)) (node (lf 5436448785) (lf 9371927886321861476428) (lf 5436448785) (lf 5436448785)) (node (lf 132507192090799) (lf 1157562554597195818) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136283269) (lf 7822176171160722800656) (lf 1062958371496099910) (lf 117110136283269)) (node (lf 16845873339) (lf 9150548923247225389096) (lf 16845873339) (lf 16845873339)) (node (lf 14564384969) (lf 141297310679048) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955257345633878072) (lf 130852689199214) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 52228882915343) (lf 7379481339386699038744) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515681) (lf 8855355985369596788782) (lf 1515681) (lf 1515681)) (node (lf 17114587355) (lf 725164212334313492) (lf 17114587355) (lf 17114587355)) (node (lf 3416479) (lf 111058593857544) (lf 3416479) (lf 3416479))) (node (node (lf 828759099802173604) (lf 7379517370382741323804) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 181424653697099) (lf 8855337977568157040698) (lf 181424653697099) (lf 181424653697099)) (node (lf 128108608430249) (lf 141297579900954) (lf 128108608430249) (lf 128108608430249)) (node (lf 3547567) (lf 8560054943508725055508) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11611119749) (lf 878288799225069596) (lf 1044926380800540710) (lf 11611119749)) (node (lf 1491124) (lf 9371927861033094037534) (lf 1491124) (lf 1491124)) (node (lf 119860996235458) (lf 9150666037728258162766) (lf 119860996235458) (lf 119860996235458)) (node (lf 8855513644349823500462) (lf 1157562556342026308) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 963870386419859607) (lf 7379535378184181071888) (lf 1126015363751772242) (lf 963870386419859607)) (node (lf 4094009373) (lf 9371729710346070769708) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961242) (lf 115454224113672) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067032763) (lf 81371779465224) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270367) (lf 7896107267041817853976) (lf 270367) (lf 270367)) (node (lf 125907840344261) (lf 9150548926545760272430) (lf 125907840344261) (lf 125907840344261)) (node (lf 106390194915959185433296928) (lf 88520619098132) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424537) (lf 137447141720072) (lf 3424537) (lf 3424537))) (node (node (lf 129205167055019) (lf 8043708243428550230044) (lf 129205167055019) (lf 129205167055019)) (node (lf 12249124504285802504260) (lf 9371909862027747311674) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15906726091) (lf 1157554857613033508) (lf 15906726091) (lf 15906726091)) (node (lf 3293515) (lf 765694407944257558) (lf 3293515) (lf 3293515)))) (node (node (node (lf 5301985295) (lf 963886881576763476) (lf 891806192627138602) (lf 5301985295)) (node (lf 11437260579666835849238) (lf 9371729708147047514152) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 990910679573217476) (lf 9298239994716249522262) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9445818463007429755056) (lf 1157540566511796298) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1270064576834289691) (lf 9298077826646756917264) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228309023) (lf 9298086849239174463532) (lf 4228309023) (lf 4228309023)) (node (lf 8191345281055680184474) (lf 725160913396727822) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792886373586534460) (lf 90167738400776) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 125905692598437) (lf 6346391615862070296604) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007486189767) (lf 9371864822732938641460) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892581) (lf 1157536164975558678) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 8707610878401625505806) (lf 3195173) (lf 3195173))) (node (node (lf 15906218155) (lf 8043555122140730982430) (lf 15906218155) (lf 15906218155)) (node (lf 61028331806795) (lf 9371864833728054919240) (lf 61028331806795) (lf 61028331806795)) (node (lf 1639371844329504812) (lf 1157540564095877158) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3473761) (lf 82471291879446) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p34561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x165c1fd519386ba0eda8c8c5dd0b15247e0b3816b123d463e6f68def069145762f1917e8a4f1cbc293870a8e6f1cdc8ae518d87aa0f02813c681204d462e1af858aa31313248c14d4784ee03026a2cd451a8e0d22876c3bf21da074a8c3c5930b1546160b584cd01e1460e0b580f0a3030c2c169415382ce0c340a9517f8b42162a8b8c2e322e145f61318261062a45ee14e828ca2f3165c2c55177869e17b41e951758bd645d23d6c8530f59459e1a89166a2eb0b340f451738bc6162a1c2c34d070945c639385170652049c3db916f908e1db28b6c72b0cde45ae1948825104e1ee28b4c20b0321459e23c845ea2cb211c41051638abe1fc442987f8a2c300e40fd80668fd3214c3f4480f907e203a8afd0ed078145763ca81d0a2b71cd440785faa2b31ccc397872d18d218bc63051578e5e29ac5a14a95842a086468a4a938e661cc454a8a8f0b562a4a3e6c7f70f991f7639987310fb91e6e0ea873d8e7a1e6a882c73d0f91021e043802722ae16848825157804e021c2f1872f0e5a1b9c16682af0dca133c0c98733068a0ccc32d865d07fa08441168421084e398c70e9155878643b40ea51538af2159c27a842b22a3128c071514f801e001a8a6c39519f12d8639987310b5e16c45d947dd8b5e16c463e479790621f72043c72f0e5a2d8404386e48e731e5c0ba87390f0145068a08e98a27f1cf43c24087810e43d689f90f4a26b1ccc3979134a2970d3c00683eb06e94526399872f068a0cec01d800d07d6187c107806ea28f1a2471d514582f2450e8778792a2831a1475e513f8d121a14763513b8e661cbc89d513d817e001a89dc1fd0c4144e61d185cea26f08540e8513587d2187a043cb610e5e1cb427a86e7059a021a898cec1080239e2894c00d000d1f063e083c0a24b02b46b051218afe1ccc39885790aea16741d785d883b3001c0ec8190a1df20fc3be4087810e446253fc0350121021e043857f055e133c399872f14fe187c1579117099e0f5487787990e761f7c1e0911ea23b1ac45b851098d56319a56ec68d18c129fe0c98333068a08bc53f859d222e0d4410a90ef223a447c3cc873b0fbe0f041e1840922360f643408e59226634d253fd105222e43bc88f8799080229f656b83c294d71ccc397912115b9021e1998193068a08bc1578351099e1ccc39885790ade162c88c9109010e16442c783fb14fa29ac53f91251c56372c71a838f07b2175c1e081a90f831f6439a877d0f8205dc34b835a94d70cec1a2820f0e661cbc7108e8514d6375a892ca7f1c560f641e0912506ad29fe8778a7f21db1e6456bc7f70fbd29f619d8345041e1ccc3978e191ca2373c535c21515ad021e884819306660d1411784cf010e29ac876821514fa44c253fc21506a20f041e183d9225129ae267859714d6085487787990e761f7c53e8e8b1d6a39641ec83c094fb1a0488e4a6b8ade15e41fd87330e621cbc7108e2b1c5238d470c866907b2310c3c4c68d1881021e884819306660d1411783510e661cc439785790ade29ac2cb83fb010e38847158e291c6a386433483d918863104556869b03062df2043c351042a43bc3ca87370f12065c011802704f6441488e80870d02363a535c19306660d1411787330e5e1cb41a0833b041e070489a821521de29e453e8a7f14d61e6431685f50e763a143ef83c2a26b0d041a2819303820cec1078333045e1ccc39785790ade38ac7148669159a29b453c85f904322ab468a83fb2267003488a510983260ccc1a2822f0b2616542c6910922621a046f381ad1d5944c66f281ad1d514426884912f9cba44b63408e58a2130d041a2819303824424399872f225a38ec7638ead042a43bc53c8a7d0f2616ac34c87350f820d62896d1090e5a1a0471a821521de29fc3ca86a922571cdc3c48196a2131ccc398872d15a62b2c3178a7a96c31cbc39685dd0bd217ac88486e916c20064676512983261ccc396834106660ff42008e6d071a3adc2518d87051a09f4591862d164d2d865b09116a24f0f041ad91258fb2448e41f87c096c3447c0c98333068a08bc88c856f0ace13fc2678b6104c5021e2bc85750ace0d1c1a084a308ba0e3407080e3085e021c00380b901e52d8610a91230e6e20643c485890b0a16040c987330e620d04199827b032e006401381a90ba20a345b081d10f321cec3ef83c307fa3364251838c96c316242c287310e5e3364251838d07fa18f431c86690bea3ab45b086a716dd448e3ca87db03a20f04890c7330e5e17dc2fc8b6a95af07bc56b8add95ba17cc56d51098bd617a43719109223f3a3c3408e8aa2130abc88891172212446288ec7330e621cbc75b8ec71d5a19a45b4868d16d5446e3408eb4a233443475e510983260ccc1a2822f042a43bc3cc873b0fbe008c01391192212441487e8d8f0d02364a882d1051ce94466399872d16ca2d9c31683c2a22f443c71a5115806a001a889c3d906b544466df86811b75443e3408e3a8f9721043e5510d8d023b02885c8310f2d442626c90f4a20f36dc74484d91d3144163408e78a2071cc43978b1b169e1a6c5a85101806a025287fcc5d0c5e315a87ec58921f7128c23050f7a1ee39fa87cc5f70bf2322a87bc6851d1543d674d86811d3943ce01180271af543c6399872d044e1972877c21503a943b671481ad1b9543ae71482151d49) (ReplayFast.packedGroup 6 0x1cb43988bb70e661cbc2ba856f0c3e05cc09184b3096e2e948cf8b98824705cc399872f2432187c91285f10e5a1cc45db8bb90e4615d42b78567236e029c91486990d362e945ba847f017602f41a983e906ba255c4e18b9902c6145c17183990e7e1db442281230dfa03d427f8bb109b61f3e26e8e7e87331cb43998bb508821cc45db829b02c61c8c2ba85670eba1f3c41a80e907321af40638493094e2eba914d1b7014e17c4396872f17721c8c91489c302c2145c17186ff109a1d143b98126a45346dc399872f2432187c31092250be21cb43988bb7176a1c8c91486bf106e1d04411805d11ba48c612484450ce148be16e86fea4530a6c14a895701662dd28dbc1730e661cbc90c861f0c421cb48db9229244a17c43968731176e1cbc5dc87230aea0d1c1a09121053603cc4ab51b78e5a1cc45db872f177215d42b7869909062e92890c2e30a2e1afc37f8835151b211c42241738e661cbc90c861f0c4248942f8872d0e622edc5da872302e62a3414c82472462448491786bea243448405387330e5e486430f872d0e622edc2ba856f096612dc5d291b7173148c6397872d0e622edc3468bb8a2431cb43988bb702e62a3414c84590e661cbc90c861f0c4248945dc87230aea0d1c1a087eb174a48c491986bf0d362dd4890805d11ba00b44ab9235817603ca890c7330e6232dc674847922421742919c7230e5e1cb45dc8731176e489422c8173151a0a643f58ba50e66486430f886b0af215d425784b7175e2e641ae858b07020eba918c72d0e662ed4123872f2432187c31092250be21c8c917c8370e82208c33884452457017446e47eb8d3212cc28786bf08e21fac41a51f5a3ea0d6a90ece590d06397a8fac7c9227e05e2882c7830cc71fdc3e341738e5a1cc45db921d0e6606a439792190c3e0f5431081eb244a2ee44358341067648ac5ba817b04f2162c3318699174a11e48fa8ddd1c9e05cc3c2c785220a0d6a8fac72f24321ccc31083410b3e47d2916c0ed0eba1cfc3b681268cc73aa42cf8e0f1d8e4814331522b8e5a1cc45db8b99096e1ccc39792190c3e188491285f117721c8c34d82dd052a1afc41a873f108a1bfc28b922980ca270a90ed2190e5a21ac90e85bf0b15487639692190e5e48943988bb717723aa434d921d16e948963968733176a1cc45db85ab173216b454685a9243215e42ba825f243a164c1db521d8e661cbc1a28341239618826b2c053000d1d963a387649ab3359435a8d58a43348742ef85db0bc21cb44358009244a3af488a9218a44f03ec3698dc2a44b17742f0872d0e622edc3978bb906760ccc34c869b174a2dd405f826305a61cb44359223806e001a910c3b703922e640198a8ca43f145c093521d8b0217c43968731176e1ccc5da872f17721c8c2ba856f243a05bc1058ae70c52090c17081f507ee1e7c2448743174a212c34c850f0dfd48761a0833b243709e412f46638d0e3b2a330c6630b0a198290cc72d0e662ed42bc8567068a0ccc3158233085e2c9c3188ba2a42f0b2c13152158aea0d1c1a080f2a4130b3c13151f99cfa10047624c3b8e661cc461d85f319111df601e81168e6b47e439a877d2426482474252138e661cbc2ed861ea41347e439a877d24123a5c3448eb6a4231cbc39685e30dcd4836167810ea41716848f952098e661cb4905865b0cc6176c9048e07045634b42018e6d240648346c3520f8af215d400683b6a41b007469652098046361c9019208a4171ccc39785850b46168430f8e072413009c736520780aa0442902c72f0e5a1b9427c8086a237446c75b477da3f21cd43be8eb2a407128c8f952018d063af28ffc03d000d47f61348178a3f71a2c74c477d9d7a1ccc397861f0bba1a0c76247358e661cbc396857f0b02196c7178eb30b2a189475e8de303d607443c987350efa1a540bc51f9a3fa47e48fd51fd8e661cb47428eb30bce196c33085a1045239b42018d2ca3f71ccc39785e10c3d47e6399872f0e5a15fc2c0865b1d6607fc31246c58b921b128fbc50b0a5247c28fac25102f606fa4d4d1f505b20b544d451f5934a0b844e951f3869a0e328f0c44d23c147c68de8126a387159c39691c2a3df112400391c506960eba8f6c3330ace05628f5c6170b1547a601b806aa3cf066414651a78e62469a8f2c16905d20c241a451e38b2e063a8f0c35d075d471e1a584490a7a47648e3857d078a13141ba51df8ca2162a33fc73308a619fa8eec5bf0b8a162a8edc7330cfd476628c851b06e9475e3db8328a3ab0c4413151d38cd218e28e3c449238e15f2502d1d300f601e450251d3947201dc59a51d1837e07242cf81a6a39f0d2c1b951b3a3660ca28e6c313061a098a8e5c17b039147263b982b90e8a1ec28e3c3a1085547161a68006a38710ac21885e50cb947063a38804a37f1d0441b51bd8abe1db442387faa377211c3ce51b9854a0a7c12f47eb908e1faa400c7451002157a8dac2e1236946de1ae8488a36b144c2fc81f507be1e843f3c8030fcd46ce3da885190a621423b3c8310ecd46c66e78dcd069146be2c78372a35b088c0f451ab8b4a162a8d4c2c7050e098a8d3c5cd0d8946962ee8622a34717a41fd4de99bd237ac1a451a182d6460c2ba8348a33f0d7423f519d824e09b43b788390f4d466e2f5858aa33316342c5519785da09441a451958b2a)) (q (ReplayFast.packedGroup 6 0x9b40bd8b9884db1ccc3968c45088a09240b2816f0e6231243978c4b0e4615d41a3834116fe0b7414a8ba512da03cc053826d0f4a1e9c39f87410e9e1edc3b7809b06522ed490f89dc976b01cc3968347025247b4522813d1b752e96396800b0ade0d1c19d8ba5014e02a44ee8133006e1cb45d8c879000d2e96398872d189212ec14a872f18960b743998c45088a09240b2816f0e46159c1a3833304da1e9439f874f0eba1edc04d80e9065201cc063814302b629125cec5e721e12e6657b85f51d690b46168808696eb03cc4b64b458b221ccc398859f03721742573cebd1c6a1cb41a28333045e383c10a8b4493870d5c46ed10502e921ae398872d18921cbc625834106761a6c34c8b7f186209e405380bd017627744b681610a2e0b8c09384bb053603b43a2c76d108e1d72314c7310e5a31243978c4b0e8a1a6c3148b7e8e8b1cbc399862504161cc43968c49188a0d141a0874503922acc2d68ea88e8b1cbc399862503fe17c43968c450e4615e42b38345066616a42c6861f242617742ef886b13ba016c48081650492111433888290e8a1d5404d8073046610bc5a2807b184d21ae396872f18961c8c2b7856706760ccc0b0851705c61bfc42687450ee6049407a82d30a062f1c07d8c3e908b1d0c41246298e5e1ccc312820b0c521cb443c87311892312c1a0833b0d3209e461880a7017a02ec4ee896d02c2145c171812709760a6c3b6873f0eba03b44228ab3005a24040258006908b1cb43978c4b0e62312434c8c3106821ccc312820b067609e405e89dd05c617c428b872302c2029c09387730e8a213437e81ff0c5221e41a281c90b1a187c2ef92230d8e1cb43978c4b0ade159c19d833305a6140c5e386d3187d18a639787330c4a1cb41a0833b001218a44228b7f001609e2314c7310e5a31243998c450b5216ac9078bfe8c4b18a42c08624908b1cc43968c49052a1cbc625869b0be21c8c2ba83470682017c00489dd01e6448425d896c8bb30d1419d8039041d0d862ec857f0bad05ce66c8cd1072233a20a3c0130391048e1a28341038d02fe3968733176a0d845cc84410e622edc2d5872f177202fc57385f50e46090c33888250e861ffc3dc88230e821d7c410873f0f3a1db40918eb50d362dd41708ba512ae0a6c0b18845096e0d0419d81f502de09e405380bd01d2051c4e140bf8e5a21143998bb50e622edc1b08b990b56048c3978bb910d60d141a0833b17621a6c5ba8173173a17cc75088dd04f2083c05f92158072001a46ec7330e62061c0bd85d882e71cb43988bb7174a255c14d816306c22e6425b8733176a110490a806500ba270c46e824902e61d3c3a887530e7e1d043a1876d0ebe1ee43ff814701d52ec63968ba512ae1ccc5da81230e5e2ee475a85f3173a2ec490ac72d174a255c1b08b99005e48aa5d2c8450e5a1cc45db92252452485405d80b516ea270c14a8ba4a45321143968731176e1cbc5dc869b16ea02ec90a5225908a1cb43998bb50e622edc091872f177215d41a3834115ce17d475a869b246a2dd25d8c72d0e662ed43988bb706c22e642d584b708821c8c14d86bf106e1d045d281630ea2270c02d88dd0492027a5d2c72d0e662ed43988bb706c22e642d584b70e5e2ee43919121176217cc46e805d173921163968733176a1cc45db8361173216ac3978bb910d62e9434c8845001a329e8d78ea8908b1cbc3968bb90e622edc5d286990e662ed41b08b99024621ac2bc856f108a2e741fd803b1d6a17d48cf8ae6908b17cc1aa8e5086c3048c3968731176e1ccc5da872f17720d845ce85f3108a2e945d1c6991d6921162bc857517460ed42d4884506a61cb43998bb506c22e7421e872f177217cc289886b0e460d1c1a283df0fc61cfc41086710492237489980a4974721141b28ba3194d211642285750af20ebc5d19224908b21142ba8579075e1cb43998bb50e5e2ee41b08b9d0be6048c2b783470682356c079848112ae03946c384a301c12e8e3968733176a1cbc5dc8361173a17cc0918579068e0d1401b803523da36cc0528d2d1446237409b80791b0e2e8c1be80e2a44b0024653522189124866004800686c3048c1b08eb502461cb43988bb70e5e2ee443585790aea15bc34c8ba506ba12241fd8009236f00ec003436182461cb43998bb50e5e2ee443585790ade17d4573836107f600ec8cfc063000d329e396886b000d2ec6397872d17720b8c28b8733176a111412481650e622edc39183470d7e20d441b873f0e821db43a887fd024a026c2af80f5027e01cc8f68a2286c31cbc3968bb906c21ccc5da85f515ce21ac6b24147818e1cbc3968bb90e46159c1a383330a2e0b8c2af81250652051c07a8157144521163968733176a1cbc5dc8ca70bea17cc5738b9d233e2ec402e806511ba270c0b282490a2e0b8c0b9874f0e7e1db44228126a33f1cb43988bb7174a1cbc5dc869919e905ce02e88dd02ca05ca653c12319d92ec6091872d0e662ed43978bb906ba2e742f98cec908b15d42b78399814e12220b9c445013d048e3968731176e1cbc5dc85750ade489409185930b1a329c7568ea90d721a6434d86b7174a2dd424480bd014e02ec4e189570a2e0b8c916872d0e5e2ee43988bb7024616349128ea90d322e9434d8b750b2615d42b784890176255c2ca8579068a0d049104123a432) (ReplayFast.packedGroup 6 0x1d1c2158c630a6e01e42af8d350ff61a6439f8ba318e148ae0b1922ca4531cbc39687331932145c28789ed017a31c2912c8390ebd470e2bc8347068a0214052479d8e661cb4442896d000e00244b6872d0e662214003800d001602d44bb872f19321cc464b85750ade0d0419d879c97ff2ffc73a519d93da145c0548b990e8a03a24b6c347006a25b2314c72d0e66487c44280070e661cbc3968347068a0ccc01c8035006e470c11691ed16da299403b890f009a012c02d86250c5238ac8ce8e06a43f1cb439980b512ee1cbc64c8731192e15d42b783410676002c004800d0f3b122413c8c710f3a2e328e1c72f0e5a1ccc64c856f0ace0cec1998039006a00dc01d8d11010e0b4c2818d3b17da1b4c64651bd8b1e173a8cec7330e5a0d141998073042608b45b651658af20d1c1a280a4a24b1ccc396857923861982882c16301da027c60dc75f10721d425d1c0bd0eda2e644f647ab8b22173a3a3c72d0e6615e41a28347014a243c2ba85670872110c21f8c631836016c21583eb075d02d65d190eb0e661cb44428007220a00d401b803b016a27b43a5872f0e5a1ccc64c8731192e1a6434d8c7101762e32140c83d05021d1c3d55105a1d62e8c399872d110a001c01a8037007602d44f690f10e95210e10b8e0a8e971cbc396873319320b8c28b834723da29940638731192e1c8c2b785671b7634d407c813d191a140c36380870df6383c421828b0e9602fc3d4829104fd43c63968733068e47b4532872f193222143988c970aea15bc2b386990d3631c45c6848321e2038c230828b04ba140c5f6808701ee366a878c72d0e660d1c8f68a650af2159c22d84a3191a10ac07c8c631a1236ac2018da6a1d715d41a38341001203ca5d1c34506820cec19991a0816b1cbc396873319321cc464b856f068e0cec01b8051009e04cc02d8625162602d42fc8ba318e1390e2fc8eb499531ad46df4c9d82c203e429791bd0249312641d8c4590061d8a61fc3911cba12347254c27984e30c41c890eb1c0530c66fb8e1d042a39c2613ce191caa08546f94bff99ea0e4c72c4bc78082001a5dbc7330e5a168c115865c976b1ad47474bb19cd63a0c2008ea497330b8c09348798d3648ba3d2c2950d7d05ce3d281731c860e5472748378e661cb441b85ab10f120de399872d106e306a5bfc5ad17312bde2af875f10721ff23a1c7430ea52b9e429877495671a4c72c4a458e5e1cb463985790aea39441aa83af18412776255845c905f2104417496d806e47b2480c5d9000d1e960b983970f491f1e7368e97091a3ada314c7330e5e1cb431487c7193121e62d88ace90d739741ec8e8e906f16b455548258e621cbc3968c9b0d56321a411c55f0d7e46fc3fe47c78bee2c5a314c7330e5a18a23d2c3931cd518a62f985f91625090e39987310af215d41a28341037e0ebc2cf85ce8287032c3558d9280b7016c314872d0e6631143978c4b028617d457b85d904862ec23cec69b224909ae34d82dd04d61afc3d2884710691bde1ad8145a20a05da0a1c24300b618a439688790ade0d1c19d814502860a2c00385d9006e00d4136813323da036c059825e8287090c3968879222a050a0a2c62919da016c6ef872d068a0d043e341438f3a16a4399872d188a15e41a28347014a24041248723088a19c441287430ffe1ee44118741106e18a46968ca90e6231243978c4b0ace0d0419d83331b0e46840ad896d148a12ec14d814502861afc2af86f706511f1e0df8e0703562aca121c2430f3a16a402d86290e621cb4624872f18961ccc62287230aea0d1c1a0800910d633b464e80f30bea25b457b84bb0536015c35f8901107a0924222809f0e771d1c3ab424380b618a4396872f18961ccc6228575068e0d0419d800901e625b4121890100ae015457b89dd0bea356c054827916fd090e398872d18920d1c1a08575001203cc4b6829b097600343ce8ae70b5218a43978c4b0e6631141248445005e090c57b805f13ba1cec5bf869b0152358239dc33b00b60d0413c42438e4617d412186711ca2208c1ab87410f8e20dc39d86bf0f061a6c0bb4ae78e621cb462482990f3a16a402d872f18961ccc62287230aea0d1c1a0833b001203cc4b684bb005a240413c805700aa2dfc57b89dd0d3617d4890479d8e621cb46248733188a1e745738ab30b5a2ed4907805717fe33a40188900976b1cb402d86290f3a17645d84ba58356380a5ccc02d19d12dd609b8d2895cf016c3dbc345068207223cec05b0c521cb43988c490e5e312c3998c45068a0d0457b85f51d4216b40e48ab280b718a4396873118921cbc6258733188a002c02d8ab30b5a1e7457b818d0bea1644750479d8e621cb4624872f18961a343ce818703f61cc43968c490e66311402d8ab30b5a3aa45a285d10b362b9a3cec7310e5a31243998c4500b62acc2d6800b0e5e312c5bf818f0d3616447544243848617d417081f50ce245943ce405b80161cb443c873118921cbc625856f068e0cec02d869b0d322dfc618817b04da02f43d3d223026509b62bc8347068a01c403780350149016e005816f0e621cb4624872f189615e42ba8347068a0d041368901014a00d402d89dd00de145c171817b16fe0a543d380a701522dd23d3c1612339016e314872d0e5e312c3998c4500b62e62136c6290e5a1cbc6258733188a))) (q (q (ReplayFast.packedGroup 6 0xccc078815b12f629a4017802d18422b5424b837d18d231c403c8d0501962ee40cc8277045a001c0ee8260892f1cbc3968731193612ec14d83410666321c06685331b1e03a43ad88530fde125c35a88251b0a2ee45a2828c96eb33d43408cf8948b334467a872f0e5a15d42b78ce508fe119463947ab8bc21e9e2ca913a83670a640d94757812e003c2df872f0e5a221c2bc85670eae001c1c3838b0076168421747578b7e18a4024872f0e5a1cc464d8c210b56025c00788870946001c5ba8d848c531ccc3988628812f1cbc39683470af20d1404b8753814a2452314c59d0f55025e2df872f0e5a221c2ba856f0ace002c39f8c21012e35843148b450746350c2448d4b18e611946aa800708be00dc01d80870a05025e397872d0e7e30841a383410aea03cc4bd80970b7e1cc464d80490ade1e9c4f780ab18e612241d18d4116fd1cfe396872f068e0d042ba80f312f61cc464d8049005e1d5c67a8c81196d16fe397872d110e0d1c2b383330b7e29a40ac896d2446486452245bf8e5e1cb444385bf001246dc2df80a70e5e1cb439f89ef009215e41a28347014a245422282490e6615bc2b3842b18d201e43a98d2101ea03e407b8c9317e6140c68e8401010e1b8c6988d110b46196a3ebc3eb007601a22dfc72f0e5a1cfc4f78579068a0d1c05289150e62326c02485750ace0d04079897b148a2ffc1a9875718420ed42c787d7005a2b542df8d411a02353c03b8079193a2dcc63480271aba10ac3288d43173a2d148a447d78e5a1cbc2bc8345068e029448a873f13de2ffc2ba80490e62326c1a080f312f60d4c3ab8c21076a163c52287331966336465b807700f232746a08b7318d233c432b85d08eaf12ec222824902ca16ac017809f073a1d5c3df87d697ff1cb43978347068215d4079897b0af215bc1d78489184231cc01780ab196d2916397872d0af215d4006800b075e32645ff8c208e7f1cbc39688870aea15bc6258a690e7e001c00680091489312e397872d110e0d1c2ba856f0ace0ccc0ac896d244648640068a4580c2017c2448a45162d1cfe396872f0af20d141a380a5122a012439985670076013c028842b162e18946258c690bee1cfa3d3c72f0e5a221c1a3856f0676029c3d34d41814e1cbc3968341067627bc05580a918e62e3c1ae827902f601c2314c72f0e5a1cc43148c9a948b1cb43978c4b00921ccc0f585f70c4a2912654c0ab0a2248aa64ec72f0e5a15e42b3862b081610c46344c818e5e1cb42ba856f06a611bc6404c998e5e1cb43988c9b0aea15bc1a0833b04f212245c7869d18e5325e75a8ddf04d2356a646cd0d0e5e1cb4443800712022c5c69681ef00723452640c48918e531c6397872d18d201245b986310e5e1cb4634873316e6198403d8d3098c720a43aac8030ea93126124844501352fc64b680dc97db24545bfcb7f15a92dd6397872d12da00dc01a8a6916ea36ba5d1ce8309fe36bc26c8c928eeb02dc003475382ca01e429b809b0e9a1d4c42988270eea1dc40a6831d023d2e360f78ddc9627128c06e49d58e5e1cb441289d5190d2b3e0b1829b097603a462486be8ee7200c3b94a998b3a0eda4f5c7330e6216742e849d5819e364a4cdc28d02a208d23b6c76d13d6275407e899a8edb1db451b80f917cd27b66db86691b5d26ce1a690fa92ef03f46e148858e5e1cb42b785670a06177437347eba2d619c23cec0490e621cb45f885ad15311db607d80f714bd1d2e39689b30e5e1cb45b98b67244e2cca3a3c0fb1b851d060ca8e028e7f01e4696437388b611fa0a1c45b090104662cb8372816b0cec13c40498e5e1cb43998c990e62325c05a897702c612ec14d8049171a04648ce872d0e66487c4428143000d09b60b1851701522e620a1c72f0e5a1ccc64c8731192e01245c6869b02850466399872d016a25dc3ce8a650e5e32643988c9700922e3434d921f110a001c01a8037023227b40a1c04f00a22c4c3128e4300b5046608c80a90182350409b8d008093012490f872d0e6622140a180070e5a1ccc3ce8a650ade0d1c19d8035006e00ec69a81331b7604dc4f6874b1b1d050e024826d243e1cb4399879d14ca02d44bb872f193222143988c970aea15bc1a3833b0d3231c42448483000e44cc01b803b026627b4878873f01ee03e45f68c8d04ba116c05f814319011cfe6548dae8c5335646b0404984da487c39687310e66325c05a8977053612ec0b1872f1932221405382772452001c01a862901da1d743af873f0e821db43a88b9913da013c02480511626243c02d8241087e027a314c7330e5a15e41a38345068207240528acf005a243a136d21f0c521cb43988733192e02d44bb829b110a15e42b78341067616a45a28279014e001c01b803b0fd631c405e87470b1a163c2ec83fb04d91fae397872d0e6632643988c970e4615bc2b386990fd636ec745845909b213fc64647478e621ccc314859f0b9e1d1c1d1872d0af20d141a3921f110a2d140038035014a243c1a0833b04f248a4053879d14ca325c05a8977053612ec0b1872f19321c8c2ba856f017a11fc4f682e317321db439f875d01d20334640837d08b6318c646843919391d1e39687330af20d141a3921f110a18a45a28007006a0294487803b06820cec13c9229014e1e745328731192e02d44bb84bb02c61cbc64c87230ace) (ReplayFast.packedGroup 6 0x25b661e8c390bea2bba3eac7d51c7d241e02d87330e5e308c3d4c62d15da17d461247a58f5215e42b3834506820cec199803b006a388468a88871c5e10bc119840912f638ac02686691c52167c3d2404d92da1ccc3978b4d1496318403b8907009a012c61185f915f925ee2c2857f0e661cbc487c3f70c3d221e2c285790ace221a3d4c5850af2159c01d80350f52221e3b085a108551ea601a8d15007638843d48e291c321ccc39685790aea159c1a283331c5e10bc1198409110e38741d6839111db2cd446ecc070c5e300a443c345006a0ccc1198341067616943d247ef8b4a08ba3eac70f1c751f4e50288ec8f530d141a0833b0666166c2cf822f0f4b463c71d8e2f0e5a15e42b3803b006a00dc710842f1a2a2a54043840916a61c3c71f47638ade15d42448341067609e43988d511d063a3c7238dd71d1609a423786b517051d86399872d068a0ccc330865b0b4608b23afc02f048244123adc639077e2b5c40e47578a7e1c823a9cb25223a2d7a1d9c45704b602921d8c3b10ae60eca39fc44d0a3615f2337c72b0cdd18a6291870681bf037c15380f28b7f0b8c37e45338b260dc224bc59306e912562d285a1046910ee1aa843b07bd08fe24a88d7047e243a24ac249047a2db21cdc1650a2a049a1c6c16105be049a084c7270a1e1a7c37f409782120e3404b41098736002c004810888833a9410a8e028737025c006838d806a1cbc3968887000d040611281e881ab0a2c12f40978e5e1cb43988c9b00920d141a085bf012e0354080827f071a34a213fc7330e6216741d191bc82030354397872d0e62326c1a38579068a20943a980d5012e328402487230b52040464685f11892318c9184101812e035469a8009193103c646e835881ab025c2df872f0e5a221c1a385670666035408083a3021203c40ac81038012488a078c0970b7e035408083a302120d1c396872f0af20d140528915110e0ccc534807716e603c41168009242903c6397872d14d203542df8579068a0d1c052891500f231a41be83410aea040c078811f8516038a081c72d0e5e15e41a283470b7e035408080a5122a0e8c04b85750ace0d04199897b073629140168ad5037e040c0ad84a714d2275403b8bb903322dca081c09706820d142df80d502021cb4397897b0af20d1c052891507460e6c522802d15aa06fc0c98731193612ec14d8109014e05942b38333018e0a2c0748bb901b61d6c3af815910a620e407a87a90ede09fc18e82f7023e2fcc08189ee87371cbc3968731193625ec25d829b012e16fc06a81010746042405380490af20d141a380a5122a111412481650b3a16a41bb87230ace0ccc22c839b018e128c90180e9190e03743ad876302b2214c40187ef1052125433785290c56324c27b842e87371cb43978579068a0d1c2df80d5014a24542b383410666056c534807700f22dcc634837d190e03344ea8cbf177200b4146819915a90426397872d068e15d42b78341067609e40798c9909122e3c4bd81091ac10e362d681c915a904260568c7282031cbc39687311936012408085ad15aa025c3db4101812e1cbc39683470aea0d141a08ddd020225ec67480f1039204245d28ad48213025c2df83450682169414581c90349040604b872f0e5a1cc464d8049068e15e41a28341014a07245f640d581aa0124397872d0e62326c61085ab19d20124397872d184211043988c9b096e16fc1bb85ab07361f54401883b012e1ccc3918341067616742e7858f020209e464c87a5171d040639885bf0e5e1cb40248c210882326c25b83770b560e6c3e988270ec20d1c2ba856706820ccc053810102b629a40af8cf501e233e44bd86b901d9041e2ba8567094d040639887330b7e16742e7858f0e5e1cb4443838b0946291206ac72f0e5a308404b85bf0e62326c44380490e660d1c2bc8575068a0d04052891502ca092401780310e7e25ec56a80f1039216741c583890b9e128c06a80d70b0216345348bb905220bfc024872f0e5a1cc464d85ab0882025c44385790ade159c19d83330012488c0038901007600e458b842f09fe18ac372916d05a60b545f940978b7e1cbc39687311936221c024856f0ace025c00780070202308431485ab0eae488c01d8ba31d2904065ba8101020e0064688410782021cbc3968887012e003c0038579068a0d1c0528915066625b401c8a69045a01dc5b941018e5e1cb44438097001e001c0248579068a0d1c0528915088a059405385bf0e62326c39185750ace0ccc5a283b7071a0df464384af092e05640808107021227bc5f98c9305ae47da24bc597168a14cc397872d110e025c0078497000e15e41a28347014a24543988c9b14d2038c412807716e606640c7818d0176014c1ba438d968a16fc2d28533092e1cb43978579068a0d1c05289150e62326c4438c69071a03545348079104b34d469486b51a7114ce397872d110e025c0078497000e2dd42bc8345068e029448a85bf12f600bc0168c2115aa14cc5f8837d18e206644b680da8a671cb43978579068a0d1c052891502ca025c0538497018e1cc464d84bb053603a43b1880310522dd40168ad5110e003c0038049088a0924391856706820ccc0e385a90cde18ac11a8c71007610ba24bcb750e5a1cbc2bc8345068e029448a8165012e003c05385bf06ee221c2ba85670682)) (q (ReplayFast.packedGroup 6 0x12441b8ad30b5e307a55fc6a9157e1f746064cb7800e097c1a28341194306840c091d0993b1a2c7334a778e661cc453b4c9b8b5a16bc59c4bd99cd6009c7014a7996d229e42d88b36972f161c27b846095831cc43968049190a16b45604b958d123a625c9c7330e6215d42b38be90d521a9c5c98bd9051612aa53bcb5f14ee16b45ae4b61809e161c06e90eb000d2a163998731150a2d845ca85ad172d326676686891d3d2a2e3a58eb095131a1c7084a858e661cc45448a8b0b562a12649c5a10b362c8a646c6871a7102de1a385750682097c06d80b701e5321e397872d16a62d44640c6cd0d96455255bcab7157216ac54e4ad38e621cb441b8ad298e71c3c31e46ab8e621cb43554b358e661cc45a78b4d0b562cd2638c4931b093196398872d106e319a61dc5670aea12ac399872d1d8a3b3473e91f91b2a124c3a9cc550c5e313a355c7530d561aa43538b208d571cb43988753017e1aac5b14bf382a202523efc7df0fee1e6436881d49033210440c4bd18b562afa5e7cc790d9a31ea599c04f0b0e0d041998263051a05440038b33011d2dd62c3848b091a118473f4b3380aa043a597c9ed17712b3664a8acd0b623062591c5790aea0ed24f6c6870fdf1a0c763475b8b0a15fc399872f0c3e18841ea81eb21d91b5e36c86d3012d1b4636b86d1012d1d2e3438eac8e8f2c9462e86cd18b51cde61d8c8e8e6b15bc2b3850306760ccc169872f0e6a1cdc7498dab056a1d1c741875b0e96221a3adce89068a0ccc117819b16ea1e723a3ce89068a0ccc2cf822f0fde3a3a39bc73506760ccc16985850afe1ccc39783450eb61cdc30f862107aa01940f581d10f321fdc3ef83bf07821d1c5f984dd045e10042d28da68e6f1d6c39a856f0ace140c19d833305a61ccc1a287370b3a1694117888718e21c3c75b8ead1b7e19a415a8b328e6f1d6c39a856f0ace140c19d833305a615e4214873713da2c92522ceb3080239b24f6c68722611cde19d833305a60d145f882b51b66369c200873713da167c1178dbf0fdf1c3c443475b8e6a0cec19982d30b0a15fc399872f068a1d6c75d861f0c420f5403281eb03a21e643fb87df077e1d1c3f791f88eb71cd4762833b06660b4c39983450eb607543cc87f70fbe29142ce85a51d6208bc3348b2e948b1ccc39785790ace10a48fc8bcf179a17cc1df475b8e6a3b146e1856f0ace140c3998731068e0d14199875b0b3a1694758822f1d9a19a45b2804916d203f435386a9141a2d7459180d902ad1d6e76287310e5a15e42ba8567068a0ccc21491f90e6e19a4758859f045e3b345a78b5316961a9c35480fd16922c7c50380d909551cde399872f0c721d6c63088190bf21cda39ad11f0ade159c2818bd10c560cec19982d30e661cbc52281d50f321fdc3ef8ad909ba2cb48aa83c117c22f9432b83d50be61cd25e8c5a11cfa168c5e2c0271c292cce26e8be09653161c2bf800d06e12c96397872d17962f443658bce95b71b245f24ad98d0e36fa522c2b522212356397805b178a1b2c5e147a587b2368a027c03b009e29140438b2518ca37ec2d280211cc5013e63287a5009d221e396809716ce1b4c59947a5808a2e3a027c03b009d18c631688d500f22832028cadb0c5a2b62027c57f0b0a1ccc397804f0c420cec01c833305a60d145928073110e08cc63287a51b562cc47448e931d0a085c31882b514d60144594404f964a01cc01c804f00762cc2027c03b009d31c63978ec517e21d2a027c33b00720ccc1698345164a01cc443823318ca1e94744804f0c6131a601d8502910f2c9403980390076221a632c037068a2c94039833300720ee4443823318d21e942c2857f0e661cc4397872d12ee021c37386e5055e133c63883c30fbe1fdc3cc81d303aa07ac10b86211d6601342fa8ec1012e1a8c6324c718812100c70585a51ce125de1a28073066608cc1dc856f0ace0cec169850312ee31c45958bcb042e2fca638c3b90ade159c281834700e647b42048bf3145e02045964977877215bc2b38503068e01cc8f6872f0e5a2fc410b8409162e2d4c5a88b4b0d9a25da625c5790ace168c2d28428964b312c0208b2518d2447a625cb25189631a601c83b9006a2cc62bc8567110e10ba592cb2518d2010488f46319b563a4c15a856f0ace140c5ba86308e972cb43658b308c631cb4024874b0c622f42634cb25189700ec6904b25806a2c9261cd15f03a92fb657486cd16192c962bf85850e661cbc5f68621077200e439888871a6234b401b8b2497db16142bf87330e621cbc5f68035006e014c698861f1a5a2c9659280871a22167c2d28d291a3a2094610c6690802317a592c035006e34245f683b900721e942b7856706760ccc16985031a762c9415a84dd17952ffe15784cf22be074a3a3c3b90ade159c28183c1077e2fcc3a389b18c6618c402447478e661d2c3168b2f13621b643a34bf39b6e13747624bf19b6e0ad47624bed80720ee401a888697733b345d2c6811d952e8e16686e6971f3a4c5bfc6871d1d2dd63878e8e91a72db445a808111a52db603c807b14152c963968345066634c46848d3b0802137468e85a5046a34e438780490c622d9a58bc7330e5a293c525862f140d2bb671f8ad58d0638d2522c5850e5e1cb4373810d0dc927be6cf8e210e5a15bc2b38e3f0a06275626e870f18b9) (q (ReplayFast.packedGroup 6 0xd041998065046a166c32b81c1048e079c16682cb0a0245dc6498ac515461f745ec4aa38ace15bc2808bdd1af63022550c5670ade14043988abd0d521f3c63b4247868a0d040cd80730666019411a859b0382195c31585750ace129402785870b0a1cc4397856f03ae48446498aa309fa0f3c02e824715422ae46fb8e6b1cfa374c41b81ad0d4e2a4c3668ad095730d141a081c10e620de42468e9f1d2a37fc6ec8bbf035a16ac55c4aa1868a0d040e087dd0d0e3ac2123c345068207043988247172a12346fb8e6b1542374a5cac345068207043988e951bfe3764550c837035a304a123c7330e621cbc3968c011822302c6078c0d15422eec47884370b5a0a6412382fd05b205948b64aa3809e161c8bb8aa316eb045402f800695470d141a081c10e622a8c5ca8ac596ea37dc7358e7d1ba620dc3e781ad0d4e2b125cacbcf0fba3ac2551c345068207040cd8b9516ea37dc7358e7d1ba61f3c5514b7596ea307e2468e9e972b2f3c6008e7d08063a4a55ece1504fa3652032c5750ace12940cd8073009e16142bc856f03ca07a48ba82cb0a02019412e8abd0b3610c48bb8b9517a3159c2bc807308623b147388e891672100c5ef4b958ace15bc280804f0af2066c039843122ee2e546fb8e631cea08642049102972b159c2b785010aea129464c8027183d2ce6738848d1d312af60cd80730ace15bc280804f0b0e1614399872d0af2169c330842b07a2018c59c47dd8e622af43ee8bd09673013c2c38006947f28fc59c807711e901962b3856f009e45d42c281e9059614042ba84a503361aac032862b043237dc60f8e1480cb013c8ba858503d20b2c0f280650b362e523a0c4031d1101962ba8567094a1aac0cd80730ade140402785870b0a1ccc39685790b4e198421583d100c6013c2c385850ace15bc28083d11b46019402e8345068207043eb8741150a1fda3a0c1730e621cb46d388370e822aaa6d1c5790aea0eb41ae8da29b4f1aa43588c0c9b4715fc8a54d8fa1d603726accabd181a16b45504c9183d2067c1314b338b42013c2c2856f0ace0d14199850109fa0b2c0f48235083a2cca3e7cc910f9e36b2648c4db09ae36aa635ce991d4a3b0439885750ade356475e80110d6a11fc72a846518d52b26398872d009232442d68ac89b031ccc397804919161b345f04d7b9b863a7c26c8e929ab315d42b784830e623b048838ea51aba3a6475e84690d6a31aa0cdc19b0b0a1cbc3968ba3165d354634c8aba993b327473e4d418cd2315a62dc6d50d92316a57dc7330e5e441c7598c5b18ae17d457d4c4d8e661cb46a08daf1d2a136c5ad8c7b0c5e31d2476c7330e5a23b25efc72f0e5a314c62a86cb18992f76397872d182230243658c0e979f1cbc3968bcf0dae2f7c3658bdc903720c440d4d4389b2313260fc72d183e382a5ebc7330e5a3b047478e9d0802135c5eb4aa3835a2a8a5bac73116ea123474a8dad106e13743538ac3958630542d78ac49a4b17cc02d4cbf9cfa32863438e7898cb13741e14c4b8b62317a5ebd0ff16952f3e397872d179e2f5a609c6a7154d2b0e3998731182632242d88ac294f31ccc3988a78978316b45e04c1f9bfe366c387848d09b631ea5b0cec10926362a46ec8dd1a8639e246ecd25183d1da66338b4f0eb718bc62f47538e661cb43a98b4883372cbc3ad8d151c76066c3448e248337237439685850e5e1da42d28e1d1c76168c717859f1c521b9427a8c4b1c422c8c6508401033e066c65f8c6491bb1da471d85a51c3a168c717859f1c521cb42c2872f0dca1b9c02785750ace13ec08584f9189638942528095091a067c46e47698e5a161439786e7068a0d0419d833317d2463a3adcb2f19ca167c2d185a50ed21d6a560c7310e5a012464285ab182123760278731012a066c56088dd0c5a2afe5cf86a918a12376399873118fa1aa45d447698b4a15d42b388dd094a168c2cf8731164645043b48b611aa2067c0cd8837150a1ac455f4d518b4a32dc145819d1a82353e6928d439cce12446bd4d41906e29dc3178abc9a4b12342498d80957b1ccc55e4cb78b0e013c65b4b618b3e1fde3448e948ed31cb42c2872f0dce1b942d185a5059e23742c3804f000e45042cf8b230aea159c252856f09fe15fc3998ead1cf23a743b483c50c3e453475b86691816123c6c9828b21d603823b4c72d0b0a1cbc37382cf1b7e23742d28e79055e1b9426785750ace1294650821103aa1e643fb876901fe009409a8b611b25237639685850e5e1b9c16785a50b46167c37284cf055e15e42b384f508522c8c46e8ca10422067c0cd8d01197e20da680ce8317624552650c587009e001c1a38567068a0d04199809502ae0a2c650825e91bb15e42b3872d0b0a1cbc37284f50852133c37382af0e663a3c75691311d8239e48a688dd22a91d6e39685850e5e1b942bc85671a7234a469884311a3a1d6c69084f50d1234923adc72d0b0a1cbc37382af0e661cc4200875b1a5a19a402486a318bd33966728b2e99b333647084ce58e5a161439786e7059e021c708872d0b0a1cbc37382cf010e33663408e0e997f1abc5424be9859e021a5dfc8370e661cc456686cd15262fa42d88bbe959b1ccc398872f1599307e74e848f1b252af655e87dd18152b4e2b38575095634ec6988d291a723474682870f09262b0241bc7310e5a) (ReplayFast.packedGroup 6 0x29e402e807b010222dc45985af115d2b162d2859f16452b0e5e085ad0d9a2aa255bd13d04f12ad63438e7c95471ccc55b8aa30b6216b46014aa38e661cc462f85af180907660ec8e1103b201942c292050fed29ee27b83d293f72c7c398872d16a61aa45a7497b80ca1614461c72f0e5a1aae27a86e483b32b140ec86a58d0e385205cc0070172037226dc9fb00ee230a0ecc01f0335019626d819b00ca16942d081d9108601cc1998345046a167402785870d4a3ab453c920f000d1a964bd8ab5033601942d285a103b2210c355807306660d1411a87310e5a29dc53d86a516e129ee39987310d4e18b45b44a778e621cb45a986a7169d25ee0cd80650b4a16840ec884300e60ccc1a282350b3a0dfc53c801f1c051fde3f78ecc83b3076426dc34100ca16742d28345038d076626d81d9009e16140cd807300ca169419983450b4208d40f4859d0ade159c56282cb0a0245dc3fb8219154610247418e931d1e1c3c3e78ac88fef380c7088dff1bf6385426b870f1591136e03285a11d3207640278585033601cc2d28333068a08d40f4859d0b0e2b141658ae51d8a36dc003917709b631aa0ecc04f0b0a066c03980650b4a0ccc1a285a1046a07a40f2859d0b0e15fc1a0837f0fee07040bd817d03b11fde027819b00e601942d28333068a168411a859d0fee25ec10c8a79158a2a2a4bdce031c2220dc38791751c291fde0278585033601cc03285a506660d142d0823503d21aac2ce87311d823a6475288370d4e2b141658ae51d8a36dc26d8ac28d5701942d283450b3a0d040e3819b00ca16942d086ab108601cc1998345046a16744bd838114f21fdc756497b833601cc2d28333068a168411a859d0b0a1cbc3968b6314ee380c7528ead0e1e29ec75846ab80ca16941a2859d0682071c35583fd009e16140cd807300ca169419983450b4208d42ce858712f60e0455a89b1081229e474183d315cb01942d28ac516652ad603285a1228125ee355819b00e601942d28333068a168411a87330e5a25ec4d88b5d0c5a2d8a4bdc6ab033601cc03285a506660d142d082350b3a3a9453b808100ca168474c804f0b0a066c03985a506660d1411a81e9068e15bc2b38ac505963b1428091ed1b6e136c52946ab80ca16941a2859d0682071c35542d18e621cbc7608e0b1d4a3af475986b519061bc41688ec48d57013c2c2819b00e601942d28333068a168411a81e90b3a1cb4355897b07022ad45728e031d5a08645a9870f05a23ac2572c8ed0e661cc45f48836956b16942d0859d1c163a945d38ab692f71ccc3988ab5189e31443a985ad1d491aae0cd80730b4a0ccc1a285a1046a1674396837f07061f747018ea51d5a08645b1870f158a3ac2032c19b00e615d42b38345066601942cf85a3094a2be41198b9f17762b9457d821712f6102c73c86ab033a302e5918a7892f7066c03285a3173e2bec57c8ae5042e167c5dd8345066601cc11985670af210c43998575169a2cd433483ad12f61f1a5cfc19b00ca168c2b380730aea12941a2833315f208cc5cf819d196d2e7e2b38579033601cc2d18431173e167c6048575076a1f725cfc5a30b3e1ccc398872d189e315462887531d823a9435485ad173e067455a48d791ae01e45084be9956e2fa459a4c099cd6102c7524b398e661cc4397872d1792313c62a8c5118a62ad42d686cd1d612afe55f8c5495f72ce47604af980ca013c2c28c91158a15d42b38065094a15e40cd80730b4610c42cf804f0b0a15fc399872f0ade0b2c28091770e82302460581d70c422bec57c8bbb17ba1f1c3e78d4095f3048c57c8eba981715d42b384a50e5e1cb46008b5316a22d2c3658bdc9813159c2b785010aea129439987310e5a08446008bdd0f9e316462b8c5d0d4e18bc7604c018ea6048c7624a798e6229e25f4c62f18952ade3998731156d2b965728e3a97831cc45e08a9297bb39f460f8ecc972b2e547084af98e661cbc6278c530bea2be25ddce6b1d5a123474a4bad9bee102c7054ba7835e33c25d1c5670af2066c0398431009e161c2c2872f0e5a0f4c3a08b5316a22d2c88186cb1d951d0655087411ce12a8e2b3856f0a021ccc3988b4d169e2d2c53a87cf0b5a3ac2032c5850e5e1cb40328e111d3a2a8c53dcbe90dcd29e653c8c9b14f616ac5384aa38d163b32091c72f0e5a15bc2b38c5518a62f7c366850105962f22032c5750ace12940cd8073068a0ccc032822d0246210c5d18aa296bf1ccc3978b4d0bea2d42551c7310e5a2d8c3518b5e9087210c10982191c5d210e4218dee8247066c2ba8567094a166c649812315462e8e00f8b959bee12346ff4ae59c4a123470e4aa397b21f7639887dd1ab1037e1f7861e80cb066c039804f0b0a0d14199806501be08d45514ab98de2025a550c4090816398a06fc0650b0a15d42b384a5009e166c55c8aa101be2b940fd81e695cb15fc1a2834103ae09740e3818a81bf066c03983470aea097c1318277059647b406f4aa19572195c56280650aea159c252834106660a345504ac58b0a2af6397872d17452a866a785850f4e013c13187330e5e15bc2b382cb03ae14048bb8aa115ca2ea45d68ba70bea1f3c75d4aa18ace15bc280872d157a2a843e78c7a95731614032804f154707ec0f242478de239d2032c5750ace12940cd8073009e1614398856f068a))))) (q (q (q (ReplayFast.packedGroup 6 0x21f46334909868a0d0411281e502fe0722480c2250122078446ec057000d21ce1a8804f068e15d42b7856706820ccc165850308be1184255828b116e069c12f815903ba44f407980da8eeb1cb42bc8575009231542058d29158219a41d6805d226a34b20edc56f0ace1b1c27e8575094a2e546fd840117bd048e09185ed03b6220c43941db8ade159c36385ed09fa17842ba84a509b61ccc3978e9915f63acc7448bcf09ae076c63a8c790bea2c1a091c5750ace12941a383410e8e21cc441834f008e048c46e828b01c21dd412f4123809e1d1c4398883069e162c02385750ace129436384db0af224040f4822504c610c40cc828b0246102c5694901808e0d3c36384db0af215bc2b382cb0a0245dc1e8843100ba089462681e502fe186c0318900916f08940d348838aea159c25284db009e0d1c2bc84291102237414581a701c6089490b91ec910315bc2b386c709fa1cb45ef8bcf08020b2c74787cf0e1e31ea439c5750ace12940ef8e031c222e54439887d8d6a383a439c6c70e621cbc396856f0ace320c64286cd0d962f6c63b87f7859614023b0c68d0d2a2e220efc1df0ec2160455e8ecd0ec2077c2c08abd17491fbe38787ee8ec3009c650474b98b63172168cb250dae0b423a3c4db23f51cd602487330e5e1d82168c72f0e5a1d1a0efc57909b6159c0ef85ed085217ac2f082d10e6a1ccc39882cb0e963a4c7628ecd1d623aec8fc866918be1ad4765474b8af2136c2b384290e661cbc900874b1d5a3a3c75b84010cd201243b0cbcd0d9a31823a5c5790ace10a4387874b00921cc439686691d0a100463386b51d69077e0ef83510d491cd602781df06a2162c04384db0bc2009c168437989b648020efc19309b615bc2b383790b1217ac2f684fd03be1ac6021834506820ccc1658263022e04541468151000e08d402f81e083bf136c1bc85eb0bc2077c168ce711cf239ac73e88af0e1e01220efc56f0ace0de42f685eb09fa17842ba84a509b632643e781df179e360457d8bbb0cd21f1a0efc3790bda136c0c985eb19321f3c2bc8567085215bc27e85e10aea12940ef8bd705a212343418e9a85a330045ad89b105a10de60c985790aea1a941a583ad000a0d3c26d856f0ace0d141a08333157a13f41bc82cb022e07a44cd826286f315bc2b3834f09fa1cb41bc8e711cf239f438787cf11050de62b78567069e13f42bc84290aea129464c87cf10e621f41bc88808d4b013c2c545e7868a0d040df45d78b1616442c7804f0e661cc42bc8575068a0d040df83af0bad136e2f38abd0fee013c2f38abd173a1a942f38abd004e2ad202ec5790aea0d7c1d6404f80ba013c2c38345068233942cf819d000e097c0c081c88337387471483911c3102fe527807712110196398872d00ca442405f40658d4e1ac45d0405d89b616942b38579033601cc2d184310b3e01742c2872f0e5a2b1403286e70dca25ec15784cf0e822a8c7148ea5042e3402032c4db158a0d1402e8333033601cc2d182330b4a159c2bc84310b3e1cb40328a791d4a30247568eb10e1e2d4a032c4db0b46167c02e819b00ca38a410b8ea480cb136c0328ac50b4a159c2bc819b00e6168c218805d009e161c2c2834706760ccc41b8aa30e8202044f789b114f62fc476091ed05a62e4c54985af1449136e26d80650b0a1cd42ce8e03240a2a2a39ac4db00ba01940cd8073009e161c2c2872f0e5a15e42b3876108621cd453d88b709f21b9245bc5670af2066c0398431068a0ccc11688430e8222dc7478ecd190e38ea45bc5670af2066c03984310e622d3c032872306820ccc4fd8a77051a22dc5a480c704ba035c5d191031636250422d8acf015a2d1a39ac19b00ba1d8442185670af201cc2188345066608b419d873512f60b4c45b819b003e2eb24f7ce1d081638ba45bc72f0e5a2d4c5a88b2b0d9a38540138e7c8e6b066c02e8761108601942c2872f0e5a1d0439a86e70dca481415784cf1bde45546fd473583361d843a0805d1086159c2bc807308621cd471789ef1c751d8626d859b17b1136e2d48345066601740cd8073045a019402785870af215d426d85a1108622da26dc4db0b520d14199805d033601cc1168e3b1c22084c60544db8b520d14199805d033601cc1168065009e161c2c285790aea136c3b088430b4e22de53c8381000e11741b283b689b70d14199805d033601cc1168b3109b616841bf884314f1136e4bd80650b520d14199805d033601cc116804f0b0e16142ba856709b62e5c27b84ab07a22c8c53c88b7147e03640888061000d28fe03285a9164620dc27b8a850d5228fc02785870b0a019427b83d107d605ca51fc7310e5e30743658c1489b716a41a2833300ba066c039822d068e15e419d91ed05a62c8c53c88b7014a136a45bce3f0426385226dca790e622efc45b85ab0b5e136a45bcbbf106e1cc43978ac3147d22be73886691cd907665b084930cd2361a02ec1d90b4a159c2bc819b00e6168c218859f158a01747568e791d82102c551405d83b216940cd859f00ba0084735405d83b2019456285a50ace15e40cd80730b4610c402785870b0a0d1c2ba8341106e2a8c3a08a7b23da01740cf825f150a1ac43ee84ab01b61dd63ba80f280bb0d1c0cd80730b0a161c027806503b216942b385790b4610c4551874114f647b41e7873303ca) (ReplayFast.packedGroup 6 0x1ebe42387ae8053214c01447f190a61fc23ffc83110211ff642088088ff720fc41647f9907e201a2afc8050abd1fde3ff855e8faf1ff42af47bb8ff6157a3dcc7f90abd0ca63dd83288e931ee419440298e9200a23dec733009e1cb432d415f869644ca0a4c15f0291052e0af814a829b057c0a6409d82ca02720a7c15f029d1d5e39687568c531cbc31447b5801a1f5a08cc013023114ce1a5853282130b7408444978696125a3d3c16518911e3e39592308efb013c8924775869647623adc4c523c11d4e00591608e970d2c8d7474793624562052c16d014904ce0b4813286e30d2c1b843cf869e0f3a0adc16702b5055e0b381568cfb1ccc33e467b8e6619ea1b7c34b06dd0dd61a5837488bb0d4422e436d86960db21c5c34d07150e1e1a6838687130d341c4445f86a2117a230c35108c10f2e1a783ca87a70d3c1e940f382d603ca077c16b01dd0f361a783cc87a30d3c1e847358bbe44d2385c72f0e151c8639687208d871cc436146c18e621b020aac16702a905660b381588e3f1cb438f471d8e5a1c7238dc72d0e351c2639787088e0f1cbc38347058e5e1c12358c03913f50ece0b683b28baf011c8bb458980ba387226dc5a3173910ce41c878e885b0ca42af91c10f790d9619482b90f5a1ed21a3c7b50651090e19487bf0f7908de0a8808e846b168421391f2846305443be41df807a2fca0edc4330aca10b20c2c231065e08da02ec1d900b901965a2804f0e661cc412185d080bb01740ed8b4500ca0d4402787330e6215d42b38341067606142c085ed0ba2090c439826104c609e4145847913b90616032856703b60d4402e804f0aea15bc2c5858f030a011c0ef828b0956488422e41df80ba01941a88185008e076c5a283410676097c90c8278830b0174032818503b62d141a883470aea15bc2b3834106760ccc439826304c20a2c13c84ab02b6117405e84610a06010c087418580ba076c0278225034622dc01f8b4500ca0d4439987310aea159c14580070956061422e85810b9e0d9412141db80ca0d4402e84db009e1cb42bc8567068a0ccc0ed8e711cfa39e46fb870f012e091c2c585ed03be10a468e82350e8208645a942478b1a091c73641db8b1217b40ed4589809e1cc402e873303b616042e884db0ade159c1a2833303be08d42c4850300860b2c13081e102f6179a2c4c1db03be01942bc84db0ace10a41a8872d0d62009c7088e151c1637ec6cd8d11175a27520efc065009e1cc402e87330b0217441a8856f0ace0d141a0803f03be140c1658261000e06040df41df807e013c398805d0e6616042e7806506a215e42ba845f000e0d941d741db80ca0d442eb406583b201920c2c04f0309019664e81df0e8e17b403281da83bf1d1c027873100ba1ccc2c085d10b12076c5a291330485076e2b3856f0e8e17b427e857909b610a42c486b103be1cd401381da8e8f1d1c2b3857909b61d2c218856f00ca0d3c02383cf07a61404165919f03cd01962b3857909b610c42ba84a5068e15bc19984fd0ea6220c4cd8ecd0e6a019402182cb0516056c08b47538ade159c27e8575094a3b045e88d308e8f1d2c26d8333068a08d42b38579086215bc3a3834f008e0f4c3fb81e88e8f1d2c26d8333068a08d42b38579086215d425287471d8a2f744cd87528e8f1d1c0ef474b809e00fc3a5834f0eb6061611288b7020207940c2800700ae02323adc74b069e175e02e804f0bad06161a38567066606123a5c56f0ace13f42bc84db085200fc2ba84a503be1d1c5ee8e930e6a47e4165887b16ea079a3a3c56f0ace13f42bc84db085215d4252872f0e5a22041bc840105a20b2c3e7874a86f33a3c2468e7e83bf136c3a38ec480bb076402e8cbe830b0b2c1458156820300fc080412380860b2c0f4405d86f217b4023834f0246077c26d804f0af215d42b381d91d9a3b147588e150b161e9c2188d3b079e102c02e875b09560a2c131804f068a0d040d381a503ba0614003475b80ca1ccc3988aa310fa06643a98b350d4e1d6a39ac5790ace10a474991f912010de60ef812306f215e426d8567085215d40ec8ecd1d261cd48fc887304c60a2c2558d951876124c5a4819916711cd609181d91d9a1cd40ef83790af2136c2b384290aea12943ba899b17ba3004480806503320b2c59c49018ace15bc27f8575094a3a4c74f8bdd1a86370a3bac5750ace12942bc84db085200fc11291751d262f748fc8c008e6b048c26d81d91d890de670a81d98bd62af2032c0650e621cb455f412386f2076439a85ed008e048c1a884db009e15e42ba8567068a0d042c587a708620f3c53d877509560a2c00381a5030b06140e447758ace0ccc1a3815900ba0d4422e8369023e1cb43ba8901081634e468c89ef0e1e0e4460847759d5a361438784930ee924062b38333068e056443e870f1a7236fc6c98e5d026e0e4451c487d8e621cb40248c670b56301a3d3c04f044a24240d147358bda077c2bc8575068a0d047018e110e1e01243348e070f4e070441b83ad0b2644d20ecc1df02460de42bc84db0ace10a443e83510d8e15d42b7887304c60a2c25584610a06010c480899b0e6a25ec4fd81d918e23ab20ecc66903b23ada4fdc5e103fe079a4f7cd39092634124cdc741080234824bdc72f0e5a314c5e486cd18a921f6398872d1c0638446fd870f0802)) (q (ReplayFast.packedGroup 6 0x3a6c2338d60967711942378d5495431ccc3968b5916ae18b45a34a95868a0d0419d8333152a2cdc8c7479b9c6a085c69a43c58e223a9206fc3c50b1a037c3988733009e17443cd85ce81bf2a843f180df16761d0469883c50b1a2f160af806496771f8c55083c50b1a019406f8e890e6615e42b3842900ba1cbc1fb800d0c3e0dd40af85dd16752dc620484011a39200e02e834506820cec199880316e22dce013918e96e32cdc6438bc4966f085c10a8d10900716244018c871cf92a863988733009e0f142c685d10b9e2a843cdc7330e5e15e42ba834506820ebc0df83f70f352a8659b8733078a16342bc87e30ace037c214872f00ca0fdc006861f06ea17740af8b710b12347473e8aa1042e321a5b8c5790ace10a402e8401167719ac2b3833b0666303416982d1106338fc4188d3a966f037c731801b19b90146399872d00a12b7e4228856878b0f142c985790aea00341fb83b506e12aa688581d494e71ccc39785dd0c3e18841ea81eb14e60742552c9b10e661cc43968b690c5a2dc253cce831cc60e4472343c5878a15d42bc83ad0fc6159c06f842902e61102539c72f0e5a1e6456b83c1099e1b92476c62d167d0f163f183c51d491b3e36786d5012d1e6e1058624878b1f8c72a8e710722017471780df1d120f1475e804f0d0a1a0c74c8ec506a246421e2c7330e5e16042c18ebd078a0f5431281eb0f360d642378d5d0012008488a8d308f371cbc39687c52216074c34182af0dce3b121e2c72f0e5a0d5c3e2879707821a0c26786e51d89037e06f83c50f3523760d88cf080a320b40288ade905b26c4399872d15fa18bc580479b8bbe00ec1f783ce8e6b29e44d88aa288831ccc39688ed13622cdc3168b3a81bf177c399872f0b1a037a1e2c441078a1cd42ca87b68e9f1a0c73e4735869e177c35244418b261cd21e2c74f0fc6017402781a30f3623744168e2908820f14539482d8aea15e41d6873314f220dc416862f154923762ba8579075a39547388ea507222aa23cdc5750af20eb42ef805d07de1f8c399872f0c3e165446e43c59c520ff42ef872f0e5a0f143728eb11d5a1c3c6398b7316ce207c369879a983f16542c54aa987de2a6a3a7c5670af21f8c21885df00ba1ccc397857507aa187c2ca8593075a1d3c3db88dd809e068c46e8dc71bba378c6e5821514f1237646e8ce9035a332246ec1ab0362380a3f1c04f0e661cb42ed865c8e9f1ccc39783d50c4a17c41a783b90082177c30f85950f6e23742ba8579075a01cc0b987330e5e2a9455488bb087a144c3d383dd0fc61d3a60ecea9036233d260ac27904c1304e2ed865a8e2316344f5416184921114171851702c2213441486fd0dfe19b433886bb0e220ca2608c6590e41303e15186c2981b14642814c0b80260dc2604c31702b1301e68b8d190af930160118ee6980300647964bf38032008c7744bf1876e15942534be988020efa5efcd851b060d225eec4c301e52f6e54691d697b30f641ad8bd78782118c267845e97a309dc13047b388c611723d8c2b909be1ecc3d84bcd8b36162a5e4c4f908c12f061a89222977f0d448ff4bbb85da092c1a44bad8b420e225d3c6ed0dce147459a4ba588ca3ee25d1c2730591095612a867a973b167c5ce4ba1a2c6137a5cfc44b07112e760dc81a2973346cc38c4b9780164452567cacf0fc12e562bf83889727128c901838b08922e4a2e1c5c30cbd2e4e1c58461074e2caa038c071000201b25bac45f08ba12645954b63882a2b125aec6eb0dce0c543ab4b5b8dda1b94175870a967306644bd4b3585e21c2a599c2a30d812cc688581d288ef11dc22f487b871e21ea595c4e509de15f2592c00d06e12c8e375870b06561c8258dc0a100cd04ae095810e960f19a42db4afb8b3e087c57cc1bb03452b960888169025a15f2569c6c106c12b3e39e81d0958b0e7c1c44ac3835605d2549c59d15252afe00d8ee2957b10041bd4ab58ef60ca2549c3a30715130626086c094f7450c0e84a778696163c2c54a4f84260742293c2f10a4d0b2615f826085830b0416448738b2e21ca164c2c9069120d641a8a8d0df528fe2d1821f036a068a51cc1ef13dd27ee22589fa90f721ec1c449fb84b2476a4f7c1b102e927760e98179108f0abc42349d5806e44a24cdc22b03450bd617a870a92f7069c0d2821103521ce40e849778516069a484c28b04c524061459208910707440d48211034519ae01b800d0696001a0f6c66b03da17fa440c80110b121f62cb837490f70ff41df4879859e0982439c0130321214e1a69222908f099413048418cda20fe42287f6907305848f8475f88861d7a318c6330c6120c60e58976905b0174613426b8e4e09aa413c7272241204625a8ca890130d2c653480782c245c20cdc05d033510ee286843a8b7f1c9c2df48058e5221e2401c05d18611fce0b08b988d8b1cc436247bf854a465a35fc7290d7d1af639486bc824b0584092412182c20482093c161024d1c5e39287168e331c9438c47158e4a1c5204cc16501311be639386f8813f059404f409b82ca026a338c72b0ce103b60b180ec81d3058c07440eb82c603aa37dc7270df51bfe39386fe8dfb1c9c37e466d8e5619b23d1c7bf0f451ece40187f28ef7200c3bd47598f661d623f2c8270fc91e7e413879e8fdb20e43f647d190721f423f1c8470fc5) (ReplayFast.packedGroup 6 0x5c6c247c183360f141fe80b7071e017c10888370b5e32042f0ce19072e33322d7c38f0e621cbc56685af0b562b421e2c0b7071e08fe0278388833702fc05b819b0b2605ca0cdc05f0422066c2c4823f14e639f211fcca10337178444287c1017e02dc083819b176210041c88e5506961a942ee920123f1066e02f82110e661cbc0cd83c50c4208fc30f43c5817e02dc1c788db0c160f140b948db8e661cbc31280bf016e0fdc0b9419b817e02dc1c7819b11af0fdc1e24885820e15e42b384290856176c5db45e180ba02fc05b805f04221ccc3978345066608bc2ed87c1242618841fe83d503d610f41fb819a817f02dc1c7804f0e661cc42c685ce816f1ccc39780b70b26243c4f680be847f0f540f5843c816f08fc05b826b910a3aa205bc04f0e661cc42bc85750b1a173c1d780b707aa1cc4399804f0b1a174402f85e10d5606645a2872f04d638646e7897b03d618842ee921c81bf037c61d426b8e621ccc027858d0ba21aac5a281a9020e1cbc46b81eb0c4217741ab87c522161e5c5dc911f04d62b5246bc05f0422221c0e88357115b448c3c948879386372a05bc7310e66013c2c685d100be17843558199168a06a4397862503d6221c887805f042207443c990ef02ea02da443c04f1c6a25ec6f245e18e661cbc2f088870b1a07fc3104887847e3aa411f88858d023ab23f7c04f230d1f8e5a38e590fab2cec72584691a951f3e1a88c1e847f27b411f8ecb13da08fc5ac47c1809e1ccc3968c12847f1f042d4823e86f335cc1459152847f177402f8211009e1cbc396834506661b9c37282af099e0de40ec8e3b22aa0ff411f87bd071208cc9078735806a47121bcc72d0e5e177437286e7020e15bc2b387350d021cb439785dd0dce0abc02f8211009e0d4460f8de503b2162c71a859303aa39643cc87930cc643bc1bc47c1820e447a3cec6e70dca1cd616784fe8e23176c2c5443d959e0efa21bc43708791aae02f804f0e661cb41a28333045e08b42ed84270cb510f63ce86d7159110de39987310e5e10dc36b86cb17d62fbc2d68a96886f1cbc6c084370b5a2b1c3668a90886f1cc43978c8f0d9a2f8a1e2c00d0a650de6399872f06ae0f5460e862503d605d21b9c7d51c5d0a561bc8e6284d7017c10887330e5e07440ea81eb0dae4634312423f820e3a3c02787330e5a0ff4609913082172b7c33641098d021a1474e41078bbe041c76385df0215017e02f85df02123b1c085c72f0e5a1a1c3448ecb0d563a6a084c05f0bbe041e340872f0e5a1a143418b590dca13d474e40df8d02397206bc5750ade0dca02fc05f0bc207fc01c81e4816f1a046f3405f81be1f8c2bc85750ade159c1a28341186202dc06b8109047e06fc38883b708fe017c2178a950e6a2a845ab8e4e80bf037c396872f00be177437386e50ade159c11f84ff021600dc1a6808d020e488a11fc10900be17749028cd88213017c2ee80d701be0d3402783450682068c2c5858d0391017e02f8bb881af017c06f834d009e16542c580bf8bba2ee205bc05f1862037c1a687e3009e1cbc3968e891c5e3b1472a85dd0dce1b9415784cf016e307c6f140b78fc602dc05f81eb0e72074a05fc7330e5e18941ea87c11d7902de06f87e3035223741e2405f80be1f8c900405f8fde1b1c06f87e306760ccc02f82d3016e02fc5df80d7020f1ccc3978c4a81af1b1c199833b00be0b4c06f87e3186202dc05f803d069a15d42b7808d0216117c0818488817f013c2bc8567085e480c2b3833302b615e41a28c8d014a1cb405f88d716a502fe39689b1017d02de36383330676017c16980b704ba15bc2b384fd012e012461880df069a17c402787330e621cb42ba80d700e600f400381070716040c90784810b5210dc02c8061047e0424338878f0ab2242c46d8913115a02bc14a826a821320a44108755151a1e9c485810911b510de04b80490be21ccc397872d0c4a016c02b8513087a08fc33888290eaa1f9c3d383df168e242a083c0df069a00f4003856f0ace13f408380d9240e023206bc0df0fc617c402785790aea159c21791f3094e1da404b80490e5a1c8c14580d701b22a544a28a1116ce2c745a98163097614dc2848805086e0b4654687ba816f1b1c2b383330676017c16980df069a1f8c02785790aea069c3e784a7016e10bc1688388816f054405b92228f9f1b1c199833b00be0b4c02780df034e0e2c168c34d068a0d0401b8007241e002c2c681bf13d5017e1318ad50d8e037c1a687e3009e1ccc39785790aea15bc2b38a8905160b4427e84a723e610bc3e7803d000e017c08a47cf8ade1b1c2b384fd0aea129c5e7872d0f9e2f9c15a8dbf1b5a12446b542d195120a2c06f834d0fc61ccc39785790ace0ccc1308c49110a055c44389b105a210bc01a808d000e312e02b80590c493126399872f1782312402fc05f00c21892624c0370ace0ccc08a810f02b615bc36385670a06013c06f81a3069a0d0419d8bbf0302040c13c4a8995aa1b1c06f87e3009e15e42b7856706820ccc1468a89042a221c28184fd2406128c21781511b1e2efa552ca7d0f311da655287330e621cb43b44c319862037c1a68593009e162c2ee8ecb186230ee3438ec69863037c1a68593009e162c2ee8c278d062d663408ecc943f18b45b5495392a6033450f4b579d2a11947544b479676))) (q (q (ReplayFast.packedGroup 6 0x4242bc85670f8e10aa14ac0b70212013c399872d052a196c2f1874e852b02dc084911f07fa1d3c02787330e5a178c32e821105291f1e3408683004e3b3470885e3176d1f063468af2816f15e42b384290212447c0cd80b70b521ccc2ba83b50f821f1c88647c180be1ccc398872f115e30643468c168f3b1ccc39887c118bd04262d485790aea0ed4084911f033602dc3ee879d07aa2c923eece750e6615e42b384291d7a1f1e334840118051e7602e8e351cea15e42b387c70856009c7078c3b0f3a2eda3e3c04f0e661cb4330865b0422178c76586d10d9e30e23cec5e31d95042605b819b0af215bc02f83fb0aea16a41d6911f00ba04243ce80bf0f571a0443540bf80be1ccc398872f068a0cec5fc8bfd17f61abc34d85ad15d602fc5bc479d86a215d42bc85a9075a017402f8345067639d472c83d90d5e00845758d35172e083a084c5750af216a41d6805d00be15bc1a2833b08fe042473a8e5907b221bc357802117ee2bac69a8b47041e00d48a7476387b21abe399872f17f217d45fe40bf817e2a6a349d2050f390a561e2858882cb17e40e840b78ec615e405b85670d26013c14a83510b16178c21481650d5e122c23086e309f2098c04387ab1ce2382c1458b608f5701741c7834506661da41178199106e1f1c5514763816e398c1ca8cdc8d5f02dc2bc85670d26013c14a83510b16178c21481650e661cc42ba87ab18fa317c25591310d5e39c41ca87628d5f1cc4399804900ba0d1419987690d5e08ba3d5c0b70d26013c14a83510b16178c02f88af072a33c43348cec8ec7100467842958d2602dc0b2838f00be1ccc398872f0af215d42b384a50f3a178c214829518fa320c5608c510c5a3acc74485f30f550a562bc856708521d8c14a479d8e5e1cb42b785670f391f1e35691308f57159c05b8575094a1a4c0b2805f009e1ccc39885790ade1eac1fd8877188230d42c58c3f0bc622ba3d5c567016e15d4252869302ca0e3c02787330e6215e41a5858b0bc610a43b18ac118a231f431691408ec7017c3e387631cce1a2473c47638e661cc461091408d2702dc4f68e7d072a33f205bc9ed177216d405b9141033602dc1a68165071e013c39987310aea159c334804907161e943b18693094e3a74357c28b0d5e2eca349c38f02ca066c05b834d0d261e943b1804f071619a434487330e6215d42b78567094e240427f87ab1b7d1d8e33487330e620d14199822f16d21f7410a87628fbb37fc3428e0e8f5713646444693816e43da2dac04f069a45ca05bc04f069a466c88b819b069a05941c7804f0e661cc4397872d0ace0d141a0833b066602dc763858b0bc63b043348c950d2a1a4c5c48c6d0716128c22d8d930dd209741678bb302ae298406591a112e902de3408e8b0d02066c1c787ab0fba06a41c78165009e0d340cd88dd0b52162c2f18ebd0cd216d44068ad7077e0f541ec80b71cb11f760278341066620dc35786ad150a1f7425181a30519237602783fd071123064218d308f57013c1a682110712162c1fe85e311ba1eac0e881ef000e002c6f247ab8f2a20648e98ebc8337017c88d416582ca066c4f68bb9099e1cbc39686e9059e021c70886b50f551e96027919a8b5f1a8c38b44b780be0d141a0833b06663aec6f481ef1c7d05963d285ab0092066c29684b70b6227b41c785a900be013c39987230af2159c1a2834106760e24489890f0392083c2d781a314da142417091c31182059422182410f76157c4008a8d0e76216437d809b0d6a01cc38a862b085d243e3d2838f009e0e241a685790ace27ac4a2890e93d71e941c7804f071215e42b389eb085e2516005894493d7013c4f687330e5a19742f18bb8928b1cd43d249138f4a013c1a689ed23362ee2487d1df085d136e2bc856709b60894217490b8d463b1a46ec5790ace1944044842e8fdf00441b847c18e661cbc56e47a58b56012435187a4833716ac02486a303361e968a68e788ec7451c71245e1809e3b348cd8e3a833716ac02486a30bc20e3c0cd8ec700921a8c02787330e5e1a343428c8b1d3a116c1c5419b80921a8c02f87330e5e15e42b7819b07f621ac763868d18851a3e3478c6e8d570d140e58333045e1ccc72c8e0f1d7a0f6410a8b3e8bc3017c75b41c19d260f6472f419b801a473a0a3c7a51b55041e3648048816f02dc1b840bf82f6083a05bc3450682051a02fc10700be1cbc396819b1d261774373805f020e066c74985dd017e02dc1c7804f0e5e1cb42b78567059e1b9427f8351183e162c2c98a790ec600241c58007094600d46bf801d1a41066e0838b7f00bf02dc0e0805f0f8217840cd86ab0bb60d343f747ab9c1e021c76541c1816e1f043d580bf068a0d0435584db03810f16397872d11b9017e0cd805f078a1aac2ed83fd04221cbc39689ed11ba2ee2355c0b7071e235c0cd86ab0f5615e41e281070ace10bc02f8225017e1f0405b8345068207060e085af071e20dc36488db83b22ee23e0c0bf04d51aae0cd805f078a15e40838567085e02241a680070336017c3e086ab078a15e40838567085e022c87588858516036a3e0c05f033602dc1e28579020e159c2178089069a02fc1a28341000e002c0e488850f8217840cd83c507fa02dc02f82110e5e1cb446d8cfd0bba237637286e7099e0abc8aa48db872e005c6bb488599d2) (ReplayFast.packedGroup 6 0x1b42083c107017d12be4f688da847f15e4461856f00be163c1fd85910b061ccc3978341067608fc6218ab714d910166408eba877b1a6c34c86f686e71cc439787c115e902fe05f826a86bf1cc43978c470bea2bca11fc7330e621cbc6218c410d362df205fc0d706be060c2bc88c30ade46542cb858100be1ccc3979119017e08fc75a8e590cd21aac1ec80491c6a310c36481d91d9508fe02f86830d0a08fc3348ebb1d2e4814703423f8e661cc4397876117161a4464a40bfa23215e4461856f06be465406b817f0b2e017c11f83730d02397475b8cf907b20e5c05f437380be1ccc75a8e5919ea19a41ec839717f10d7e3db80d6847f230c2c085790ace017411f842f09b600fc0f2429980be3ad40f78e3481af066c20280d7223219a4123826b07b2041e2c7912e81af44641de8097080a18bc0cd866901ae041c46187310e5e15e42b3837306be30945a18ab1188e10bc1be808b053230dc52186a7095e14c418386bd106621444f6871686bf230c02f85790ade0d7c1fd43738e661cc41b0911903360dcc202c5791186159c3978733077a035c630842f020e066c3c480730e661cbc2028c4302be1cbc3988733192a025c461805f0b3221ac1b086a706fa31fa202c8c300be15e42b783fb06be163c5668404877b035c083819b0f124464461805f0e661cc42bc856f0d1e0fec123859906c20ef402487ab1882308c1be8c330d4e1a3476347ab91860f64896886a877b0e3c2fa85f30af2230c2b7805f07f6016c317843d0d922ee42c0872f0e5a1b9426783bd0fb2448c0ec83571c311a3e461911f0d1e012406b819b0f121604397872d0f5637943648ecb0dca1b9c26782af03b238d40f78aa503a51eae0cd868f0de22d642c0872f0e5a1b9c167872d0e5e1604373804f010e1a043b087ab1c211d8639987310ec11a3e2c7819b22320dce334826a81af041c0cd9119009e0ff406b868f0fba0dcc1af83888fbb035c0af868f01ae163c88c824708120ff408387890e661cc46868d291a6a08fc1b187dd19651a3e06b911913620ff4083804f068a0ccc489838906ce471401c8035046510160af8d2881af017c3c480d70b310ffe0f78af081af15e4461856f00be0fec123810703361e2488c85a90d1e0dcc2bc88c30ade017c1fd840907fe10144d883fd068a0d0419d833301ae46c46f283d914e5035e2bc88c30ade017c1fd873301ae20245568abb07b22aca06bc0490af2230c2b7805f07f61ccc39880d707b2242a06bc581009e1cbc3968e590de2397c8f980d70dc9202602f87330af215d42b78567068a0cec4048c2b15420f642fc8c0719a22c140d5820f044a37ca404c7330e621c8c2878ab307b231045368299096632ac411468f87fa013c39987310e5e025c3168c95188647cc1ec83bb1cb2322c06b868e8fbb06c46a88aca86e718b469242479186447a083c19b0f12017c46191190b021cbc39683450676017410781070dca1b9c26782af06e626c436786d103de091c0e787990f262b5c87787dd02f21a5474547dd86760d1402f805d041e230c36786d103de091c20083c10be61f7473a46d180ba388420085888d9f375c2008dd286e71e2419d834500be017410788c30af2159c214819b22321ccc397856f06e62bfc63086690bee30941fd858f0d9d0dce3c4833b068a017c02e820f118615e42b38429033644642b783730bf2241c1fd835f0b1e2a8c367c9eb1c510dce396872f0b02041c37382af0dca133c3c4833b068a017c02e820f118615e42b3842903364464399856f105a2bf433485f3120e0fec2c78d011c51041e4618107171d091e399872f048d041e3c4833b068a017c02e820f03364464399872f06e610048fc85891ba607bc0838247812e18b458841079186066c88c8247020e2ec21b9c78906760d1402f805d041e230c2bc85670852066c88c856f06e620b43a384b70bf21bc448383fb06d60d7c1b48aa310110dce3c4833b068a017c02e820f118615e42b3842903361ccc3978373096e38fc57f8afd0be610f21b9c05d0d9e1b448aa83728f5709740d2478980be446c2bc88c30ade46542c891190e661cc43d58e8b1d0619a43c48a1f0bf21a3434a8b0f030e2e2250fce831d161ccc398872f176a32523c4c7330e621e2450f47ab8b2244641358a7907b2165c72c88c30f5529e633480490af2230c2b791950e661cc450f890b9882242c539c7330e621e22536c7330e62310434c8c2a943f1ccc398872f18862ac42d68c4693d7017c5c68ea0928b3adc0f78de69227025c399872f143e2d42487c0490be6025a461d0f50b02230c59741078cd2041a46ec04509ee0f42457c6cb146d21de02381e686e7017c7158e3f06e62ae471a486f808e07a241bc03b07d60f3a3eec58900ba017c39987310e5e0d1419d820f1ba607bc588868d161d1e762bc8567085e017c69686690f3a34d23e3c57907aa159c21783bf0fb620643e3866923a61e6e3ce879a8f8f15e42b7805f07f60d1419982330ace10bc3e38b5f042e38a413f80210b111f1e2bc856f00be0fec1ea8345066608cc2b3842f06820cec028820f0f8e10f4714827f168a2dcc2c447c79086085c5a28e288e9f3af4399872f0d023b04334840915ba1da214ac6f5085904262da8bb8816f042405b82950e5a013c399865b0bc6309a14ac295016e)) (q (ReplayFast.packedGroup 6 0x39ac02e8e29223e15e42ba83b506e20f540af8d290452100c108843c86f3021405b8e6b00ba38a488f8345066627ac1bc834b02be275469482291b5e100c108823303061ef42f18eb086f315e42ba83b500be021405b8ea1223e15bc1fd8e4f02e61d8a032d11f010a013c39987310af215d42e78065075e0de40af8df700be381c02e8345066608b4688877d0806210c5af437980ca37dc02f8e0706660d0419d834500ba463c88f823f045a34443be84031086091a11fc7310e66013c04285790b9e15d40af83ae84730214399804f0e62179c2e84065810a1ccc02787310ba201743968b4500ca19843de85e3042208ac0cc8aed00ba08e425b868703f508e602e833b068a017c107911f0472017c399872f0e5a10f457e8b0115fe17cc2024239a23e013c4bd8dd308063432032c05d06760d1402f8b45041e02140328733009e1cc42e8911f06f208e4522823f0d9e07bc59c8050847f39c400d8cf084730214399804f0e622d140328379223e017419d834500be083c2e881a90e5e08e47598de303de2bf457f81750be608fa11cd11f010a01941bc805f047233b400d8e6c847302140328353168a1cc4399804f0ba206a402e82390f0210dc1e28dd2886f2d140428733009e1cc42e881a9003633141e2c1ef02e908e619d834500be083c397872d22161e5c1df83c307ae133c11c82af0dae1ba425b882d03a108e60ea81d304721d1c0f791b486f30d2c02e808515da38d436386810bc10dae4f88a87019a24c214cc02517bd091e399872f16a208de21e85f3169908a604280b71cd6447c694840300be3a842bc8575076a159c215877d1d4a11043e38c0b02e507ee02f894483db072c59b88c0820f02142da40df807a08da05acbe501ee27a2042c24701be00e446185810af215bc0429195001607ec14c81e6810b1604399872d009e021432e80df0452041c8b2800903da0dac05a826086d715bc19d81d7059604cc03840b58682041c00480b486d30a3490d4107820e037a14cc0df0b021ccc396804f010a197432d81d7238602fa0f6c0df0af2230c2b7805f07f60dac083c039095d037e2c087330e5a013c042865d0422196c1fe88c30af215bc08383c501be0f548ca829881bf041c2c0872d009e1ccc042865b07fa197410883c501be07b414cc43d077e1f7c25b41ed81be041c2c0872d009e1ccc042865b07fa197410883c511860d141a0833b066607b46f484b70382074400683790f321e4c76582991b862b5c87783c323fa13646b491671d3d07b63968581009e1ccc042865b07fa197410881070306037c2c1805f0e5e15d42b78341067607b42c783691ca23ad46d98103192e12246ad827908de2e146408b8686d31cb42c0804f0e66021432d83fd0cba0844083818306760d1402f820f1186160c397834107b2243c0a38dcf1cb2320408181ef1a9609e41348ae283db1cb42c0804f0e66021432d83fd0cba0844083818300be037c2cc837915b1060e26e82b522a9037e08385810e5a013c39980850cb60ff432e8211078a230c02f85970b22002c14c81ed0382037c0c1915509ba135c6d98bc11d2d060e02f85911d420abc21b818304c1037e46185810e5a013c39980850cb60ff432e8211020e0f140e083d901bd070602f81c11d7507b62c0872d009e1ccc042865b07fa197410883c50c56017c3988723087a0efc02d81eb0fb21f84407873d03aa0b5417e83691d7632bc7588ecb03da035c296871910b6090c35d83bd86be31021b4c2af0dae0ef214cc8c30b0615bc2b392230a05041e083800b09b5041e08383691c3215e4461856f00be0fec14c8e2b0b021ccc396804f010a197432d857509b643ac8e18ccd0d1e1aac2fa896911fa00bc01686af0b8a2ab2355c72d0b02013c39980850cb619748e18579118615bc02f83fb0e5e15d44b588ff005e00b43578ab10b8b17141db468f999a0cec1a2805f041e231c49e802f005a221a26dc107006e12be2c1800686d30d0419d83450666160c0818d4500be38ac399872f0b2e00341bc8dcb041e38d413c8bc106d209a4712846917022e141ffc5f515c1041e0838aec877b1cbc02d8c3d0d9a235214cc05f1c56230c399872f0ade159c1a2833b06660f541ec890f1c32165c006820f1c6a0a6471f86f106f2140c1698d9f09ba322c2fb8bec86f30cec1a2805f0b2e083c00685810e661cb402780850cba196c8e191e885331604397872d0dca1b9c0838037020a01ba083c72d0e5e16043728733009e021432d88c30ade159c1a2834106760ccc04384ff03b2463c5db81591a2a00741bc40d78e661cbc4b64085820e035c2ba80850b8a15e42cb83b6820f021406b85c50f6d02fe01c806a810b230c88f80d70352230c02f85790ade02fc2c7859107f6066c257808506760d1402f820f0e621cbc75e8de31caa38bc1ec81ef15ea0ef45794085817e164419d834500be12bc107819b0af2230c2b7858f07f6035c0d4804f020e0f641ff838907fa02146f2829902ea08fe1df808b95ae1e0a042c3d90b220cec1a2805f041e15e4461856f0b1e0fec1b985791186159c217856f00be163c1fd805b0b220cec1a2820f01ae1cbc1998035047e18bc1af85f522ae08bc04580850332290c0358b9b21d61aa406d896b0196364a1ffc05b0e661cbc2bc85670852241c3d486cf07fe) (q (ReplayFast.packedGroup 6 0x83a028c23f0091013639987310779012602e834d000e00d402e80850b6a01741a6800708820124028819b009e15e42b38345066610bc1198097010e0134081805b0c5e18b459e85f31225025e429805c809b013c028834506661104119804900be0cec0438097041e0134081c9771c1501361998567068a08cc2bc842f0336016c3b483ff009a101204bc56f00ba013c02885790ace10bc90184ff068a0ccc22082330336012402d911f01ae0f1488384d9095e1da2024c05d069a4854083822900ba15e42b7805f07f609fc0cd8567068a0ccc2178233012e34c469487690cd234e43518048812f01742bc856f00be0fec13f911f0336159c1a28333085e08cc1af874f1d490146025819b223e042422081071b16025c028822906be341204bc04b0882041c6c5819b00ba447c1a2833307b235dc01a827f0b1234141198d85081219a402640518096042422081071b1635cc88f85790ace0d1419980351a0a10bc1198409042e2cf2025c19b00ba0d3402f87330e621cbc1a2833b00a2025c0e08103192a10dc2fb8b15041e002c084805102061cc4397826b14ce01741a681c1086e0d140cd80970e6632542fb8b15010a16d4199803500960de411989111a6201dc5b7410380ba031c0e08051012e066c04285b5223e0f642ba8341230617640818cd1096e33c2081c16300ba0d340e0873100a21ccc04b819b0be610dc1a2833b00be17e4587820f0016447c1ed83d7121e27b439180e501ce040c5308539060e200442c8719000e00d41bc410380ba0d3406380970336447c1ec85670666055c0ec81031a95070604b83d500a2031c0cd89ed00ba0d3488f80850e621cbc2ba856f0ace0d040e0800d230633f41ba85d901ca35a408184791b86140c74f84d90e6d176639987310e5e25d42f989788b8b0c1c38c45b38cd216cc8e9881b1015025e597809700ba02142da9118812f15e42b7805f012e0fec59784b782be0de6315805100ba0d34042804f0af2159c1a28333085e1da48cd823286bf10243e341d98ace0ccc0af815a812f447c0cd805b00a21ccc3988c410e5e311c2fa8097165e1104042805d0b6a076488c862d0c5e10f20ecc7330e62310402d8345066638bc334862f1c522d045a2822e812f01444f6805d00be1cc42bc856f068a0d0419d81d907f609fc1af820f06f212dc0e4809714dd0de62bc856f00be07641fd805d009e0de41c485898af2159c2c44379868201742bc856f00be07641fd827f068a0724028835f0b8a0df41bc805d069a013c1a2833302be275411980870ed2068c70545c580ba013c2bc856723e616260af8107085d0d7e2bc856f00be0fec006805d069a48520ecc051033627b402e808500be013c39987310e5e0d1419d8c41188e0d7c2fa820f088237ac0ec85d10b9e09fc0d4838f1386397a0ecc33b068a017c0cd80510e661cc4620835f041e27b402e834d010a013c1a081c9155e466c04bceb119fa06c46f5405180a2003404b805113da07645dc43738a720c1c21641d983b213742bc856f00be0fec0fdc6a313da01741a680850bc23b1c005805f068a0cec10781fb06e513760cd86a310d50146028810889b7276c52080f7178512be3518e9c888301741a68437810a1e92028c051020e2cba123c97f13fe03ec4fe4107820e0172028c039006a00dc04b824700a21a8c76042478af2159c21789ed1062447a028c037010e00d41a28333007208cc2bc8567085e00dc13580970336447c02f805103d617641ff8b17080a04dc0268d9f0c5e091a202c79d1a222d1469443ffa23e1ccc39789b1081218b45b5868d1a6901461a28333046615e42b3842f0336017488f805f0ade014420283ff08120fec13f8824880b0d1419982330af2159c217819b16be18bc3cd43ff936229ac39989b111d90f161a28333046615e42b3842f0336447c6848d9f1b6e102410b8b5f00a10a6603c8077087909ae59780c70ace0ccc0ad8157007a042411fc00900160d0419d827910f108e634d8b7a846f0ffc5c042298af215bc02f815f07f507b628b812683bf04943d387430ee104268e2805c812f025c346805d0af215bc02f819b00b60fec13f804913da021413581090cd23af202dc90f00b5035e399872f01ae2bbc58685f31615035e0f587330e5e43e406b417387fa1e5c1df40b780260632032c05f1d2e0f64725405d810a02dc02e81df1515017611f81df00ca064c02e911f0e661cb42bc8567068a0ccc215822d0cc205cc0f688031c5d077e03281df0bc61a4a0efc22900ca021c0c9805d0af2159c1a28333085208bc0ef90f28453019488f85790ace10ac1bc817303da009c2c441ed80ba064c1a28333045a017c399872f03da009c5a68b511cda17d411b4173a23e2dc43a08d3080cb0214399804f0e6205cc2e785790ace01942158575045208e4005803523dd08a60428bc482e7019404280b71c06021405b85790ace10a4215804f0456069c735834506820cec199828b0531019604280b700ca380c1e2822902e50de62f187bc82e7017c04280b71d42447c2bc85750ade0fec1d68e4f07b205cc5fa4229878a0de402f8085016e3a8402e8e29223e1ccc3978345067608a41078aff15fa17cc21e8211105a057c3be8ea4878b021405b8e6b223e1ccc3968bb1080619841158d2884530de40098085016e) (ReplayFast.packedGroup 6 0x9e46a9894709ea1a7c383896481a305ac4b08167124a05a448d85690ae2140c36386e10dbe259c4b28539060e1fcc3b5877310a2213438b86810d6502be0b5816912360024014800d0002059c69f811101a2144405740d182d6059c492895d028603744af80d11a7902be0b38169000200240148d3f022202bc27c800b067e0ce42b8816b024209e438389470d3e2592090c02902d605a448d81210ee21d0c3b787ed0ed62b9c057845902ce249423885510ab212040a68321013512060b3816b00ea2492057c00102d2059c00480291a7e043c088816b123600346a485770ad215c46a9848112ba144423281210ee6213435980af09f91ace36386df12ca0b8c37d40af805205a40048d530002059c69f811109f61a2c6b3402980520034005800902d605a448d85770ae21acc057848912b91ace19f833902d609e44a3437b87aa07ac03840ad8aee15a42d284aa80530024005800d02ce05ac0148ccf01ca00b46ba80dd09ba333c0728d750aee0cfc0b48571068637c40df80271342390405584a309022a7a014c00100161e243cd80ad015602a41ac87c30f921f2c417913f02f20b7c3ce816b02ce00b465d80db04f603740008029003e13746634029891600b464f8245052e05b40b3815d19620264047874d0ea21d541fe9225065203ac25d8029004e33542138cf719de1c4c359402986f600a23cec009015a02ac006857702ce15c40648489147502b6000800b00121e6c016800d02ce05a44c487a50f3a15dc0b381690ae205ac06e84dd198e1ea412e89b7015a275c24084a3004e33523d4c16702d603740b489890ad205b42b8810f138a330407e89d900ea009c6588cd5011e128c20e84fe8f4b032465d479d82d2059c4c4816b01b626fc0658cba8f371e2419f816702d20d0c0b5877d131226840df879b0332036c4df80cb005632ea3cdc16902ce26240b6808d135a01dc65880e509ba340a3c4c33f02da059c0b4834302d6330c072802d1ada036c3c48989134206fc0cc808d0f3626b23c4c16b02ce330c0728d6d01b600b419f816d068602a43c48a81142a06fc0cc808d16321e6e03b8d0a8f1305ac0b380db067e05a41a184dd04ba06fc0878a8f13ea03dc6cb477d815602a402541438aee15c40a14769891223ba3b1c397072233523b0c2bf0dcd1d66152829d03491b461cb86b506b21b442dc474f801645a23a3c2bd00b51d166fc827d1af91d0612f82e504c51cfe2c68bcc8e6f0924222866e895b0a6c25d80eb18360272254c4ad0ac612a2399c0770606053a398c29f049a06640e3472f8e62098c0a9c153061a0564250872e8e630c4c2ba81590e5f1504230472d87d62ca2391c4c5097a0e2a37bc5610ada10ba104c2090406016a103c201040e016a36bc3150a8a1c82314c2f10c511b46331880c8cc3010420e83ce858347cc32f86610bc60b02367c5e7173e19f233fc67f173e476a364c5a5077a47cc25f83b68d77168c4cd46af8b3e174a356c5e508420f3a355c7590f911a960d28311053a0122349c3b7071506060c081a28d1f0794000868f03450d162d183448d1f15fc0c642a38b3e06e415181a48ccb14fc370871c8233132c26381188cb717b4188830910dd152618c8548849f196c332824f23b5021e29d80868c7f151c60445f983220a940c645f788c2117c25e84aa8bcf114c33e45e18b4608ac0d345d9808e0f3a2dac39306ad15262a48c108b1316940d342e789ea11820f4c1e905ce07922bec6e10581021e25f8086820b10241e140bf8b4a068c2be81e880db07fc358806d017e0ba40828009026515f60f28309053e159a2bcc1e90ace07922bac31301b2151c0ad456f8bda21da2b3c25105ce016a28dc1b90b3e175226ec16702d62212266c16702d20b2c08744b782da059c22744af801e05a40b58d46889f089404644418022030a21bc16d02ce05ac4b7889700f2249a202c01305e21844314887c87ff0f14225867d0852076c12d854b01190f16225864b049e19f21dec5a507110de62c2857f0c4e1884227867c86bf12f41a4c54300b90d1632e866513f6068a1a0c4f507a10cee1ec83be855b0ab48d343338a2e2a348b791bb0dfa049415a81f285831514135427f812602442a380d9062600f40ab426b862a1c7211fc4bf099a038211cc6050c7e19ea114c74501d107ee4978a83015626720ecc4f508bd07062cd86730cbd066e28d852108bd058e037806904a602920a3c6730c4505162ee9198809301245dd410980922e4a083c04915c9040e0248b7481af0124595409780920b02043c0490e7d021602491c680cb01243df405f8092479202ec0490af9016e1a4804980922cbc2f4834f010a1a92028c0b514b9013e5c2894d015626ea026c0f913a5012e0a2835880932cbc025911f033601741a6805f0e620d1419d804900a2016c027843700ca002c107804d07b221ac26e8d771b9e386425181ef0d5a2c22026c19b0092014402e834d086e0cec1a2805f0016083c02681fb00b50196006804880a3017c2bc856f001a0fea027c049223e15bc2b3800d0012002c02884ff009e01942ba856f09021f8c74d8dbb09b230a2032c5750ade1204398872f06820cec3ea8279185e08e4616404f8ade159c02884ff0092002c006819b00ba0d3488f808500be013c1a2833b028e019426c80d72336)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59c17b88fd143908e60b386f301ee05b445a82d7110e21ac19f815d02d20ce411c89f9005a091414b89070eda21f452c872b088a242c17b8a1d11fa296c2d69105013e029c0548751143210cc0d9816f04f1242e14b8245005a0ca43aa809e90fb05b40b388b502ba15ec1a1867b0c8e0adc5248093141610e45b682f9194621f2483c887052e05b40b380f7116a091401682d702ba15ec1a1872505fa090c194885b0eaa027c2a984450e322964315867a8473059c37980f7110e08e4147829b143a296c47ec577166508e637980f702ce05a411c82f905ee0bf45058a1d0eda23b60cc88810f5a193c2b483310dd61c723d6c56906860cc43d64881867215c438547ad8e3e08bc1a3c5eb0dd50ade2bd83430c9219ea11cc6f301ee23b40b68167116a21ac0ae8169067215ec2b88343056e090411e8249048e282c52c82390cf623e4315864b0c9228f4524876d0dda110c29a87090e32225c44042b78de603dc476816d02ce22d416b88870aee0574194875511e628f415b82ad14b50ade37980f702ce221c0b688b502ba23b416b83290eaa23cc51e88f914b20d1c3d68243109e0ce42b8870b0de60b5c07b886b02ce05a419c8343112e29742df86fb0d3617d450c824702f6083c0e582b691f315ec1a185cb23b523ce0178443013d23b60b3872b0e5229644428a5a8df317a42c546f382d20ce42b886f30e1627a2379c16702d2264c17d816d1152221c2bd86ef05b223b44f3829b09761bcc37486f90b5223cc120823d0492269c4d789e50c920952479c4bb05361c9c0ae8243107a1a3435f46f98dde0a6c25d86f30dd21c9c0b4816d115215a40ae857b06860cc48ed89e50492111412186f922da1ede31587208df3213c0b483430af6476c4f286ef0dd221ac0b385710b5627643db86f90dfa1a6428989e109b60d748d186ea8f6f05a41a1857b23b627942d589d9109e059c43585f309b61edc34686fa8f6f15dc2b481690af615c4198850f13c20d7439083fb075a00ec20d87b68de71c9c0b4816d1152059c4c9886b0ad205742bd834306623ae438e876d0a721bcc2d491db13ca09243348b988de7059c0b489930a721c9c0b688a902ba23cc4f28249088a090c216883d0de61afa479c16702d2264c29c872702da22a40ae857b068619ec315871910aa216442d91bf04861afc11e86f3135e2004325843913bd23b637788870aee0cfc47686e90d8621ac0b4816d115233ec017802d13b217344d148f1805a33ea476c6ef0ad20cc4390871d11bf178c375486b8ad20cc4363871d10d5236e0b3816901fa03ec369899891ab05b40b388b1049228c2463c16702d228cc07c89d0809b059c0b4804c918705b40b388b1088a10e45188647145123060b3816902d6246407c8922917f279c07b8a5a912f03dc28b8a5c910f059c0b4816b125203dc48e48858af60d0c2e491da90d7059c0b4886b0ed921f604e87430e9121ae2b883390d8e1c24435885315b521de065828f156a053a435c16702d21b64366805090a7059c0b486cb009b013451a48438ad215ec01f8047085d20ce0068068810b0fac006883707a21984042837090630c6432a8720905f147c099482d857a0982412c3b708a6113431246938fe61a4a411c2a70176206e26480f2901708940d140d981b2151c0ab45d98bda1762404c2a90d85200e905808717591fce1c5844923e51fb68a281d28fc71774376444787a2111c1e947df84e609823eec397036227bc2db87d58ffa1dfa202c20b0b2a1d3c1fb8623080a189a3e5c4f708c11f1e130829d04c51f062b1856523e62a641c347bf8bd22d6a3dec3a1239d0d7e223819b08c20d7c22f47b78bca0f4a3d5c59d0746163c2e947a982da05a419c857b0ae20d0c1fd87a580e21e6c107479d845e02323cdc16d02d2002c0344789917e00bc49b47798ae215ec2b48577180e0edc658839700511da60b68167011d1c4e0b3816b1752295406589708de3059c0b58baf14ae032c4b946b38d1234da34fc16d02ce199620e808e8ab337043418db88aa31bc46dc448199f61a0c67944718356270a114cda5072633020a1c393005103460b3816b162502be70d8393199501b60b68167011900a62bb816d02d215c40b5800d001200a4450888f00da02ac3b4406d82da059c01488b302d6223c0b488a1001200340008331196a01b40688143015e23bc28884b5024208a4238814b1a7e14e4087866511f111c60b68167116605a4450833101ee237c33288f90a7200540a742298eee1de48b79225024e0c8c0744121863a0c7c114812681a305b40b388b302d2228408888f301f234fa057c02902da059c459816b0192223a036c16d02ce22cc0b5888f01ba23c40668d3c805300240148cb5005600240068029196a059c0b4816b1236249405780f912c20344288806c81a3059c0b5895d0286037400b8d3c80db0024014800d1a9202bc07a816b02ce24940b4891b01f203dc4ac80d112c2002c090806d0dbe1acc4b2884d0ee61fca036c00b001200a40068d4902d605a448d8167124a02bc07c896101ea03dc4ac80d1024200042408339066215a42b8850105a61164036870912ca1fcc3b787710fda1d0c238855903ae24ec1208075013512060b58167124a05b4046893f00ee33fa036c16d0ae20fbc0364121867e0ce42b8816b08ca) (ReplayFast.packedGroup 6 0x5a4296876d0a56263432c898105f218ac0b589170a52264443e8997053605b444d81b3132a1114124857702ba15ec8b685a90b5626241be83b4836702d40b080fb01fa059c0b4857b068619ec0d9852d0a561db4323898c836702d40b080fd01f608e40f6816702d215ec1a191db1102266416c85090e4e16a40b6889b02d6245c4358577067e0574400855f0fae21343c887650fa21bec0d98989005e0e741a9829509731b044cb429582ce05ac0b489170aee15c414d869901da0e644c741b38472059c0b4857b0686476c44089990b5205b444d816b122e0cfc19c85cd11f2265c4be829b0d3600b412281b3130603b40b780a704f108e60b3816b02d2245c25c84bb131217344cb41ed82c2059c05a80fd01f605a42bd83430cf622044cc82d90e4e18ac0b6889b02d6245c435815d0aa610e4221898d13121adc32585cd0eda26044cb82fd047a0a6c5cc4161816a21ac0b6816702ba05a419c857b0ae20d0c4608239130e22c414a887d118e0a6c0b08553088a10e45188a290cf61adc325870b0c561db4501804d060a08f41718b9882c302d4460887d118e12ec14a816702d208e44c3850b02da22c4435815d0af60d0c0f6876d0a5a20042af88590e76058433d862b0e320c844798855144a00b447c89f282c302d4460887d118e12ec0ae816702d208e44c3850b052a07b43b6852d1002213441d8859053621ac19c85710c9a058431586b90e321c54384831d0d6a1bec026464d8d461af20b0c16702da08e445880b5118205a44c3887d118e12ec14a850b02ba07b43b6852d1462200443583390ae21c2c0b381690eda013437481610cd23b0a0f6c56906621c8414a80b5118221f446384bb02ce05a411c89870a160574399855f0e7605b4458864d145207b415b8a03047a01ec04d41ed82ce08e43268a290c560a5405a88c110fa231c25d8169130e142c0ae87330abe1cec3dc87e9100220a40b688b110ca15dc19f857b068628c446a81ed0cde23cc2d68a2513e607241db83b50b2e0ddc2d0840f00f6280c327858a8c9b18ac14a80b5118221f446384bb02ce05a411c89870a160574399855f0e762004414816d116221942bb833f0af60d0c35b864d0ca628c446a81ed0cde23cc2d68a2513e622160e49179076d215639d809e8e6702d443e88c702ce05a411c886510d60ce42b8834309a614ac51486b714621ccc488864d0cb2194c37a87091d723a44757804d0bea21bc2d682470b1627cc0bf820e906b059c1be841b144a16ac74046f5867215c437a47338472059c05a852b14521adc2b4833103da1c8237ac70b0dd507b62d4823911aa059c51880b5118221f446384bb053605a44c3850b02da22c4435862b11021cdc026882910420b8c3aa8773151a20d42df869b0bea284c0f682468d6f15ec1a186470cf50a560b38239067215c439382948b9b15ec1a185c723b507b60b38169130e0b8c0b688b1067e0ce40f6809f014e00b413c817b13e50a563858a3484730ce42b8870b0e6605b40b480b501f2227c35b89cf088a09240b382950eda1c9411c852f118221ac0ae804d0dd2142475c8ec30cd23abc2e688c7053612ec21688010dea20ec35f45cd82da05a444f8cfb005e00b44e285cd133d1cce0b68169016a03e444f86b7139e11141248167052a1db439282390a5e23044358577067e057419c85710c561c6442b8859108a19bc2d486b90e120134284880109761b0c46346b98bc61bb235bc16702d20a543b68725047205b405a80f9113e14bc460886b0af60d0c33d91db0c5616a44408719009a1ba442a885910b6142475c91bf0d6e231c44288f1133d1ade0b68169113e057414d84bb0d7e200437a84390486272411e864b13550a5611c816d02d202d407c889f0a5e15dc19f816702ba15ec1a18733139e19ec15b8647110226ac4e48093120e013411e8077087234ac3938d370d8234cc46386b70d720a52399c0b50aee0cfc47687330d82231a399c16d02d203e444f89ab088a1cac29788c102ba12ec48387b915ce032439949118ad20cc439048ed816a15a4198872102da05a407c889f0a5e23043158659139201e448388ed10fa231a476c4bb11d9241e0b483390ae2142438589d291db05b40b4889f088a0924395857702ba15ec40087b910521fa4337840f0b5216ac1bb83b5138908e60b68169016a03e444f88c102ce0c84183813d02720c0c17f876d135626f415b88fd139e231c22284ad005a23b44cf40b582ce05a411c8a2f120e2f8405a830706061db415b8b2c816b05a411c89cd02ce28bc2bd8343120e2f8433d8881016a0b8c28b862b02d6256c43e8be309760a6c488816d11ce21ac0ae89250eda14e438c885910b620041218439047a2f2c3258b2c924b15ec1a1867b02da239c0b38a2f02ba0adc3238b2d179608f429b84390859171629c85c4906b20d435f490782d608e44ad887d17c624440b489cd02da239c0b38a2f02ba0ce42b88913120d248e4918445049210b4194811d0eaa31143d3813701d1248e12489229227092414d82e31226248e0a0813f06521d543d3491385c6145c222824909760a6c216855f027a1cec3d349118472059c5178169067215c43938906921f059c51782ff11fa2e42483c70b01691bce3aa88f28473059c44386f301ee08e425d8a5b10fb15dc19f86c08867)) (q (ReplayFast.packedGroup 6 0x15a40b6814b018e033425388a68453022417d86c7016a077e285816585ae4724092414d829202d40b38169022602242bb856902da05ac44588c51196227417d852f029a142c16b81250d8e1dac57387f10296137c06380cd08b2129c464414d82da0ce42b887091b821b4c4664149816a059c0b48113036602240a4814d1b5200ec1ea816d02d20ce41a187a4829b0f546d8816d02d20f646d0800d029a01a20a4c16702d2044c05a8db103663674044816d029207ac0f78d970016019c0a6c0350be5052605a816702d2044c0d98d9d011236c41148da90532341c01a8cc11b3a0a64683816d02ce05241e087e10e7a08e40e841499b3a053414c8ca50a5e18042ff850902910536409881515ae1cf41df816503a105260ae816902d611143d3874d0e862b9c3fb8149029a039c18e82fb03be2462114c34702ce05a408980b51b6206cc6ce808902da138402987b51b423304114852f0be60ee4039839d0d3e36942da87c522161ffc0e786010bfe0dec3d3873b0fe908a605a816702d2044c6608db102da13843da8da1068e014c04485770af601d4683869f1b4a08a41d785b513b21f143ff86010bfe145c0ef82d7177913860b38169022602d4044816d02ce05a43da803b00ce138433285f380ea341a270cda10aee15ec11484b9875e00a21cec04102da059c11c437b8a121b4c2704347816a059c0b48113036602246ce816d02d20ce41a18071041e1e6c01a803b1a0e0a646d442b782da0ce42b886c70da61c2447f41b382d215c40b38113016a0ce43858db9068e1a0c6e040898ae20ce4385808882c3100c109843c8113058415b82d7036602240b38169022602d46d8816d06f636d437585e90bd636a46ce839d097217cc2fa8d07006a1da41fe8239087917d62048217087912e62b4816d02ce15ec52e88b90a16077c0398409085e29321cec2d702da059c1a183310bea073452e88b9141e142c0ef807304650dee46f81b2856f0ce42b8870b0366237c0b08167145e142c0b688b1056e06cc0448169022602d46d88db50dea17a42f586dd1b52367451a82e30be617d4876840903bd0ade0d988810dd107b60f686d30d9a297a0f6c8af145d06ce0b38169022602d46e08db10aa2059c0b48113016a37042b883390e12297436d8a3482cb08440b6816707fa06ca044c0b502ce05a4089816d067215ec2b8834301121c246e081650cf607b452e8a3511721b6453482b70c8e17f40d98a0e83db059c04480b502d2044c6e085511b6105965188a590da6298a044c16702d2044c05a8db1073a022438681ed04220adc52586591b6a0dec377863b0dd6207440f85e90bd62b5c39e8da91b3a05941df41ed81120e740b383390ae217ec0f684b90bfb059c3238881149917ee044839d016a059c0b481130ad205b42bd83430cf6292c1bd86ef0dd617a4319842e86f736c46da816d0e1a05a431a8817101e17ec1bd85fc81130e7405a816702d2044c2b4816d0af60d0c35c86ed0dd219ec2f486ef149610bc0448633806a0232044cda91b6205b40b480890c660f541ec88331b4118ce1df915b0fb10e7605a816702d2044c2bd834306620ff41ce864d0d721bb433d8db50bd629943198a0d052a08ca326c3fd02da059c32682b70126341c44088b900f6283a0d9c093036519362b8833902ce12e63858a62873b0ff405a816702d2044c37781ed1b6a1bac2f48da90812341c14ac0350ed107b637788de82c302d40b38169022605b42bd8343130e264c44d8161132a19ec44089990da6370437482b70c8e07b20b0c16702d2264c4c38113016a36c40b08db51102266436985f30bea37044c5897f0dd617a42f58da91b3a014c14a83fd08121da468342958ad205b40b381690af6263421e842f04730844046416182d2059c0b08881133107b64c08093131a06ce03d8d0682c3059c0b48993130e044c05a86ef0da6237c6e040b58aee0cfc0b6816702ba05a419c857102d621ac05a816101fa03ec48b889b036626543958249088a07b414a862b04721db435c82fd0e121c644cc885710a2142442287b90cde12ec2d486c3132d08e614a862b03da05a405a816101fa05b40b380fb113606cc4ca84450e56057419c8571073a12e439b88290472200225cc0b502c203f407d829502d2059c0d989950b5212e40b481670aee15a419f83310e3a1b0c2f189970b5616b44c4864d12f908e628482388b9b17343fb464d82d2059c42f8577067e15ec1a188848b9b1d0c04f44b982d205b40b3889b0b42168c32a86531302024c4c6807b1a36009c687429583da05a405a816101fa05b40b380fb113606cc4ca844504921cac0b589170aee0cfc19c85710e160a544cc876d0a120b6417e85cd097612e22e6c16702d605a448b857702ba10b4147829b130a2ccc4cb429582d202d40b080fd02ce03ec14a89830ae20ce4385899905b214240f6816d113606cc4ca844504921cac0b5891710d615a40ae834306621c7c1ce86eb0f761fdc2f58a8d0e861bf42fa8247041e05ec04f802d12f90a562b483310e420a521cec16902ce05ac48b84bb10fa265a14ac0b502c203f40b3816901f615c419c870b133221ac37486951d9107b605a816902ce15a4198852d0eda1c840b480b502c203ec07e8167067215c40f682d904731c2c4cc41ed82c202d407e80fb02ce) (ReplayFast.packedGroup 6 0x47607480a9023605b4473816b12b602242f88577067e05744878cad0d8616a41df8be10d8a2a440168cf281d305ac4ad829b03fa0ae2054c16b12b615dc054828f05360adc59982b88153022419c857102422f9438385dd02da239c0938ae90482046c0b5895b02ce28bc43681b30be215dc2b4833f02ba0cc407480a7023a02ac0548bd516ee122413c8593068e05bc15c858b0dda07d439484bb23761c848eb862b0caa19040a0830301922d92074c16d11ce049c5748241023605ac4ad815d01d2156c2aa84bb071a0ae43b9890f065103a604483390ae204845f287070bba05b4473812715d209040b5895b10da06cc2bb816702d215ec3af8bbd01d2155c28a8511220a136c5ea802d06ba2a448ee83b681d305b4473816b12b6049c574875f177a090408d8167145e06cc2bb815d071a48ac3b78773005a489454880e9055a04e415c8729065104860b688e7024e2ba4120816b12b6059c51781b30a2e0b6c15c84bb053604ec05388070272048209dc2db05721a645ea869b16ee05ac4ad813b02da239c0938ae90482046c04485f10aee0cfc19c857104f212240b7835d03ea2ef437987a085b705b4473812715d2090416d8be10e4e046c0b5895b0aee0cfc0ae86c3121e1b142e38a91177a0a5c3798328827705b4093816900e1049e08d816d11ce05ac4ad8167145e06cc0448577067e0ce407380510e4e145c1368327048a09245488be10d8a185415c8bc30d3612ec21f8b7702f609e4053812710721dbc09d922501d109b607380510a2e05b44738167145e02242f885690af60b6c5f08615178610fc13687430fca026c1ee807300ee01e41dc8b2d1796192c217426d82da239c04480e700a20b6c5f086151786046c0b5895b067e0ce43b8839b04da029c5bb820b04f10b6e393811b02da239c0b5895b02ce28bc0d980890be215dc19f815d12260ae4361890f0b521e3c415824303fb0a3c47e82b681cf046c0b688e702d6256c04483390ae2184c304861d0e0e18645f08bc30492111428a82db0ee2049c05380ab17aa039c0548b7681cf15c42bb848302da239c0b5895b10da022419f833904f207f40bd8a910dda162c1a380b5005a039c15c917d018e12b216dc16d11ce111412480890be215a42bd87430fca21143d383dd0cda01cc20483b90c5610bc5e5411b83660224191832505be0b6c08d82e315d22ddc5f2861317c20f5c0b688e7088a05ac4ad80890be215dc04f91050eaa12ec41482b90ce216a440443d795d202243048b7702da239c0b5895b10da0cfc1a1802d005e2a445de817b23ba07221dfc249088a1faa1ddc16902da22a44e681b30112090412489a70c260dea1cec445107e1e3a1bdc16702d2279407b8a58857306cc15c8be2868f15dc599826280a306cc0b3816900a10ae60b38169117d0ade0d9816702d22e4450d80f9137908e604485dd0dd61bb42b483310452168c39042298bba47aa0f8c5dd0e7d077e2cd8a768367059c0b481131b721a046de416582da059c524890500ee2d2a0a6c5db0e7d052e1a18331045a168c11941498af60d0c19886450cfa167c1174125849219b2073c167145e0d0c198807300f201dc5e58b2d0cae08ca064c249088a210205ac35104c6162c230828b015902260b38169022605b419c8571016a05241a3857b0ae205a40b680e703d601c40b38113016a36c40d98d9d03de365c00580670076465401a82990ad20534114816901ce05b40b38113016a36c40d98d9d03e20524044816b120a238c45288930a5e0bec28581250ed62b9c064814a829b059c0b48113016a039c0f5816d1b6206cc6ce81ef1b2e002c03380351a0e15ec2b88071007646546d482990812100c6da915d1b49039e0a481b30112059c0b48113016a36c4652816d02ba0ce41a1816b029a083c0ef83d50f3600ec6d483d707b60594454889911ce08e416b82fb056e0494482876b22de14dc57387bb0296039c6604165867205242b4816d0ae20cc40b286c70e121c741bd4165816a059c0b4811303660ce41a1814d041e077c1ea879b007636a41dd8db107b60524044816d1b820adc452816511c50ade0d983390686053410780b502ce05a408981df1b620f543cd803b1b520f646d08597006a00142b4857b045310bc2f182b90d71059617d816483bf052405a816702d2044c0b681df11c223ec15b88a3045237020efc339029202d40b38169022605b42b881df068f1c246e08239068e0dee1bd86d30d9623aa1bdc8e90db224521a3c56906621c7214cc57b0ae20d3c1a583fa847302d40b38169022637042b883390e1205246d8816d0aa224320efc1df0bd21bd20efc1df029a014c0d9816702d2044c05a8d9d1b520f043f0873d03a208e414c8db48573194c2c542998bc61bd211cc21102da059c2fa808d1a0d077e0a681b306720d0c107814902ce05a408980b51b3a02240ef816d02d2227c3638db103a61e4c407823905c6180211cc16d02d2227c285816b111a14bc2bb8571024a1dac3f884df08b212bc69f80ab090623920efc0890d8e052405a816902da05ac17d823903be222211cc339029205a40b6857104520ae411c850905310ae60b68169067215c416c82998e1622aa11cc22901120bec29786c7016a1ec404482fb0d8e02d422c82390eee1ebc15c4239829202d40b480890aee))) (q (q (ReplayFast.packedGroup 6 0x14ac2948a29145a026408d8a310e42059c0b688b10aee15ec3158835024a20a43798121876a289208dc57b0686191c33e409982ce154c43285f10ad20cc42d480990ce228c405ac6730b7a051438f409982ce13540b489870a1621942f88569067215c41988821151a16fc026870703e21c82028c1b30056014407d816701f221f45194051805606cc43e816702d2231c07e8996805706cc2bb833f02da05a404c89cd115200ac122824913460dec02886c5057101460448099005606cc0b489cd02da22a4124837b016a09144d1823d135e0c9c0b3899302d6247419f83310976014407580c70196479c4e04051813200ac1dd805102d205b44548241134e02240d989cd04920dec30a89db0a260c942f8875d151a04f437e410b826e04fc57b80ea816b05a40b688a9048a268c12089a702d6247419f8343005e27642e5820b039100ae04481690132218c01580b500e6059c4c9816d115201dc4d7807913be048407bc5690af60d0c198865910621c7c119842f0452177442183d0816b05ac0b48099123a00ac0b688a9016a00b44d1802f13b2218c0448577067e15ec1a180e70bba4774074c3b5038e07242d28c1e81cf0ce42b88706816b15dc19f80f702d205b404c88a901ce02743aa802b139a059c4c982fb02d6247404485770ad20cfc0ae83310e520a6c2568329018e032c06682d51382278c4d3828d094e182430c80b48057039c0b4809902da22a4074802b02160272015c16b02d224740b6802b1151042e0b48099139a014416c872702ce264c17d816b123a15dc19f815d0eaa046c19440e982ce05a404c899302da22a40448343066201cc03b89af01d21ac411940e9813205a40b3899302da22a403c89df00ee26bc0d980e90eda04f407389cd011217c4315864b0b8a042c1bd40e982d2059c0d98051024e144c26d8099132605b445488630ad20cc407489df028201dc4d786590f5a08e438f4141813205a407489df00a2049c28789e102ce06cc28984db0a9e273416c872701ce264c17d816b123a05b4454815d10ee270447e82b905361d2419487430ef602740a7802f019a27644f1837d0eb503a60b4809900a2049c0b3854f139a0b6439380e713260bec0b5891d02da22a40ae807910ee270447e82b9053603a2093c051024e04f636385690662059c0b481b300a202644e686cd0e3a1db2093c1690132273416c872702ce264c17d816b123a02242f88577067e057437e884f0486046e14d80f78d820ae2073c169013227340b3899305f605ac48e816d115206cc04485f10aee05742ae8557087e111421c84db06f6277c30a861100a226a407386fd109e090c14b828f0536268c4e082b90b92303a073c1b30ad2059c0b483310d8e1b34054c76d0c8e1c7a04cc1b3011217c40b681670152221c07b88b5024e04f408d831f056610cc15c84bb01ce014444b85bf1092212c9128743028203ac00e8098828306cc05480f702ce05b445a8887024e04f408d80890be20acc073889700a216fc42686f3147a212c42282f914160bdc50e802d13f21cc42d485cb0f1e0dea073c1b30152221c07b8127027a046c21982b90976059c0b482fd0eda0be450582f7143a0ac40b688b505ae02242f8856902ba15ec073837b088a0504123861d148214540a488290eaa1f9c400809b07ba101c03983b914921964217414982da059c45a84450ad20cc43db8124828311140f987a123761d54410809f0ce200b42d4873113f1039e2b4833101cd04f60b68167036602a407b808902d21cac393837b14ba1844309807082771924375871e824f05b40b381b3015203dc45a824906f602240b48241048e183c302823d141621a435881490b15046e0d980a9110e046c25d887d0571046e0b381b3015203dc443811b051e0a6c50e88fd0571048604483390ae204763f18706823705b40b381b3015203dc45a82d7110e02242f8857702ba05a42bd87490486475c194879f0fca2114427916f0de628f408d890b023a048421688970a2a144426d8a510c220d741bd83b70b520efa090c1b3015203dc0b389f9147a05b445a82d7011217c42bd83430a9e0484336837b0b9619f409380510dfa07b4323864916da2922093c167036602a407b82d7110e02242f881690c2618441238a4103ea0e343be83de8243153c0398167036602a407b8869011217c42b481690af60cc4315840d149210bc21883b90bbe0df41bf8a530a621db438f86eb04520f74520411d82ba02a416b91d7023605b40b381b301ee03a445a411b82da059c0d980a901ee22d416b80890be205a421f844509b60dec308861500a20ccc12340e98e921d0c04d40a982d6256c08e82b909761ca4074811b02da239c0b38a2f10da06cc044815d067215c40548be112260924222892317ca04f409c830305fe1c1c2568b2d056e1774016802f15222ef48ee87308153059c51781b30ad205a419880a9060e0c0c3b68b2d01cf192439040a982d6256c08e82b909761ca407480a9023605b447380890be205740b4857b068604842d4867d01ce090c136884f00e2184402885170dfd039e0b5895b023a0ae425d87290152046c0b688e702ce28bc0d980890be205740b48241047a2ba459680e70c2a19240288bc30eda145c37f843f0a720b42090c7290be2209c35f8be5107a184c121824115d1) (ReplayFast.packedGroup 6 0xcc404e882b013e091c16a824100f6155c28485071332262c30889950f6e19b203dc84f0be2059c0ae81690abe1bf403d8998813f05a40b681671136057404f855f087e11144c586151329027e0b381690169027602881b30056013407d816702d605a407e8917053605b444d87290112057404f8247013a02d62848507133218744c5409d836605a40b3802b009a03f40ae80510e5203ec0b6889b02d6245c14d809f048e02643b684bb011217c42b48331013a2664054c613024e265204fc2d50482090a04ec051036600ac02680fb02ce05ac0b480fd122e0a6c25d816d11361ca404485f102ba0b6437e8243109a09241208801132a091c21f86151315026602881b30056013407d816702d605a407e8917053612ec0b6889b0e5202242f8815d0db214b417e80991332142416c86fd109a213c4008243087e1114120898b132a18541234099809a0bf4015852d0db201440d980fb02ce05ac0b480fd122e0a6c0b6889b0e5202242f8857702ba15ec04c85070a0a262c4c786110c3a2654123824905aa0efc12185a90b56216c4c487190e2e0d7431686a7075a26341be8990813302240d9802b009a03ec07e807b05fa14b436c805102ce05ac0b4891709761ca40ae87b910a216ba03dc16902da059c44d843f088a262c3088994809b01440d9802b11820a6c25d8729011205b40ae816900f614bc07c889f0132273c1248445013a269404f80b50a12141c026861d138d027e0b4802b036601ec07c809d134a05b444f8099139e21842978051118212ec39480890be215dc19f815d0af60d0c016802f133e271404f804d0c1218744e38507073a16a4074409f805606cc03d80f902d223040b6889f005a267c04e89a50132273c22282490a5e014414d84bb0e5202242f8833f02ba0d0c284839d0abe02a42d4824303920b740bd89b4813b05b40b4802b036601ec07c889f1182022404f85090a0e141402689c71396181c04e802d0192267a04ec089036600ac04f8509009a01ec07c81690a0e271c30383390ae21c1c28289cb02da227c04c89cf10c2014446085f1013a01cc03b80791356272407b86ec819305a44e3886102da227c01780c923ba271204ec16d02d2227c2228249053612ec2bb8571013a1d443aa9225105203b43c780a70b5612241ae89c4819305b40b4889f0aee15ec01791931389027e0b68169005606cc03d80f9113e02644e7844504922184297805111820a6c25d8729011217c42bb833f02ba0ce42bd85710686042c064839d133e18ac2d485ab138a027c02687070bba03a2054c051036600ac46084bb02da05a403d80f9113e02644e784450e5214bc0ae80890be20e742d4829b0216267c18182ff13561cc415b409f80a212ec0ae802b0a5e1ca4400884d053606cc04485f10ad2059c0b4833105c21bf41b986c70e3e1db204cc16d02d200ac0d9807b01f2227c297805111820a6c25d8729011217c42b4816702ba0cc408e80a9133e02642af87f710021cec3b287e5109a046c4d28241013e271c30880eb009a26a436386cb085a1db4181871f0c9226aa08dc11d02da05a444f88c1053612ec2f8833f06720d0c309804d100a26d40bd8279014e03b401781c90b96271204fc16d02d2227c2bb857b0482027c1ef802f06a627142e583b681d704742f881690c2a18444d486fd0099026601581b300f603e40b480a9133e05b444f805111820a6c394808902ce10fc21c8443138e27244e286150b96269408d82410eda0c1c09b8098815302240d9802b01f204740b68169113e14bc02888c1053612ec394856902ce0574198810b087e10e44e389c90c22013407586c70d9602a2075c0f902d205b444f815d118214bc08e810b087e271c308804d0c2a26a401682450be2026437e813910924894075411d82d21424283804d0c22271a085c02d048a02d6085855f0e76027204cc16d02d2227c2f8815d0aae10fc4e386150c2226a40268243109e1bf203dc051036600ac460829b097602242bb816d02ce05a42b888b1130e142c03d89f3005a026408e843f088a289c5188615048e0b7c408922b07ee0e64515409982ce01ec4f9816d1162014401581b3011215a41988099087e11144618a2714621c7c30186110dd50266460816702da22c4016824502d2261c28584bb0e5217c42b4815d06622154415855f0a5628a404c8a310c8e1c8204cc5ad0f1d01ee0b3886502da22c40d9808902d215ec1a1807b11aa090411e824714061854513843f023a02d4324867c80f700ac0b38169130e142c0b688b100a206cc460829b09761ca404485f102ba01ec3b6852d013228940908137023a10fc2228439144e28c451486150c220f14123804d14060b7c37e830517b504760d9802b02ce05a43b681370a5a261c2858051118212ec39480890be2057419c8571100221342df811d009904de19c85710d8e1c1c429412182ce05b4458815d0b52172c0904099805e110c2e6407b8056059c0b489870a1621940b688b100a206cc46084bb0e5202242f8815d013201ec2d480b502430e7451840b58ad20cc405a407b82ce05b4458857702ba15ec1a18137146219f408d862b1186192451487b90abe280c3f4873b00f6103c4798377024104de2f8856902ba0cc4093c7b7019102660b381b30056230402880890be215a4198855309a6)) (q (ReplayFast.packedGroup 6 0x67412f451384c60cbc18591d1088514462ce85d28a1f004c23485670321142e29f84608a13118422f84bd0a8612aa283c7050e161394291845e8a0b12ac10644c7898e1172270c1a5049a069a09cc21f0346096409c44238cba108c38e44df8e421d5c2a284608987130c264845c89b712f4291805c862700dc6344155862603840aa44d585e21c1a269c57f0b0a187a266c6190e1512ee184828c896f165c0c640bd84ba118422f80bd0226045401e857480df00ec15b805d029e01ba098c29d05c604c48ba44ad855e0982243c5eb0dd91216143828b02ad120e2f68047058646b2234c01323c5090e0f68242888f0a0c223825e8303086c0c04459903231ca228c26322f60982227c44f208641142348fb4889f113c5d28fb6889f11bc2339058888f0a1415380da888b043c1898262830306d40c0431d811a0c74048443388ae19f20fbc525026506060fb84330b0a16040c044438516068221fc2cb0086078221cc157012510ce0fb821b0d1d0f962c683e4838716140e183d0848712f4121442d8802026a043d1cf06ea021c22f441b8426085c82b44158b1a103a1ddc5a107750f7600583dc84ff168413f440f869e1be2090c5e9024104ee2d4813a881b0d448cd42e38bd60b8a190c045064107c62ce81f083eb00ec0fa42298b4a0e1435d8229023b096433f40bf823a00fc05f440788a609520c0c18b030206321ccc59107310526020841d02910fe61a78bc687db10748f943e58ce6173a1efc01f1ecd0c862f483208563099415843dd831e06440db820687b7175412c867a8733167c1cc43d78d0a1a2480b43c58a8a1c6a114c427046a17841158389097e08a41db43bf88aa0eda18dc31b0e410eee13f8673070903be2b48577094e1a4a053c0a7018e039407743ad8e421b920a4c389029247ca1cec6890d0a40ba0a4c0fd083a0524330439b874a19ea1cccb9d0372063c352818c871b1d64024430f861e1c821c2c427045604e42f040bf844a02fa15cc5e9057107d62f281f486f7416c340905886e73fdc3408ff486bf404c340901485bf0b7c340868721bd0d26867868121990d1e26c83d9224d0d063408f4685ab0fd416a430786460c1a199c3b707110ca63ea8b0686470f641914327842e0752192c425082e0172191c66315ae21ec1ab432189f60f42160c685201d0ae615c84f109d20b0213fc235084e08ac2f086bb060a09fa15cc3d305720f4218fc68521450c762a581568633006c0128ee681ff0abc07f431783de1fb2183c1ef0f061e644418174860b095c17e424f8b0215fc12743038d0a407217fc5810afe08ac2e186ba85fb068c0d3829f03910bee1cb81b113850bde3c1817885e71a1479842eb8d0a401a171c2cd03cd0b863428f3c816309a423780b10d560d6a16fd0e10d06437216ec66903de1f7216dc31702ad0b5e14181a685ab0fe402e42d18a7a3032160c03b029e017420883ce857310640a7404b872e06c402542b782d205b4033429785de0bb414b833705de0bb40528066856712f424442b1835205da098c311009101be098806e855b15cc255429780de1144033414f87ca053a147c419093e1f02136c30904d9091e2bf824684db0c2c2c442498ada1bdc36442458dbe0912123c4990e461172122c2eb0e0d090e1e98447069109062b08563091108f62b68573091108e603482f300d5083622e820d08c103be07789488453105433a8138818305ac0b480c0841b146424441fd841a081402d41f588360f4c40183ce83e708547c541f1874e12741c541ed8a3214841e841c5859a0982090c4f50242070e1af83d28383146402e41b3859609820aec4870ad612120a7c3ed00b9052604383d28283460c8c284c3070904fe0609189018904f61848746821316740844107806e041a042c03b010904ee00687788273168416040bf817e162204dc249013504de01d806c824f071419e81c2824b176c0e041218bd20d0208ec03f096d046e01f844e8233164428d410b8632304205ac5ed016901ee2ca807a81b30c4c06c40fd80821a7a07dc5a523e503e62ca874e81ef16941c540ed80861332075c34b023103a62f6886e81cf165c60540c9872e0d6205ac04707a102a61a691aa813f0e441ab409d8eb2097a04dc4450136318c09240998a3a1c1a044c24b045901ee005820b031901462c2857f07c20dc422483ce809b15a4198859b0e4100ae2b4816702d20cc404485f1036600ac02680fb01fa02643b6807b00a2153c2a9852b131a02744cc82d90dfa212c422809f0e3e1774375409f82d205b40b3889b0c56191c0928994813b059c0b481b301321db4015804d01fa03ec044807b00a214ac4c6809d02da217c07385dd0452162c30c8070813b15a419886530e4101ee19c85710d8e1c1c46d405182ce05a40d980990eda0144015804d01f605ac07e8917097605b444d8729011217c42b4815d0662027418e82f91302027c03d89990dfa2134400843f088a262c4ca8603027501ee04480510e5206cc015804d01f603f40b3816b02d2245c25d809d063a02643b682f91302027c03d87a305620c840b6889b0be215a40ae833103e602a4123409f82ce05a442f83390ae2142428389991316244432a82290e0d02760b38169036602643b680510056013407d816b01fa245c25d816d11361ca404485f10ad2) (q (ReplayFast.packedGroup 6 0x102453e40298006162c30f859d0b7600a41c9852e815f0d0c19c820f0006053400080630aee15a419f816d02ce15ec19885dd028a167c2ce81bf045e0ebc2148537011a11c4014861300f20e4c05786e7042a346c157840922a9042e1a18339041e0cfc28885dd028a167c02681bf0dca03063098536811705346618cdb196a332c677808b021605e43c1878115ae442c0b083c2811705b40b383fd0812023c658407f8012018c0f585770af60edc014808b01820e5c6618cdb196a01fc085c26919e501fe000816d02ce05e43c1878115ae442c0e981d1055e0844015808d099e04ec03f83c281830cfc1a181c919ce355c6ed8577067e05a419c857102d6122413c810b1d4d01d6031805306860ce41078577067e05b40b4857b0ae205ac2c686c300ea01a400481c9076e122413c80290182376c7538ce71aae042e134846f129200cc0fd40c1867e0ce413c816902d60e5c6618cf3196a16bc1348b830b6207ea045ce27072e332a03ac3430672083c03181eb067e05b40b38169066205ac00080350116042c7198d130182030c6a2827900e903062c68e2708c603043c186630192332a085c1eb06860ce4031820f0b1a000401b8035011605c430c85810afe15dc0b4857102d6157c69385bf0186118c23f80c10b7a1e0c3c0866322160d6452785311c02034408545bf9d4e15dc19f816d02ce0ce42b8848904f2355c03ac26908de285c03a88d88abf0d0c19c8063041e16340008035011615dc0b4857b02d6157c23180c30b520edc2df44ada21612b40e945bf867e0ce413c85770d860d0c0e485af002a33ca2d7c46f196a06c41cb8a810d3a2a9a2d4cd3308de33fa2afc1eb00c600d4045855f196206c41cb80f08abf07ac03183430672083c2c68037006a022c2de85a90b5e15fc1a1833902e2083c2c686190b02042c2af45bd8aee15ec1db410b8ad20d0c1c482fd07fa084408586e70dca0abc26791551afa16d600b8cda8b5f14c407881b1004233522d5ccf30d0233da2d4c4dd0a9516266fe86851c19022e685801f011613746e2408b9ada005c661406380a60d0c19c820f03d6018c01a808b1a2d03062bb857102f20304244408b803e37c400e84dd1ae9018e7228e1702da059c0b4806900060024667808b00c617742ed851102e2394c267810f055e074c3cc8ad707860ff4204808f1a2d018e031801b1c8105c62b485710a061442045cd49199e37342bb833f02d20ce42b8834302d6163472b848904f207247268269036207ea031c16d02ce0d0c19880a90b1637c42d0801f045e023468b405386860ce410781eb07aa155c305861b00c6014c1fb8dcd1c8a385c66785891be206ac045834d0e6a162c68b85a10bea394a045ce450b520abc0158261099e09941e0808b02e116a67208e171c8a43b41fe84030ed2345a2c4c55706860ce410783f7199e13742ab83390686083c1fb80171ae915d62cf83b48abf007c00e8d6e8abb33fc69991fd08de1e122adc02d12cd155e2ad806d008e155a060c2650181156e03683530af615c40ff83fa8aaf0d3c8cf4555836206bc6e244318ad215ec2ce859b0861154e3598d228aa334cc3408d368a6f15dc19f857b0a6d153e01988948a97005400f8cc68a73074c689408182da059c04040799bea331c03c8d0e8a6f16741d78ad28a2300ac2bb856902ce0ce42bd83310a210a660318d6480db01b4029820b0532467a298c76319ce0e4c734452f9cee1a047394511820e0b4a03cc40b072601e2238c57b0ad210c41a98577075e05b40b38e6f19de34bc1c98081940a01e44678081116501e60b681670fa501b603683d506720d0c10783ef0c16186c30a851080db0d4c0f583d50ad215ec2b883b907f617c410581ff0c16186c30a806300a601b405480791b92374404d85311a1610ac201843d0422168c32f409b8ad205b40b3857b011a023c115842880f302a40b68167000e161c23880790456023203cc62b0af60d4c2bb83af0b0e0ee42b4816d02ce10ac32f82110a5e174c29b886710ba21d44388079013514de0578763087a349c2018e688a5f06a40cc89c312f602ba238c3b90ad215ec1a1833108521da411981a3035205d44e187830f0202bc56b910b078205860e984cf055e00aa092cd891ae217d4681406d8ae215ec1a983b900a60fec30a861b0c1607fc10581eb07aa15a4198852f00da0224092842b069a45fa092c1250cbe16840b084710a72074c157802b099e0f0489387d921de448c0bc853706ad14e63cc87930cc643bc1ab835b02f214de34b87631d4d05866e28dc91a1605846e8406d80a605b40b3808f07aa15ec2b8835307720fec10581ff00a614bc0f583fd084e01b4108843d08e23722297c16d02ce0d0c198822f011a07ac19f83430a6206fc29745319b9237842fa8d0a8a5f15a42bd83b9085e0d0c198822f067e0ce42978e2d1996463c6898409043206ac53a452f8a5a17d46778e091586450c527452d9a5e32c4687821514f62b0a238c33f06720d0c1988ccb231e02bc23845298a3634bc6878215080210f228dc4030bea10f41098e088a2307ac6ea85110152336c1a985770af60ebc7308393138606a40d886af1d01144666d8dd5067e0d0c0df8df908e20e3c1cb83931d021444730447d88f611f402e428185021af228bc26f04bd14562a184a6833b) (ReplayFast.packedGroup 6 0x15ec1bb808880db05b40b482b700da01a2044c3af028502062f581dd044e2d7203bc00500e101d60b4816b08f21102029c045021d00a64dc80ab129500160028029009a00140298035013501361a68b96800b00a402985770ad215ec26e804d069a169400284a701f610bc03a85970b2203ba002c07700a601342d2834d00520d0c1988005034608cc044800b04c20204003408980a616940d283430662068c1198211069a00a425785770af615c4157808904ba05c423480990b221224364845f07fa133c0608125803a347a060d1550425001603b8053009a16941a684dd005215a42bd817d02fe06e4003858b000a10bc1de838f0181042e6b186811abd03062da810b0182005c2ee8ccb19ee339c6778cf319d6102410b86b50b65042e00b84808113014c01483430662068c0d2823304ba042c23481fa809b014c26e804d1976006c6bc404d805212bc02984dd009a15dc2b484ab0af610ac0128088811733dc3448ce08113335468d8e771a9a39940728491086d0136026818680ef014c26e8062809b00a425785770ae2014c26e856909561174230857b0856002c244859706a207ac0b68167000e02240bd85850b46052c02680e707aa03040458313024a124c523890300ee2d22092c1251af90c4e7468e390bea3afa0bdc3430662068c002823281130d44029802902f6067413080890b1503c607885311c81061e66a80151a3502060c38005800a0202109c017199502be4aa89510d4e255a040c0810b1501d68b980ae80a7152c03a8053042600d46874213804e14ba086c8a1123600b44d040f18a6239341ca8cce811703c4730808b1cdd03c6201840b1d0d022608686e302e102062b485710bc60c4c288407580a615dc2b4816d02ce05ac044808101e202343b486510cae037403a84a481e303c46b78017198d0596198845081e3014c0138d79002e335203ac35100e90206078808082c3033c069892081e303c402980290aa20584201801f1be905860f58161087a084c0108df482c30f543cd40f180a603c2044c5690af6014c2148769005207ac0b68169001601a41ea808901e3386c0108d12811302247378e870a3634ba044c0810bea14a468d4081866637e2029c16d02ce0d0c1988053006a03c43ce4053866202240b0817100a6020404c8d2f003e382204cc34d22b90206014834302ca0e4c25781eb0aee15ec2b8857f0b02165c2c881870132122434983b723b6097c13083890cba0abc1fe857d08be0f9404090ed07b2381400c8cea87cb396c3448e48872705840b88053069a37e474385a10bc601d401a8333803e347a0b2c20b005105860b2802903d615dc2b4816d02ce05a42bd800b006e1cd40348107021e344c0b08d1e82cb00a40f585770ad205b40b381690af6007c6fc8ded001600dc0348165020d07ee01b87a882cb043c0b0c3d517fd042e2ed8c1e81e305b40b38427011d030603f8d02815f15a42b884fd0a210266014834d0aee15a42bd858b00ea165c2c88035085e0cca029c099006a014a040ce390d12388a029c053010102660298343066218ac117816d02ce0234040c07f1a0603442a9407f802e32c203cc5dd183d01d60148c1f0b16165c3d440538af618ac1a680290686014c03c867d04aa16743028c1e80a715a42bd862b00e610bc1a18331045e059c0b580d101b6014c130807500fe0204167801f1bf237f426b8e128103007c6fc8dfd09b2366203ac5690ae213fc16784fc80a701d401481eb02f6014c0e8879915ae097400f802b1bf2133c0824079866215a4315872100ea15ec039842f068608bc2bb833f02ce05ac14680af1282281c5a98b1f0196364435486c1169d01d619f833906860cc404040538ad215ec3158073085e0d0c198822f067e0ce470f8ccb231e102410c8074805307ac0b6816906720d0c107805300520d2c2c9800d11ae01a401b803502e217742c5804d0132168403c40af867e0cc4146816d02ce10243188e8d0e8a2c9a04cc5930bba0d2c2c5804d0aee15ec1da814d00f3152c03c4081842e08648c7407582da05ac4a088d1005a29d2031cd8d0d023642026c5770af602a42ba402980c6014c1a18339041e07ac0b6816900ea00a40348005006e00d40b885dd0b1601340a585f10aee15a419f816d0af60d0c0e483b7013214c421580811a1632c468f8d271a361f740d888bb085a2a7204cc14b0ad215ec2d285a1085e01e40408099072e16aa04cceab0d023a9a03fc16d02ce234c0b240799a2614b4685404d86860ce4029816d02d200a40348035000a083c01b81710bba01d42c5814b00c607ac19f814d0216167c02684cf037e0304373861f055e199c2ce85770ad215ec21583af00fe11c403c808b07861f6c3f088190e7a18e410c8538811710042048d1a80ff398468f85690af610ac2bb833f06860cc41d78cdb07260204119814b0d820f92014c06306860ce410781eb0aee15ec0008003001201fc045810b005202641d781431cc102662b485710b3a051427e80d1002e35f2014c33f06860ce400480750006000403f810b099e07ac10780630116053402985770ad205b40b381690af615c419887210d8202bc0b884fd0132043c10682af0052161430285cf0ba20e3c1d7837d03520344047816102ea03c43c08b311c59058600b8d6c81e303c40ba85a90f06))))) (q (q (q (ReplayFast.packedGroup 6 0x14f409287f309ce0172098c5410a8e1182092c45d05a21182090c3510289042e2f48148800b001422e40038006162a043c26304be09b4172805a800b00140434109800a0e32081c00508f903f600284da81ef001412140f1800a070a076c0050261035e002850e81a700141ee40d1800a0b52067c0050731033600283248197001415c40b7800a048205ac005029d02be00281f4815b00140fe4085800a021204dc005040d025e002813c811700141044089800a15e203fc0050acd0126002804880ef00140844075800a040a037c00501ad01b6002809680cb0014032405d800a017202dc00500b5019e002857f23e614f43f9845d048e0702031c3e100c600041e74063873e0f845ca837080a7080c12c84b680530a84079400580da05a40b687b5005200dc006806701da0012027c597016d00ae2c98710805300a4015814301a100ae03f802900c600ac17180251a3500ae036800d006a05c400282b6805301b401480130e6a075a014c06d011615dc2b4833f068600a4253802b037e014c027807700c500ae0158569011615dc01484a700da05b41a581670af60d0c08d85a501ee03ec54982fd044e10bc42185ed02ca462c05a40538ad2022c2bb84a700da0cfc1a18331051a06fc044804f809e163c1d1806e809f026c6738cc3035a331a015c569011615dc01484a700da018c19f8343066200ac027828d037e01d42f1823503be08b402980890136072a044c06302ce05ac1b5405386860cfc0df806300a6022403bc07701a6033c48f4089832a026c663407780c6059c0b58939019627da03ac33f0662022c146806d0ad20d0c390822f015a1eac03a80af011201dc3178052815f15dc19f86c3066215a43908063015e1bc45908bab150e18bc2d68ea2815f15dc19f86c3066215a43908167015e28045118a210c5e1a9c75f40af8aee0cfc361806302d603340be80af126216b4755407580c6059c0b5807512a61c4a056c06d069615ec1a1867b0cfa029e2ce814480a7018c0b3816b00a603c203bc06300ee3822044c06302ce05ac37880d3019e24b203bc27d1d7d01d6031816702d61c4c06980cf1255014e031816702d60582027c569011615dc01484a701f601b42d2834315260bf42a480f700560d2c19c8571009e02a42c983670e16001c37283c909fd013e2d2807680570ce419882d300a500a60368075067e0ce413c802906720cc4130817f05a500a6036807501160cfc19c857106860cc4014802b08be1184166827904be0a340568077009e02a417e859306c61c2c1de85490dc901de19f85770d8201b42bd83430b0217742f185e90cf644e40ee82fc805301b403a833f067200a43718c14805313d4267806d00ea0d2c045833f06720d0c198804f039201dc2c5827904c2097c0e282af0dc20a340d1802908b60d8c07b4029842200141a1857b00da164c8ed8577067e1b0c03a806300520224127827f07fa4554092408980da0d0c198815f046500a619c85710e160cfc13c8343066237247198d4504d200a203bc33f00da01d40458339066216941b4404f8b3a29da014c0630aee05a40b58029009e029c11b8cea80df167404585770ad20cfc1a186c1094e175407b81be80db042c03680fd03ad01b60858077026e155c03185770ad215ec01d806f056e01b40128d4d19aa374409b807707aa018c0728089016239ca037c00900dd042e09b814b00ee0f54031810b08de0d6c00b81d70f8a336c0b98294821704ec085417f80c605b40b38023002e075c08d8cc68297018c00b8cf2827704dc00481af006a075a09bc17f1cad03c650480cb128501de03180f100ee007468b407781e201dc03180fd004a390203bc0f1030e05b40b482e300ee345a078c1ff030e084c1718343007601b40b6816900e20ce410781870bd20f3c0d78331027604dc07e8313045e052c078859f082904ee09d8d270b1a10c4207421380c605c419941ff842605b40b48753030e05c40b6816900e200e40ff81af03d600241718d1f1a1634ac1ec855c8727167c0a2407782e201da0ebc33300c5061e031856902da059c0b48571030e03d403f82130a0600ac038803903ae0234199c01703970074658407f80c6007403f418783960ccc0c385588667018c10980ed002e33020c3c0ed030e38f43458e22816b15a419c85710662014c28080b48627010435641cb85c6072c031816d02d201c4002807f862603f403f431380c6009429742e3803a018a109c16d02d201da0fdc5db22fd014e015856902ce05a42b8850100a613f205ac0b505a506be0b68169035d018e045806283bb05b40b4800500e215ec2b883430662178c2ee823307f600d400682b6830f059c0b48186835f01a42ab82b680db05b40b4800b0ea601b2014c16902d6013c34c8028830f13dc022811082ff1a0472d417d92aa03345d5416582e20d0c1989175092a0b340b2834d233645d417182cd0bd60ce42b8822704c613345ae416581160592019c8bd006622420bdc47908b905c60b6816702360cfc198808b051a03be16682628117022c0a184dd01de00646fa414b8aee15ec00684b88117050c0458cd481a339ec3438e76811703440454143803616aa077c4dd01a21624077801919ed03be344801919c103062cd91728137026c2aa8e00813706ac0d78dda81330d3c8db40898aee) (ReplayFast.packedGroup 6 0x52c06e421987ca162a0a3c20b028d07ce1cf841100c607cc2c0837082f7104c20a40c382f600441238479093e128c1b7839f06fa0e04150805d0a3e030a0b5c62b02d507ce00083cf0b0a0e220b5c16b043207ca088c04509ee23741e690fd022108062628200892f44fc1b3436d805215044d9424788e60e84123836c86bb0d7433043ed8d023e7a1e5d1cd02ad0d762c283ec85c7126405a4295897a0a520c3c1870932104414d835d08bd061e24f849905c60f2c2c28ac5093e1264171829b06ba061a1e5c06306ba0f2a04cc00b0131044620e811087370104047839b071112565ad830f1645124e2f4841d106d0556171847506c605541b843e7815e0c3a171c3e705c512462ce8120891f14ec2a183ca891b11d4272845e8863017403784a108c10e9e17881a482831f8421840fb8b4a117407d846081e316743f983a70715031602284f701e1030e0628141018504762e5811c86bb13b41ae448b8d0a3c9a240c6811f4d11fe3428f7282830a9c0a043a7874e017223ec1b5036e016a1adc35b23ea1f1413284ac88e31844293446f8b022e9a234c581058e098c1308315174d116e3408689213d116610d82bb00b5017e007805e888b06c4368444184c2098c228829d065609e20b2c4ed09c6059422e443d8e061d8221dc6910b7110de55487808847098c37586e90bc61b5a190c32b066e0afc20d86e90bc6137a10fc50705e20b22030c001059e0c8427d8061022904e62c0857f00b604e410f81a30382108a13ac27510590a460fc81e285030a44140443385160f92218c7c917b10f962bf8168837f0a7c0df432f865e0f920a3c5db0b1a051a216c2f904bd0276204821722a9021e270809d010d1096164825f0506016a20dc2630dd60984178829d00b51066168805b04e20a1412f41ed83da131420ac41f00b90d0e15a834288071a2486344019df21a0477d43fb802e3d6a1f2c25706390f761ee802307b50f761ee8f6100323b3a1eec01f003a005477143db803a005c76843d18d0a42a21e4c68520850eb6342868921510eae342907487470f6c2e7435d89c601720dfc24d033206fa0b9c16d06ba05ca07dc5190e4603ea03fc07f04c10d9e0d8817682e715940b943658512144a113c29f044d0886196822086370b1422240d78b2e035a09cc5a30271039e2cb80e685f30a941b342138d0a084a029c01300a50a4e2d08b6284cf0aec3ef4245884e2eb20b6c4c502d908ee28e824482ff153418d40e791ae0fdc105807b01f205fc8d2804f0026165c24b80e70c52189431385db02fd074e12f80bb01b507460d783ac82eb07bc3c1879902ea05e40e981d1052608ec13382f906c90b661ec81ef224e444c26887c50f92442c3ff913f03a60744300817502f20be411d82d90df60a4c5ed406b87ea01aa1cdc4bf08aa01721ccced90d023b6a12dc25b0865053e0a78399209a123c82d43998922124c824438d80de11821bac4f300b90c3e2a2830e86d71bac29f86e686cf09448e541e78fc21cf43ec90ef03de27720e4c53b095615ac28140ed81de03b40e2404380860b2c09181c903cd0d8e2f484f507950d0e193821708b21e5219fcfd50d023f5a19cc2cb01d10cce2d281a2822313dc02283cd0832104422f8461022212f4292805c85b71b5431e408f811e0b6c0484329886a1c9429a83288663190439043298a1a12c43fb87e508750c96192854f11dd0c96018802d12b90c360d581ad1e290c2e145816885d31f143cb8be885cb105c1cf838685c70f8402e427784ee2f4216ac01f1da5069e000853d0a8202520b4c16904bd018e208806282cf13840d3875902cd0b4613a82c88573010405b42b7894600a422e42a188c2117c14dc49f052b11d402e427784ee01fe03f825e84ff112422a808e84fb0e2c28a8388840312fc22e413f9c621a0471b405f825609dc127826104be04fc18482e900be089c100818884db3c0412cc6811dfd093e13b80d484871a043438f5c846f3cd43418f3084673c643408f1a845b00d458d41bd80b6026c0de818c844f0a340da805a84430cbc14381c684271a2c34490e8841f1a14806412b8506145a036c03502a2083c02d806d0255083e01a822101420232104c461040f11748f987f30a7a1464391805c819700ec065420389961b020c8c59d0baa0e6c2e8418f807602da03fc3090322063c14f807e83ff1a2484441fd9e521a0479341f5859a03a61308263053a03a42b7865b0091069612e8b5c82b716940d241118222056c08a41df89161ecc1ac40f789ee03dc2304069814601a2033c4a300cd0776273847683af3fc425190b081ef160427b804501ed019e03384608397118407bc0f708bd072613087c70091070e021920901da06ca0e0c259053e016a0a2c5e9028906be16386ed062a098a0cac32b066e08ca0c3c3cb079a1604000837482ff09642e585e682fb0eac3a54173875e10943e04171801244520acc54102b1056e186815a82db1484226805c82d73df420d903882d3069c270875904c6059e172830b00b50596239805c82c306c41948a3882ab112402e414f9fa23f5c2468fd2829705540ac414589d20f420a1c4b505361a64413413d802211e400240bd89f2482405e8878827714f43e040fb8b4a03ec3f9853d00b900a606e80e3099200a209bc59d240626cc251807703e2)) (q (ReplayFast.packedGroup 6 0x1a247ff40558d1200640574009841e070c107834f001100ee2ce849f07490026004866b041d002600482fb0755002602a820f029600ec0308019007a03d43638f131e6e338c66f887905a209c47a2812900120cec18d80cd1e81018600c82e1004e083c0a5806101ea1b1c06f83c119a63cc466b83571e5d037e43c827105a200f4094800906360336056822d00b501861e08f1080ab01541d5803b041e009c00c8f131e6e3cb42ce806110f23d0413281ef06460bda02ac0cd004e00640a5820f007a3c741a6800700aa3012066c02706c603340a5820f007a0dfc1a6800701be119c07a86c700c2015400c80231dda32f465c817505b1037e01e834d000e015400c80231db903360a5820f047e00f41a6800700aa00640118ee480ab0b3c01e815103e208c490684eb00aa033406f406da41221e414e828900d908fe00c8f10841f052c0af820e84731a047ab420f804e0dbc107803b047e08e20fec01903f908fe00c859d0922064c011823e8757006478f420f841e0e8600c80ca87071a04860436f80323cc43408f32868f41f4340907e847300ec1078019004608e479b42f38d0242ba107c2f3041d0bee00c848a85e7052c013801907820bca107c20f0296057c1d6420f84360d8c013836f08ce0d1c34482fb00c2083a1b7c68900323b7a1b1c01905c300ec17040a5810a02921abc46502e90d3e5e484f910f2482416780bd08460a7413c8703043d0d061f68fa082b311cc218414b80320d02014c9b3094613bc22e814b0052206c19681588683007c1cc430d9ede1a047b642eb9f5a1a047d542d59f361a047ce42c184be098c13282af086e05da11fc13708263bb477381e71dc908e679581371dd5083e00c8f5283db429434090a6824f11bc13040cb86823d1205ac689015f1a147ad40a78d121a1486840a589023ea2042c6890d0a3eba031c68120ed01861a680a68077063c01d405189ea118424f845f015e17a420781d1070603f41b183e307cd00ee01d8063047e0114802403b8076018401d82b900a2018c00c8ef6807700ec05b805100c6007c0228f7080c701140f682eb03da0214013806309260b02031c0630581021601381ed041e021405a81ed0bd2049c160408583da007c23f4061869e01848ff4045808a0d3c030800680c70fac006803b0bd2018c0428337014a08e2042c03b010a032a11fc05103da05ee0bd902a83db01441ce417b8d0240b20a2cf790d023dda05ac03b0bd205141e783d309e202d20a2c03b083e05ec05a81448357116c8504163858e098a028c02700a105267cb86811f3104ce2a287be824f05242ce81aa810b15cc2b5800d07d60e841b7816308f604ca028c1f503da032c05781270bd203d404282d5061a0524330805107de06ac11f80191e4908fe00c8f21086a3c8a0d5c41d0cc200ec0d5823e861b049c00f8019080506ae0d681ab07d10b560f680cb032616740f8810b07b9021609381ed010a042c2004085807607b406581270bd203d42bf859d010a0b54330841d061a0eac11fc3d50ac61cd402c8a7f011e084424e8387071e08fc1ab827b22561f0a201c6851db10c3e372830f0dd51006342801f1f250fa63448f4c85ab006416a439780323b521bfc68500323cc217dc685218d07b6093816b8d0a100a028c00d007615fc396914b106e01440f641278822063c200803b0afe16740fa83e90bd2021406585a105f619841e7837f080a064c0fa85e90cc206140d6808502d6049c538801f1f2a0e5c76b42fb87aa0fbc21d9085213a436c0f782fb1e8510ee1f783d5035a158c07a843b083a1cd402c8a7f011e084424e8387071e08fc13d81970f1a1e1c33187f906ae2c1c84d443b803e3e2c21a8fa287d3167486c868121ad072e27a846108be12f42f481cb00020fa4247815487cf076417384f50bd2127c1f34411831e3004085801f00323b5a207c40f05ce127c27a81d90bd2074410f80fd0c2e10441b143e7892a148c37583e70dc9101600f8fa48803063c1ebd0b70d0242d21c2c68120f90a6e17882788437086c00d840084370a6c10d85a508090d7e3608b330552097a14dd0110d02403a149c293053601d2182c21d15f104761228385023a1aea10dc3d704350ba6174809e8437086c1af411b82360894182880a84371014235821a86cf06c43c1880d08760d9a10dc30b08a103b627284768103177407682cd038a03bc8d487590102068c03281e28103086c040870300b511ae202846b06161a0480780251f85028e051808e88d7081c2358681002e3be2236c32f05f911ae3408fc288d3015c15d81e088a33f1400b8efa874b01741d28380886b07bc0d68739226d0f06004873482eb444c331817486770f640ba866315ae444c1ab833b078211ac23684350a562e82202c451080a402a061c0c3002211e48b3845d0392126c25085030ada066c1da836e8187030c23c91670336117424f850280570d2c015445188a211a201cc03901d911a600c8efa88a31a0400c8ef8882b0d2c2c99190871707ac0bc435b908e07520f3c3d903ce07bc5eb835a87030e041c54413881a0b342348450880b1a0480440e181b618fc070427781ce176c202400f801e09da1e6c03f01d90e265d1805a87030a841c442078946081c4d9437d848230320ddc05b03760a32150c4990199091e2a1805c8297) (q (ReplayFast.packedGroup 6 0x202c08d82fd01b2094421f40838106006404180ed00460d6a078c28f020e1f2c171811081db020c00482590d02005c7e44083810601d4121801705c1030601e84e7057a04bc08a4075801e1674104803b0ada07ec24f80f1069a124427280ed00ea0d7c211832108c60abc163814b06d20cf48dc820f02ca05b421382450182178c1c785c10cbe08441ac81d482db07442c0819082cb3c0c00b8fcc829716740b482830376016c10e83328107003c04182b901520b92083c1970881020e0a582e5001e16940b48287050608a407d849f09320d341d080a3012e0ef41c084170336139c22f8525015a041c04180708147003c2d28169050e0a0c07d849f093208a41a680352432028c06880ad01ee0c2436781fb0c49052e1a7816502960c6a0b2c34f0d02052c00b8f0a8147003c01a8499093e0a84051805c8297003c01a8137801e16940b4828301f6127c8d48157093203dc118805b04ba0bc421184e500de09fc1c040f7843a08fc19940a9801e0a3c20e85a501f602a4364856d07350146340901c80533c0414f8f52801f003c04c8050801f00a41a0801f001d037e1608585065d003e06f85a1001e00a410383ac81bf003c06f802902d9037e007802920a6169410380de801f003c2d0820701ed048e0958356801f0e94014800f066a037e0288ba3069a169409580fb02d246a403c805b0dae089c199824b001606340c4825d024d003e007805180a2048c06f80291f42037c01483ec81bf014409180df005240a4014902701bf014409180df005204dc004816c826f00a406f80090295037e02880290246037c813838881bf0144091802906ee037c82981d701f5048e091818702ca118206fc0df005204dc1c580df8052037a1d2c0290295037e2d2830b01bd0e260149028826f1a1c82a4051826e01441884137803e04dc02882e486b322b41ac437d878a142c38d413780a216941858137003a0cea09bc5a506160e22028c051026d05b686a868321a1052e34383a6826f05b409b8029094603ec80c80191df904de0b684a301f600a40a5816d094603ec01483ab02da128c07d8029074a00a40b68137094603ec1be845d08c60024827800900523c1c2229050875b00747f843a78d02434a0b6c02902da3dd400e8fc682db00a40b683a702960eae00f9052874f05b4014814b02da00a41c583a58d0e007c82a438b8052002419a437da0820024343909882db00a41bb80fb02da3e840ebc01d03ad05b601483ed01ef00a406fc01d01bd02062068081059a049a054c0f7022213dc07d80a908be127c1e3816d0779080e10185d086db414c19ac68120a1052e0a58f7a861315b411e850308bd065e0cb8309051a0cd4169419784be1d0413c832d05a502ee230837d08b9019e12f84bb04c100a61c581970052003e2518bc9001d00a6014836d061900a601180ba801f1cbc2518067005226cc06e845d001e139426184888717065c05d800906da051217dc2650715065e1b6819706da0bea1d0c5990bde162a1ccc13b18190e2600e82e086ff008c17041f183e240bc341903286df1a0c7af436d803e02ea1b2d0750d0641e21b1c363211a1a0484743638d0e1a0c84540f18ad6158c24c80f086b71a1c77a42db88121f8440f82db0209099e141828704620e9c02d40f980f603e4139847c83030604133805a86af28fc1c4433f85c20cee80186831ffd0c4617d81979f661a0c7d740bb817616941038197003a005c1cc42fb8d021a1c7d842e18d021a1c8004197861a065c00a82e081770b9405d82fb00520c1e82386812089083681f8681207902ee18882e5060e1614197872f05f6454425189b305121614197872f01ba130c27284ef00ba117423184cf06a6083420c80bb038a0984157823b067619e406884d28677449c1ec903b1efe0274831432f89f22f2416792090dae1bb2191cf810d023e0a18dc6811fa90c462d08307840e0bee1ed833e85830d3c5e4807905810a4e251845d13663034061829285ef1a0c340906c85cb0854836868320d10856343821485c31a0477842d980162f02014c4a300ce2f2409e802885a32f24160c4f9059e087c211415588e6055214fc5a5060d06ee14f81ba8527128c1b6427b835e106a11fc24d065d08e6127836483f715840fd41cb8b26072a111c22308b108d62d28086846346a42124173898a05ca09dc53b027504762d2811c845b0d448b941f386a2001a091c3e103e500260b780088077126401d4043a42e010c1888122842b1a04835420f9f9e005c78241fb8a3a03f422f41f18d0e1a0481841099f96005c7804097850e16940f783b70ada1134229809704c21354412810905f20cca04bc283057a025c383862504a2092c0d141ef8b3217bc05441ad9ff21a1c7fd41979de600547b740cd84020ed202ac7c704f100260118027019a0154004814b069e0dbc0cb81ad03de091411a84270402127c14983bf006a023a0f7c15f1fc506b60a58009069e0d4c01a81ad048a08d42138201077e127c04741ad80323bba0cbc36f040e168400c82391eb105d67f581298d023fa202ac055074103d63408f44819b03d40d680cd025105664d984e509460b940ac4129829600641e6823281eb002400c8f4d0d023d2a06fc6811fdd033610a82c104f6065c3c3878b21de442c1ad8176815f0d340fd40618d0a) (ReplayFast.packedGroup 6 0x161424d84a1217a02b406886270dbe042c22f407d86a602fc1858909023e1614157807d013a133c061c45f02160c3a03ec0b100f902fe0078128816346a426f800f01de0b342f580f50102121c1338783227e067c2678ad70282078c08281f92179028e0238061001e02fc00e80c30236028c07b810f2186102410b80b08147003c0518fea8187007405f80470772018407080f30cd61cbc06140f3801e04da061c0ed0516047c22380db0936030c079411b801e4252087c00f219503c634390c481c3003c08740c58d0e003c00a8f34817f01841a7872f003a02fc007909502663faa05fc061001e0d3c397801d017e424c0998fe6817f011c030834f0e5e007401c80bf002a085c20480c504be098c0b48265055e161404e8327099e1e543c9846108be0c3c40c87fb08c61bbc31e80e10d461a82070c00f1e610316007828b1dd102fe0078fdb026641ba03ec00f0709011e030800f01c20074023811b2161011e023800f00fa0314185813680fb04ec07880bf00f903c609d80f081ef003c83f40e180c2007407b818f01c1042e291828b03a60aca07ac0ef038a020416685eb033e03d2023c047001e02fc7f54047801e011c7f5407d801e3f9c7f6837d0e5e3f0415a834300fa042a09dc00f008e04de3438fec82670a2c219811f088e036c09e849b01e5046e34390b2821f1a1c84b410b842e1c3c5088a37032a4602078c00f01e103de007818f05e503d617d81e281d3168c18540e1a16216941858ff0808f17b419c80468113009400d8ece808f0a2c07480d501c2011c15281a0808f03ec14580470906038404481a081e31a1c84040e584c60994157831680c3039407880608163060c05840f18042006c76b40e18516088c15380e081cb0184344802100363b6a030c061014902c6335821a814f088c1314061826a16941858061003a0dca030c01d00c1010e7c68f9100863e3a043c47509ea0b9c099815480cb3f9400b8f2a809b0544087404b8b4608b2014c12d00ca012c01485dd0b4a021c133830b069a00d490c80f101ed00a603285a5005201341858ff3002e3d02026c02902be041c09680650b4a042c02680a7210641c418583d91fba0f047898fbd01ca02c484340a7820e00a40af812d00ca16940858349053e06aa014c0f500ca04b402681ff01ea01940af80a70b4a0c2c18f86890052005c7fe40f580ca1694096804d01ea0c2c344811a81eb0194083815f014e1a2414f83d0814f04b403285a50216029a032c06507ae019407a801b1e8d03d600d80f4826b0f5c032c06502d504be2f1865d087a0702080c0d50562110a032c6890d0a006c7ad404387b20ba2015c5a30055010602083f8807f00fc112804300ca04bc2c2859f020207940f482c3063a094c02d8283085a0682097c065008600fc11288b710160b5c143823f00b60aec13082ed03c104b610982de8243167c18240598406174a020c041084208ac02c8312823b0e540b0405980b2024208ac1f708bd03fe00780ff2049041e041800f012e041c8124109854a09e2083c00f01ff1a0481140fb85962422078c5dd24120b3c43c828305362d72032c225007e035418580ed0886161417c81e4808708940219217036610fc2c2828700ca202a051c433027a03541458263242e1d040a980a281db167c18540d98b3e0482064c5dd08c2117c1878523056502fe185828b01aa0314397811f088e036c24d882301e6076414580d504c61d04138823905a502e616291d4815300040d383cb0129028e2238278812f006c136408d803600947704083873a05ea03bc473071901d6181901a80a3014480f404d8bd602fa025c3bb023900ee10b82da801f003c01d84a308ba012c20e835d02e60e1a025c03b09461174007834d009a00ec103859d09461174230804b05260e62026c151007a02e415b404b801e0d345cb804d0096015600480550d020064780405580323bfa025c03b0946003c22e846301f601dc1a680550d02418480f8f0d02e2012c1348fba80ab00ec2518bc9043611742318461099e03ec03b800f069a407482f8f0b0192012c0b882b70f8a099409a876701fe0982026c00f0076128c22e815903fa00ec251800f01f611740ac83068077003c0af800f069a2e5c04b800f0b3a082401d849f009a01540468083022a008c051404d809a01d404180a90676008c03a40a9810600240118fca80eb020c04b807506760fec00b836e814700647794097801e025c05483cd0106028a054c097020e003c1a68b9701da003c1e680d905c9025e007834d172e025a026c04d001d025e041809702120024051c0230675025e0078097057202a41e080f0812f020c08a80fb093e126400785a502d20a1c1418229006a04bc0f780d1014602b404b83bd0702105c09681fb00e2096c312412f869e04da08dcf1b002e3f7a08acfd7002e3c32041c00f069a2e5c0414111847a117a060c33d045d020e04181150106041c0768111001e00ec02a849f001e0f3404686871fb2005c7874055801e0b2c0d981dd01820152046c59d001e00fc0f98225046a202c242808d050e11a40dd40ed801e0f3407641118106044408ac00f079a0dfa088c083001e0f3406c8214820f003c01f81f3083a17b42ec85d7008613b402c808e81db118422e8209027630342c2804281b3003c2d28225046a)))) (q (q (ReplayFast.packedGroup 6 0x42fa00fc00f06a22e5c00f8023064501f600781c900f901ee04980718262055a036c00f026501a62d186bb045611b201cc069007201b400480e680db00e40588047079a07c2034c027007100fe2d2800f00d900e601f8069007101be2b280be80db02dc2b980ac80d7114c33d406981020a1c1618262807f00fc01c405580aa16440dc859f00b2101c06d825480ab164402a82a3080e046202ec3d91e1100e601c82e480ab06dc2cf815480a30ddc087401f803e047a006c00d00d1013600182d0809702c40048096808b012c01bc0d102b10046340904c8007000c1a584150022168c8d4806f0052004c04840038032000c05e82cf17a200a409d400390f2482414e8045059e177402880030b2a09e4014829b06560bbc176805d099e00dc02a862507aa01b402680d106da113c035812880db21e4904829d04f20cac02880290519015601b887924120a74167860d00e20ecc026828c800748242ee82cf10f20a7403d829b0dce0c540288029051a069443c9209053a00dc2ee805500da000c14b827880f702c42ee805100f6240409d407b80f61774028815d174602c40e182cf2412089c8d480b9089e044c03c808b0b3a0882045c20b0162053c2548b5517a62c0c0e6815280d7449c1e4405d8bba014443c9209053a0b3c37686eb035e09ec38182790b2a022c01b800b00f6045c0e0824d04ae01ac2a6887924120a74022817f051a02bc0a8806d0855014616784f901fa1baa008c01100a60d3a008c4150b260d2c43c9209053a0b3c2ee8147034a1c040b1801100ba169c02884f3016501760b180110bba21e490482cf0b260d2c0a381a50e020a74062816502960174059c6ed035e03840bf8545051a02cc06e41658b260e7c1f887ee82c721e4904829d0bba164c1a58147034a1c0c029827882c302c408d415980420c8a0aac2a30ba1043e0878025157d054e81b80251f9905462f180550cbd052e3ba8374828b003c0a241498042057c191412982520516825801b1e1504a6007812882270d441a5834d0289030619680c081b715cc3608118815b1a4c5f880ac816f09242d286c9085e158c1238692814b029c0524085814e02147d340a780920c42044c2c7057e11f2024c0490086044a024c11300920224053404985b21cbc8d48ba308fa04ac21980d5049e0a2c221804901b5021e05b808682270c8c068c0b10012011a020c041008502462ca812b0726024406840e38862126c03b40db81b6038c5ee82a70225051e02a917282230c943c48a9e81bf02dc06f401582de005415c802881fb044422f8461048203f20a2c15d0952113c0a7887e812306d4045847d0e060de203bc07708b900fe01f8042807b00f4048414185ea2cd4439413b86f6046e342811a8107006c78640558b460154058813a80ab050402a80828283168c09dc1290b461a1409bc68120b504ce8268681209504a6834868920b1047e010801d803a3f4208dc68920d1045600483648217006c07940f582163d4202ac009025900660588055003203ce07980f482270aac0c540df8b2e021a065c5dd0f9d02d600580de8163006405a80190162032a087c02717e503ae075880882171a0c7aa40fb86be130426340bf8ae603ea029c00b04ee02fc02941058512058a081c00b0b2201fc13781bc820320bc08a40fb801e141207bc45f0482028a05dc0bb001e03dc0e4845e81ef090407b40b186a2003c05840f7981a028a07acf5d0d0e3d6a079c68106dd03be01a800b03e5039e00780e581ca432434390c681cb1a0434190ca81632e5c05840878396021c0ec40e18dda05fc08940b7800202da06fc09b03190346045818c818b004423d87bc80a7165c1fb820b00f617e48d28053038d02fe05f80e680d300d41f98068817f0fdc0a34023804e008c1ef4051817e0142058c01f0161030e39a83b480a3004402840bf87e20ea429940b1804e0e5a056c00f04f9028e00785f6810304ac0c0407d801e1422037c35101bd018604b9020802b05bc00a40298052010a023c04702890146081817d00b9011e021801f00a1010e0218047002a03fa023c015012d010e041801580c200540518015062202b400a80430b460c2c186404380c2005405891a9015a1cbc02180bf02920d040f382eb0bba0c3414584331212047c223807d0e82126c36f805b00de19e41fa861e8087018400a80ad01621cbc06880c301c2031400d804301023b4a021c0c5008603bc023828b227e05047b540818bba46a426f808080873d8c076804281873da40618f8881c33d940618f8481a313d40fa807d1ec503160078f871ece030e14580ee810303bc166808104ce067c14840bf831e0182058c015062200540568061069e1cbc099830c815b018400a8025014f003c16a40a3869e0c4204ec1d50422040203ec30b0b0a030c08f401580420052023d1a909be03d200ac061002a168c185800f003a05d201dc0e504bd0056030800f00fa430c030809d00fa007407b8015021e011c0078feb01da035485c82651e66125c01d409d80fa00540238061001e0074051809d0812430a051c00f01f63faa04ec061021e003c397821b18ca1f648778feb0516111c053810080fb00540628060802b028c0308047069e1cbc03e800f002a3cca03ed1a906a6003c058801d00fa3f9c83d830b0866242408f844703ce) (ReplayFast.packedGroup 6 0x3b400982830022010c0908231002d004e0098283002200ca009c28704ba137c0008013024e000c0768017867e005c07940138506000c008804302420a1c076859f0025005600a8003005a167c0b44015805a0a0c008804302be003c001802d0506004402181210b3e03b414380130b02099c072401381f6016c0018001002606fc00a83a30b9e01bc225845704ea01ea00ac00f04020ebc22484550aca00f421c401380b201ac2ea40118006167c000800f0b2206e402c80fb00aa0464027845304020eba001c003003201b400880150026165c03f827304de000c007803101c9004600c800f0006005401980110289005601a80150006003c0158023218603c4000800f217a063c01790ad03ce0182011c00f00060004011800f006a000c0228043005e0392022c02b001e00540018351172e041c0f38045057208dc16e90b90d0e42ea022d0ab05ba3caa015c00f006a0054001800106a2424402280a7172e3c74083802b002e3f82022c00f212a01cc0218687005e425a01ac003005b006403640158072003c0018346801346a40958ba30101000e001802c800b009419f400382be0014004800301de025c18c8001051603541318265055e0c5c00d8f22800b001400c8003006a1a040af9046800b011400c8003006a00540048323042e102c340904705ca00e40c28001001e004c2cb80df000a076c23a814100fe2d44075868d169d011600c8035008a0004023c68120c9011601a86810012005400c809720c204747864037816204a201ac019025100560018015006a00dc00c803320cd00de01a8003002a1a0400c8033025100d600181ec802b07b405880130b2e00543408687025200d487240158026165c058906721c61a0c01a90e68013002404b8015016200e41068597002600e41b18035825601fc1398031a352020200ac003007241d401c8062801300e40018009002a018c001800902de00ca00ac16f007200cc83a40098012009c0ac40098072057c08a90348007005401c800300363c52001c0150032000c094868120c1000e00a80030012025c0158031031e00940d6403183ce006c79c402f8256002c00091a9043e2e8c04d847d016a06242c081a507c900ae145803a802b000c015801506a22e5c0108084802b025c017803902160054018801b046500c60f3801b1e7900be01381288057000c0048097005e00c4013802b06d900c6340801b01e6005479f402f87220f6404f82e90d02198c1b38f58805b0084053402b831e0bda001c0090005007600d8f0880130d440108b97014d000e00180970012009c006c18f05c9002600a801b000203d2001c0010072000c00d8f168007025c0008009003a000c00d8f488007000c006401d8002006c79d400d8002006c7a740038722000c1458263055e00343c18799013900363e6866303be2af2004c01900020db4831905d05d2006c02e40038002006c0128eec8003000c000810a800f01f4092400381ce00060038593027a00ac0168415006a00bc000825f050a0cf4118800300a20022001c02b020d00060038593082a04f4015802d006a000c08083510002053400e8047001a00c200ec001003a001c2c98415027a00ac0168035000604040048045001a001c1a88001029a00c646b800f0199000600e8001000e164c20a813d005600b401a802f055246e4246800f020e169c00483610752038c028401d800e00ac0194001800e00ac0198049003a001c2c98415027a00ac0168035005e021c24685dd000600e400785a7018200dc33b85bb01c601dc038803109de150c187800108e20dc2024c0070056041c0198009801201b200ec0070b261054001848d001e168c33a86450c86038c03b805301460a5400280a90092034401b801c80a7000c0038593027a00ac016848d0cea038c03884150c8619142d180530bba003c2b184ef0dca11c402b80190265015e00384150b460d440a68593006e000406183708003000404a40538c82137a01ac5dd05920afc38182ed06d61b9c1988620805f001c015802f0067057c0214031801e00c414a80a3085202a400240318aca0ab2017c0070b2604f40158279005a016c246806701c61774003859307e219e41028622805b0cac19691a9020a09e4033402b800e014c0038013082a0d44015802c800f001c0178007016204a400380b1001e004400380b10d02020a017d1a901f100b68d48090800f041c00480932352001c03484de800f010c1a880af000e0cdc050802d033a05c4084402d800646a40218007043a110c01a831c800f02bc2d191a900860ae406c81930bba000c2f88039001e0d44118826704ca1d04131805b055e46e413882a70552068408380c902020844277823b06f207ac01a82990762001c269817900ae199c1ff867d0efe1e04047823d0ffa206488580c7039e08cc088802d016600cc018802f126900b608680b7017200b44998963129e06c435484b306020a02016c02d015616dc7df40b98ab62aaa059c355016618dc83940b7917623dc44788f50362050a059c13f06aa0ca431c9072815f010c2ee8351043202bc10e822b04cd02be1a885dd04320c2c8d480030086068c0978267006a08fa034c5a301960d440a68003015e03a4021803500d102be00c8093801e04a434080832099022e00c82e4810311f405a40238706)) (q (ReplayFast.packedGroup 4 0x16941a6812d00f2000400580cf013216940958287051602b4003809b007e158c2c0800504d604e41a282730332062200ac00d020e004c00a8001025a0224131401582b6000e0018021014900360838013001a2e5a009c10702c20004008c0b1026e00da007c11b00020dea006c5870b06001c1438168800f04ac0698273010100168d48122800704d4000c0190126000400185a3061601340028001009a039a000c00d050e000c2d1830b00e20044020804304560004003910080030044021835102e20044019800306a2168c8b9801100861aec0d48041061600042cc80f715f60bfc267823107fa099400780f7099e02340bb878315ae0f0c00d80251dd5003e00780ff02ee1e0c56b83c300c9004600880030b460c2c00682870506098402f80d7002608c404c80ba802728fc0014011801a0a1c001828304e628fc02d400d8006168c0b4400380060034131825f0022167c0b34011802a022c0258129000200340088013012e00ec02340138116003413182c70e82040c0014011802a022c0258022801b007c00980110019004e00b80150022007c009801b1e09004e008801f06da000400a8013012e008c0f3801c8047005401c801b1e05007e0138014802f006400a80110291004e00185910022002c03f827302060a2400f40118006) (q (ReplayFast.packedGroup 1 0x4014400382de00040018005000e006403a4007800a02c408d80010022001600080290b2e000401480090259000e0068003002a003408380130002) (ReplayFast.packedGroup 0 0xc800f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34561 : (runProg 6 (evenMask 217) (s34561,get4 s34561 0) p34561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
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
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 10] [15] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 10] [63] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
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
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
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
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h68 h70 h73 h89 h122 h123
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u6 := (R u70 Z247 70)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s34561 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R Z7396 u122 122),(R u65 Z20 65)⟩,⟨(R u70 Z1133 70),Z5223,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1989,Z5762,Z1989,Z1989⟩,⟨(R (R Z2759 u50 50) u53 53),Z6426,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z320,Z4676,Z7659,Z320⟩,⟨Z1385,Z5342,Z1385,Z1385⟩,⟨Z2184,Z5859,Z2184,Z2184⟩,⟨(R u57 (R u49 Z2895 49) 57),Z6606,(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨Z646,Z4875,Z646,Z646⟩,⟨(R u32 Z1579 32),Z5487,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2344,Z6104,Z2344,Z2344⟩,⟨Z3192,(R (R Z6804 u68 68) u123 123),Z3192,Z3192⟩⟩,⟨⟨Z923,Z5059,Z923,Z923⟩,⟨Z1799,Z5634,Z1799,Z1799⟩,⟨(R u113 Z2507 113),Z6268,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3491,(R Z7104 u122 122),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3827,Z7535,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1184,Z5255,Z1184,Z1184⟩,⟨Z2019,Z5788,Z2019,Z2019⟩,⟨Z2782,Z6464,Z2782,Z2782⟩⟩,⟨⟨(R u70 Z382 70),Z4758,(R Z7752 u123 123),(R u70 Z382 70)⟩,⟨(R u96 Z1445 96),Z5376,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2228,Z5882,Z2228,Z2228⟩,⟨(R Z2972 u50 50),Z6656,(R Z2972 u50 50),(R Z2972 u50 50)⟩⟩,⟨⟨(R Z693 u6 6),Z4923,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u32 Z1629 32),Z5526,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2385 112),Z6140,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3262 u123 123),(R Z6842 u68 68),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5078,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1846,Z5684,Z1846,Z1846⟩,⟨(R u113 Z2613 113),Z6310,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3533,(R Z7150 u123 123),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3868,Z7589,(R u65 Z233 65)⟩,⟨(R u32 Z1215 32),Z5280,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2047 48),Z5811,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2818,Z6534,Z2818,Z2818⟩⟩,⟨⟨(R Z506 u73 73),Z4795,(R Z7789 u123 123),(R Z506 u73 73)⟩,⟨Z1502,Z5407,Z1502,Z1502⟩,⟨(R u112 Z2274 112),(R Z5970 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3101 u122 122) u123 123),(R Z6696 u123 123),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨Z740,Z4971,Z740,Z740⟩,⟨(R u96 Z1654 96),Z5556,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),Z6176,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3333,(R Z6864 u68 68),Z3333,Z3333⟩⟩,⟨⟨Z1037,Z5133,Z1037,Z1037⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5714,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2666,Z6346,Z2666,Z2666⟩,⟨Z3632,Z7298,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u70 Z291 70),Z4148,(R Z7621 u123 123),(R u70 Z291 70)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5307,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5833,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2837,Z6570,Z2837,Z2837⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4850,(R Z7832 u123 123),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1534 32),Z5436,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2319,(R Z6002 u68 68),Z2319,Z2319⟩,⟨Z3147,(R Z6765 u68 68),Z3147,Z3147⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5016,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1751,Z5575,Z1751,Z1751⟩,⟨(R u112 Z2472 112),(R Z6224 u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3436,Z7055,Z3436,Z3436⟩⟩,⟨⟨(R Z1089 u81 81),Z5173,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1951,Z5743,Z1951,Z1951⟩,⟨(R u113 Z2714 113),Z6386,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3670,Z7353,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3794,(R Z7420 u122 122),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1139,Z5229,Z1139,Z1139⟩,⟨Z1993,Z5774,Z1993,Z1993⟩,⟨Z2769,Z6434,Z2769,Z2769⟩⟩,⟨⟨Z342,Z4733,(R Z7680 u123 123),Z342⟩,⟨(R u89 Z1398 89),Z5359,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R Z2188 u122 122),Z5863,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 (R u49 Z2907 49) 57),Z6616,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z659,Z4882,Z659,Z659⟩,⟨(R u96 Z1599 96),Z5496,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),Z6112,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3208,(R Z6813 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R Z930 u81 81),Z5063,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1814 u67 67),Z5647,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u113 Z2516 113),Z6278,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3500,Z7110,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u3 Z113 3),Z3831,(R Z7544 u123 123),(R u3 Z113 3)⟩,⟨Z1190,Z5260,Z1190,Z1190⟩,⟨Z2024,Z5797,Z2024,Z2024⟩,⟨Z2786,Z6472,Z2786,Z2786⟩⟩,⟨⟨Z471,Z4763,(R (R Z7766 u122 122) u123 123),Z471⟩,⟨(R u96 Z1452 96),Z5380,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2239 u123 123),Z5934,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3006,(R Z6664 u122 122),Z3006,Z3006⟩⟩,⟨⟨(R u70 Z702 70),Z4932,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u32 Z1642 32),Z5533,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),Z6148,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6846 u68 68) u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z989,Z5100,Z989,Z989⟩,⟨Z1856,Z5694,Z1856,Z1856⟩,⟨Z2628,Z6318,Z2628,Z2628⟩,⟨Z3572,(R Z7156 u123 123),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3876,Z7598,(R u70 Z275 70)⟩,⟨(R u32 Z1221 32),Z5287,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2061 112),Z5815,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2822,Z6542,Z2822,Z2822⟩⟩,⟨⟨(R u3 Z517 3),Z4807,(R Z7795 u122 122),(R u3 Z517 3)⟩,⟨Z1508,Z5411,Z1508,Z1508⟩,⟨(R u112 Z2281 112),(R Z5980 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u57 Z3106 57),(R Z6706 u122 122),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z746,Z4984,Z746,Z746⟩,⟨(R u96 Z1658 96),Z5560,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2435 112),Z6194,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3340,(R Z6869 u68 68),Z3340,Z3340⟩⟩,⟨⟨(R Z1041 u68 68),Z5140,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1912,Z5726,Z1912,Z1912⟩,⟨Z2672,Z6354,Z2672,Z2672⟩,⟨Z3641,(R Z7317 u122 122),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u70 Z295 70),Z4236,(R (R Z7630 u122 122) u123 123),(R u70 Z295 70)⟩,⟨Z1327,Z5312,Z1327,Z1327⟩,⟨Z2146,Z5837,Z2146,Z2146⟩,⟨Z2841,Z6578,Z2841,Z2841⟩⟩,⟨⟨Z588,Z4857,(R (R Z7852 u122 122) u123 123),Z588⟩,⟨(R u96 Z1548 96),Z5459,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2329,(R Z6008 u68 68),Z2329,Z2329⟩,⟨(R Z3154 u121 121),(R Z6770 u68 68),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5025,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1755,Z5581,Z1755,Z1755⟩,⟨(R u112 Z2476 112),Z6232,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3447,Z7060,Z3447,Z3447⟩⟩,⟨⟨(R Z1094 u81 81),Z5185,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1956,Z5747,Z1956,Z1956⟩,⟨(R u113 Z2724 113),Z6398,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3680,(R Z7367 u122 122),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3813,(R Z7459 u123 123),(R u65 Z70 65)⟩,⟨Z1148,Z5234,Z1148,Z1148⟩,⟨Z2004,Z5778,Z2004,Z2004⟩,⟨Z2774,(R Z6444 u123 123),Z2774,Z2774⟩⟩,⟨⟨(R Z349 u67 67),Z4742,Z7736,(R Z349 u67 67)⟩,⟨(R u32 Z1420 32),Z5368,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2205,Z5867,Z2205,Z2205⟩,⟨(R u57 Z2950 57),Z6626,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z666 u73 73),Z4901,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1603 96),Z5504,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),Z6120,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3226,(R Z6820 u68 68),Z3226,Z3226⟩⟩,⟨⟨(R Z934 u81 81),Z5067,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1821,Z5658,Z1821,Z1821⟩,⟨(R u113 Z2552 113),(R Z6286 u123 123),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3514,Z7114,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z160,Z3854,(R Z7565 u122 122),Z160⟩,⟨Z1197,Z5264,Z1197,Z1197⟩,⟨Z2028,Z5801,Z2028,Z2028⟩,⟨Z2797,(R Z6481 u122 122),Z2797,Z2797⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4773,(R Z7774 u123 123),(R (R Z483 u2 2) u9 9)⟩,⟨Z1480,Z5388,Z1480,Z1480⟩,⟨(R u48 Z2253 48),(R Z5958 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3018,Z6672,Z3018,Z3018⟩⟩,⟨⟨(R u70 Z715 70),Z4940,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u96 Z1646 96),Z5540,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),Z6156,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6853 u68 68) u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1005,Z5111,Z1005,Z1005⟩,⟨(R Z1867 u68 68),Z5701,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2648,Z6330,Z2648,Z2648⟩,⟨Z3595,(R Z7171 u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3880,(R Z7609 u122 122),(R u70 Z282 70)⟩,⟨(R u96 Z1238 96),Z5293,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2071 112),Z5825,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2829,Z6552,Z2829,Z2829⟩⟩,⟨⟨(R u3 Z530 3),Z4818,(R (R Z7815 u122 122) u123 123),(R u3 Z530 3)⟩,⟨Z1512,Z5415,Z1512,Z1512⟩,⟨Z2300,(R Z5992 u68 68),Z2300,Z2300⟩,⟨(R u57 Z3112 57),(R Z6735 u68 68),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z761,Z4996,Z761,Z761⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5564,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2457 48),Z6204,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3394,(R (R Z6875 u68 68) u122 122),Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5145,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1922,Z5731,Z1922,Z1922⟩,⟨Z2676,Z6366,Z2676,Z2676⟩,⟨Z3654,Z7323,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u70 Z299 70),Z4560,Z7645,(R u70 Z299 70)⟩,⟨(R u89 Z1336 89),Z5330,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2159,Z5849,Z2159,Z2159⟩,⟨Z2866,Z6588,Z2866,Z2866⟩⟩,⟨⟨(R Z616 u68 68),Z4862,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1558 96),Z5477,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2335,(R Z6016 u68 68),Z2335,Z2335⟩,⟨Z3163,(R (R Z6776 u68 68) u122 122),Z3163,Z3163⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5043,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1761,Z5585,Z1761,Z1761⟩,⟨(R u112 Z2480 112),Z6246,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3455,Z7075,Z3455,Z3455⟩⟩,⟨⟨Z1104,Z5196,Z1104,Z1104⟩,⟨Z1962,Z5751,Z1962,Z1962⟩,⟨Z2734,Z6410,Z2734,Z2734⟩,⟨Z3733,(R Z7375 u123 123),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3820,Z7493,(R u3 (R u1 Z91 1) 3)⟩,⟨Z1167,Z5242,Z1167,Z1167⟩,⟨Z2014,Z5784,Z2014,Z2014⟩,⟨Z2778,Z6456,Z2778,Z2778⟩⟩,⟨⟨(R Z374 u6 6),Z4746,Z7747,(R Z374 u6 6)⟩,⟨(R u32 Z1431 32),Z5372,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2217,Z5871,Z2217,Z2217⟩,⟨Z2958,Z6640,Z2958,Z2958⟩⟩,⟨⟨Z671,Z4910,Z671,Z671⟩,⟨(R u96 Z1607 96),Z5511,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),Z6132,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3235,(R (R Z6826 u68 68) u122 122),Z3235,Z3235⟩⟩,⟨⟨Z967,Z5071,Z967,Z967⟩,⟨Z1839,Z5671,Z1839,Z1839⟩,⟨(R Z2574 u122 122),Z6298,(R Z2574 u122 122),(R Z2574 u122 122)⟩,⟨Z3524,(R Z7135 u123 123),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3861,Z7571,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u32 Z1203 32),Z5269,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2039 48),Z5807,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6486 u123 123),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z500,Z4782,(R Z7785 u123 123),Z500⟩,⟨(R Z1489 u25 25),Z5394,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2260 48),(R Z5965 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3056,Z6686,Z3056,Z3056⟩⟩,⟨⟨Z736,Z4946,Z736,Z736⟩,⟨(R u96 Z1650 96),Z5548,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),(R Z6164 u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3322,(R Z6857 u68 68),Z3322,Z3322⟩⟩,⟨⟨Z1019,Z5124,Z1019,Z1019⟩,⟨Z1871,Z5707,Z1871,Z1871⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6338 u122 122),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3617,(R Z7224 u122 122),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u70 Z286 70),Z3885,(R Z7615 u122 122),(R u70 Z286 70)⟩,⟨(R u96 Z1245 96),Z5303,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2083,Z5829,Z2083,Z2083⟩,⟨Z2833,(R Z6560 u122 122),Z2833,Z2833⟩⟩,⟨⟨Z557,Z4831,(R Z7821 u123 123),Z557⟩,⟨(R u32 Z1523 32),Z5423,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2313,(R Z5996 u68 68),Z2313,Z2313⟩,⟨Z3121,(R (R Z6745 u68 68) u122 122),Z3121,Z3121⟩⟩,⟨⟨Z774,Z5002,Z774,Z774⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5571,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2465 48),Z6212,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3420,(R (R Z6879 u68 68) u123 123),Z3420,Z3420⟩⟩,⟨⟨Z1076,Z5152,Z1076,Z1076⟩,⟨Z1930,Z5739,Z1930,Z1930⟩,⟨Z2680,Z6376,Z2680,Z2680⟩,⟨Z3661,Z7331,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z309,Z4620,Z7651,Z309⟩,⟨(R Z1359 u122 122),Z5336,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2171,Z5855,Z2171,Z2171⟩,⟨Z2882,(R Z6596 u123 123),Z2882,Z2882⟩⟩,⟨⟨Z622,Z4867,Z622,Z622⟩,⟨(R u32 Z1574 32),Z5482,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2340,(R (R Z6024 u68 68) u123 123),Z2340,Z2340⟩,⟨Z3180,(R (R Z6790 u68 68) u122 122),Z3180,Z3180⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5054,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1770,Z5608,Z1770,Z1770⟩,⟨(R u112 Z2484 112),Z6258,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3463,(R Z7093 u123 123),Z3463,Z3463⟩⟩,⟨⟨Z1125,Z5203,Z1125,Z1125⟩,⟨(R u70 Z1970 70),Z5757,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2754,Z6418,Z2754,Z2754⟩,⟨Z3758,(R Z7386 u123 123),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R Z7397 u123 123),(R u65 Z23 65)⟩,⟨Z1134,Z5224,Z1134,Z1134⟩,⟨Z1990,Z5764,Z1990,Z1990⟩,⟨Z2763,Z6428,Z2763,Z2763⟩⟩,⟨⟨Z335,Z4708,Z7660,Z335⟩,⟨(R u89 Z1388 89),Z5345,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2185 u122 122),Z5860,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 (R u49 Z2898 49) 57),Z6608,(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨Z647,Z4877,Z647,Z647⟩,⟨(R u32 Z1580 32),Z5488,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2345,Z6106,Z2345,Z2345⟩,⟨Z3193,(R Z6806 u68 68),Z3193,Z3193⟩⟩,⟨⟨Z924,Z5060,Z924,Z924⟩,⟨Z1808,Z5635,Z1808,Z1808⟩,⟨(R u113 Z2509 113),Z6270,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3495,(R Z7105 u123 123),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3828,(R Z7536 u122 122),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1185,Z5257,Z1185,Z1185⟩,⟨Z2020,Z5792,Z2020,Z2020⟩,⟨Z2783,Z6466,Z2783,Z2783⟩⟩,⟨⟨(R u70 Z383 70),Z4759,(R Z7760 u122 122),(R u70 Z383 70)⟩,⟨(R u96 Z1446 96),Z5377,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2230,Z5883,Z2230,Z2230⟩,⟨(R u57 Z3000 57),Z6658,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z694,Z4926,Z694,Z694⟩,⟨(R u32 Z1632 32),Z5528,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2386 112),Z6142,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3264,(R Z6843 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5083,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1847,Z5686,Z1847,Z1847⟩,⟨(R u113 Z2614 113),Z6312,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3534,Z7153,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3873,Z7590,(R u65 Z237 65)⟩,⟨(R u32 Z1216 32),Z5283,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2048 48),Z5812,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2819,Z6536,Z2819,Z2819⟩⟩,⟨⟨(R Z507 u73 73),Z4796,(R Z7792 u123 123),(R Z507 u73 73)⟩,⟨(R u89 Z1503 89),Z5408,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2275 112),(R Z5974 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3103 u123 123),Z6698,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z741,Z4973,Z741,Z741⟩,⟨(R u96 Z1655 96),Z5557,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),Z6184,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3335,(R Z6865 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R Z1038 u68 68),Z5137,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5720,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2667,Z6348,Z2667,Z2667⟩,⟨Z3633,(R Z7304 u122 122),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u70 Z292 70),Z4172,Z7623,(R u70 Z292 70)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5308,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2136,Z5834,Z2136,Z2136⟩,⟨Z2838,Z6572,Z2838,Z2838⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4851,(R (R Z7849 u122 122) u123 123),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1535 32),Z5441,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2326,(R Z6003 u68 68),Z2326,Z2326⟩,⟨Z3151,(R Z6766 u68 68),Z3151,Z3151⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5018,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1752,Z5576,Z1752,Z1752⟩,⟨(R u112 Z2473 112),(R Z6226 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3437,Z7056,Z3437,Z3437⟩⟩,⟨⟨(R Z1090 u81 81),Z5178,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1953,Z5744,Z1953,Z1953⟩,⟨(R u113 Z2718 113),Z6388,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3672,Z7358,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3795,(R Z7421 u123 123),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1140 70),Z5230,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1996,Z5775,Z1996,Z1996⟩,⟨Z2770,Z6436,Z2770,Z2770⟩⟩,⟨⟨Z346,Z4736,(R (R Z7685 u122 122) u123 123),Z346⟩,⟨(R u89 Z1400 89),Z5360,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2189,Z5864,Z2189,Z2189⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z6620 u122 122),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z660,Z4888,Z660,Z660⟩,⟨(R u96 Z1600 96),Z5499,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),Z6114,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3210 u122 122),(R (R Z6815 u68 68) u122 122),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨(R Z931 u81 81),Z5064,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1815 u67 67),Z5648,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6280,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3501,Z7111,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3832,(R Z7549 u122 122),(R u3 Z146 3)⟩,⟨Z1193,Z5261,Z1193,Z1193⟩,⟨Z2025,Z5798,Z2025,Z2025⟩,⟨Z2787,Z6476,Z2787,Z2787⟩⟩,⟨⟨Z472,Z4766,Z7770,Z472⟩,⟨(R u96 Z1456 96),Z5381,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2240 u123 123),(R Z5942 u122 122),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3009,(R Z6666 u123 123),Z3009,Z3009⟩⟩,⟨⟨(R u70 Z705 70),Z4933,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u96 Z1643 96),Z5534,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),Z6150,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6848 u68 68),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z992,Z5104,Z992,Z992⟩,⟨Z1858,Z5695,Z1858,Z1858⟩,⟨Z2645,Z6320,Z2645,Z2645⟩,⟨Z3579,(R Z7164 u122 122),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3877,(R Z7602 u122 122),(R u70 Z276 70)⟩,⟨(R u96 Z1229 96),Z5288,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2064 112),Z5816,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2823,Z6544,Z2823,Z2823⟩⟩,⟨⟨Z518,Z4808,(R Z7796 u123 123),Z518⟩,⟨(R u89 Z1509 89),Z5412,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2285 112),(R Z5982 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3108,(R Z6708 u122 122),Z3108,Z3108⟩⟩,⟨⟨Z747,Z4988,Z747,Z747⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5561,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2436 112),Z6196,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3341,(R (R Z6871 u68 68) u122 122),Z3341,Z3341⟩⟩,⟨⟨Z1042,Z5141,Z1042,Z1042⟩,⟨Z1918,Z5727,Z1918,Z1918⟩,⟨Z2673,Z6356,Z2673,Z2673⟩,⟨Z3644,(R Z7318 u123 123),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u70 Z296 70),Z4512,(R Z7631 u122 122),(R u70 Z296 70)⟩,⟨(R Z1330 u25 25),Z5313,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2150,Z5844,Z2150,Z2150⟩,⟨Z2853,Z6580,Z2853,Z2853⟩⟩,⟨⟨Z590,Z4858,Z590,Z590⟩,⟨(R u96 Z1549 96),Z5464,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2331,(R Z6010 u68 68),Z2331,Z2331⟩,⟨(R Z3156 u121 121),(R Z6771 u68 68),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5027,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1757,Z5582,Z1757,Z1757⟩,⟨(R u112 Z2477 112),Z6236,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3451,Z7063,Z3451,Z3451⟩⟩,⟨⟨Z1095,Z5186,Z1095,Z1095⟩,⟨(R u70 Z1957 70),Z5748,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u113 Z2725 113),Z6400,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3708,(R Z7368 u123 123),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3816,(R Z7471 u122 122),(R u65 Z71 65)⟩,⟨Z1160,Z5236,Z1160,Z1160⟩,⟨Z2007,Z5779,Z2007,Z2007⟩,⟨Z2775,Z6446,Z2775,Z2775⟩⟩,⟨⟨(R Z351 u67 67),Z4743,Z7737,(R Z351 u67 67)⟩,⟨(R u32 Z1424 32),Z5369,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2209,Z5868,Z2209,Z2209⟩,⟨(R u57 Z2952 57),Z6628,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z667 u73 73),Z4902,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1604 96),Z5505,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2362 48),Z6122,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3229,(R Z6822 u68 68),Z3229,Z3229⟩⟩,⟨⟨Z936,Z5068,Z936,Z936⟩,⟨Z1822,Z5659,Z1822,Z1822⟩,⟨(R u113 Z2554 113),(R Z6288 u123 123),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3517,(R Z7115 u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z161,Z3858,(R Z7566 u123 123),Z161⟩,⟨Z1198,Z5265,Z1198,Z1198⟩,⟨Z2029,Z5803,Z2029,Z2029⟩,⟨Z2807,(R Z6482 u122 122),Z2807,Z2807⟩⟩,⟨⟨Z497,Z4774,Z7775,Z497⟩,⟨Z1482,Z5389,Z1482,Z1482⟩,⟨(R u48 Z2254 48),(R Z5960 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3024 u51 51),Z6676,(R Z3024 u51 51),(R Z3024 u51 51)⟩⟩,⟨⟨Z720,Z4942,Z720,Z720⟩,⟨(R u96 Z1647 96),Z5541,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),(R Z6158 u122 122),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6854 u68 68) u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1015,Z5114,Z1015,Z1015⟩,⟨(R Z1868 u68 68),Z5702,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6332,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3613,(R Z7172 u123 123),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3881,(R Z7610 u123 123),(R u70 Z283 70)⟩,⟨(R u96 Z1241 96),Z5298,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2073 112),Z5826,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2830,Z6554,Z2830,Z2830⟩⟩,⟨⟨Z531,Z4821,(R Z7816 u122 122),Z531⟩,⟨Z1516,Z5416,Z1516,Z1516⟩,⟨Z2310,(R Z5993 u68 68),Z2310,Z2310⟩,⟨Z3115,(R Z6736 u68 68),Z3115,Z3115⟩⟩,⟨⟨Z771,Z4998,Z771,Z771⟩,⟨Z1712,Z5565,Z1712,Z1712⟩,⟨(R u48 Z2458 48),Z6206,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3395,(R (R Z6876 u68 68) u123 123),Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5146,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1923,Z5732,Z1923,Z1923⟩,⟨Z2677,Z6368,Z2677,Z2677⟩,⟨Z3656,Z7325,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z300,Z4572,Z7648,Z300⟩,⟨(R u89 Z1338 89),Z5331,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2164,Z5852,Z2164,Z2164⟩,⟨Z2867,(R Z6590 u122 122),Z2867,Z2867⟩⟩,⟨⟨(R Z617 u68 68),Z4863,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1559 96),Z5478,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2337,(R (R Z6018 u68 68) u122 122),Z2337,Z2337⟩,⟨Z3175,(R (R Z6777 u68 68) u123 123),Z3175,Z3175⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5046,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1762,Z5586,Z1762,Z1762⟩,⟨(R u112 Z2481 112),Z6248,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3456,(R Z7079 u122 122),Z3456,Z3456⟩⟩,⟨⟨(R Z1119 u6 6),Z5197,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u70 Z1963 70),Z5752,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2748,Z6412,Z2748,Z2748⟩,⟨Z3739,Z7378,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3821,Z7494,(R u3 (R u1 Z92 1) 3)⟩,⟨Z1175,Z5247,Z1175,Z1175⟩,⟨Z2015,Z5785,Z2015,Z2015⟩,⟨Z2779,Z6458,Z2779,Z2779⟩⟩,⟨⟨(R Z377 u6 6),Z4751,Z7749,(R Z377 u6 6)⟩,⟨(R u32 Z1432 32),Z5373,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2219,Z5872,Z2219,Z2219⟩,⟨Z2959,(R Z6644 u122 122),Z2959,Z2959⟩⟩,⟨⟨Z677,Z4911,Z677,Z677⟩,⟨(R u96 Z1608 96),Z5513,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),Z6134,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3258 u123 123),(R (R Z6827 u68 68) u123 123),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z969,Z5072,Z969,Z969⟩,⟨Z1843,Z5678,Z1843,Z1843⟩,⟨(R u113 Z2602 113),Z6300,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3525,(R Z7142 u122 122),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3863,Z7573,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u32 Z1206 32),Z5270,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2041 48),Z5808,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2811 u53 53),(R Z6488 u123 123),(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z501,Z4789,Z7786,Z501⟩,⟨(R u89 Z1497 89),Z5399,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2261 48),(R Z5966 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3067,Z6688,Z3067,Z3067⟩⟩,⟨⟨Z737,Z4956,Z737,Z737⟩,⟨(R u96 Z1651 96),Z5550,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2428 112),Z6168,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3326,(R Z6858 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z1022,Z5125,Z1022,Z1022⟩,⟨Z1873,Z5711,Z1873,Z1873⟩,⟨Z2660,(R Z6340 u122 122),Z2660,Z2660⟩,⟨Z3618,(R Z7225 u123 123),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3886,(R Z7616 u123 123),(R u70 Z287 70)⟩,⟨(R u96 Z1247 96),Z5304,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2110,Z5830,Z2110,Z2110⟩,⟨Z2834,(R Z6562 u123 123),Z2834,Z2834⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4837,Z7823,(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1531 32),Z5427,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2314,(R Z5998 u68 68),Z2314,Z2314⟩,⟨(R u57 Z3124 57),(R (R Z6746 u68 68) u123 123),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z775,Z5007,Z775,Z775⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5572,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2466 48),Z6216,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3432,(R (R (R Z6881 u68 68) u122 122) u123 123),Z3432,Z3432⟩⟩,⟨⟨Z1077,Z5160,Z1077,Z1077⟩,⟨Z1932,Z5740,Z1932,Z1932⟩,⟨(R u113 Z2708 113),Z6378,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3663,Z7334,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z310,Z4628,Z7656,Z310⟩,⟨Z1360,Z5337,Z1360,Z1360⟩,⟨Z2177,Z5856,Z2177,Z2177⟩,⟨Z2890,Z6598,Z2890,Z2890⟩⟩,⟨⟨Z628,Z4871,Z628,Z628⟩,⟨(R u32 Z1575 32),Z5483,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2341,(R Z6026 u68 68),Z2341,Z2341⟩,⟨Z3181,(R (R Z6791 u68 68) u123 123),Z3181,Z3181⟩⟩,⟨⟨Z920,Z5056,Z920,Z920⟩,⟨(R (R Z1786 u33 33) u51 51),Z5618,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z6260,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3465,Z7099,Z3465,Z3465⟩⟩,⟨⟨(R u70 Z1127 70),Z5205,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1971,Z5758,Z1971,Z1971⟩,⟨(R (R Z2755 u50 50) u53 53),Z6420,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3759,Z7387,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3764,Z7404,(R u65 Z30 65)⟩,⟨(R u70 Z1137 70),Z5225,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1991,Z5765,Z1991,Z1991⟩,⟨Z2764,Z6430,Z2764,Z2764⟩⟩,⟨⟨Z336,Z4720,Z7669,Z336⟩,⟨(R u89 Z1389 89),Z5353,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R Z2186 u122 122),Z5861,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 (R u49 Z2901 49) 57),Z6612,(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z654,Z4878,Z654,Z654⟩,⟨(R u32 Z1581 32),Z5490,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2349 48),Z6108,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3206 u122 122),(R Z6808 u68 68),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z925,Z5061,Z925,Z925⟩,⟨Z1812,Z5636,Z1812,Z1812⟩,⟨(R u113 Z2511 113),Z6272,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3496,Z7108,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3829,(R Z7537 u123 123),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1186,Z5258,Z1186,Z1186⟩,⟨Z2021,Z5794,Z2021,Z2021⟩,⟨Z2784,Z6468,Z2784,Z2784⟩⟩,⟨⟨(R Z404 u68 68),Z4760,(R Z7763 u122 122),(R Z404 u68 68)⟩,⟨(R u96 Z1450 96),Z5378,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2236 u123 123),Z5895,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z3002 57),Z6660,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z695 u6 6),Z4927,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1633 32),Z5529,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2387 112),Z6144,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6844 u68 68),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5091,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1850,Z5692,Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z6314,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3564,Z7154,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3874,(R Z7594 u122 122),(R u65 Z238 65)⟩,⟨(R u32 Z1218 32),Z5284,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2050 48),Z5813,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2820,Z6538,Z2820,Z2820⟩⟩,⟨⟨(R Z510 u73 73),Z4802,Z7793,(R Z510 u73 73)⟩,⟨(R u89 Z1504 89),Z5409,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2279 112),(R Z5976 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3104 u122 122),Z6700,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z742,Z4978,Z742,Z742⟩,⟨(R u96 Z1656 96),Z5558,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2433 112),Z6186,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3337,(R (R Z6866 u68 68) u122 122),Z3337,Z3337⟩⟩,⟨⟨(R Z1039 u68 68),Z5138,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1899,Z5723,Z1899,Z1899⟩,⟨Z2670,Z6350,Z2670,Z2670⟩,⟨Z3635,(R Z7305 u123 123),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4212,(R Z7625 u123 123),(R u70 Z293 70)⟩,⟨Z1307,Z5309,Z1307,Z1307⟩,⟨Z2144,Z5835,Z2144,Z2144⟩,⟨Z2839,Z6574,Z2839,Z2839⟩⟩,⟨⟨Z567,Z4852,(R Z7850 u122 122),Z567⟩,⟨(R u96 Z1546 96),Z5448,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2327,(R Z6004 u68 68),Z2327,Z2327⟩,⟨(R Z3152 u121 121),(R Z6767 u68 68),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5019,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1753,Z5577,Z1753,Z1753⟩,⟨(R u112 Z2474 112),(R Z6228 u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3439,Z7058,Z3439,Z3439⟩⟩,⟨⟨(R Z1091 u81 81),Z5183,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u70 Z1954 70),Z5745,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R u113 Z2719 113),(R Z6392 u122 122),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3675,Z7362,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3799,(R Z7450 u122 122),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1141 70),Z5231,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1997,Z5776,Z1997,Z1997⟩,⟨Z2772,(R Z6438 u122 122),Z2772,Z2772⟩⟩,⟨⟨(R Z347 u67 67),Z4740,(R Z7686 u122 122),(R Z347 u67 67)⟩,⟨(R Z1411 u123 123),Z5362,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2203,Z5865,Z2203,Z2203⟩,⟨(R u57 Z2947 57),(R Z6622 u123 123),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z664,Z4896,Z664,Z664⟩,⟨(R u96 Z1601 96),Z5501,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2359 48),Z6116,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3211,(R (R Z6816 u68 68) u123 123),Z3211,Z3211⟩⟩,⟨⟨(R Z932 u81 81),Z5065,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1817 u67 67),Z5649,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u113 Z2549 113),(R Z6282 u122 122),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3505,Z7112,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z158,Z3842,(R Z7550 u123 123),Z158⟩,⟨Z1195,Z5262,Z1195,Z1195⟩,⟨Z2026,Z5799,Z2026,Z2026⟩,⟨Z2795,Z6478,Z2795,Z2795⟩⟩,⟨⟨Z475,Z4767,Z7772,Z475⟩,⟨(R u96 Z1457 96),Z5386,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2241 u123 123),(R Z5943 u122 122),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 Z3011 57),(R Z6668 u123 123),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u70 Z706 70),Z4936,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u96 Z1644 96),Z5537,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),Z6152,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6849 u68 68),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z993,Z5105,Z993,Z993⟩,⟨Z1865,Z5696,Z1865,Z1865⟩,⟨Z2646,Z6324,Z2646,Z2646⟩,⟨Z3589,(R Z7165 u123 123),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3878,(R Z7603 u123 123),(R u70 Z277 70)⟩,⟨(R u96 Z1232 96),Z5290,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),Z5823,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2827,Z6546,Z2827,Z2827⟩⟩,⟨⟨Z519,Z4811,(R Z7800 u122 122),Z519⟩,⟨(R u89 Z1510 89),Z5413,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2286 112),(R Z5984 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3109,(R Z6712 u123 123),Z3109,Z3109⟩⟩,⟨⟨Z748,Z4989,Z748,Z748⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5562,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2437 112),Z6198,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3392,(R (R Z6872 u68 68) u123 123),Z3392,Z3392⟩⟩,⟨⟨Z1044,Z5143,Z1044,Z1044⟩,⟨Z1919,Z5728,Z1919,Z1919⟩,⟨Z2674,Z6362,Z2674,Z2674⟩,⟨Z3649,Z7320,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u70 Z297 70),Z4536,(R Z7632 u123 123),(R u70 Z297 70)⟩,⟨Z1333,Z5323,Z1333,Z1333⟩,⟨Z2153,Z5847,Z2153,Z2153⟩,⟨Z2864,Z6584,Z2864,Z2864⟩⟩,⟨⟨Z591,Z4860,Z591,Z591⟩,⟨(R u96 Z1556 96),Z5473,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2332,(R Z6012 u68 68),Z2332,Z2332⟩,⟨(R Z3157 u121 121),(R Z6774 u68 68),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5028,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1759,Z5583,Z1759,Z1759⟩,⟨(R u112 Z2478 112),Z6238,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3452,(R Z7065 u122 122),Z3452,Z3452⟩⟩,⟨⟨Z1099,Z5189,Z1099,Z1099⟩,⟨(R u70 Z1959 70),Z5749,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u113 Z2726 113),Z6402,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3710,Z7369,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3817,(R Z7472 u123 123),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1161,Z5237,Z1161,Z1161⟩,⟨Z2009,Z5780,Z2009,Z2009⟩,⟨Z2776,Z6448,Z2776,Z2776⟩⟩,⟨⟨(R Z352 u67 67),Z4744,(R Z7739 u123 123),(R Z352 u67 67)⟩,⟨(R u32 Z1426 32),Z5370,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2211,Z5869,Z2211,Z2211⟩,⟨(R u57 Z2953 57),Z6632,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z669 u73 73),Z4903,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1605 96),Z5506,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2363 48),Z6124,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3232,(R Z6823 u68 68),Z3232,Z3232⟩⟩,⟨⟨Z941,Z5069,Z941,Z941⟩,⟨Z1828,Z5668,Z1828,Z1828⟩,⟨(R u113 Z2555 113),Z6292,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3519,Z7130,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3859,Z7568,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1199,Z5266,Z1199,Z1199⟩,⟨(R u48 Z2035 48),Z5804,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6484 u122 122),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z498,Z4779,(R Z7779 u122 122),Z498⟩,⟨Z1486,Z5391,Z1486,Z1486⟩,⟨(R u48 Z2255 48),(R Z5962 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3054,(R Z6680 u122 122),Z3054,Z3054⟩⟩,⟨⟨Z724,Z4943,Z724,Z724⟩,⟨(R u96 Z1648 96),Z5543,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),(R Z6160 u122 122),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3318,(R Z6855 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z1016,Z5116,Z1016,Z1016⟩,⟨(R Z1869 u68 68),Z5704,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6334,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3614,Z7217,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u70 Z284 70),Z3883,Z7611,(R u70 Z284 70)⟩,⟨(R u96 Z1242 96),Z5299,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2074 112),Z5827,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2831,Z6556,Z2831,Z2831⟩⟩,⟨⟨Z545,Z4822,(R Z7817 u123 123),Z545⟩,⟨(R u32 Z1521 32),Z5417,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2311,(R Z5994 u68 68),Z2311,Z2311⟩,⟨(R u57 Z3117 57),(R Z6739 u68 68),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z772,Z4999,Z772,Z772⟩,⟨Z1723,Z5566,Z1723,Z1723⟩,⟨(R u48 Z2461 48),Z6208,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3397,(R Z6877 u68 68),Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5147,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1924,Z5733,Z1924,Z1924⟩,⟨Z2678,Z6370,Z2678,Z2678⟩,⟨Z3658,(R Z7329 u122 122),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4576,(R Z7649 u122 122),(R u3 Z305 3)⟩,⟨(R u89 Z1339 89),Z5332,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2167,Z5853,Z2167,Z2167⟩,⟨Z2869,(R Z6592 u122 122),Z2869,Z2869⟩⟩,⟨⟨Z618,Z4865,Z618,Z618⟩,⟨(R u96 Z1560 96),Z5479,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2338,(R (R Z6020 u68 68) u122 122),Z2338,Z2338⟩,⟨Z3176,(R Z6778 u68 68),Z3176,Z3176⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5051,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1763,Z5597,Z1763,Z1763⟩,⟨(R u112 Z2482 112),Z6254,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3460,Z7087,Z3460,Z3460⟩⟩,⟨⟨(R Z1121 u6 6),Z5198,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u70 Z1966 70),Z5753,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2749,Z6414,Z2749,Z2749⟩,⟨Z3741,(R Z7380 u122 122),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3824,(R Z7498 u122 122),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1180,Z5253,Z1180,Z1180⟩,⟨Z2016,Z5786,Z2016,Z2016⟩,⟨Z2780,Z6460,Z2780,Z2780⟩⟩,⟨⟨Z378,Z4753,Z7750,Z378⟩,⟨(R u96 Z1440 96),Z5374,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2224,(R Z5874 u68 68),Z2224,Z2224⟩,⟨Z2962,(R Z6648 u123 123),Z2962,Z2962⟩⟩,⟨⟨Z678,Z4916,Z678,Z678⟩,⟨(R u32 Z1627 32),Z5520,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2377 112),Z6136,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3260 u123 123),(R Z6839 u68 68),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z971,Z5075,Z971,Z971⟩,⟨Z1844,Z5679,Z1844,Z1844⟩,⟨(R u113 Z2604 113),Z6302,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3528,(R Z7143 u123 123),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3864,(R Z7575 u122 122),(R u65 Z231 65)⟩,⟨(R u32 Z1209 32),Z5272,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2044 48),Z5809,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6490,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z504,Z4790,Z7787,Z504⟩,⟨(R u89 Z1498 89),Z5404,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2269 112),(R Z5967 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3077,(R Z6692 u122 122),Z3077,Z3077⟩⟩,⟨⟨Z738,Z4957,Z738,Z738⟩,⟨(R u96 Z1652 96),Z5551,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),Z6170,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3328,(R (R Z6860 u68 68) u122 122),Z3328,Z3328⟩⟩,⟨⟨Z1028,Z5127,Z1028,Z1028⟩,⟨(R (R Z1892 u33 33) u53 53),Z5712,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2661,(R Z6342 u123 123),Z2661,Z2661⟩,⟨Z3619,Z7231,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4012,Z7618,(R u70 Z289 70)⟩,⟨(R u89 Z1281 89),Z5305,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5831,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2835,(R Z6564 u123 123),Z2835,Z2835⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4848,(R (R Z7830 u122 122) u123 123),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1532 32),Z5429,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2315,(R Z6000 u68 68),Z2315,Z2315⟩,⟨Z3133,(R Z6748 u68 68),Z3133,Z3133⟩⟩,⟨⟨Z777,Z5014,Z777,Z777⟩,⟨Z1749,Z5573,Z1749,Z1749⟩,⟨(R u48 Z2468 48),Z6220,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3433,(R (R Z6882 u68 68) u122 122),Z3433,Z3433⟩⟩,⟨⟨Z1082,Z5164,Z1082,Z1082⟩,⟨(R Z1948 u6 6),Z5741,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u113 Z2712 113),Z6380,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3665,Z7336,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4632,(R Z7657 u122 122),(R u3 Z318 3)⟩,⟨Z1380,Z5338,Z1380,Z1380⟩,⟨Z2180,Z5857,Z2180,Z2180⟩,⟨Z2891,Z6600,Z2891,Z2891⟩⟩,⟨⟨Z634,Z4872,Z634,Z634⟩,⟨(R u32 Z1576 32),Z5484,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2342,(R Z6028 u68 68),Z2342,Z2342⟩,⟨Z3182,(R Z6798 u68 68),Z3182,Z3182⟩⟩,⟨⟨Z921,Z5057,Z921,Z921⟩,⟨Z1796,Z5621,Z1796,Z1796⟩,⟨(R u112 Z2487 112),Z6262,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3488,Z7100,Z3488,Z3488⟩⟩,⟨⟨Z1128,Z5211,Z1128,Z1128⟩,⟨Z1977,Z5759,Z1977,Z1977⟩,⟨(R (R Z2756 u50 50) u53 53),Z6422,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3760,(R Z7390 u123 123),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3793,(R Z7408 u122 122),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R u70 Z1138 70),Z5227,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1992,Z5767,Z1992,Z1992⟩,⟨Z2768,Z6432,Z2768,Z2768⟩⟩,⟨⟨Z341,Z4732,(R Z7670 u122 122),Z341⟩,⟨(R u89 Z1397 89),Z5357,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2187 u122 122),Z5862,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 (R u49 Z2904 49) 57),Z6614,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z658,Z4879,Z658,Z658⟩,⟨(R u32 Z1582 32),Z5494,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),Z6110,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3207 u122 122),(R Z6810 u68 68),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z927,Z5062,Z927,Z927⟩,⟨(R Z1813 u67 67),Z5637,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u113 Z2513 113),Z6276,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3498,Z7109,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3830,(R Z7543 u122 122),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1187,Z5259,Z1187,Z1187⟩,⟨Z2022,Z5795,Z2022,Z2022⟩,⟨Z2785,Z6470,Z2785,Z2785⟩⟩,⟨⟨Z459,Z4762,(R Z7764 u123 123),Z459⟩,⟨(R u96 Z1451 96),Z5379,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2238 u123 123),Z5930,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3005,(R Z6662 u122 122),Z3005,Z3005⟩⟩,⟨⟨(R Z697 u6 6),Z4931,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u32 Z1636 32),Z5531,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),Z6146,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6845 u68 68) u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5097,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1852,Z5693,Z1852,Z1852⟩,⟨(R Z2626 u123 123),Z6316,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3566,(R Z7155 u122 122),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3875,(R Z7595 u123 123),(R u65 Z239 65)⟩,⟨(R u32 Z1219 32),Z5286,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2058 112),Z5814,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2821,Z6540,Z2821,Z2821⟩⟩,⟨⟨Z512,Z4804,(R (R Z7794 u122 122) u123 123),Z512⟩,⟨(R u89 Z1505 89),Z5410,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2280 112),(R Z5978 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3105,(R (R Z6704 u122 122) u123 123),Z3105,Z3105⟩⟩,⟨⟨Z743,Z4981,Z743,Z743⟩,⟨(R u96 Z1657 96),Z5559,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2434 112),Z6188,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3339,(R (R Z6867 u68 68) u123 123),Z3339,Z3339⟩⟩,⟨⟨(R Z1040 u68 68),Z5139,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1900,Z5724,Z1900,Z1900⟩,⟨Z2671,Z6352,Z2671,Z2671⟩,⟨Z3639,Z7312,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u70 Z294 70),Z4216,(R Z7628 u123 123),(R u70 Z294 70)⟩,⟨Z1325,Z5310,Z1325,Z1325⟩,⟨Z2145,Z5836,Z2145,Z2145⟩,⟨Z2840,Z6576,Z2840,Z2840⟩⟩,⟨⟨Z574,Z4854,(R Z7851 u123 123),Z574⟩,⟨(R u96 Z1547 96),Z5453,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2328,(R Z6006 u68 68),Z2328,Z2328⟩,⟨(R Z3153 u121 121),(R Z6769 u68 68),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5020,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1754,Z5580,Z1754,Z1754⟩,⟨(R u112 Z2475 112),Z6230,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3445,Z7059,Z3445,Z3445⟩⟩,⟨⟨(R Z1093 u81 81),Z5184,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1955,Z5746,Z1955,Z1955⟩,⟨(R u113 Z2720 113),(R Z6396 u123 123),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3677,Z7366,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3810,(R Z7458 u122 122),(R u65 Z69 65)⟩,⟨Z1143,Z5233,Z1143,Z1143⟩,⟨Z2002,Z5777,Z2002,Z2002⟩,⟨Z2773,(R Z6440 u122 122),Z2773,Z2773⟩⟩,⟨⟨(R Z348 u67 67),Z4741,(R Z7687 u123 123),(R Z348 u67 67)⟩,⟨(R u32 Z1419 32),Z5363,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2204,Z5866,Z2204,Z2204⟩,⟨(R u57 Z2949 57),(R Z6624 u123 123),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z665 u73 73),Z4900,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1602 96),Z5503,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2360 48),Z6118,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3222,(R Z6817 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R Z933 u81 81),Z5066,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1818,Z5652,Z1818,Z1818⟩,⟨(R u113 Z2551 113),(R Z6284 u122 122),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3510,Z7113,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z159,Z3852,(R (R Z7564 u122 122) u123 123),Z159⟩,⟨Z1196,Z5263,Z1196,Z1196⟩,⟨Z2027,Z5800,Z2027,Z2027⟩,⟨Z2796,Z6480,Z2796,Z2796⟩⟩,⟨⟨Z478,Z4768,(R Z7773 u122 122),Z478⟩,⟨Z1466,Z5387,Z1466,Z1466⟩,⟨(R u48 Z2248 48),Z5950,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u57 Z3012 57),Z6670,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z707,Z4939,Z707,Z707⟩,⟨(R u96 Z1645 96),Z5538,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),Z6154,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6851 u68 68),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z999,Z5110,Z999,Z999⟩,⟨(R Z1866 u68 68),Z5697,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2647,Z6328,Z2647,Z2647⟩,⟨Z3591,(R (R Z7170 u122 122) u123 123),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3879,Z7606,(R u70 Z281 70)⟩,⟨(R u96 Z1236 96),Z5291,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2070 112),Z5824,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2828,Z6548,Z2828,Z2828⟩⟩,⟨⟨Z522,Z4816,(R Z7801 u123 123),Z522⟩,⟨(R u89 Z1511 89),Z5414,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2295,(R Z5990 u68 68),Z2295,Z2295⟩,⟨(R u57 Z3111 57),(R Z6732 u68 68),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z749,Z4992,Z749,Z749⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5563,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2456 48),Z6200,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3393,(R Z6874 u68 68),Z3393,Z3393⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5144,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1920,Z5730,Z1920,Z1920⟩,⟨Z2675,Z6364,Z2675,Z2675⟩,⟨Z3653,Z7322,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u70 Z298 70),Z4556,Z7643,(R u70 Z298 70)⟩,⟨(R u89 Z1335 89),Z5324,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2156,Z5848,Z2156,Z2156⟩,⟨Z2865,Z6586,Z2865,Z2865⟩⟩,⟨⟨(R Z613 u68 68),Z4861,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R u96 Z1557 96),Z5476,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2333,(R Z6014 u68 68),Z2333,Z2333⟩,⟨Z3158,(R Z6775 u68 68),Z3158,Z3158⟩⟩,⟨⟨Z883,Z5030,Z883,Z883⟩,⟨Z1760,Z5584,Z1760,Z1760⟩,⟨(R u112 Z2479 112),Z6242,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3454,(R Z7066 u123 123),Z3454,Z3454⟩⟩,⟨⟨Z1102,Z5192,Z1102,Z1102⟩,⟨(R u70 Z1960 70),Z5750,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2731,Z6404,Z2731,Z2731⟩,⟨Z3716,(R Z7374 u122 122),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3818,(R (R Z7486 u122 122) u123 123),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1164,Z5240,Z1164,Z1164⟩,⟨Z2010,Z5783,Z2010,Z2010⟩,⟨Z2777,Z6454,Z2777,Z2777⟩⟩,⟨⟨Z353,Z4745,Z7740,Z353⟩,⟨(R u32 Z1430 32),Z5371,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2214,Z5870,Z2214,Z2214⟩,⟨(R u57 Z2956 57),Z6636,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z670 u73 73),Z4904,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1606 96),Z5508,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),Z6130,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3234,(R Z6824 u68 68),Z3234,Z3234⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5070,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1834,Z5669,Z1834,Z1834⟩,⟨(R u113 Z2558 113),Z6294,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3521,(R Z7134 u122 122),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3860,Z7569,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1200,Z5267,Z1200,Z1200⟩,⟨(R u48 Z2038 48),Z5805,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6485 u123 123),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z499,Z4780,(R Z7780 u123 123),Z499⟩,⟨(R Z1488 u25 25),Z5393,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u48 Z2259 48),(R Z5964 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3055,(R Z6684 u123 123),Z3055,Z3055⟩⟩,⟨⟨Z735,Z4945,Z735,Z735⟩,⟨(R u96 Z1649 96),Z5547,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),(R Z6162 u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3320,(R Z6856 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z1017,Z5117,Z1017,Z1017⟩,⟨(R Z1870 u68 68),Z5706,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6336,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3615,Z7220,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u70 Z285 70),Z3884,Z7614,(R u70 Z285 70)⟩,⟨(R u96 Z1244 96),Z5302,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2076 112),Z5828,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2832,(R Z6558 u122 122),Z2832,Z2832⟩⟩,⟨⟨Z548,Z4825,(R Z7820 u122 122),Z548⟩,⟨(R u32 Z1522 32),Z5422,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2312,(R Z5995 u68 68),Z2312,Z2312⟩,⟨(R u57 Z3118 57),(R Z6741 u68 68),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z773,Z5001,Z773,Z773⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5568,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2462 48),Z6210,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3399,(R (R Z6878 u68 68) u122 122),Z3399,Z3399⟩⟩,⟨⟨Z1070,Z5150,Z1070,Z1070⟩,⟨Z1927,Z5738,Z1927,Z1927⟩,⟨Z2679,Z6372,Z2679,Z2679⟩,⟨Z3660,(R Z7330 u123 123),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z308,Z4612,(R Z7650 u123 123),Z308⟩,⟨(R u89 Z1341 89),Z5334,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2169,Z5854,Z2169,Z2169⟩,⟨Z2878,(R Z6594 u123 123),Z2878,Z2878⟩⟩,⟨⟨Z621,Z4866,Z621,Z621⟩,⟨(R u32 Z1573 32),Z5480,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2339,(R (R Z6022 u68 68) u123 123),Z2339,Z2339⟩,⟨Z3177,(R Z6786 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5053,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1765,Z5603,Z1765,Z1765⟩,⟨(R u112 Z2483 112),Z6256,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3462,(R Z7092 u122 122),Z3462,Z3462⟩⟩,⟨⟨Z1122,Z5202,Z1122,Z1122⟩,⟨(R u70 Z1969 70),Z5754,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2750,Z6416,Z2750,Z2750⟩,⟨Z3756,(R Z7381 u123 123),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3825,(R Z7499 u123 123),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1181,Z5254,Z1181,Z1181⟩,⟨Z2018,Z5787,Z2018,Z2018⟩,⟨Z2781,Z6462,Z2781,Z2781⟩⟩,⟨⟨(R Z379 u6 6),Z4757,(R Z7751 u122 122),(R Z379 u6 6)⟩,⟨(R u96 Z1444 96),Z5375,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,(R Z5875 u68 68),Z2226,Z2226⟩,⟨Z2965,Z6652,Z2965,Z2965⟩⟩,⟨⟨(R Z692 u6 6),Z4921,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u32 Z1628 32),Z5524,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2378 112),Z6138,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3261,(R Z6841 u68 68),Z3261,Z3261⟩⟩,⟨⟨Z980,Z5077,Z980,Z980⟩,⟨Z1845,Z5681,Z1845,Z1845⟩,⟨(R u113 Z2605 113),Z6304,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3531,(R Z7149 u122 122),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3866,(R Z7576 u123 123),(R u65 Z232 65)⟩,⟨(R u32 Z1210 32),Z5274,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2045 48),Z5810,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2817,Z6492,Z2817,Z2817⟩⟩,⟨⟨Z505,Z4792,(R Z7788 u122 122),Z505⟩,⟨(R u89 Z1499 89),Z5405,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2273 112),(R Z5968 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3078,(R Z6694 u123 123),Z3078,Z3078⟩⟩,⟨⟨Z739,Z4969,Z739,Z739⟩,⟨(R u96 Z1653 96),Z5555,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2430 112),Z6174,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3331,(R (R Z6861 u68 68) u123 123),Z3331,Z3331⟩⟩,⟨⟨(R Z1036 u68 68),Z5128,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5713,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2664,(R Z6344 u123 123),Z2664,Z2664⟩,⟨Z3620,Z7232,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u70 Z290 70),Z4124,(R Z7620 u122 122),(R u70 Z290 70)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5306,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5832,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2836,Z6568,Z2836,Z2836⟩⟩,⟨⟨(R Z561 u73 73),Z4849,(R Z7831 u122 122),(R Z561 u73 73)⟩,⟨(R u32 Z1533 32),Z5430,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2318,(R Z6001 u68 68),Z2318,Z2318⟩,⟨Z3141,(R (R Z6762 u68 68) u123 123),Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5015,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1750,Z5574,Z1750,Z1750⟩,⟨(R u48 Z2471 48),(R Z6222 u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3434,(R (R Z6883 u68 68) u123 123),Z3434,Z3434⟩⟩,⟨⟨Z1083,Z5167,Z1083,Z1083⟩,⟨(R Z1950 u6 6),Z5742,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u113 Z2713 113),Z6384,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3668,(R Z7341 u123 123),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u3 Z319 3),Z4652,(R Z7658 u123 123),(R u3 Z319 3)⟩,⟨(R Z1381 u25 25),Z5339,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2183 u122 122),Z5858,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2892,Z6604,Z2892,Z2892⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4874,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1578 32),Z5486,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2343,Z6102,Z2343,Z2343⟩,⟨Z3184,(R (R Z6803 u68 68) u122 122),Z3184,Z3184⟩⟩,⟨⟨Z922,Z5058,Z922,Z922⟩,⟨Z1797,Z5624,Z1797,Z1797⟩,⟨(R u113 Z2506 113),Z6264,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3489,Z7102,Z3489,Z3489⟩⟩,⟨⟨(R u70 Z1131 70),Z5217,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1980,Z5760,Z1980,Z1980⟩,⟨(R (R Z2757 u50 50) u53 53),Z6424,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3761,(R (R Z7395 u122 122) u123 123),Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34561 ok34561)
