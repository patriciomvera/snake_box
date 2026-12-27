import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s31039 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3375457) (lf 8781596042767016542276) (lf 2113540)) (node (lf 31338833174565) (lf 7600959370658021179432) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 1157533969039278148) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958087) (lf 8781415869095107444750) (lf 1958087) (lf 1958087))) (node (node (lf 13624270987) (lf 9372080975723843518480) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 9150512897748741242926) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300615) (lf 6272568599774962565128) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867061) (lf 1071938082960162836) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 954862087250813060) (lf 7896026202248525037592) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825655861) (lf 9372062992111659581512) (lf 3825655861) (lf 3825655861)) (node (lf 990910679573217428) (lf 84672327663636) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2105599) (lf 747682208323780634) (lf 2105599) (lf 2105599))) (node (node (lf 10478164982626875818004) (lf 7379454321087469649950) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12819325103) (lf 17249026170) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356763) (lf 127556503011396) (lf 138003676356763) (lf 138003676356763)) (node (lf 3309863) (lf 7453376409769309945894) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 8781596043866528170054) (lf 13221666949)) (node (lf 101716168319113) (lf 9298275998224501112872) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502109321) (lf 1157562556744679498) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930637) (lf 945833994992893966) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113809185431691) (lf 7895918115857467949080) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288702993) (lf 7822320306140008218676) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297806) (lf 7748380183268449107976) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 113643749955258445145505848) (lf 9224110709665224228886) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 100615985488007) (lf 7600977376260437671960) (lf 100615985488007) (lf 100615985488007)) (node (lf 1531963) (lf 9372026971011221946454) (lf 1531963) (lf 1531963)) (node (lf 122609976631495) (lf 107762206408726) (lf 122609976631495) (lf 122609976631495)) (node (lf 3449251) (lf 909811794909413402) (lf 3449251) (lf 3449251))) (node (node (lf 86441664369572614550798358) (lf 9150404802561591132190) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564849) (lf 882794047583322132) (lf 1564849) (lf 1564849)) (node (lf 8389369885) (lf 129755928952906) (lf 8389369885) (lf 8389369885)) (node (lf 3506477) (lf 1125991174495977510) (lf 3506477) (lf 3506477)))) (node (node (node (lf 22541129293829) (lf 3473789) (lf 1071967769774112842) (lf 22541129293829)) (node (lf 102815948431499) (lf 9150485875051465343020) (lf 102815948431499) (lf 102815948431499)) (node (lf 113813212455051) (lf 1157562559160598638) (lf 113813212455051) (lf 113813212455051)) (node (lf 69826438094895) (lf 6051225691885624573972) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 44533509398537) (lf 8043537104443686584344) (lf 44533509398537) (lf 44533509398537)) (node (lf 12550856885) (lf 9150666024534118629430) (lf 12550856885) (lf 12550856885)) (node (lf 16174948557) (lf 8560181037701221892104) (lf 16174948557) (lf 16174948557)) (node (lf 139105067032763) (lf 9224137731262988501014) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 101715094446217) (lf 9372080980121890029592) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094124085) (lf 1157533965012746248) (lf 4094124085) (lf 4094124085)) (node (lf 5973286937) (lf 10335715354) (lf 5973286937) (lf 5973286937)) (node (lf 3277077) (lf 7748398213060121411620) (lf 3277077) (lf 3277077))) (node (node (lf 1319057) (lf 9372026940224896368670) (lf 1319057) (lf 1319057)) (node (lf 1459212463857270853) (lf 1157533966220705818) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054815) (lf 15838642284) (lf 6376054815) (lf 6376054815)) (node (lf 3227973) (lf 8560199070791429079082) (lf 3227973) (lf 3227973)))) (node (node (node (lf 92918464454789) (lf 9150341744470226436112) (lf 92918464454789) (lf 92918464454789)) (node (lf 846773498580123812) (lf 9297996778346138517550) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121509793849541) (lf 9127755784) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192107185) (lf 765693308432629780) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801155093) (lf 8043564126041450856472) (lf 46732801155093) (lf 46732801155093)) (node (lf 846777897163456660) (lf 9150666026733141884986) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 64327135158293) (lf 1071931485890396168) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153060609606779068) (lf 909809596020375574) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 120407194837147) (lf 8855220867485170778140) (lf 120407194837147) (lf 120407194837147)) (node (lf 12684992669) (lf 11007172644) (lf 12684992669) (lf 12684992669)) (node (lf 52232909840411) (lf 130853024677926) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 9224443983734231646244) (lf 3440925) (lf 3440925))) (node (node (lf 1324087980348211239) (lf 9150395800859894513704) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 179226167279687) (lf 1157536166049300518) (lf 179226167279687) (lf 179226167279687)) (node (lf 106390194915959185433296928) (lf 6272586617472006963214) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195211) (lf 1071950177722286122) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 9262121092) (lf 3514795) (lf 1044942873609175108) (lf 9262121092)) (node (lf 57727112224777) (lf 9150485872852442087464) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485861384) (lf 141300398473284) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 8781532962685419290638) (lf 1908841) (lf 1908841))) (node (node (lf 909820593553129611) (lf 7379400274593406222360) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 131403384971407) (lf 8855401021365870575662) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405666967695) (lf 8559964864919107715080) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121147479) (lf 1125981278891327508) (lf 8121147479) (lf 8121147479))) (node (node (lf 47830836387863) (lf 9371765728147973521432) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639529) (lf 9372062994310682837068) (lf 8120639529) (lf 8120639529)) (node (lf 1761367) (lf 107762072190996) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 7748398207562563272730) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186389) (lf 9297915704756752678942) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819292319) (lf 1157536164438687758) (lf 12819292319) (lf 12819292319)) (node (lf 138003407790235) (lf 13154304068) (lf 138003407790235) (lf 138003407790235)) (node (lf 3457321) (lf 8560199068592405823526) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10134560903) (lf 3539313) (lf 1044943973120802886) (lf 10134560903)) (node (lf 6789194545579406164104) (lf 7527055302971760164908) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769540) (lf 141301337997394) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104396091597) (lf 1071934784425279502) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 96217938911371) (lf 9297870665461944008728) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583703057) (lf 8855419039062914973748) (lf 7583703057) (lf 7583703057)) (node (lf 5436465225) (lf 8560054936911655288840) (lf 5436465225) (lf 5436465225)) (node (lf 140754200232120) (lf 7748380190965030502422) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 819742003801809030) (lf 8043708241229526974488) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12685107371) (lf 9372081016405773746266) (lf 12685107371) (lf 12685107371)) (node (lf 999917878962176198) (lf 127553416003606) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3383707) (lf 1062934182374506522) (lf 3383707) (lf 3383707))) (node (node (lf 7010483411371519295630) (lf 7822320294045380313118) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548465) (lf 141297177231380) (lf 1548465) (lf 1548465)) (node (lf 14832853149) (lf 137452510462026) (lf 14832853149) (lf 14832853149)) (node (lf 3391803) (lf 8560172049193664806954) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 1126010965705277514) (lf 40133852274697)) (node (lf 102266259726474) (lf 9372026947921477763116) (lf 102266259726474) (lf 102266259726474)) (node (lf 981897982156300426) (lf 78074452492296) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 17114718415) (lf 6125057704176870785044) (lf 17114718415) (lf 17114718415))) (node (node (lf 97316511015049) (lf 9371702677753190219800) (lf 97316511015049) (lf 97316511015049)) (node (lf 1482805) (lf 7896107285733515526202) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 891787500929466376) (lf 16174948497) (lf 16174948497)) (node (lf 138555311210682) (lf 882787998121885718) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 7969822190145161576584) (lf 6420223628153316507676) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094074909) (lf 1157552656710696968) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 107763145932836) (lf 14564384969) (lf 14564384969)) (node (lf 3293463) (lf 882795694703280164) (lf 3293463) (lf 3293463))) (node (node (lf 1315079681179164676) (lf 7379481348182792060968) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 117111747322053) (lf 1157555956453589018) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 137454926381166) (lf 14967070935) (lf 14967070935)) (node (lf 3211591) (lf 9224281857446180896810) (lf 3211591) (lf 3211591)))) (node (node (node (lf 92919001391241) (lf 7600842263873569800208) (lf 92919001391241) (lf 92919001391241)) (node (lf 1062952877965025444) (lf 7822320302841473335342) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 990906280989769924) (lf 7453124191697502322696) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9445818464107209818288) (lf 882786898610257940) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 99516339658901) (lf 9371729699350954491928) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508503) (lf 9371864833728054919240) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762089264516544363790356) (lf 82472901722126) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 115457138711704186097745982) (lf 9224416954439885979670) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 102815008776331) (lf 7379535384781250838556) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564735) (lf 17248370730) (lf 1564735) (lf 1564735)) (node (lf 67626072629275) (lf 107763548586026) (lf 67626072629275) (lf 67626072629275)) (node (lf 3408159) (lf 7231889380094826070054) (lf 3408159) (lf 3408159))) (node (node (lf 161631833538599) (lf 7896026211044618059816) (lf 161631833538599) (lf 161631833538599)) (node (lf 113812943986823) (lf 141298385190950) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105567) (lf 9224065669270903930894) (lf 2105567) (lf 2105567)) (node (lf 3342667) (lf 1125993373519233066) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 4630585349) (lf 3309929) (lf 107760059318340) (lf 4630585349)) (node (lf 101716168335525) (lf 8855364989270316662824) (lf 101716168335525) (lf 101716168335525)) (node (lf 110514274869385) (lf 1157555959406379078) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 891790799330131982) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43433863553039) (lf 6420178589958019465240) (lf 43433863553039) (lf 43433863553039)) (node (lf 7010555477762724118670) (lf 9298140893534214635566) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131406606491851) (lf 7231817306008113594376) (lf 131406606491851) (lf 131406606491851)) (node (lf 8523800663) (lf 693636813906198550) (lf 8523800663) (lf 8523800663))) (node (node (lf 1252047977422454807) (lf 9297996766251510611992) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416639129) (lf 9150666037728258162766) (lf 12416639129) (lf 12416639129)) (node (lf 47834326425623) (lf 127553281785876) (lf 47834326425623) (lf 47834326425623)) (node (lf 3252619) (lf 765696606967513114) (lf 3252619) (lf 3252619))) (node (node (lf 990895282853224596) (lf 7600842271570151194654) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 17114325151) (lf 1157555955648282638) (lf 17114325151) (lf 17114325151)) (node (lf 6241869909) (lf 127556637229126) (lf 6241869909) (lf 6241869909)) (node (lf 3195179) (lf 9224281855247157641254) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 108859570946118) (lf 11208351879)) (node (lf 1400875) (lf 9297942734051098345516) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769480) (lf 141302814392424) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 138554573168812) (lf 1125977980356427790) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 7600770206283894702214) (lf 6641584554839210524696) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686383) (lf 7822320307239519846454) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 7305793433487435923464) (lf 5436448785) (lf 5436448785)) (node (lf 69827377979483) (lf 7231889371298733047830) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1253401) (lf 9371873814539030609944) (lf 1253401) (lf 1253401)) (node (lf 12819325083) (lf 9372081032898448162936) (lf 12819325083) (lf 12819325083)) (node (lf 999917878962077846) (lf 137449020801046) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3211535) (lf 9224443978236673507354) (lf 3211535) (lf 3211535))) (node (node (lf 8191210140627843072142) (lf 9298059819944828796958) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515681) (lf 945838393777602582) (lf 1515681) (lf 1515681)) (node (lf 16980353229) (lf 14093811794) (lf 16980353229) (lf 16980353229)) (node (lf 3375425) (lf 9224254835848416624682) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205152083657170948) (lf 5829855753602429288464) (lf 1126029657402933356) (lf 9740205152083657170948)) (node (lf 11068316686594672508964) (lf 9371756733043346669614) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1679437) (lf 91268592222216) (lf 1679437) (lf 1679437)) (node (lf 1144046262788145326) (lf 8560036929110215540756) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 936836693155233928) (lf 6641611576436974796824) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11363716799950966136868) (lf 9298059835337991585850) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1522266157846528083) (lf 909801899304763400) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727329235005) (lf 7748524306153106620438) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 50029859676187) (lf 7600815248872875294748) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107741) (lf 141296371941384) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 127554355527716) (lf 16711885013) (lf 16711885013)) (node (lf 3473689) (lf 909817292467552292) (lf 3473689) (lf 3473689))) (node (node (lf 99517413499013) (lf 9150368779262130241576) (lf 99517413499013) (lf 99517413499013)) (node (lf 116561924391109) (lf 1157533966891794468) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967038159) (lf 7453151216593801478158) (lf 14967038159) (lf 14967038159)) (node (lf 3342663) (lf 945849388155682858) (lf 3342663) (lf 3342663)))) (node (node (node (lf 6198790635083801870468) (lf 9150404794865009737744) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 34637770743823) (lf 9150485876150976970798) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523139599) (lf 639585921796259848) (lf 44535523139599) (lf 44535523139599)) (node (lf 1007733) (lf 8781541973183208931348) (lf 1007733) (lf 1007733))) (node (node (lf 117110136316053) (lf 7600869289869380583448) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633159703) (lf 9371873840927309676616) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530389) (lf 107761669537806) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153061709118554334) (lf 9224443976037650251798) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 837756402579759242) (lf 9371864809538799108124) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8523341883) (lf 17248632906) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139091) (lf 127554758180906) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195173) (lf 765703203903062054) (lf 3195173) (lf 3195173))) (node (node (lf 100616656707719) (lf 7379535391378320605224) (lf 100616656707719) (lf 100616656707719)) (node (lf 14430101703) (lf 1157533967294447658) (lf 14430101703) (lf 14430101703)) (node (lf 2105565) (lf 7231871352502177021966) (lf 2105565) (lf 2105565)) (node (lf 3342675) (lf 891820486144081988) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 10000343173) (lf 3285391) (lf 8781560015069509140550) (lf 10000343173)) (node (lf 101716168335497) (lf 9150548923247225389096) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147913) (lf 1157552661139882058) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 909805197839646734) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1216014783430656015) (lf 7379409281792660979736) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8781505959783715618958) (lf 9372026949020989390894) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606491791) (lf 8560027915313891016712) (lf 131406606491791) (lf 131406606491791)) (node (lf 66528440393833) (lf 7453223278585886048278) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100615985504407) (lf 8043681219631762702360) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622837) (lf 9372081009808703979598) (lf 16711622837) (lf 16711622837)) (node (lf 65426780905495) (lf 137448886583316) (lf 65426780905495) (lf 65426780905495)) (node (lf 3318163) (lf 882790197279359002) (lf 3318163) (lf 3318163))) (node (node (lf 52228882915351) (lf 9371729702649489375262) (lf 52228882915351) (lf 52228882915351)) (node (lf 466993) (lf 725164212334313492) (lf 466993) (lf 466993)) (node (lf 8389369941) (lf 13288521798) (lf 8389369941) (lf 8389369941)) (node (lf 3326251) (lf 1071947978564812838) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 8781695125257353756746) (lf 13356032135)) (node (lf 163831125213227) (lf 9297996777246626889772) (lf 163831125213227) (lf 163831125213227)) (node (lf 181424653697099) (lf 141303082827884) (lf 181424653697099) (lf 181424653697099)) (node (lf 1957999) (lf 7453160227091591118868) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574514024582) (lf 7527028270378879615000) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879653521) (lf 9150485880549023481910) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 882780301674709000) (lf 14027448525) (lf 14027448525)) (node (lf 8523833403) (lf 8560054944608236683286) (lf 8523833403) (lf 8523833403))) (node (node (lf 84628054252200188107194376) (lf 9371909843336049639448) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16845856923) (lf 1157503178686709768) (lf 16845856923) (lf 16845856923)) (node (lf 5973401673) (lf 108861986488346) (lf 5973401673) (lf 5973401673)) (node (lf 3440913) (lf 7453232293481722200100) (lf 3440913) (lf 3440913))) (node (node (lf 270353) (lf 9150512888952648220702) (lf 270353) (lf 270353)) (node (lf 2105505) (lf 141297311449110) (lf 2105505) (lf 2105505)) (node (lf 6376087639) (lf 15570206824) (lf 6376087639) (lf 6376087639)) (node (lf 3506497) (lf 891806192492920874) (lf 3506497) (lf 3506497)))) (node (node (node (lf 92919001325703) (lf 7379409277394614468624) (lf 1126030756914577518) (lf 92919001325703)) (node (lf 103915460059301) (lf 9150404811357684154414) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249052440094493458500) (lf 111059801817096) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 111225898279995991998988336) (lf 7305676346494193844244) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1220629) (lf 7527055291976643887128) (lf 1220629) (lf 1220629)) (node (lf 12685058213) (lf 9371873833230728282170) (lf 12685058213) (lf 12685058213)) (node (lf 14631485651) (lf 945830696458010632) (lf 14631485651) (lf 14631485651)) (node (lf 139105067180253) (lf 891795197510860822) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1270064574955225115) (lf 9371702679952213475356) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16980091067) (lf 9933168660) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 11006820388) (lf 16711884953) (lf 16711884953)) (node (lf 3244315) (lf 945846089620799524) (lf 3244315) (lf 3244315))) (node (node (lf 98967322140804) (lf 7600869298665473605672) (lf 98967322140804) (lf 98967322140804)) (node (lf 116561924366468) (lf 765703206922960934) (lf 116561924366468) (lf 116561924366468)) (node (lf 14966972575) (lf 7305586271203111387150) (lf 14966972575) (lf 14966972575)) (node (lf 3457353) (lf 9224416965435002257450) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7379454317793767399558) (lf 7896134284241535614992) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318524510375) (lf 7822347324439237607470) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232104534031) (lf 6272559592575707807752) (lf 52232104534031) (lf 52232104534031)) (node (lf 1007699) (lf 9224281845351552991252) (lf 1007699) (lf 1007699))) (node (node (lf 117110136283269) (lf 7379517368183718068248) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819292311) (lf 9150566955237920948296) (lf 12819292311) (lf 12819292311)) (node (lf 119311307415701) (lf 129751902421006) (lf 119311307415701) (lf 119311307415701)) (node (lf 1056895) (lf 7231862351899992031258) (lf 1056895) (lf 1056895))) (node (node (lf 981886983952621706) (lf 6420223629252828135454) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228243487) (lf 1319028) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356819) (lf 137450362978346) (lf 138003676356819) (lf 138003676356819)) (node (lf 3162407) (lf 7453367402570055188518) (lf 3162407) (lf 3162407))) (node (node (lf 12282355879) (lf 8855274917277769089064) (lf 12282355879) (lf 12282355879)) (node (lf 963883583378350214) (lf 1157555957527330858) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 9445732885817342951584) (lf 747675611254013966) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3342681) (lf 8781560013969997512772) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 1106053) (lf 3408225) (lf 945863681672626244) (lf 1106053)) (node (lf 22542605918217) (lf 7822320299542938452008) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 1157552660737228868) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958055) (lf 765690009763528718) (lf 1958055) (lf 1958055))) (node (node (lf 11476885643) (lf 5829873772398985314328) (lf 11476885643) (lf 11476885643)) (node (lf 105015105904807) (lf 9298086850338686091310) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405666967755) (lf 7231799291609604079624) (lf 131405666967755) (lf 131405666967755)) (node (lf 66528305913909) (lf 1071938083094380564) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 954862087519248516) (lf 8043600154838469885976) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3825655833) (lf 9372081006510169096264) (lf 3825655833) (lf 3825655833)) (node (lf 972894631594852500) (lf 90169885884436) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2105597) (lf 747682208457998362) (lf 2105597) (lf 2105597))) (node (node (lf 85837127663781805736280084) (lf 7527028273677414498334) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325087) (lf 1157509776159227918) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855819) (lf 129755526299716) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326247) (lf 7748524314949199642662) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 945864781184254022) (lf 13221798021)) (node (lf 128104447385737) (lf 9372062974519473537064) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 1157552661676752978) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930605) (lf 8781695092272004923406) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96216999387271) (lf 8043492068447412797464) (lf 96216999387271) (lf 96216999387271)) (node (lf 7583703085) (lf 7896107282434980642868) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125265038) (lf 747672312853348360) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 113643749955257345633878072) (lf 6272640665065582018582) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 118208171532423) (lf 9371864807339775852568) (lf 118208171532423) (lf 118208171532423)) (node (lf 67623924883483) (lf 9372062999808240975958) (lf 67623924883483) (lf 67623924883483)) (node (lf 122609976631447) (lf 108861718052886) (lf 122609976631447) (lf 122609976631447)) (node (lf 3482023) (lf 909811795043631130) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572614550765582) (lf 7379535385880762466334) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564833) (lf 1157532866306408468) (lf 1564833) (lf 1564833)) (node (lf 14832853205) (lf 130855440597066) (lf 14832853205) (lf 14832853205)) (node (lf 3391797) (lf 7305793452179133595690) (lf 3391797) (lf 3391797)))) (node (node (node (lf 40133315338245) (lf 3506557) (lf 1071967769908330570) (lf 40133315338245)) (node (lf 102266259734699) (lf 9371864818334892130348) (lf 102266259734699) (lf 102266259734699)) (node (lf 120410282221707) (lf 17247944820) (lf 120410282221707) (lf 120410282221707)) (node (lf 1648379043718479918) (lf 7231817312605183361044) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 10035389090458612408334) (lf 8855193843688383250456) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1491124) (lf 9372062982216054931510) (lf 1491124) (lf 1491124)) (node (lf 14027432081) (lf 8707754990291166740488) (lf 14027432081) (lf 14027432081)) (node (lf 139654890217690) (lf 7305793441184017317910) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 6789122479188201341064) (lf 6198817663272125448220) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4094124077) (lf 945830694041690120) (lf 4094124077) (lf 4094124077)) (node (lf 8120901657) (lf 10335731738) (lf 8120901657) (lf 8120901657)) (node (lf 3211543) (lf 8781415881189735350308) (lf 3211543) (lf 3211543))) (node (node (lf 1351717) (lf 9372062969021915398174) (lf 1351717) (lf 1351717)) (node (lf 1459208065542299652) (lf 1157536165243994138) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8523604047) (lf 15838658668) (lf 8523604047) (lf 8523604047)) (node (lf 3293509) (lf 8781559999676346351658) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92919001325701) (lf 9371702673355143708688) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062946280693907620) (lf 9371783754641110941742) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886871749) (lf 9127772168) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057856721) (lf 7305793440084505690132) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46732801187861) (lf 8855220865286147522584) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 9372026955618059157562) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 1071931486024613896) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153060608667254972) (lf 9224281846451064619030) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 102814874558603) (lf 9371729701549977747484) (lf 102814874558603) (lf 102814874558603)) (node (lf 16980091053) (lf 11006910500) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694859) (lf 11141021734) (lf 67626072694859) (lf 67626072694859)) (node (lf 3473693) (lf 90167873273892) (lf 3473693) (lf 3473693))) (node (node (lf 1324087980348211239) (lf 9371756729744811786280) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 179226167328839) (lf 1157552658723962918) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827037) (lf 8781343811501069385742) (lf 1827037) (lf 1827037)) (node (lf 3244363) (lf 9224443987032766529578) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1089541) (lf 3539297) (lf 1071964471239229508) (lf 1089541)) (node (lf 89464347826477860678582280) (lf 9298059825442386935848) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455614661) (lf 1157536168196784198) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 882783600075374606) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171471) (lf 7600761203478323494936) (lf 1171471) (lf 1171471)) (node (lf 105015105872015) (lf 9150548926545760272430) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439695047) (lf 675614718681071624) (lf 122609439695047) (lf 122609439695047)) (node (lf 69827109511255) (lf 7305604289999667413014) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47832447000599) (lf 7379535382582227583000) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639513) (lf 9372081008709192351820) (lf 8120639513) (lf 8120639513)) (node (lf 48934106587159) (lf 108861583835156) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195139) (lf 8560054946807259938842) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489084564) (lf 6420241643651337650206) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 17114325175) (lf 1157540562485264398) (lf 17114325175) (lf 17114325175)) (node (lf 8191345281055680184474) (lf 137452107808836) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3506473) (lf 8781559997477323096102) (lf 3506473) (lf 3506473)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 8781713137456840015942) (lf 11208302727)) (node (lf 8560118009301034123428) (lf 7600842279266732589100) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7969930299079227113608) (lf 1157554862176436328) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057627309) (lf 1071934784559497230) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113811198697611) (lf 9371657641756916432920) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879702701) (lf 9372026952319524274228) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 8781415865796572561416) (lf 7583965263) (lf 7583965263)) (node (lf 1153058409375531192) (lf 747680009300525078) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 963857191877664902) (lf 8855364980474223640600) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12685107355) (lf 9298276037806919712880) (lf 12685107355) (lf 12685107355)) (node (lf 8191327264458147414166) (lf 130851950936086) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211529) (lf 9224434971037418749978) (lf 3211529) (lf 3211529))) (node (node (lf 8191075032088930599054) (lf 7896107270340352737310) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548449) (lf 141297177247764) (lf 1548449) (lf 1548449)) (node (lf 14832804045) (lf 127557442535506) (lf 14832804045) (lf 14832804045)) (node (lf 3473723) (lf 8781532978078582079530) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40134926016521) (lf 3441023) (lf 9224444021117626990696) (lf 40134926016521)) (node (lf 1417261) (lf 9372080991117006307372) (lf 1417261) (lf 1417261)) (node (lf 113263389532298) (lf 81372987424776) (lf 113263389532298) (lf 113263389532298)) (node (lf 17114718383) (lf 7453223277486374420500) (lf 17114718383) (lf 17114718383))) (node (node (lf 114908697059465) (lf 6420241640352802766872) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325524299813) (lf 8043681238323460374586) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728595) (lf 7748542312855034740744) (lf 1728595) (lf 1728595)) (node (lf 139654822838458) (lf 882787998256103446) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 7969822190145161560200) (lf 6641584557038233780252) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8389107765) (lf 1157554855733985288) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 108862657576996) (lf 16711885015) (lf 16711885015)) (node (lf 3326231) (lf 882795694837497892) (lf 3326231) (lf 3326231))) (node (node (lf 1315079681447600132) (lf 7600842277067709333544) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 112713432342661) (lf 141297579884570) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070927) (lf 966772) (lf 14967070927) (lf 14967070927)) (node (lf 3227975) (lf 8560235099588448108586) (lf 3227975) (lf 3227975)))) (node (node (node (lf 110511187435657) (lf 7895990169053459496976) (lf 110511187435657) (lf 110511187435657)) (node (lf 1433647) (lf 7896107279136445759534) (lf 1433647) (lf 1433647)) (node (lf 1062970472298815690) (lf 8559928836122088685576) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9445818464106941382832) (lf 882786898744475668) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 117108525703317) (lf 6715425574329711493144) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638307581975) (lf 7896134315027861192776) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726246480931749908) (lf 84671925010446) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 115457138711701987074490430) (lf 1062931983351250966) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 120407194820747) (lf 7896107269240841109532) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228341815) (lf 13154656324) (lf 4228341815) (lf 4228341815)) (node (lf 104575551798932480008470554) (lf 108863060230186) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3473695) (lf 7305676356389798494246) (lf 3473695) (lf 3473695))) (node (node (lf 100617059377319) (lf 8043600163634562908200) (lf 100617059377319) (lf 100617059377319)) (node (lf 14430052551) (lf 141298385207334) (lf 14430052551) (lf 14430052551)) (node (lf 1826977) (lf 7453223274187839537166) (lf 1826977) (lf 1826977)) (node (lf 3391821) (lf 7453376426261984362564) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 2483200005) (lf 3342697) (lf 1126007667170377796) (lf 2483200005)) (node (lf 92919941079177) (lf 9150512894450206359592) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 141300532674630) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621361843598065704) (lf 891790799464349710) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 43433863667727) (lf 6641539518842936737816) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715651750) (lf 9371927869829187059758) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609439694991) (lf 7231862342004387381256) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523800631) (lf 9224065673668950442006) (lf 8523800631) (lf 8523800631))) (node (node (lf 1252047979033067543) (lf 7600959361861928157208) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622839) (lf 9298239990318203011150) (lf 16711622839) (lf 16711622839)) (node (lf 65426781003799) (lf 130851816718356) (lf 65426781003799) (lf 65426781003799)) (node (lf 3260675) (lf 9224137733462011756570) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 7895990176750040891422) (lf 1302559) (lf 1302559)) (node (lf 516157) (lf 141296774578190) (lf 516157) (lf 516157)) (node (lf 6241869901) (lf 129755660517446) (lf 6241869901) (lf 6241869901)) (node (lf 3244331) (lf 945847188998209574) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355835527) (lf 3473785) (lf 1126008766682005574) (lf 13355835527)) (node (lf 32438747504683) (lf 9371729710346070769708) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262142083443753096) (lf 1157562558757945448) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131957301805228) (lf 1125977980356444174) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 7600842263877932630150) (lf 6715371531134182948888) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879686313) (lf 7896107283534492270646) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 7453367386077380771848) (lf 7583965257) (lf 7583965257)) (node (lf 69827377979451) (lf 7305676347593705472022) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 13745439023113) (lf 7896161310237346398232) (lf 13745439023113) (lf 13745439023113)) (node (lf 16845889723) (lf 141302814277665) (lf 16845889723) (lf 16845889723)) (node (lf 999917328870719638) (lf 90170288537626) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244303) (lf 84670315135002) (lf 3244303) (lf 3244303))) (node (node (lf 270367) (lf 7896134291938117009438) (lf 270367) (lf 270367)) (node (lf 2105529) (lf 1157540563022135318) (lf 2105529) (lf 2105529)) (node (lf 14832738461) (lf 14093828178) (lf 14832738461) (lf 14832738461)) (node (lf 3408193) (lf 7453376411968333201450) (lf 3408193) (lf 3408193)))) (node (node (node (lf 84122371432583) (lf 6420151563962208682000) (lf 1126029657402949740) (lf 84122371432583)) (node (lf 11068532865974057410596) (lf 7600878309163263246382) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 44535388921925) (lf 93467615510536) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 8781397857995132813332) (lf 1974385) (lf 1974385))) (node (node (lf 936845490254913678) (lf 6715398552731947221016) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 93091568025198314593222676) (lf 8043708259921224646714) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 120410953392339) (lf 909801899438981128) (lf 120410953392339) (lf 120410953392339)) (node (lf 114852675792889672658288700) (lf 8560181045397803286550) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50031738724379) (lf 7895963154052764991516) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 1157562552315494408) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 129753378816036) (lf 14564368537) (lf 14564368537)) (node (lf 3490073) (lf 909817292601770020) (lf 3490073) (lf 3490073))) (node (node (lf 810742502202318980) (lf 9371729708147047514152) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 954875284611965060) (lf 1157552658589745188) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 17114587351) (lf 666610817961197582) (lf 17114587351) (lf 17114587351)) (node (lf 3375433) (lf 8781695107665167712298) (lf 3375433) (lf 3375433)))) (node (node (node (lf 7379382255801213173892) (lf 7600959357463881646096) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026049810447) (lf 9298059828740921819182) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523106831) (lf 5534689829625983565832) (lf 44535523106831) (lf 44535523106831)) (node (lf 958547) (lf 891794097865015316) (lf 958547) (lf 958547))) (node (node (lf 99516339626117) (lf 7896017195049270280216) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639143) (lf 9150539933640156676168) (lf 12416639143) (lf 12416639143)) (node (lf 121510330785989) (lf 108861181181966) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153061709118423230) (lf 82471291879446) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 981871590655615114) (lf 9372026939125384740892) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4228309039) (lf 17248878696) (lf 4228309039) (lf 4228309039)) (node (lf 121510733439131) (lf 130853293113386) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227941) (lf 765703204037279782) (lf 3227941) (lf 3227941))) (node (node (lf 12282306727) (lf 7822257249148155150376) (lf 12282306727) (lf 12282306727)) (node (lf 118211393151111) (lf 1157536166317735978) (lf 118211393151111) (lf 118211393151111)) (node (lf 1777873) (lf 7305658328797149446158) (lf 1777873) (lf 1777873)) (node (lf 3391829) (lf 891820486278299716) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 11074084997) (lf 3309935) (lf 909835984165224518) (lf 11074084997)) (node (lf 128104447402121) (lf 9371909852132142661672) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 1157555959674814538) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 909805197973864462) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1216014783430770703) (lf 7526983234382605828120) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8781505959233624260750) (lf 9298276001523035996206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125297862) (lf 8781388844198808289288) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528440295513) (lf 8781388851895389683734) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 118208171548823) (lf 9150485864056349065240) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416524441) (lf 9372026969911710318676) (lf 12416524441) (lf 12416524441)) (node (lf 103367511432038939215151126) (lf 84672461881366) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326211) (lf 9224254827052323602458) (lf 3326211) (lf 3326211))) (node (node (lf 52228882915343) (lf 7379508364282998194206) (lf 52228882915343) (lf 52228882915343)) (node (lf 96718788214909369626001440) (lf 1157509776561881108) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820701) (lf 137452242026566) (lf 6241820701) (lf 6241820701)) (node (lf 3391789) (lf 1071947978699030566) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 1044946172009840714) (lf 7305658333200028598407)) (node (lf 163831125229611) (lf 7822320301741961707564) (lf 163831125229611) (lf 163831125229611)) (node (lf 181425459003467) (lf 1157562559026380908) (lf 181425459003467) (lf 181425459003467)) (node (lf 69826572574799) (lf 675621315750838292) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187857) (lf 7600815246673852039192) (lf 1187857) (lf 1187857)) (node (lf 16174686377) (lf 7896134305132256542774) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 9224254817156718952456) (lf 14027448521) (lf 14027448521)) (node (lf 69827243499579) (lf 8781415873493153955862) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 84122774184073) (lf 9371927857734559154200) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001260044443) (lf 1157506477221642248) (lf 138001260044443) (lf 138001260044443)) (node (lf 8120901719) (lf 115459056353306) (lf 8120901719) (lf 8120901719)) (node (lf 3457297) (lf 8781397866791225835556) (lf 3457297) (lf 3457297))) (node (node (lf 1319071) (lf 9298086841542593069086) (lf 1319071) (lf 1319071)) (node (lf 9445588753034933305504) (lf 141297311465494) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 15570223208) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 891806192627138602) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187370119) (lf 7895918111459421437968) (lf 137447141720180) (lf 110511187370119)) (node (lf 130303739125925) (lf 7600896323561772761134) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285802504260) (lf 115457848393736) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 111225898279995991730552880) (lf 7748398204264028389396) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 15944596496389) (lf 7600842268271616311320) (lf 15944596496389) (lf 15944596496389)) (node (lf 12685058197) (lf 8855401027962940342330) (lf 12685058197) (lf 12685058197)) (node (lf 1744981) (lf 8781695088973470040072) (lf 1744981) (lf 1744981)) (node (lf 139105067180221) (lf 9224263832052555104278) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1270064576834289691) (lf 6420241642551826022428) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685058221) (lf 17248190484) (lf 12685058221) (lf 12685058221)) (node (lf 9150562459341049888920) (lf 137449960325156) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3277083) (lf 8781695104366632828964) (lf 3277083) (lf 3277083))) (node (node (lf 98967590576260) (lf 7822230227550390878248) (lf 98967590576260) (lf 98967590576260)) (node (lf 1630279) (lf 1157518573862993958) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 8559964868217642598414) (lf 17114587295) (lf 17114587295)) (node (lf 3490121) (lf 8781713122063677227050) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7379454317793767399556) (lf 9371873810140984098832) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131403519221931) (lf 7896134300734210031662) (lf 131403519221931) (lf 131403519221931)) (node (lf 61028197556239) (lf 7453151213295266594824) (lf 61028197556239) (lf 61028197556239)) (node (lf 8389599349) (lf 945837293393559572) (lf 8389599349) (lf 8389599349))) (node (node (lf 810733705035423876) (lf 7527091320773662916632) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12282290327) (lf 9298239987019668127816) (lf 12282290327) (lf 12282290327)) (node (lf 121510330671253) (lf 9530408974) (lf 121510330671253) (lf 121510330671253)) (node (lf 1056893) (lf 7748371185964799000602) (lf 1056893) (lf 1056893))) (node (node (lf 1286173) (lf 6641584558137745408030) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 2105460) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066907) (lf 108864805060676) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 8781532975879558823974) (lf 3211559) (lf 3211559))) (node (node (lf 11745419399) (lf 9150422822457658785832) (lf 11745419399) (lf 11745419399)) (node (lf 1646665) (lf 141298653626410) (lf 1646665) (lf 1646665)) (node (lf 1958121) (lf 747675611388231694) (lf 1958121) (lf 1958121)) (node (lf 3359067) (lf 909834884653596740) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 1138821) (lf 3440993) (lf 945863681806843972) (lf 1138821)) (node (lf 57727112241189) (lf 7896107275837910876200) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 1157555959272161348) (lf 57729259970569) (lf 57729259970569)) (node (lf 1630375) (lf 765690009897746446) (lf 1630375) (lf 1630375))) (node (node (lf 13624369291) (lf 6198808653873847435288) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 9371873826633658515502) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858300559) (lf 7305586267904576503816) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727329169461) (lf 81371780251668) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 9150404799263056248856) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 8855365009061525962828) (lf 8120639543) (lf 8120639543)) (node (lf 990909030104334484) (lf 91269397528596) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105593) (lf 9224119719063502241818) (lf 2105593) (lf 2105593))) (node (node (lf 10478164998020239958042) (lf 7822176178857304195102) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 17114325179) (lf 1157518572252381198) (lf 17114325179) (lf 17114325179)) (node (lf 120410684874907) (lf 130855037943876) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408169) (lf 8781541983078813581350) (lf 3408169) (lf 3408169)))) (node (node (node (lf 882795696851320965) (lf 3482023) (lf 945864781318471750) (lf 882795696851320965)) (node (lf 128104984289417) (lf 9372080988917983051816) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035209) (lf 1157555960211685458) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722466349) (lf 1044913186661007374) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938927759) (lf 8855148807692109463576) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288670225) (lf 8043681235024925491252) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092016033906830) (lf 7453250292487068925960) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140754200363224) (lf 7231871356900223533078) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 118209782210711) (lf 7822347312344609701912) (lf 118209782210711) (lf 118209782210711)) (node (lf 11585104751533025091626) (lf 9372081014206750490710) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 118211661586583) (lf 111060741341206) (lf 118211661586583) (lf 118211661586583)) (node (lf 3514795) (lf 1044919783864991770) (lf 3514795) (lf 3514795))) (node (node (lf 87421577519247) (lf 9371783745845017919518) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105535) (lf 1157533965818052628) (lf 2105535) (lf 2105535)) (node (lf 14832853197) (lf 13556940874) (lf 14832853197) (lf 14832853197)) (node (lf 3424565) (lf 7453367404769078444074) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40134925950981) (lf 3359103) (lf 9224444004624952574026) (lf 40134925950981)) (node (lf 95669055742090) (lf 8855364991469339918380) (lf 95669055742090) (lf 95669055742090)) (node (lf 120410416439435) (lf 141304022384756) (lf 120410416439435) (lf 120410416439435)) (node (lf 1648386740299874350) (lf 8781343814799604269076) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 82209907429036952849072136) (lf 9150341748868272947224) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1523892) (lf 9372080996614564446262) (lf 1523892) (lf 1523892)) (node (lf 16174948553) (lf 8781541966586139164680) (lf 16174948553) (lf 16174948553)) (node (lf 139654890217658) (lf 7453367393773962166294) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 7969714099905612644488) (lf 7379409283991684235292) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4094124061) (lf 945830697196208136) (lf 4094124061) (lf 4094124061)) (node (lf 103972048106303450790821912) (lf 91270471270436) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3227927) (lf 7453367401470543560740) (lf 3227927) (lf 3227927))) (node (node (lf 24741763391493) (lf 9372080983420424912926) (lf 24741763391493) (lf 24741763391493)) (node (lf 1459212463588810756) (lf 1157552657918656538) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6375989279) (lf 15972860014) (lf 6375989279) (lf 6375989279)) (node (lf 3342661) (lf 909820591002435626) (lf 3342661) (lf 3342661)))) (node (node (node (lf 110511187370117) (lf 9371720687753653223440) (lf 110511187370117) (lf 110511187370117)) (node (lf 1062952877965025450) (lf 7527172397661583638574) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 130306960629963) (lf 137448081276936) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057660081) (lf 7453367392674450538516) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182981059645284720644) (lf 9150368770466037219352) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339772698647) (lf 9372062984415078187066) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327672045637) (lf 9224443968341068857352) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827243729007) (lf 1044917584707518486) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 120407060603019) (lf 8855247889082935050268) (lf 120407060603019) (lf 120407060603019)) (node (lf 16980091037) (lf 17248321572) (lf 16980091037) (lf 16980091037)) (node (lf 50033349713947) (lf 11141038118) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490077) (lf 1125990074984333348) (lf 3490077) (lf 3490077))) (node (node (lf 161631296618535) (lf 7379517376979811090472) (lf 161631296618535) (lf 161631296618535)) (node (lf 118211393167559) (lf 1157554857747251238) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 693632415725469710) (lf 1827033) (lf 1827033)) (node (lf 3260747) (lf 93466408157226) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1409359877) (lf 3178857) (lf 1071964471373447236) (lf 1409359877)) (node (lf 89464347826477860678565896) (lf 9371846801737359360040) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119310502125765) (lf 1157540566243360838) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 882783600209592334) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 25840603766799) (lf 6198817661073102192664) (lf 25840603766799) (lf 25840603766799)) (node (lf 131404458746023) (lf 9371909855430677545006) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532717255) (lf 675614718815289352) (lf 131405532717255) (lf 131405532717255)) (node (lf 69827109511223) (lf 8781343815899115896854) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47832447049751) (lf 7600896311467144855576) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 9150548944137946316878) (lf 12416639157) (lf 12416639157)) (node (lf 52232641470487) (lf 111060607123476) (lf 52232641470487) (lf 52232641470487)) (node (lf 3219847) (lf 8781415875692177211418) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615939732) (lf 7379472335485979164702) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819226783) (lf 1157552657113350158) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029609626) (lf 111063962566726) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522857) (lf 909818391979180070) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13355786375) (lf 3408249) (lf 1071965570750857286) (lf 13355786375)) (node (lf 8560118009301034123400) (lf 8043564137036567134252) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560226109437932765320) (lf 1157555961688080488) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127393965) (lf 9224443971639603740686) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113810124955783) (lf 6346436649659320827928) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879702697) (lf 9372080995515052818484) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 765686711228645384) (lf 5436465169) (lf 5436465169)) (node (lf 1153058409375531192) (lf 747680009434742806) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 963870386017198214) (lf 9150512885654113337368) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16845873339) (lf 9372063014101892137072) (lf 16845873339) (lf 16845873339)) (node (lf 999917878962176150) (lf 10067279894) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3293449) (lf 1071941381495046170) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140627843104918) (lf 8043681222930297585694) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105533) (lf 1157515274254319638) (lf 2105533) (lf 2105533)) (node (lf 16980353237) (lf 129756465823826) (lf 16980353237) (lf 16980353237)) (node (lf 3506491) (lf 882798993238163498) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40134926082057) (lf 3473791) (lf 1126027458379677800) (lf 40134926082057)) (node (lf 33538124898341) (lf 7379508373079091216430) (lf 33538124898341) (lf 33538124898341)) (node (lf 119860459298954) (lf 82472499068936) (lf 119860459298954) (lf 119860459298954)) (node (lf 16040714415) (lf 8560027921910960783380) (lf 16040714415) (lf 16040714415))) (node (node (lf 114910844559503) (lf 7379472332187444281368) (lf 114910844559503) (lf 114910844559503)) (node (lf 64324987297813) (lf 8855337977568157040698) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033618231379) (lf 8560199052099731406856) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727732084845) (lf 9224254824853300346902) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269787) (lf 6715371533333206204444) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 1157555955245629448) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 111061680865316) (lf 14564384921) (lf 14564384921)) (node (lf 3408153) (lf 8560199067492894195748) (lf 3408153) (lf 3408153))) (node (node (lf 99517413531813) (lf 7895990182247599030312) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111478853765) (lf 141297579900954) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587355) (lf 16778215540) (lf 17114587355) (lf 17114587355)) (node (lf 3260743) (lf 8781596028473365381162) (lf 3260743) (lf 3260743)))) (node (node (node (lf 110512261177481) (lf 8855220860888101011472) (lf 110512261177481) (lf 110512261177481)) (node (lf 25841409253391) (lf 8043681231726390607918) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472298815684) (lf 8781289765007005958152) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9445818463007429755056) (lf 7453376399873705295892) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 99516071190661) (lf 7379508360984463310872) (lf 99516071190661) (lf 99516071190661)) (node (lf 65425170161703) (lf 8855365006862502707272) (lf 65425170161703) (lf 65425170161703)) (node (lf 102762974726248130400518164) (lf 90169483231246) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204578824415) (lf 1071939182471790614) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 120409073901723) (lf 9150485866255372320796) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341807) (lf 17248583748) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961242) (lf 111062083518506) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522847) (lf 7453250308979743342630) (lf 3522847) (lf 3522847))) (node (node (lf 96218610196615) (lf 8855256902879259574312) (lf 96218610196615) (lf 96218610196615)) (node (lf 118210990497927) (lf 1157562554328760358) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810649) (lf 738668411999256590) (lf 1810649) (lf 1810649)) (node (lf 3457357) (lf 7748524331441874059332) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 4630683653) (lf 3211631) (lf 1126007667170394180) (lf 4630683653)) (node (lf 128104447402149) (lf 9371873823335123632168) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906183) (lf 141300532691014) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638012073) (lf 8560199055398266290190) (lf 15638012073) (lf 15638012073))) (node (node (lf 1215997190170869775) (lf 6715326495137909162008) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 8781442908838841073806) (lf 9150666020136072118318) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532717199) (lf 7305649318299359805448) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986667575) (lf 6272631657866327261206) (lf 7986667575) (lf 7986667575))) (node (node (lf 1252047979033116695) (lf 7822320290746845429784) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416622761) (lf 9372026966613175435342) (lf 12416622761) (lf 12416622761)) (node (lf 65427317907527) (lf 9933062164) (lf 65427317907527) (lf 65427317907527)) (node (lf 3285391) (lf 7305793443383040573466) (lf 3285391) (lf 3285391))) (node (node (lf 17044242358287) (lf 8855220868584682405918) (lf 17044242358287) (lf 17044242358287)) (node (lf 516153) (lf 141296774594574) (lf 516153) (lf 516153)) (node (lf 6241869853) (lf 130855172161606) (lf 6241869853) (lf 6241869853)) (node (lf 3260715) (lf 945847189132427302) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11208417415) (lf 3506553) (lf 945866980207509578) (lf 11208417415)) (node (lf 1342104577880981547) (lf 7379535393577343860780) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1663051) (lf 1157555961956515948) (lf 1663051) (lf 1663051)) (node (lf 138554371571884) (lf 6272568606372032331796) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 7600842271574581174410) (lf 6862945483724127797272) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11879686289) (lf 8043681236124437119030) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 8781532959386884407304) (lf 5436416017) (lf 5436416017)) (node (lf 68727731871803) (lf 7453250300183650320406) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 84628054252200188107210772) (lf 8043744270026546003992) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12550758555) (lf 141303216980001) (lf 12550758555) (lf 12550758555)) (node (lf 1777753) (lf 93468823470106) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 1125984577426194458) (lf 3293455) (lf 3293455))) (node (node (lf 270365) (lf 8043708244528061857822) (lf 270365) (lf 270365)) (node (lf 1450145) (lf 1157552657650221078) (lf 1450145) (lf 1450145)) (node (lf 16980353181) (lf 137453047332946) (lf 16980353181) (lf 16980353181)) (node (lf 3440961) (lf 8560181056392919564330) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92918464454791) (lf 7600743184681767469072) (lf 130849803501678) (lf 92918464454791)) (node (lf 97318390292645) (lf 7896026214343152943150) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132458688581) (lf 107761266884616) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129856946281) (lf 747678909923115028) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7674638256168252850312) (lf 6862972505321892069400) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622757) (lf 8855364999165921312826) (lf 12416622757) (lf 12416622757)) (node (lf 14363033811) (lf 8781596009781667708936) (lf 14363033811) (lf 14363033811)) (node (lf 114852675792889672121417788) (lf 8781541974282720559126) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 50031738740763) (lf 9150341751067296202780) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 17248141326) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 130852890460196) (lf 16711885001) (lf 16711885001)) (node (lf 3522841) (lf 9224281854147646013476) (lf 3522841) (lf 3522841))) (node (node (lf 98967590600869) (lf 6715425583125804515368) (lf 98967590600869) (lf 98967590600869)) (node (lf 112163609419908) (lf 1157555957124677668) (lf 112163609419908) (lf 112163609419908)) (node (lf 14967038111) (lf 666610818095415310) (lf 14967038111) (lf 14967038111)) (node (lf 3408201) (lf 1044928579823796266) (lf 3408201) (lf 3408201)))) (node (node (node (lf 7379454313395251101828) (lf 9150485859658302554128) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026049777679) (lf 9371846805035894243374) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556295) (lf 6051198663690790535176) (lf 61028197556295) (lf 61028197556295)) (node (lf 1007735) (lf 909808496374530068) (lf 1007735) (lf 1007735))) (node (node (lf 117108525670533) (lf 8043591147639215128600) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639127) (lf 8855401035659521736776) (lf 12416639127) (lf 12416639127)) (node (lf 121510330785941) (lf 115458251046926) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153061708313116862) (lf 1125982378402938902) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 981886983952629915) (lf 9372080982320913285148) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228309023) (lf 17248911468) (lf 4228309023) (lf 4228309023)) (node (lf 121510733373595) (lf 11409457194) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309861) (lf 9224137740059081523238) (lf 3309861) (lf 3309861))) (node (node (lf 11342766215) (lf 7896044225443127574568) (lf 11342766215) (lf 11342766215)) (node (lf 13893165191) (lf 1157540564364312618) (lf 13893165191) (lf 13893165191)) (node (lf 2105561) (lf 7453232281387094294542) (lf 2105561) (lf 2105561)) (node (lf 3424597) (lf 9224263857341322543172) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 13221568645) (lf 3342703) (lf 909835984299442246) (lf 13221568645)) (node (lf 97318121808009) (lf 9298239969427482083368) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455598217) (lf 141300801110090) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117024664621220008) (lf 9224281842053018107918) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 87420906365067) (lf 7600770210677578252312) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288719377) (lf 9372062977818008420398) (lf 3288719377) (lf 3288719377)) (node (lf 8191291231262545068174) (lf 738665113598590984) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 113643749955258445950943288) (lf 738672810045767702) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 118207768879239) (lf 9298059816646293913624) (lf 118207768879239) (lf 118207768879239)) (node (lf 16711622825) (lf 9372081013107238862932) (lf 16711622825) (lf 16711622825)) (node (lf 119311441748167) (lf 90170020102166) (lf 119311441748167) (lf 119311441748167)) (node (lf 3350935) (lf 891797396534116378) (lf 3350935) (lf 3350935))) (node (node (lf 34636696838159) (lf 8855247890182446678046) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564861) (lf 738678859507204116) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 115462277578826) (lf 8389369933) (lf 8389369933)) (node (lf 3440941) (lf 9224443984833743274022) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122313) (lf 3416479) (lf 1044946172144058442) (lf 1122313)) (node (lf 102816082665643) (lf 7896107278036934131756) (lf 102816082665643) (lf 102816082665643)) (node (lf 181425459019851) (lf 141303217029230) (lf 181425459019851) (lf 181425459019851)) (node (lf 69826572574767) (lf 675621315885056020) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 26939175854089) (lf 7822176175558769311768) (lf 26939175854089) (lf 26939175854089)) (node (lf 16174686353) (lf 8855401025763917086774) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 7453376393276635529224) (lf 16174948559) (lf 16174948559)) (node (lf 8255135803) (lf 765694407810039830) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094462613) (lf 9372026936926361485336) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150619963546) (lf 1157516372826439688) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901717) (lf 127553684439066) (lf 8120901717) (lf 8120901717)) (node (lf 3490065) (lf 7305676355290286866468) (lf 3490065) (lf 3490065))) (node (node (lf 1319069) (lf 9371873817837565493278) (lf 1319069) (lf 1319069)) (node (lf 1613893) (lf 1157516374034399258) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 137454523727976) (lf 6376087583) (lf 6376087583)) (node (lf 3178821) (lf 9224263843047671382058) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110512261111943) (lf 8855148803294062952464) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304007577765) (lf 8043618181331607306286) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 127552476479496) (lf 114912724082885) (lf 114912724082885)) (node (lf 111225898279994892218925104) (lf 8781415872393642328084) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 29139004497941) (lf 7822203197156533583896) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148056213) (lf 8855419042361449857082) (lf 12148056213) (lf 12148056213)) (node (lf 64327135158341) (lf 1044909888260341768) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153060609606910172) (lf 8560199059796312801302) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 87421711769739) (lf 7379472334386467536924) (lf 87421711769739) (lf 87421711769739)) (node (lf 12685058205) (lf 17248206870) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 107763280150566) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 1044925281288912932) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 7896017203845363302440) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 1157532867514368038) (lf 47834058006599) (lf 47834058006599)) (node (lf 761945) (lf 675618017215954958) (lf 761945) (lf 761945)) (node (lf 3539273) (lf 1062942978467528746) (lf 3539273) (lf 3539273)))) (node (node (node (lf 10403045515) (lf 9372026932528314974224) (lf 10403045515) (lf 10403045515)) (node (lf 97318524477583) (lf 8043708253324154880046) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104501263) (lf 7748299118475156291592) (lf 52232104501263) (lf 52232104501263)) (node (lf 8121131061) (lf 945837293527777300) (lf 8121131061) (lf 8121131061))) (node (node (lf 954848893111279748) (lf 7600878297068635340824) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 855785096552431766) (lf 9372026963314640552008) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 990910679573217476) (lf 9530425358) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1056889) (lf 8707610884998695272474) (lf 1056889) (lf 1056889))) (node (node (lf 51131384569877) (lf 6715371534432717832222) (lf 51131384569877) (lf 51131384569877)) (node (lf 8523341855) (lf 1319030) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356811) (lf 111063828348996) (lf 138003676356811) (lf 138003676356811)) (node (lf 3227943) (lf 882796794214907942) (lf 3227943) (lf 3227943))) (node (node (lf 819750800968704134) (lf 9371783751342576058408) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 48933166964805) (lf 141298653642794) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908935) (lf 7305676343195658960910) (lf 1908935) (lf 1908935)) (node (lf 3539291) (lf 909834884787814468) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 1138823) (lf 3490145) (lf 1044942873474957380) (lf 1138823)) (node (lf 57727112241161) (lf 8043681228427855724584) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 141300398456900) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 130857454583974) (lf 7453367389375915655182) (lf 130857454583974) (lf 130857454583974))) (node (node (lf 13624500363) (lf 6420169582758764707864) (lf 13624500363) (lf 13624500363)) (node (lf 131404458746027) (lf 9371900848231422787630) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912858267791) (lf 7453160220494521352200) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523817079) (lf 1125981278891311124) (lf 8523817079) (lf 8523817079))) (node (node (lf 30238650343447) (lf 9297978751853001097240) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639541) (lf 9372026965513663807564) (lf 8120639541) (lf 8120639541)) (node (lf 990910679573102740) (lf 93468420816916) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2105585) (lf 7305676349792728727578) (lf 2105585) (lf 2105585))) (node (node (lf 10478164998020239958036) (lf 9150341752166807830558) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12819292335) (lf 1157533965415399438) (lf 12819292335) (lf 12819292335)) (node (lf 138003407855771) (lf 13154287684) (lf 138003407855771) (lf 138003407855771)) (node (lf 3424553) (lf 891803993603883046) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9597689991) (lf 3506545) (lf 1044943972986585158) (lf 9597689991)) (node (lf 128105521160329) (lf 6862972516317008347180) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906121) (lf 141301337981010) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 1044913186795225102) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113810124972175) (lf 9150296712871999160344) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583703081) (lf 9371864822732938641460) (lf 7583703081) (lf 7583703081)) (node (lf 1712209) (lf 7748398197666958622728) (lf 1712209) (lf 1712209)) (node (lf 140754200363192) (lf 7305658333195195957270) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 118209782145159) (lf 7896134288639582126104) (lf 118209782145159) (lf 118209782145159)) (node (lf 11585104751533025091610) (lf 9372026973210245202010) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 122609976533143) (lf 115458787917846) (lf 122609976533143) (lf 122609976533143)) (node (lf 3547567) (lf 9224416956638909235226) (lf 3547567) (lf 3547567))) (node (node (lf 122606218043535) (lf 7600959365160463040542) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548473) (lf 1157552657516003348) (lf 1548473) (lf 1548473)) (node (lf 16980353243) (lf 13556957258) (lf 16980353243) (lf 16980353243)) (node (lf 3359035) (lf 7748515309948968140842) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 111058594201674) (lf 22541666230281)) (node (lf 102266125508746) (lf 9298140892434703007788) (lf 102266125508746) (lf 102266125508746)) (node (lf 119860593524939) (lf 141304022384758) (lf 119860593524939) (lf 119860593524939)) (node (lf 17114734831) (lf 693635714394570772) (lf 17114734831) (lf 17114734831))) (node (node (lf 10035389090458612408328) (lf 9297915701458217795608) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 1523894) (lf 7822320309438543102010) (lf 1523894) (lf 1523894)) (node (lf 14027399313) (lf 891787500795248648) (lf 14027399313) (lf 14027399313)) (node (lf 1144052860663316666) (lf 8781532967083465801750) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 7969822190145161576596) (lf 6346436651858344083484) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094074925) (lf 1157540562082611208) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 93469494558756) (lf 14564384981) (lf 14564384981)) (node (lf 3277079) (lf 8781532974780047196196) (lf 3277079) (lf 3277079))) (node (node (lf 1315075283132653572) (lf 6641611585233067819048) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1459212463857246212) (lf 1157554856941944858) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 8523603999) (lf 15972876398) (lf 8523603999) (lf 8523603999)) (node (lf 3162439) (lf 909820591136653354) (lf 3162439) (lf 3162439)))) (node (node (node (lf 110512261111941) (lf 7379481334988652527632) (lf 110512261111941) (lf 110512261111941)) (node (lf 1062952877763674276) (lf 7600959373956556062766) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323589) (lf 7231763262812585050120) (lf 130306155323589) (lf 130306155323589)) (node (lf 9445818464107210014928) (lf 8781532965983954173972) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10182981059645553156100) (lf 9297942723055982067736) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 65424767508519) (lf 8855355999663247949896) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 81373390077966) (lf 64327135043605) (lf 64327135043605)) (node (lf 115457138711704186634616894) (lf 1044917584841736214) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120409073885339) (lf 7379517370382741323804) (lf 120409073885339) (lf 120409073885339)) (node (lf 9298010295745849426076) (lf 17248337958) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626072694811) (lf 137450094542886) (lf 67626072694811) (lf 67626072694811)) (node (lf 3359007) (lf 1125990074984349732) (lf 3359007) (lf 3359007))) (node (node (lf 161631833489447) (lf 7822239234749645635624) (lf 161631833489447) (lf 161631833489447)) (node (lf 13893181639) (lf 1157555957258895398) (lf 13893181639) (lf 13893181639)) (node (lf 1827025) (lf 693632415859687438) (lf 1827025) (lf 1827025)) (node (lf 3293515) (lf 1125993373519216682) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 2483101701) (lf 3211625) (lf 9224444001326417690692) (lf 2483101701)) (node (lf 97318121824421) (lf 9371864816135868874792) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147973) (lf 1157552660871446598) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 9224254820455253835790) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43432789811215) (lf 6346391613663047041048) (lf 43432789811215) (lf 43432789811215)) (node (lf 131404458745999) (lf 8855419035764380090414) (lf 131404458745999) (lf 131404458745999)) (node (lf 113813078204559) (lf 9224047651573859532808) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528440148023) (lf 693636813771980822) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1252030385236410391) (lf 7896044216647034552344) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416639145) (lf 9371927887421373104206) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003847) (lf 115458653700116) (lf 65426781003847) (lf 65426781003847)) (node (lf 3227907) (lf 765696606833295386) (lf 3227907) (lf 3227907))) (node (node (lf 990895282853224602) (lf 7379481342685233922078) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325167) (lf 1157554856136638478) (lf 17114325167) (lf 17114325167)) (node (lf 1810525) (lf 115462009143366) (lf 1810525) (lf 1810525)) (node (lf 3162411) (lf 909818392113397798) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134610055) (lf 3424633) (lf 1071965570885075014) (lf 10134610055)) (node (lf 8560118009301034107016) (lf 8855220876281263800364) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262138234951729288) (lf 141302814376040) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 138554573168844) (lf 78073245368334) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 6420178585566483398790) (lf 6420223625954293252120) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702673) (lf 8855274924974350483510) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 765686711362863112) (lf 5436448841) (lf 5436448841)) (node (lf 2056315) (lf 9224119716864478986262) (lf 2056315) (lf 2056315))) (node (node (lf 963870386419851398) (lf 9298086838244058185752) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819325099) (lf 9372081028500401651824) (lf 12819325099) (lf 12819325099)) (node (lf 972895731106496662) (lf 10067296278) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3326217) (lf 1071941381629263898) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627843104910) (lf 9150485867354883948574) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515697) (lf 1157533965952270358) (lf 1515697) (lf 1515697)) (node (lf 14832803997) (lf 130855977467986) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 882798993372381226) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205152083120300036) (lf 3539327) (lf 1126027458379694184) (lf 9740205152083120300036)) (node (lf 59926403964965) (lf 7600869301964008489006) (lf 59926403964965) (lf 59926403964965)) (node (lf 119860593516682) (lf 90169080578056) (lf 119860593516682) (lf 119860593516682)) (node (lf 140203773255855) (lf 738671710668357652) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 114910844559497) (lf 7600833261072361553944) (lf 114910844559497) (lf 114910844559497)) (node (lf 11363464596172608667668) (lf 9150485882748046737466) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 6107619411) (lf 8781559980984648679432) (lf 6107619411) (lf 6107619411)) (node (lf 68727732084797) (lf 7453376400973216923670) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 32437673631771) (lf 7379454319987958022172) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107757) (lf 141296371925000) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 115459727441956) (lf 14564368585) (lf 14564368585)) (node (lf 3424537) (lf 8781559996377811468324) (lf 3424537) (lf 3424537))) (node (node (lf 99517145063557) (lf 8855220874082240544808) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747289221) (lf 1157562553523453978) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967070879) (lf 16778215542) (lf 14967070879) (lf 14967070879)) (node (lf 3293511) (lf 945849388021465130) (lf 3293511) (lf 3293511)))) (node (node (node (lf 110512261243017) (lf 9371756716550672252944) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026049810471) (lf 8855337970971087274030) (lf 61026049810471) (lf 61026049810471)) (node (lf 1695823) (lf 639585921662042120) (lf 1695823) (lf 1695823)) (node (lf 974965) (lf 7748524305053594992660) (lf 974965) (lf 974965))) (node (node (lf 117108257235077) (lf 7527082313574408159256) (lf 117108257235077) (lf 117108257235077)) (node (lf 65425170161687) (lf 9150512912042392404040) (lf 65425170161687) (lf 65425170161687)) (node (lf 119311307530437) (lf 93468018163726) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773386943) (lf 1071939182606008342) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120409073868939) (lf 9371846795140289593372) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228341791) (lf 17248600134) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439179) (lf 115460130095146) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178789) (lf 8707628905994274553894) (lf 3178789) (lf 3178789))) (node (node (lf 11745435815) (lf 9150404808059149271080) (lf 11745435815) (lf 11745435815)) (node (lf 13490512007) (lf 1157532867782803498) (lf 13490512007) (lf 13490512007)) (node (lf 1810641) (lf 738668412133474318) (lf 1810641) (lf 1810641)) (node (lf 3490125) (lf 8781541999571487998020) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 4630814725) (lf 3244399) (lf 7748542346939895201862) (lf 4630814725)) (node (lf 97318121824393) (lf 8855401018067335692328) (lf 97318121824393) (lf 97318121824393)) (node (lf 119310502125705) (lf 1157562556476244038) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803273) (lf 8781559984283183562766) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1216014782356914191) (lf 6862900447727854010392) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 8781505959783715651726) (lf 9298239972726016966702) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439662223) (lf 7453223270889304653832) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826975031351) (lf 7231862349700968775702) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 87421443301511) (lf 7896107267041817853976) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416622745) (lf 9372062995410194464846) (lf 12416622745) (lf 12416622745)) (node (lf 65427317907479) (lf 9933078548) (lf 65427317907479) (lf 65427317907479)) (node (lf 3293443) (lf 8781532969282489057306) (lf 3293443) (lf 3293443))) (node (node (lf 34636696870935) (lf 9150368773764572102686) (lf 34636696870935) (lf 34636696870935)) (node (lf 1056829) (lf 1157507577538592788) (lf 1056829) (lf 1056829)) (node (lf 6241820749) (lf 13288505414) (lf 6241820749) (lf 6241820749)) (node (lf 3309867) (lf 8781713119864653971494) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 945866980341727306) (lf 13355901063)) (node (lf 163830319906859) (lf 8043618180232095678508) (lf 163830319906859) (lf 163830319906859)) (node (lf 50033081294923) (lf 141303082811500) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135039063399170220) (lf 7231799298206673846292) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 7600842271574581174406) (lf 7379454317788934766616) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16174686381) (lf 8855337975369133785142) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 882780301540491272) (lf 7583965201) (lf 7583965201)) (node (lf 8523833435) (lf 7748398205363540017174) (lf 8523833435) (lf 8523833435))) (node (node (lf 84628054252200188107210760) (lf 9150548914451132366872) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845856939) (lf 17248092168) (lf 16845856939) (lf 16845856939)) (node (lf 5973401685) (lf 107762474844186) (lf 5973401685) (lf 5973401685)) (node (lf 3408145) (lf 1125984577426210842) (lf 3408145) (lf 3408145))) (node (node (lf 270361) (lf 8855364983772758523934) (lf 270361) (lf 270361)) (node (lf 2105521) (lf 1157555956185153558) (lf 2105521) (lf 2105521)) (node (lf 1826911) (lf 130857453863016) (lf 1826911) (lf 1826911)) (node (lf 3473729) (lf 8781541985277836836906) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110510650499207) (lf 6198817656675055681552) (lf 1126030756914561134) (lf 110510650499207)) (node (lf 130304007577771) (lf 8855256906177794457646) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710789) (lf 108860778528776) (lf 59928551710789) (lf 59928551710789)) (node (lf 111225898279995991999184976) (lf 7231889370199221420052) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 936845490254913672) (lf 7379481339386699038744) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12416622741) (lf 9298086856935755857978) (lf 12416622741) (lf 12416622741)) (node (lf 14631469267) (lf 945830696323792904) (lf 14631469267) (lf 14631469267)) (node (lf 114852675792886373586534460) (lf 891795197376643094) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1270046982769180699) (lf 9297915703657241051164) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12685107357) (lf 10805739540) (lf 12685107357) (lf 12685107357)) (node (lf 14564270233) (lf 11006804004) (lf 14564270233) (lf 14564270233)) (node (lf 3195163) (lf 945846089486581796) (lf 3195163) (lf 3195163))) (node (node (lf 94569275629700) (lf 7379508369780556333096) (lf 94569275629700) (lf 94569275629700)) (node (lf 116561655931012) (lf 141298250989604) (lf 116561655931012) (lf 116561655931012)) (node (lf 17114587343) (lf 6272568603073497448462) (lf 17114587343) (lf 17114587343)) (node (lf 3424585) (lf 1044928579958013994) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7379454317793297612932) (lf 9371864802941729341456) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61027123585039) (lf 9371864819434403758126) (lf 61027123585039) (lf 61027123585039)) (node (lf 43435743043599) (lf 6124985639985762959368) (lf 43435743043599) (lf 43435743043599)) (node (lf 974931) (lf 909808496508747796) (lf 974931) (lf 974931))) (node (node (lf 117110136348821) (lf 6863008534118911098904) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819292327) (lf 9150548940839411433544) (lf 12819292327) (lf 12819292327)) (node (lf 117112149942421) (lf 127552879132686) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105473) (lf 1125982378402955286) (lf 2105473) (lf 2105473))) (node (node (lf 981886983818403978) (lf 6346436652957855711262) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8523341879) (lf 17248927854) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066955) (lf 11409473578) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326245) (lf 7305793449980110340134) (lf 3326245) (lf 3326245))) (node (node (lf 100617059360903) (lf 8043618178033072422952) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430036103) (lf 1157552658992398378) (lf 14430036103) (lf 14430036103)) (node (lf 2105553) (lf 8707610878401625505806) (lf 2105553) (lf 2105553)) (node (lf 3424599) (lf 8560199085085080240196) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 11074183301) (lf 3375473) (lf 9224281872839343685702) (lf 11074183301)) (node (lf 128104984289445) (lf 9372026945722454507560) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906181) (lf 141300801126474) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 945833994858676238) (lf 1941613) (lf 1941613))) (node (node (lf 96216999387275) (lf 7822131139562495524888) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583703087) (lf 9372080992216517935150) (lf 7583703087) (lf 7583703087)) (node (lf 8781587041621250719886) (lf 7453232278088559411208) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 113643749955258445950812216) (lf 738672810179985430) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118209782161559) (lf 9371846792941266337816) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622809) (lf 9150666042126304673878) (lf 16711622809) (lf 16711622809)) (node (lf 119311441748119) (lf 93468555034646) (lf 119311441748119) (lf 119311441748119)) (node (lf 3416479) (lf 9224263834251578359834) (lf 3416479) (lf 3416479))) (node (node (lf 52228882882575) (lf 9371756724247253647390) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564857) (lf 1157515274120101908) (lf 1564857) (lf 1564857)) (node (lf 6241755165) (lf 127556905664586) (lf 6241755165) (lf 6241755165)) (node (lf 3457325) (lf 91267384901670) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13745036271621) (lf 3441021) (lf 9224416983027188301898) (lf 13745036271621)) (node (lf 96218878664843) (lf 8855337969871575646252) (lf 96218878664843) (lf 96218878664843)) (node (lf 120410416455883) (lf 141303217045614) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856700463) (lf 9224047658170929299476) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 44531361898505) (lf 7895963151853741735960) (lf 44531361898505) (lf 44531361898505)) (node (lf 8855234388183685070992) (lf 9150548930943806783542) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027432137) (lf 7748524298456525225992) (lf 14027432137) (lf 14027432137)) (node (lf 140204713140411) (lf 765694407944257558) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 119307280507017) (lf 9372062965723380514840) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548349) (lf 1157532865501102088) (lf 1548349) (lf 1548349)) (node (lf 8120901705) (lf 129752707727386) (lf 8120901705) (lf 8120901705)) (node (lf 3522833) (lf 7453250307880231714852) (lf 3522833) (lf 3522833))) (node (node (lf 1319065) (lf 9371900839435329765406) (lf 1319065) (lf 1319065)) (node (lf 46734412161093) (lf 1157518573057687578) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 130857722298476) (lf 8523604055) (lf 8523604055)) (node (lf 3195205) (lf 7748542331546732412970) (lf 3195205) (lf 3195205)))) (node (node (node (lf 84122371432581) (lf 9371657637358869921808) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304812884133) (lf 8855274920576303972398) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323595) (lf 130851011411976) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192107217) (lf 765693308298412052) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46731190542357) (lf 7895990173451506008088) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996881045) (lf 9298140900131284402234) (lf 103915996881045) (lf 103915996881045)) (node (lf 46734814781461) (lf 8781713103371979554824) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153060609606910140) (lf 909809595886157846) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 102815008792731) (lf 7379481341585722294300) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091061) (lf 17248239642) (lf 16980091061) (lf 16980091061)) (node (lf 51133398212635) (lf 127554489745446) (lf 51133398212635) (lf 51133398212635)) (node (lf 3391773) (lf 1071946879187402788) (lf 3391773) (lf 3391773))) (node (node (lf 30239724216359) (lf 8043591156435308150824) (lf 30239724216359) (lf 30239724216359)) (node (lf 179225630408775) (lf 1157533967026012198) (lf 179225630408775) (lf 179225630408775)) (node (lf 1056861) (lf 675618017350172686) (lf 1056861) (lf 1056861)) (node (lf 3162443) (lf 1071950177588068394) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11476787339) (lf 9372062961325334003728) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221927) (lf 8855364992568851546158) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197523471) (lf 8559955857719852957704) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727597867093) (lf 1044916485330108436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954862087519273109) (lf 7822239225953552613400) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1515577) (lf 9298276015816687157320) (lf 1515577) (lf 1515577)) (node (lf 8117540287063797563540) (lf 82473304375316) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1056881) (lf 8781397861293667696666) (lf 1056881) (lf 1056881))) (node (node (lf 10478020867438799962132) (lf 6862945487022662680606) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12819325111) (lf 2105462) (lf 12819325111) (lf 12819325111)) (node (lf 122610245001371) (lf 115461874925636) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 882796794349125670) (lf 3260711) (lf 3260711))) (node (node (lf 1384489) (lf 7527172394363048755240) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 1157562554597195818) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908903) (lf 7453250295785603809294) (lf 1908903) (lf 1908903)) (node (lf 3318163) (lf 9224281871739832057924) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p31039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5288bcf531ea319bc7a8510d8aa61d1a850c439214208e2883c20f077536d60df855702911d1e0df81488e630e0419e456783760e0c0d4450d8e6220e43f0448d8136444c3e542e5808200fc0ca910d05ca12342b38d770e8e36d404880870a1a369a849d0630fc136d6005803d020a010401f8195221a159c0ee808b0e8e09d4004803b0c02371a3a3c00f001a43e4171867121fa0b0a2b3c041007e065488682e51aee373c020803f066e0b1c1718746891b010401f8195221a0b94082800d002215746da85670ad2424c24680871a1a35f43bf8d9c891b0774045803d0016369c227800908de00ec2468dc704ea441a88ac09b0efa444e4158732a127341c6b4877f1add36d62ae8041007e065488682e503ba04140068011212615946bb91131a32362c3bf8db4a2270cdc36582c7058a0e2c888c30d05f9424e020803f032a4434006800f1aee373c19b9093010e0b1468682dd1a99424e020803f032a44346e78d77212609ac8855093832a424c0209106a12700fc020800d001e11bc04890f905c6444422780871a0e424c6a351119a1a3534849c2dd0585143638a843d06421f8438687432126043a285c50d0a161782887c03b001144361788746a2170cdc12451098c0217f47ad510781361ccc388877d03c943ee17190faa20b1be42e186eaa2071be437551018df616841cd81870f6620f43af50ff8dfe196c3dbc39b104620943db477f89ee135a38ac15b0eb61c543f2843c8e8f043c3a387150efe079a87ecd5705ba34525b1d0a108750b96172804104da41dc175c791046d0b96020803f032a09b487c82eb05ca02f40dc800d001e002c125834d21fa061c3af871f0f660e6c5b18b5905ba076a87ec195007e010413690f905c616540f2877b0e1a1d5c0ad90fb86420b1a2efc7a30f4a1c7c39087b30ec20e6c2ef8186a1f3078408790f78efe43d640c8746a1e71c1c3818701163218f45894a778e0e1c0c3808a9f1532188453b50f18bee17c40148009003a11b2877c3b7075a008c13450ed8bee0ee41db80d293f31c1c38289fb13e2182c4fc50a78ffe1f3a837d0a7087930a6875823a8e1f1c3c0004bfb84da08ea3c9cb7f17f61c0c380906f0bf61b1419087070e0a30a43c9865104d643b411d87910e1a1dec3e481e903ca43bc878860f0d262cb2878d06f17f61c0c38086c506421c1c3c9865104d643b411d87910e1a1f243bd81e90d2a0f82877c68f0c220f82876c7030e021b1419b8b68983b07940e48b718ede1de23f1d0a50eb11e4e38187010d8a0cdc5b4879317f611bc38187010d86157436283210bf641bc6148c1d0e221f8c21e8b70983b1f2c1ef83fb07fe100c33790ed0f2e1c643f3843d183943b638387030bee17c43378239169e301c125801d0c6211ac1ea4c298cde30ba3c9d06f17f617ec38187010d8a0cdc3618c290cee1e4a865c19302b52f5e383870521951e4e876832103ba1c1c38083b7074a2ff461890ef0ca20a4404090f1219e0f842888bbb005e002400580010e161c3c38687110ef61e4c5eb50f18f921f3c38687190f221e045ebc23503ca092c5eb50ef88de10fc86a83df0f331f4411d871d8e3a1e62876c7070e0209ac32884950cee2ff41368b9498531c0c38086c30b0630a2837d06f17f543ae3cb90e980021c5e38c8716a0df180483750e78cde304a872c43d214208ea871d09507bd438638e8782a1bf1e0c1f190dd8e3a1f4286dc8390e6143662928037025d2f5e0ff8207040a2d445eb90d78036075a86ac3fb07fe100c6048b5121a700741ea50d1803a0022867c3ff080630245a890cd803a41f2560c7070e0a183c3088ac0a197183c3088b1ea19320ac3f14bfb8e061c045fd86c2a187005c0e54c25a18630923bbc71d0eed2fee5fd90c1a18230a2863c7070e0642da862c1cb0f1f1dbc3c750c38ce630f2860c6770ce6310a85dc7070e0642ea83fc00120fe072a07cc0f9001142fe0148008a17b1c1c38287030e022cb43408b2ea177096c31850b984de08da85bc4630c5d42d613a81e897f71c0c38085830d8a0cdc5fd50b3987e11d460a50b181c22ea2857c01f020542b63378b92a15717d42f8801f0046141a3b7c8370edd42a621d90a780021f8c852c82b0e1d422602b80d497f741cc190855d0e0e1c0c844862f06422fec2ae845120be1e5c38c87e70876423a851c6971539422e34b868f162d42260ee83a5076e0a4c85185fd17f60edc1d6826f20be422c84787970e321f9c21d908904ca28c2851d06f17f6417c847879708ea2a5e84f843c94631c1c3818a97146142863cb909f8ffe1f9a84ec70d0ef6424684882c6a13711d484cc43d212f0f8c84ad0750fc11ef641b87bca1270b8c163509185c607a254bc7070e0618943138a96946328c43108a2ea11f307c846c66f1839422e38387050e0630e46218c310caa2a5433d8a96a11319bc61b5073a0e630f283bc70d0ef60792837d06f18252fee83b8bfaa10f0bc40f35085805e0022841c1c92103000483fc76f106e1c2283ec027001141ee5e6866f179541e600981caa0ef19bc5fe507590721f22839c66f187d41c64158792a0df19bc60a506d8e0a1c0c5278a810d022a0a835c52509b130a6613866f185141a682f906783d241963c8906390721dea830c47507c5417e137823aa0bb12cc153860f0cb5) (ReplayFast.packedGroup 6 0x4504447879d07760aec45286bf22be226c8b0c5b3031d457e2cb86250f4145761f4803a8d7f00fc020888d11060d7400780f72282223c44f8343069e225c0ab88a90eae16d438687430222043c28482dd0dc2135436086bf114622ac26686971eb11e7638187050e0e22a445388a50b320d3c33f853d0c4613b412987f510621e728adc3c90a0d453e0ca803f007a003c008800d037202fc05e8043029a0b944a281a911262264441800b229e0cfc1b08365111e22a42ce889b22b60f2444f81db0d0a355a8adc1db1a911fbe29a85490aaa153c45088a7113e0c1c34185990a2d16762ce86270f43094c22d87a110121fba8a7c1b9017a00fc0ca82e5007a003c008800d017e0104021814d128a06a4449914f110606f444683bb05660aec44788a5068e1bfc0c7858f0b5e16cc2da889f113622a4342862704a61b5c3cf882510814566180869722af0e6c88191558f62454e4238844a2a3153c080514f801a003c37b87010e061c1445588a9114e0d2c340830705a61e8c38f87b307360dc41bb8157021e44ee3ab913790721d0a895c6f70e021c0c38288ab1152229c1bd912786960c1c891c6810bbd06a601e8011001a06e405f803f008605340ca82e5128a041404581bb035206ac1c6839d0bc617640c78976a21f235c04889129aa71a3434b89368b630d04180839b0b620b3a6a2c83d0f4526c6474809112612636469809111f92626004821512ff08b401c8430842b0854207910e92f3234404888f092ef221c048888a928b041404581bf02861d1c29a85e50bda154c2ab85590a9a06ac4d589a9135e2514074899b0d060c1c28b859913620d940c745df85a60e6c2d8c7a3107a1eca28bc6fd09da1fcc38f8803105a178428b869e84e30acc156898d22360d1c16987a30f4a1c7c39087b30f3a0e6c138825085cb06540a68105007e010405e81b90116003400789890d5e0b9417f839f074e44a42d8888d062a0c3c4498895069244d4891833d04620b3c3d285df0e420dcc3ce889104a208f444745b1874e0e7c17f831706360c4489b897f12fa25ec19e834904620b3c3d285df0e420dcc3ce897904a208f44bb42e593121abc1728195020a010c01f8041017a02fc0dc800d0022003c01e800b224e351444688991aa62d6c6848d0316b22d5c682820f042a44ac1dd913b11260734447834d0b620d341e4889b0b3e061c3b187230f3e094c30f86270dbe22a289dc369069244ec44f859b030e1d7c38f87b307360c1c45385550d5544ee1a483690a9e0f2444d859f030e1d7c38f87b307360c1c35588a6a25744ec1aa8259112e0c8c6834d5391321abc0bd800d0022003c005914f225635246a980fca2570b74895514f801a0044007800b229e0b6c8a0888f113205ec16e80fd16ca452c6a4514f82f6453600580fa8eb320ac3ac4d53874a0e841ce84fb1aa61b841a888a8a25705ec07d4d458d5e05ec08281bf02861d1c2f685f50aa6155c2ac912b020626a44d7839d05ba0f5c3708f490cfe26c24c4c2e5032a05340828043007e010405e81b901160034008800f007a002c6a2839f225205ec4c4888d062a03ec68182111a0926261d983b1075e0e9c0bd8105062e0c6c18f913712fe26044c3897b0aae0d240a28103229a074c4bb8d4909f60f244c18d570b3e1a040c389890ec61b8c391861f0f3e094a8a6c1d91ab60cdc13045b1913e0f642cd81870ec61c8c3cf82530c3e12fc2d8866d114a188c4545139850609226a9c4fb0792226c2cf81870ec61c8c3f6845b0c3e1b8c4548621114a131430c866c9a8b002c01e800f002200340dc80bf008200fc02182e5020a449c6a9817b032a44e48a68d452285452e1a684fb0792226c2cf81870ec61c8c3cf82530c3e189c37188a89a8b351416e914aa29b00fc01e8105224e0654020800b001e004400681b9017e010c1728d53227222348a681cd1a8b356c8a48d44a29b00f401f8105224e0654005800f002200340dc80bf0082010c1728d53227205ec07d914b9a3234148a4c333228f0bdc1635139874605ec08281430e8e14d42a985570ab215340818981135626a44d7859b0dfa451c4c6834d2271451e0e6914587ae35226a9c1951aa544ee16c81daa20f186c3564d5382f644ac44688992276450c6a98b5b1a062d5c68282d9220d354e44780fd05ba0b6c5b28b611a920eec1e482bb1136229431286331aa5450e07d81db1a0544ee159913b228203ec5ad8d0316ae09641dd514185660d6c0e6913f96ca2d841dd513b856644ec89ec2b306b60734130513b81f62d6c5ab83bb06aa0b12895c17b020a1d1c89585350aa6155c2ac854d131a26ac4d489af069a166c37e9139830e1d7c3b0871f0e42200c3fa850b09d144d61a49134a26306fc3a385f5077544ae0df91310285449e0a6808b037606a40a6912702a644aa89bc34505fe0c5c18d831112f625f489ac36b2267177c1675131837e1d1c2fa85530aae040c4c0912f86b60acc1dd512d837e050a895c3a3011606ac1c685e50b9e17643a388e1012224a2894c1bb0351449e1d1808b03560e0c1c685e50bb21d1c892c90d01222352891c97f0636225a890c47707bd447e3b2839b0e4a1ee288ec8c71b6a282a5eccbd917b60eea857c0fb221a42ba88dc98f1b6a224288cc7030b6316c437142eb8e1a0baa3cac75b1032)) (q (ReplayFast.packedGroup 6 0x11dc4934743a1f20eec16d8d048e1b245c4448919123e242c47c86970b2a0dc435d81810dce454c3ae436d811606ec0d885db0bb217542f485e50b6e06e41a983bb05660ab488789b112ee441c19d834d02fe1d743af87630e521c7c39188450f661e7c128836d058226321b6c3771aa6440c1cd8273060a239219dc8cb0122233a0b0c105011606ec0d885db0baa173c2db8145035200fc02080bf03720034008800f007a002c19d86eb02c222c444288c5118222fc1a4836c8dd71be437e893e86db16540bf853b06850586005800f002200340a2808b020a44a40dd81b10bd2058401e80bf017a010401f81a90676176c2ec85cf0bce178c0c981b901f605dc04180852286340c5ac8d071a1a092c15983bb067e0d8c12f846b0dd61e844bb875702fe0b8c3af810f0e3e1d0c3d9870d0f2208dc11c809106da24b4183839a8f4307bc1484757837226344d88977060218641bb910112211bae47a88f1086e23ba19dc105011606ec0d885db0baa173c2f485e30b6e06e419d88b1110a232446088bf069205fc37c85950eba1d7c394871f0ff6200c285856d0d5e1aec35888b5118e0d64370433b811606ec0d885cf0bd2179c2f285e32252058419d461b8df20e4e47c88ed0c32242a19dc0fb02ee02148a18d091a060acc1dd825f08d60f5430d82e5845a181421841618376450c1598355077505160dd81a9020a010c02080bd017e06e4045800d0022003c01e800b02c20bfc1cf83a7075e0ecc18b831b06220c7c89481b10b6e178c2f285e70b9e17542ec85db028a0e4c172815f01d60cec375861913d627a427489e68dd727d44fb84e913e50cee4ef89db09d22772172c041072606a402180bd0372022c006800f05ca1d5c0bb833b13ae253c1a486eb02fd1d5e04182910c060a5a1c9c6f90dfa288a19dc1a9008202f405f81b901160034007803d00160b941c986eb02fe25644a9894b129a255429d837705de1a048ac89570c721b8419d82968dd70034007875f0ec21c7c39087b30f4a0e6c16789e306ee27521c9c3930eae25644a9894b129a2554004868d0a760d1c4a3823d05220a5c01c863908621bac304884b0d421c8441747578692277c4f089dd0b2a14ec2d8c181068717843af883d10050b960dc82e506860d240bf87610e421e94167434392a202444a442e5938e02444ec4161837604140a187470a6a17942f685f50aa6155c2ac854d035606c41b4838307120e341c8834302c203a43ab87a105ca1be437e8b0085cb21042c882e5154616c45594841954a16c455a47a195e62a8455886fd0b611d5e56786fd158e2b2456584e98b220b921a1c369068627c450489e5129e0d1437e8305099b447c0bf434382060da4266895f12ce25bc4b5896d12d21a3c37c830509d207344ae834304660e6c12887b3107a1e6a274c3d71e9513361d0839d099a05fc3af87610ec61c7c390872310061fd43cf86bf039a1d5c2cd84e909da21043d0825304a2187c11986e314e219fc53947a1947a1e84520484195922b3c3d0c6fd0a151d5e51d8ac714d208cc12846bf845217fc11744cd87420e741a28351069a2b4451a81cd0452452437043978b1e16a42d788a3113e0b962dc84cc835306e405f80bd008200fc021819505ca06a40458105029a0e7c8948397111a1a1618a830f058518661b585b08b7f08f40f68290872f0ec41d382ff029a04140068011001e00f418b831b06220c7c4a1898112fa25ec4c38557028a03ac4c286830a7a0bbc1a0815709d61d5c4c1870d0b2e1d0c28b811085df1bf416987a30e3e1ecc416839b05de1a7a0d4c2e5032a0534021803f008202f405f81b9001a0044007803d128a06a4441888d113206f435f839d07420e941cb85bf031a16bc2d985b5113e226c45482e1039a223c1a786188b7f0e5c35f83a507420e740ca803f007a003c008800d037202fc05e80410086053417289450352220c0de8899111a002c07b889f0b7e223c342889b0c320d3c45485b5031d18662cb915f114a131430c866d0c3e1e82342c195007e00f4008800d037202fc021814d05ca25140d488830d7e0e7427545bf81ee05340e684eb07b23522275c1bd22c10e5e01e8011001a06e405f803f008605340ca82e5128a06a444986bf073a065401f803d002200340dc80bf017a010c0a682e5128a06a444181bd22ce227c0c7858f0b5216cc2da88a3113622a41cb86fb0d0a16fc35a86d3107e210439087230fea1fb4275856508b1133629b84cd0bc213a4403c803107a1fca2dfc369112e055c1bf83850eae2254455870d06021be43a1839b02221ee429b85bf0e4a201c2f051638702458c44b43978b2e1afc1b481a9007a004400681b9017e00fc021814d032a0b944a28105072e0d0444b815706fe0e141c08757112a22ac88d870d01221d0c08885370b7e1a5c2f0880110061ca438f88450fd61b9c22c91698ad21c528b3c6bf073a065401f803d002200340dc80bf0086053417289450352220c8b2c1bd0b5e063a8b1c369070e0e3c44a88ab229f1be42d846bf832a00fc01e800f002200340dc80bf017a0104021814d05ca25140d48883037a22348a7835d0d7e06342d985b52282226c454888f069e167235fc195007e00f40078011001a06e405f80bd0082010c0a682e5128a06a4441914f06ba06f444680f7113e) (ReplayFast.packedGroup 6 0x168c041913d0a9e0e941d183a1073a02f40dc800d001e25541178d490836103c27b88410bf2352c6a7808f0b92250a4aac2dd02fd2106441914b111d158e2a783a5074604142ba84bb066205d42e585a30bf1105607e8171070210542ba43b58a1605140828043007e003401e8563076a2d6c5ab857510820ab41dd484182fe003c2b1800d108125262a785008aeb15d44a843b58ac605fc2df81450082022c0068011001e002c4a483b5076e3424681820f0f4234140ba8321066a341c13681e5129741945fd494996b634245ab83bb12770d4c0ba87a18976172c4ac87570bf210fc336c54f07b1158e0bf85bf0a160514021803f01160044007803d0016158c156866d0f4205c2445c5c90bf119b6156800f06a60b7489f45eb8e0e13143364229855a252400481ed0451158e07e8105011615d44a8856302ea05c42d185cb010a0b745b28b610eae35222b1c0fd0a9e022c20a808502de17ac1da83b705ba35246a684f709f6353c3ab91070bae1744160833911a6356c6ac85631aa624ea2f5c353097617ac24e888b081e0b74117488b96d62db41dd45eb8bd217ac1dd479f879216ac23444158976153c386861508610a362e584bb074a0e8c2d2843f0bf2128424e8415051a08b219dc88b11e2243419d88fc8e87220c44a88970676224a38cc7070cd915d6048808f223505fe005850b0b7e03ec0a281a9007e02f40dc800d0022003c0bf857504d60e040ba81710aba020c04291431a0e343412582370f2e1c643f3894b087915d61d283a301f6022c2ba808516b234243cf833112ba05d22bac3a5074603ec045817302e20e144aa84bb0e1a172c24e85750e86153c2fc49558f3e1be44d8417f8016142c2df80fb028a06a4082803f017a06e4045800d0022003c01e817f04d60ab44aa8083010a2d6c5ac914316ae341c1488d0d04960eec0f58355046e05d43cb855d0e321f9c21e808f112a225c30c889292ab0ab407d817122860d544aa894917462e841dd417f81f6022c4ab808516b634248a18b5705660eec1aa817502fe25762e5875712b3168c2d283d882ff2d6c5ab83bb067e06e44bb817f12f1255e07d817122860d541598b5b16ae0eea4aacb9f173a0eea425c4bf0e1a172c167c43f093905fe0bf87610e421e9416783071096254e38288ce8c370e3c1c083870c35254644e808d11b5253613681e09297023c8b188928f3f0da40dc897712f21e7c1a4817f0aaa1d7c425871f060e1ecc1cd47a7871e0e043d34949842a00240f6822c928f0e0448fc387058d245e32a864291f3043447e479f874a0da40dc897712f20d240bf875f0e3e1ecc1cd8307220e212a174c2ad069a05fc3ae875f0ec61ca438f8723108a1ecc3cf825104620a4414b81eb0c72193c47c891f0df2440c174839a8b7f142c0d4800d001e002c2df475789761d5c2fc48d3912a023446945bf8b7e245c68049438a22249a48bc2dd1a6516fe07d8d008a1700f408287470aae154c0df81430016040c008800f00160b748a24161887e11aa0afc15f0122023c4c7415f934e0234533414583520414021803f008202f405f81b901160034008800f007a002c0dd814502c20bfc1cf9129036216dc2e785d50bb2176c285815f02ba16fc45b88c9118222fc45a86f906e21aec48b8313061a2314458868b068224fe3738919a2aa0e6a48bc8c90df222fc27488bd0d760dc445986970c321b9c4588845063203dc39488c51cd6200429d83c90bc2164c45c45bf8372022c18a830f063a186c37585bf001207b41f7803a8b7f06e44bc898d0c324492285c105011606ec1cf81b10bb617542e785e30b6e0ecc1d381b90b7e221446488c1117e1be42ca81810eba1d7c394871f0ff6200c285856d0d5e1ac437088c68b7f041404581bb073e06c42ed85d90b9e44a417f8315061e245c1d7839f0b7e1e8604187a08b7f0c541d7839f02ee450c2df8008922f06e44d8897712f226341a48377226505860b089118712242e1c182c691eb073411748ef9a2e03dc1ec8d888f4f222448f890b068a05fc3ae87290f4e0c9c35786bb0d66246448e85a70dc1233e2aa9106909724b404888e48c37186c48f4757881a12723a1c43f07b23422386c3e900110cee180913482c305140dd8105007e010405f81b901160034008800b225206c42f185cf0baa176c0b0815d02be0b141ae833b1192230445f86f909d222f41b6c0f703210cee08282c705fa07c40044161820a022c0dd81b10bb617542e785e90bc616dc0a281a9007e010405f81b9001a058419d88851192230445f86f90b2a06043ae875f0e521c7c3fd88030a1615b435786bb0d6222d446383530dc10cee082808b037606c42ed85e90bca0514021803f06761be43759107123d0cee0458105037606c42f481610bb617642ea85cf0b6e05140c981a9008600fc02080bd03720034007836d0676443c386826b055a07ac17187428677003c00680bd007e010c08281a9028a05841b6808b225206ec0d885e9225e17642ea85cf0bce17942f181b90eae0ab44bb833b069a05fc3b187230f3e094c30f800d0022002c0bb808508d613644258d090a020f62425c00d001e43f416e84d90ce6353a3abc011001e00f400583bb10961d5c042817690970034007884185b2340a3abc0fd05be08bc6a48d4d081e13dc6a58d4f0a22))) (q (q (ReplayFast.packedGroup 6 0x6f42db8901126e24cc18086fd0d061864177890f067e0e8a2dbc2ad037a043448288ff0dfa0c1c2db868309d20eec28b89030b2e0a3447d45b1924e0e5c47c4563855a04142d8856309760d2416f85bf070e185e0f582fc8b7f06f42df8901126e1bf430c890f06ae0e041dd870112721a345bf45bf821a24142db85bf0e0224242efc68b16fd16fe0de83bb071e0e0448488f70d160d0448184158b5210522dbc3070dfa0cfc1b2839b120e1ecc340871f0f460b4a2b1c2ad037a0e5c47e83010b6e0d2449686fd0c3224341ab83bb0e06158c49745b7871e0e04498914f121916c608288f105be167e479810d11d60e5e1c38396875702340de81050372022c2ba88d109760eac29a85e50bda17d42a485550a9e237c47288dd0dfa0c1c34184e90a2e23842cb88d9076b10fc3ab8468875712ec046819f033a04140dc834911ca1bf418382df11be043446983b507561c0c47385638696448a1d5c1bd075617e21dac5a90b5e238427488dc875714ec18386fd0b96175c47088e90d160d0446a84cd05660aec46588e3068e094e1cd87b10f661ed4394871f0e4221143cd882f2206094c1bdc6550d410d0618386fd06810856005803d001e004400680bf017a00fc021814502fe059c0dc808b1126085413582ad22c60e5c44a837b12a6229a1bdc17f037a051401f80bd0372003400786fd060e18641bd889701360d5c39983bb0e221c0c3a288a902220d2c340853b05dd0e5e15681eb053217ec116437b860e1bf40de8619112e0d5c1dd87010e061c1c45588a9114a0ddc346834b0c76246488243498e0a441a10ac893037a04140dc808b0aea446c1a482150a6a17b42a485550a9e1fbc45088a7113e22a437e83070d0613a41b28517114606342cb81651096226a10ac893225612ec0de83ab1142085488388a70dfa0dea10ac3ab1142224c44a9107114e1bf43478619112e0e5c1ab84bb037a06340b1870d086210ac10a8e4e869345440de88932256233c45386fd09760eac450834906f70dec1cb85f886f70c1c37e85b70b96175c45188ab0d160dec1da84cd112e0d061a086bb127d13360de835706fe0eea1dac37b060e1bf415982bb111e22941a3863d22ad0eae25d81bd0ba20f942fc842b0b5e0d362d983d88693224c0de912b119e229c37e88950c32225c18384bb020a228429d8349113e1a0c28b84e90b1e10544514349914e2254450868f06e61bf425d8893037a16bc2fc85b70bae22ac1a482b30576223c45283470c7a45621a4c35722ca058c6ac89891b110c760de818e82cf06f408281b902861d1c6da80e901d614d42f685f30ab215340b3808d063a0ab41628357070244c218ec1b902be29a45358a4d14e21a0c18386fd0a2e13a42cb8a6d14ca10fc138c3d708d1060626a858a82cf04143a3854d0ab206f40a180eb01d236d40bd89ab135225144cd89af0d06062418386fd04e213a489889ad06d2059c4d183410bbd05fe0a281a9008600fc02080bd037200340bf82ff03020c7445b8981129e0c5c18f819d13ae0eac504431d85fe0c5418d831d11da226444483b5123506060bf82ff028a06a4082803f008202f40dc800d03020cec4468885011a067404788af1176142c266834911620c341a6450b89760ecc1d786f90dfa1bfc46488c51186193c1d8c6170cd50cee18b8311058506060bf83b307620ebc1cf82ff028a06a401f80bd0372022c0068011001e002c18a830f06360c740c08d010a163424681821103b60a4411e81750e86023c3d0833a8a1706e4469850b011a0dcc44188930756229a285c891110e234447283b5833a0eae1a486fd09990e4e048808f112106060bf831b062a45320bfc14503520414021803f008202fc0dc800d007a05fc0c088b71302253c3a3819f0a6a154c2ac8a031412166c37e85b0830305fc0a281a9020a00fc02080bd017e06e4045800d0022003c01e800b1b6a2234046808f115e22ec0c0839316b634246818b5703b2075c3d0835b055605d41d1c38107750e4e0828b991c822e6c0ec81d705560d6c1dd8387069b22cc08688bf0a920b7e2e883e50a61060625d81051b6a22141c980fb01fa0e8c04180850f3e22e42cf81810ec61c8c3f6845b0c3e0d346a482df076a075a1a6c0fd01f6221427d834d07560eb449d434d876a22b40eb834d0b3a2d9437188c6876b0aac13243a381fa153c25d888d020a0024386817322ba07dc21585cb116613dc086852b117d0e4e69982dd03b10ba61e4842a82ff05140d48043007e02f40dc808b001a003c005850b02fe2264444808d033a067c04788d712260ed45ad8b591a062d5c174839d0f4d0ba615682e907460eec466825906aa0a440f58392876b222407d83a3073a0e943d343a385d24504466417f8b7e0514045800d0022002c1da83a3074a05fc68485630f420cc40ba456382fe003400581450b7e0ed40088d090a160414021803f007a15d41c0817512b205c40428d0d0ac615242068d0b1a2e11dc28c89268ac700f401f8043020a05142ba800d002234241d283a30742158c0f7822c8ac7106c20785f91a1617242bd84771286343a0bfc3b5074a0e8c2df850b028a010c01f803d001603f42a78563070205d42d1817f097610562e585f882ff142c00585bf01fa05141da803d002200fc021810502fe10542b1838102ea) (ReplayFast.packedGroup 6 0x287a1f2c6090e0e1c1438083b707662cb43078a23076b0ec401880090046007411743b1876e0ecc115822d003641f21d5c08b060606dc38387010dee1ce43da80c5073621f41b980a515310e8e11181d6872f07c4004438f8c7e30d21bdc08500110d361a6818686ef0f841b6c3c5069f1ef43e3434d8bea17c41a4c0d90a0d0d1e15484b70cb90d0e1a586d68683005c1e387c50eee072a19fcb7103cd0cee3ba83018ffe1f0a17fc68116f5019e033800885df1c043828ac30e062b1433d8b7a85d32eac34c8ba685bf054c35a8bce851b0b84161427f8cfe2dea129c7070e0618c210ac335058d07c62fa83b90766051c014814a83a70ce416341a9982e11d4620417f80fa05e20b4c7070e0618bc5ba41678f0643741f04165988219c461e416380fa00220a2c2cd20f1050e38387030c5d04361c18169035d02f637e853b0b721782021c4bf05d101061a18186807f0e942f481ae8077010c01f8041017a02fc0dc808b001a004401e800b028a05fc0de803b05fe0ecc19d8685111a22dc046819d033e023c45788bb0a1612ec0a188bd03a614d42f285ed0a92155445f88c5021a13a445988c1061a22c434185170b2e0ed445c414389760ecc0de81050b5e153c2fc82ef0bae174446088c9117e04344598313061a2314458868b068222d410a81430b5e0e9c18e414382c60022075c317058500ee0bf814503520414021803f008202f405f81b901160034008800f007a002c01d80eb111a22dc046819d033e023c45788bb0286059437b87030e0a44744628377069222f20b2c35d020a059c0f888bd03a617b42a488bf021a13a445988c1063a0594004821583ee45720a1c1051162050c37b87030e0a447489388c4828722c445b84bb02ce050c45e81d30a6a17942a48555117e231427483070d06230428b8597117210fc1f3849c83a722f425d82ef03a6230427488be828722dc2a7814282cf1bf40b388c483a712ec0de85d107ca17e41a6842a82cf12ec37c86ff1192230c32782b10761050e45888b7097606f408285af0bf2175c2e888c9117e1be408688b3070e050c1dd82ab0562074c45688c3068e059c46283070d1614ec12941678b5e06f40c88d4909ee1ab46a7840f0a22352a0a1c5af116e0cfc1b0836503a622b488e859d11720f248ad81891df103ae0de81050372022c0a187471b6a03a407585350bca17cc2fa85590a9a26044eb8a0314122814046808f0d061bf4183810d09d22724500851713ca281c2cc8597070e282c4ff8365087e0eec250827f05f900ee0bf8145008600fc05e80bf03720034008800f007a002c0b3803b113202340ce819f11ae085414686f70e061c1448e891b16b603dc1a48914851b0d7415681bd128e0eea114c1cd05c1085615681bd11da186c10a83bb0dee1c0c382891d224e246a10ac357058900ee005803d001e004400680bf017a00fc021814502fe059c0de81050372022c10a835d045206740cf808f05be14d42f285ed0bea15242aa854f00760ab42d883bb071e0e041c3837b0602240449c890f1aa60eac49a828d11dd0c061c783870dd60ab4086834f12122414146868b11dd00ee04681050372022c2ba88df11ca237408686fd11a613a401d88e085bf023c0cf819d020a06e4045830106da1bdc381870506ee0e5c16f892d125e24941a4c53d06910e5e1d281050c2e1c143808397120224e46a98b7e872f1c14380810d1212177c482437b91fe0434499437781ee2d6a1b6c2ad06ba06f408283bb071e0e041c391070dd60db416f8931121a23f4496868d060a07c4492853d075624a42d485c90bf212fc26289211256165c2f0880110062014394871f0e4221143f5882f22060dec22d436d86ba06f415683bb071e0e041c391070dd616c425d82ef03e20d3c48089371272243c49989350a7a354c1d5434f821a23fc27489028603067c0468105037215d416f88df03e2237429b83010dee1c0c38288e711ca0d2633f85990bc2201c276430189760bbc47084e90dfa441c472422986ba06e40458301072e22541a485ed0a9215542a788a1114e227c37e868f09d2228c18e8165045236221a4c397112a0d3c44e82df11420d24453868f16fe0db4450434f872e225415683a30dee1c0438187050e0e22ac45488a7114a170c1bb83050d1a18ec88188450e521ec440f839b0cb60d3c30488f5111d0e8e1cb8895055a0d740de83bb06d20e3c1c088ab112e170c1d19107114e1a340f8889f0a7a10541d588a30b52222a1d5c6f90b221aec2f083ab0dcd0e8e1ae81bd055a0eec1c788ab0df20da41cb889511421a5c88388a70a7607c444f84e9114616a420a85f9074605942bf88ef045211a220ac5c30df212fc262889b114a165c31d85e122060eae8a98800860306e40458575060217942f685490aaa153c45088a7113e1bf427488a3075600ee01d8165088a06021d5c8a71142225434783a302ca212c47743a386ba0c72180c4bb05be22841a488a70dfa07c444f84e911460bbc1d2879d2282223a0f8c35d037a0c0201dc70d001207c401d436d914e1bf425d835d037a0bbc45184e9113e0c062d7836c85df06f420a4215801600f40078011001a02fc05e803f008605140bf81670372022c10a819d033e023c1d582ad0ac614d42fa85490aaa153c2cf85b105de133416242ef855a)) (q (ReplayFast.packedGroup 6 0xbbc1b5837315c62a64054810c80c70ee41d985f5029600f40f887010e0a1c1c596853b10061cdc3818b2f0b4206d437b806f00c62bf425a85e1017a03142e08b270116270401f816b0011047638387010bea0ee41d98399054a0a8414e8a1f14922a6489e823f023a052c0318396823b1c043828707165a1bdc388813b0f3a1a8a08dc7010e0e0bfc555882d0f661c0c5978351036a1c1459686f70bee0ee41db811b023e04744e082ef060a0dd41cd87890e2204ec07880d7163621f429e82a505421a8c50f8a490f3b182431147898e021c1c17f8aab0e0a2cb42fa83b90766052c3c4879d10fa01a43c387a78c3a2dca3cec7070e020a94150829d143e292454c8063227a08fc00447898e0e1c04035806f10fa0a9450f42ff8e021c1c3828b2d0e060bfc597478780d201ac2cf47858d1e0bba174c2e917511e0e3a888250f1116fe0db85be8aab1c0c3808707165e1c1459685f50be20ecc1d6850705c22c6c2aa8aaa8ecf1c1c38083b7074a022c136829115311d8e1db83b3007217f41164757836e04e4063874f10621ce23a1cb1b01ee2aaa393c7070e0217d42f483b3074a14c417e8b2102160bba391c569164d1c4638187010e0e2cbc3828b2d0cfe1a0458d80f115551bae1398be68da31c1c38085f70be20ee41db83ad08d2110c040808508822c9c069818f007e2c5443e89731382023c0a88b828d5b304c5dc87070e0217d42f48c270a561444590469d906a20243a9467b97be2fc41378c108c9f2fbc602826f17b90eae04083aa8c4b303c60c8475185916c608f87468aeb0d440c343438d020d0a083c575020e30042018c028b3f1c1c380859f0c1616c22cfc7070e02167c57e4623876e0ecc47a434b8c1a0d2a30dc7230e75045e2fa85e907720ecc1d281170e8e009c0d846198e4e1ff230bc81f108e1d9a2efd0e30871177604380088b8700841ec45bf82720a8c0c34591827604b22bac107080a15d22b1c7070e061c042b18591165d16de043826486770cec1e245b18c22287a2cfc60d1419166638187010e0a2cc43838b2f0bee17d42198b030c1601245a445978e0a1c0c3808b310d1e2c922c8c6251495158e38387010ac515fe1db83b3075a0e940158035226115d62008c0e8ac718843138a488aab1a04858453588460f52285c3c709d30cec0e444cd80fe41f2172c7270e7d09de13b8143076e0eb413482e4882b080c5f1434b808e2d22172c1430e021c0c585870709d22c1a13bc1c30e0a1c04584870316161c1c58385f70bea17c41dc83b707660eb413b86090c1618345748a0f082a21dc26681b90a160734553834b0a6a06444b882e5060e00f403789230a86037409c82d31a8a1d3229ac7050e022c24183870316160d2c3838b070c1a283c3058ae901b20b4c3d1871f0e9a14d401e806f124614de2a181388a6b18242fb85f5076e0ecc17245178bee17d41db83b300ba25fa285c4cd0e021c1c58381430e062c2c5218623186d1336380870516121c1c58382770c1a283c0a1870316161a042858aa6882b17dc1dc83b700da035a13bc5170e021c145848703161619ec20a87070e0a17ec3808b09141e0c2430e85ff099a2a9c0e182dd0e021c0c58583ad0be20ee40c8897106a216840da85f5076614d443b8277007a011c0a5892284ef1c1c3808b07096e0a9c3818b0b0dee0edc1d2820d0f0a1e1c38f872110761ce43da88210dae03141cd865b011609dc14c8a768a6b1c1c3808b07054e1c1458486f70bee0ee41db80d7007a01ac10689230f12150c39188330d45145e38084cd154e050c3818b0b0e0e2c1c285c1cd09d308a452144cd8e021c0c585870516120c1c1a5868103861bdc16887a30f4a1c7c390882d107e1a8c34e85dd095319d436944158e021c0c5858705161219ec61743e580fa0eae018800885471d7c41e874c84a71c8c41142298c462dd2083cb41167e0ffc5a440a78d46102441988250fb1028e08282ef020e029408580d90bd20ee41d280a30452029c0d8422987f6036438387050e061c041d983ad138a27044e189bf0c1619fc0708b4f185e267c30e822305c1029e1d285e9020a0ee40d6807d05de03641d983ad05860b840538009004e00c459e82f116a1029e0e8801b04a62d2a052c7070e0217a41dc83a5096612d425489c110fa2c5405381b0814717d42f885070a020c0c38387010bee17a41dc83b7074a0eac05181b113820aa4069885e814717d42f885070e0e1c042fb83b9076e02944e0829f0552266442f80a3013e002400e80d6814b17d42f88507077a1c1c38287010bd20ee41d281ad00fa0ed420487d90e4620cc1148b2d053e0aa454e80a510fd08a62fa83a50bd20ee40d6807d0e0e1c0437b83b3075a1a8c1148b21217a14c4555803305c242ac00442298e061c0414f82a3054e0aa411486811102029454f42298e020ecc1d683e5014a21bc432822910c50f9638083b3075a2944519822913a50eae1de85e907720e941f283ab03610f9638387050e021bdc4e089c30c16102432e87d7106220821d5c08b09960ef418181b70e0e1c1438187010dee17a41dc83a5035a053403e83b508121f4c3eb87d90e521c8439187fb0e72208441980c50cba21f45978b2d16420eac05386a309a61b3c3688b15164e16ec2b643b58e0e1c041db83b30c120f943058611076a) (ReplayFast.packedGroup 6 0xd442d08705165a1bdc2fa85f10c3e1b5c226867f08c613f458d40ab80c6041438387010bd20ee41d281ad138202ac593815116bd02ae03181050e021c1c2fa83b9076602ac05e893d028e1c445e540bd8e021c1c3828b2d01561c0c5978199163619fc5e540ab8e021c1c1d285e900c604141dc81ad13820eb40a78ae304a22c6c14e893d01be0304357833d010e02ac05e429d8e0e1c041288b1b074a17a40318105077206b44e0814f15c617d41d983ad0e8e051c00c80d9017a030404386af06790946380870700c604141dc85f50766066449e81470e021c1c1d285e900c604141dc81ad1382066449e81950e2203bc05e8081172502f605e800883331c0438383a50bd2018c08283b9035a27042fa81091642065e269852c81831c0c3808707165e0d442d081b50e0a2cb437b867f0da6210c39287650ae902ae3808707074a17a40318105077206b44e08199032e17d41d98251053a2c6c0608147015624f400e855481831c043828707165a14f403181050e062cbc1a885a1036a1bdc2fb83b9076e0ecc1d683a501b2006406b9131017e21f449e871f06161d343d9880302720e6c06085e0853b1c0438383a50bd204141dc81ad138217d42f8829d01de008449e81091642134c27e429d8e021c1c1d285e9020a0ee40d689c10bea17c41d98147127a042459084d30a01094603181050e0e1c042fa85f107720ecc00f801b0046051c49e8109164202ac58d84d309fd02ae0558b5a82331c1c3808021003a0f2c1e78afd163602ac08c4241875a0edc130823f8e0e1c0c13b811b8c6e090205ec7010e0e0e942f48063020a0ee40d689c100c606545aa81050e0e1c041db83b3075a0e940138033006244c4054c7271279018e38187010e0e2cbc2d081b500c61c7c3af83b301521bdc3828b2d1076046c11f80a900c61c7c3af87070e0217dc2f883b707660eb41d2826908da11ac5248b7516ba44fc1278b69010e43c405f80bd16360f2457e423f81520edc1d68277047e09a4120c56316e908fe05480630e3e20ec3af87030e021c1c59785a1036a1c1459686f70766046e1d6861f06862aac17080d90ae902a63818707015218bc38387010e062cbc3828b2d06a2018c38f883b0b421bdc054861f0dae19fc58d83431556046c2fa85f107920b7428340a9823602a400d80630e3e1fcc38187010e0e2cbc2d08705165a17dc2fa85f107720edc1d983ad047e11b423583bd07922c6c33f853d09da036406f893d028e01bc87885b703ad08fe054827700361c1c3808703165e0edc1d68b7b16ba2dd401486cd0ac600245c0826504821b1208dc0a90036018c38f883b0e061c043838b2f06a216843828b2d0dee17dc2f88afd02362c6c33f86d70c3e0f5c2368277077e301a0d1c61f0bee17c41db83ad01060214132818788d6158c13b411b8386018c38f87a30e061c043838b2f06a21c14596818702362aac340830705a1061e38387010e0a2cb42cf87a68237046c06c80a90036070c031871f0f361c0438381cd0426088c52481a30bea17c428383d5030e0ec20d1c7030e021c1c59783510bee0ee41db80d310fa0a845b3825116aa08c43b341878e061c1c2fb85f1010218c4235411b80c61c7c3af811a823b1a0418382d28153018c38f875f0e061c043838b2f0b4206d43828b2d01521a0455585750e0e1c0405f8b1b0bee0edc1dc80d710fa1fac3af8703165e16842fa85f10766036408e814b0a0e24f41de83c904ee12c40c3845a81531c1c38080630e3e02fc58d85f7076e0ee406b887d10761d7c3818b2f06a2168437b85f507661b5c08d80d9029624f406e8aab023a02a421983c904ee061e2b18b37039a011c50f411d8e021c1c05e8afc82371c043838703165e16840da857482331c0438385f7076e0ee406b887d0bea0ecc0a58b3b009224f205fc7010e0e1d7c3818b2f0b4206d42ba80ab8e0e1c042fa83b90766036406f80aa817b1c0438385f7076e0ee406b887d0e062cbc1a885a1036a17d41d98187166e036402480ab829624f2054c5ff0e021c1c2fb83b70772035c43e80630e3e1fac3af8703165e0d442d081b50be217a405483bd079209dc258818516ce11640a68793086a2e042c6872281531c0438380630e3e1d7c3818b2f06a216840da834c80c71c0c3808707165e0d440da8705165a17dc2fa85f107720edc3a682ff1556018c49e8543061604dc09a803d01b2037c06b8b1b10fa011c0248a1f15fa02a40e181cd1492141c15083bd079209dc258859c81530ecc1d682e080c717d41dc83b300c6051c3888bb880c71c043828707165a17dc1dc83b700c621f406b878700d201ac3d340638e021c143838b2d02362c8429d82ff155620b440187690e062cbc2d081b50dee0474054839506120c1450f82ef00c6046409d89c10b8217840d180bf166d02a641687010e0e0bfc5558705165a046c590853b023a1ecc3818b2f06a206d437b839b01521c4434f868f05de04644e0836f05822b8a054c7b3036a1c0c3808707165e0d4437b882d0e0a2cb429d811d0736200c2fa83b907660eb40a580630152006c17040a983e20ee41d985f5029602ec03a83970e021c143838b2d0a761c0c59785a1036a1bdc2fb85e9015227042e083790bc22a6425884ad04ee2c5436880ab0882104424e40a98e0e1c042f483b90232)))) (q (q (q (ReplayFast.packedGroup 6 0x1c1459880571606182c25987070dee17dc1db80550c3a220402c82a912820a9432d86390543128c14c82a0854b1c0c380870516620c2c29f80630c1612cc37b85f50bd2208c4138825101220cc3a887db0d4204dc20381ed8a3209fa01cc0630e061c043828b3100ae2c0c30583b90bee17d42f483b707660e9406a888103da00e401b8149036225044e2804916722d2404685fb03ef0a6454f41ed83da07da151cc19093a11dc58c41ed8e021c0c2fb83b70772035444080570e0e1c142f483a50c3a17ec25182a103da0a62150c7030e022c640318a9f0c7e0a920fbc7010e06018c3828b3100ae016e581860b16e5015e2fb85f503ee0fa402b805b0bf610c202dc1f700ae18e41f480630e021c0c1288881096e0aa40dc870516621bdc1dc85f50bd20e9401e802900ba016c0d88a251282271430683090a86196c41188250ea2042409b41f78e021c0c12888810bee17d41db83a5163207dc15082a3006e00d421882a50bf60a62152c7030e022c643838a9f0ca202445c842a38e061c0458c82a104a222041dc85f50bd20ecc1d28149036225044e2808f1672011c51286150a2d0a860fb806309561c04381825111020aa40dc870516621bdc1dc85e9074a00f4014805d036228944e2860d011e196c0628827053b202439e4251877217dc1db908883ef1c0c38080630bea17a41db83a50c7218fc54f82990afe07dc01a80391282094456240578bee17a41f484a280ab1c1c38283b90bee0edc06a805700aa1872061c2a9096e030a084c10904ff14c459242518a62042a120c88106962892053c4b30c1614fc05341998a222c920c3c0ed0011060e00e841107a9042e38187010b2e042c592417b836e0c2c2a181350d3a1a8a0a9c5f70bea053e1fc85fd0865047620880768217042c5dd411b979219545e2411982aa2f3a060c7030e021b1a05fc7030e0217c42f486c50b1902f63db865c8157018c382870115ca18344fe40a58e0202944b140a997da2ef45ed8323047102963818701153e2a4c16f8a628147054c5e7406396f60eb42f883b90e021c1c031897303221c0c5978705165a19fc340874280c71c0c3808707165e1c1459685f707720edc1d983ad074a018c08280a301ae44c443e893d014a09dc59b8047143e2dec3408aab02360edc1d681cd028609a2052c7010e0a1c1c59683b7074a0eb41d98063020a028c898893d0bee0ee406b887d01521c0c5978b7b0cfe2c6c3cf8afd00922cda051c1b50e061c043838b2f0b420d440558b1b017a06143808707007a02ac58d80bf127a1c0c59785a106a202f43828b2d0a860c2c06080dd155603640548063020a1bdc2fb85f50be217a41dc83a50ebe1d9438f87250faa210c2808507077a046413b83c908d62bf430f80a30daa0b043578ae30d6a2c9c2c684d3164204244e080a5036205ac1da84088233046408e845102d1047638087070e062cbc2d08351007a02ac58d80bd017e24f43828b2d0a860c2c06080d90bea17c41d68501076e187c366856316be09945c083350b0e1b1a08cc7650e4a210c3af871f105a1c0438380ab163602fc49e8703165e16841a88705165a150c18586f709521a7a060c1b5018102fe05e80a900c6041438187010e0e2cbc1a885a1036a1c1459686f70bee17d42f883b9076e0ecc1d681470e2203c406c8aab03061d843b287210e4a1e94421811d0dae070c30f8269030d02f603181050e0e1c042fa85e907720ecc1d2814d035a27040a88b27033224f40a3871116f502ae38087050e0e2cb4381827f165d02a603181050e061c043838b2f06a216843828b2d0bea0ee41d980ab029a02a401e80bd1636046449e80bf028d046629e81b50616037c060c1390546060a05fc7010e0a1c1c59680bd163614f43818b2f0cfe02a40558085029a0d442d081b502f61bdc06c80190306002407e875f00b2016c38f8a1f0b3e20b418486a2817b02a405587070e0202f45938585010a018c2fa85f109fa041438387010bea17a41dc83b3074a00740048027005a06c429589c11642042449e81470e221ab2054c7070e0202ac0a680bf01522c6a05fc7010e0a1c1c59683b7074a0eb41d98063020a44c449e830b0a8617dc1dc80d710fa1c0c59783510b4206d437b85f50cfe037c05f81830e3e1d843a6882d0e4204e435187f5009218242768afd077a10ca054c7010e0e0edc1d283ad0766018c0829131127a17dc1dc80d710fa02ac05e8b270b0a02142fa85e90182002459b8047143e1d8c29580a9164204244e040c18e021c1c1db83a5075a0ecc0318105226224f42fb83b901ae21f405580bd164e16142c480c115fa01245a98679168d03062fa85f1079a13f205ec063020a1c0438385f50bd20ee41d280bd0b7616f42dc8b1513822c840d8848f0a6102f62ae80ab010a05ec0bb855d0156021403181050e0e1c042fa85f107720ecc05e814716b624f406f8b1b089a03042318506822f098431840bd8aba02ac042817b02e60cd40a6843500c61c0c3808707165e0d442d081b50bee17c406c81830eba1d9439487250ff6210c2b584cb017a02a4004801f004211b412040a98bd204141d283b903621c1c3808117006600c405440c18bd2018c08283a5077202ac042817b02e606c42fb85f1089a113c23680ad0232002205ec0ab010a1c0c3808707165e) (ReplayFast.packedGroup 6 0xf6c38187010e0a2cc40318b030966182c29f81b7080e1f64412875102fa2ccc0cd80d9033e25041858138833f1c0438181f7155a00e4031870516622c0c30581b702fa066c5998b49096614fc02983db080e1f5c41888050dee0ee42f483a5027603c407481b1176a2c744ba89c5033e166c2f041f7836e018c38187010e0a2cc4581860b02fa2d2401c819b01b22ccc6178bd3096614fc02983db080e1f6441287510fb620243dc86f7077217dc2f483b7074a0c1c1658139128204ec0d88bb5138a0674069839b055222020cdcc2f17a61c0c38083b3075a066a0dbc7030e022c0c01c8053077217dc1db83b3007a0354440804b144a17f41174039807205f62fe8052807301a43818701076e00e43828b3100c60ecc1168109944a18345b940698c0a014a023c3c90c4608fa01cc04701b2070c38187010e0a2cc4031803d0072015c034806d00d628944a0860d061204240db85430f0604e2034c03904fe015c01e804701b21c0c38087051662018c44080690c1a289409bc06f12820c2c2a1875680d31c043818881037200e413f8057007a011c06c81c30e0a2cc403186f700d218e432d8823105220943dd87510f1a0424512806f12820c2c29b410986120832034c053007210643028c2d171a1c0c38083b7074a01a45f14039807a011c00f805307b600e438187010e0a2cc403186f7076e0e9458184b30c1614fc20387db1012209c2fe8b8d21da220403a82a90426196c5f1863900d309d40fb40478e061c041dc85f7076e01a40298047026e104420c810916f504de3818701008e006c03180bb00721c145988b0300ea182c1118b7282131c0c380870516620ba40f68c030d323022023c7010e060ee41d985f5029625040e185f1075a06445ad897501be037458e8aad0a0e0ef438187010e0a2cc403183b3074a2cdc09b8047160628941e49141047d014e38087030bee0edc1dc805301aa22042fa817d021210c20bec7010e061c1459880631606182c5b987010e0617dc1db83b900a6035444081098bfe042209bc543096e0aa40dc860b0092031c204873f0f761f72029c7030e021c145988063007a014c305860d1606289402b806f00da250444081b70616150c25b80c70eae1cf439f873b10121eec41287b910161d4409b87030e0217a41d283b9020a06c44e280d90dee17c41d68b55032206740cf8975073605f42f040a78e061c0438282e9166101563818701077217c41d983ad01b20644170897501ba2ab2029c05500ae09fc380870321da22040dc803d00a6202439e80c680a71c0438190ed11020154029827f00ae00f43828b3100c61bdc3c588270cb618e405381dd04362894184820a84ff1c0c3808063077217dc1db827e80a7015402b80630e061c0437b83b90bee0edc5c68c0f0542014c32d827f896e01a6069888080a717dc2fa8055085200746178057007a1c0c380870516620ecc1d68823105220943dd878d00d225040378a25061208340e180530276066e5d382e1059a2ab2034c75110662ccc60787030e021c1459886f70bea17a418585430d4204dc28c810504fd015e03187030e020a9c1548a2500da220202ac03d0e061c043828b3100c61bdc58184b30a7e015402b89410276066c6178b8d181e2e9c0f684090fb6202441382a10cb641741548a2500d22202150c7030e0217dc2f4863908fe128c58c41ed8e061c042fa85f1077a139c152419b8e021c0c02b89410e0a1c1c30e821b00d22204084c5fb014f17dc2f483b7074a0a8202bc055020a1c0c380870516622c0c29f8063096600f401c87070dee04c40db830b026e1d4c3aa88090f7620d43ee86a308120ef402b861d0446029c02cc7030e021c1459885f50be20ecc1d682e10a0e2ab43418b1c80af1c0c380870516621bdc1858b030a7e00f402a8105036e04dc3a98809106a1a8403184b30eaa1eec3ee84071016209c1dc85f70bea17a41d28b8d00ae178402c847d0a2a271458c8b25035e12742518529010a161431c844d0cae187c8784059971a1c0c38085f70bea17a42e285c10b7a066c58c8b2516522f1424e85850a51015e03187030e022c0c259803d0e0a2cc429f8105036e0c2c09b87550f761f7420483bd0dee1d4c40488350d4604c401c83b90bee17d42f883b709ca2c74283801901a601ca02ac7030e020ee42f483a50362271402a894100ae04245da40578e021c0c02a8941160600f401c87070e0a1874111805900ae029e00c90ed00e5015e38187010e0a2cc418580630dee17d42f883b3075a0b845568057014e2ea41de80e105490166380870300aa25042f483a5077206c44e281091759015e38187010bd20e941dc81b1138a0b340848b9680ab1c0c38085e9074a0ee40d889c500721c1c38285f50766051c00c80530c3a086c034888100122d5438187010bee17a41db83a5011e023458c8a9f093a021c14840538e061c042f483a5077206c44e280390bee2e346078bb5032a2f140048085054500e638187010e0a2cc403186f7077217dc2fa85e9074a015c58184b30c1614fc01c802d005206c44e28055171a303c5da81091282014c02c8881144a0aa404783091632128c31c865b1046209441981ed0d41042638187010bea17a408442a58a0e2c7202ac7030e0217a41d283b9007200a40d889c5036600ac016803d00c6)) (q (ReplayFast.packedGroup 6 0xeb413f83a5067a0ee40c787070e060edc132862f08a20a7c1258b69059e1f9c3ff879704720b465af832317010b3e21a85f10bd2163421d8439054a028e05182cb8c8218fc03140a38e0e029431d8a5f12c21aec05142a5979215a462040a9815209bc151cbc906463102150d0ad17290a7e125827f16d210d438387030e020edc1d681b70ca201f41358265046e18bc3cb84510ffe1f9c21d855d0d8641ec2b48c470cde311213fc7010e060834120c3370d89086e6108675183d08365c0867516fd082e3728c1e83ef1c1c38089bd136e18f44c841f18ad22d7a0f6c7030e021b140b786c2839b2efc5f987010be217a45ff858d0ad21b9458741b78bee17a40be86010939068e533819f95e218f4576419b832a066604d8001214a1cca0bec7070e020edc1d286510c060a4203dc07b000601e20b3c2b501a505263218439213e206a09cc5cd0de904de52c90a3151504d617c82c7070604a208bc42d0be610ba085c4b9059d042625f85a50bf1038e26380d281bf0a7c32c40dd8b5a1b82062c1bd0321030e15a826481830eec16a826080df007429a405d8bc6179c235405b8a92174425d85f880b306842b686190ed9013600087e302ad011e01380c9043a01d201cc3ad076617c42fa83b90e021c0c01c8047009a01fc02d805d128201bc2838059163a06444ba80e3155a0b8400d839680df00e402d8027009a01fc034405d8072016c013804d00fe017402c80698032002202cc03900b6009c026807f008e2ea4004801b00b1017602387030e020ee42fa85f1075a01a202dc0470e061c043828b31077217dc2fa85f1076e0eb406b888103720174082806f12820c2c2a1805b10621d3c09a806981b2141c0c8806880df17d401c805d005e1c0438183b9009a01fc3828b310766052c0c38aad001203bc58e868316f5017638087030bee0edc1dc80d7110206e4023870516621bdc2fa83b30292250418585430b32182402d8831105e1d3c351805d1606012459f813901b207b202ec7010e060ee41d985f5029225042fb83b701ae220402385990bfa10aa02dc7010e0617dc1db83b901ae220403181b90072022c39c80c2809b011c026805b0036006402c8b7a80b717c42fb804700b611a401c808120fa013202dc3b7075a050c132823e809b011c38187010e0a2cc403185f70bea0edc1d6804d047e099402e843300b5017630487010e0617dc1db83b901ae22040dc80390116018c37b806e809b17dc1db83b901ae011c01c85f1074a11a42368081009a00cc24780b30c02015e3028292809b187c03187010e0617dc1db83b901ae220425b82a90372011c01c808b0e0a2cc437b85f5074a10ac581860b020e0d1c2ff85fb104e0a4c4048a9f0e7a193c33d84010189011e01c808b0e061c0403187070e0a1bdc1dc85f70be20edc1d680470c12015c026807d00fe02040c78975036a017406b888100ce01be30f8347104e202439e80c280cf17dc2f883b7075a0994235823e80bb108c30e83d50446045c23540578e061c043828b31077217dc2fa85f1076e0ecc1d6801d004600840c880d705c2052c4ba8881155a250406e8ba916761a0c0248b1d079a2c0a026c04d001101560b381e6809b0ecc01c802f00620e9417e87010e060ee41d98039005e17d401381491282011c2fe8ac5021617d42f48530808f1c0c38087051662018c2fb85f5008e0154026860b0c1a2c0c512843100ba019a026c055008e015c5d38021001200e43818701077217dc2fa83b70766009c018802f169210c4116814916062894026894080af015c02a8047007217dc2fa80d90336008c1eb8009004e10c202bc05500721c0c380805700de066c5d380230012009c01781f116922ed4099894080df011c02b8c0f00aa00e438187010bea17a401084f70012308c0178bb50a56066202bc055008e1c0c38087051662018c2fb85f50c1618345818a2508620f3402e800880ab011c01c808b0e061c043828b3100c60ee42fb85f50be20eb403e818f12ea06d45b9860b0c1a2c0c512843100da00f402b806f1102250425b830b0a86031439d88250ea204e406f80dd00aa2c7455683c9039a08fa023c7030e021c145988063008e016a05fc2850491029e05f80c080d32c7406f8974808f10441d983b70e021c0c3828b3100c62dcc3068a25045a00e4019806900460ee42fa85f1075a002403e818f12ea04240a580a71282037c06e8b1d008e2ab2084c3b305ba42bc035c2fb058501a638187010e0a2cc403183b7076608bc084403980722d52029c2fb025d00e602985fd02fa00e402987030e021c1459880630bea17c41db83b3075a01a4170819b155a1834512822f082201bc05385071282038458e406982fa1c0c38087051662018c034860d144a00e41db83b3045e1c04381806d1102036402b827f007a1c1409b8b3080d3036401c87030e020edc1d98bd3033e25040358b49045e01a420a8a24833f1c0c38087051662150c0cf406b82fa00e402987030e021c1c1dc85f70be217a41db83ad074a104400c806b027622040d88bb5138a06540478bc516321c3404180850346098423486371855067e0db803d033d06de01c87030e021c145988063077217dc1db83b301aa08bc120419f8e061c043828b31061630bc59986f702721d4c40488350cde1a820bec03900a6) (ReplayFast.packedGroup 6 0x7bc10580aa814b306c1db83a50bfe0a4c0a48c1e80af028c1d683a5067a1c1c38183b700ae0294317863108a213ac12582370f2e1ffc3f3843908760b3c1528569052611d43028bc0814b015c05185f10bd216341d683a5067a1c1c1db80a50bfa181414980a706121b9461c8c31179a19541918118814b015c05185f10bd216341d683a5067a17dc24d80a5015219d485940a5875a0e9419e83b705460c8c5e38bc108ea029408d85ff05262f340a4c6e5014d015e05183ad074a0cf43838703076e052461d862f0c621144275824b046e1e5c3ff87e708720b3c02b81a88293028c62083ad074a0cf438383b7029208ec3cb87ff0fce05942fe860518660a4c32a8a5e82cb1c1c38185f70bd2126c0d48ad715aa188421c4149814631045e785f10bd21634383870507720edc1d281490bfa18146198293188e19545478063152a0554345868d132a2a2452b81250359052662087050e0217dc2fa85e9076e0e9424d81a9014a195461985ff0526311c5408a8514fa1a2c346815514f6294c4c881250a61029638387030c86052458988150c4e0baa051d08f0be217a42c68165075a0e9419e87070e06028c11d87970ffe1f9c052856908762b7456f84510c4205a20b2c60317da311c2fd8c33075a0e9419e82d104761e4441c877b03ca07a40ff8693015504662b48adc81531c0c3808ad315b21ac456b40a58cea2f32051c32320f5019e38387030e020ee42fb85e9076e0eb41d2827f16d207c404581ed052e028c36286c3021a019c222844301a618bc132823f04521c0c38080a30d86019c2c181ed1849019e05187930e021c0c3628321076e07c404583a504fe07b414b806716d21c1c382829f18362f8413985ff0c0a08ec60c8c0b0f2211fc41c8a7f15021f2430583de8147019c05280a2814f1c0401c8a930d6a298a052c0850435028e1db81f101160e9413f81ed052e2da438387030bee17a41d6833d023218c418380a3094611042228605047e2ddc053827305be07c413f8b6903da17a42fb808b02321c1c3818631060e028c2518605076e0e9414b8441088a0eb419e823f014e2d9c5bb827308de0b1c17180a92169028e2f883ad0772063c04583b7074a0cf414b87070e060ba42218b7704e6028c052816514b608cc5c042e98772022c1db85f701a60e9401f82970e0e1c0c11f8b77045309cc0b282e914fe08a454142e98c7621b4047899482cb28bc31d8a2a823307c4045827f0e0e1c0c1db83ad02320a7c22082e882330bfc1d6827f074a0cf41dc81f1011600fc1db81ed052e2da438185f1031e05940528309014607dc5418a7d0232296a184c70318820a8c13b40a3814a1c1c051863b151d059613f81ed03e22da41398164860f09fc0f8808b01110bfe13f87070e0617c42f483b7075a163422182e98c5e09920f6c1f1011609fc5b487070e061c041db83ad074a180c0db817d0c9a021422084450c5e1b0c132833d047e029c5b3826d03da0b7e52f822914c107b60f8827f16d2180c04581b70e0e1c0c0be84410c5e193404284450e021b0c1db83ad04ca0e9419e823f014e2d9c136846f058e0b8c0f480a98f021ffc39a809b0152055435d8bce81531c1c3818a8f04522a42053c3b9011600fc053826d145228b44c58a27146205545e340a78e062fb40548bbc80cf07c4045827f16d21c0c38083b7074a10d405381b7052e0b7c0f6806705fe2ddc1398b81150a2a0c3588a7c80cf07c404583b705be07b41d2827f086a06dc14b80a716d21c1c381816f05d218c403382ff060e2ddc5c0823304e6296a119c2330d662a0a183c707148a28ac31e8b7685ff10d40f8808b04fe06dc23d8b7685d310d42ae827f03e2022c0db8b690e0e1c0c1db83ad04960994317845108761f9c3ff8797046e09cc83942df83e2022c13f8435011104663598118854317dc2f486030c0a126a0f8cb55010207c4053908e81530c8c15086b11471029e237827f16d21c1c38185f70bd210d414f807d05d2126c30282df04fe2da421a87070e060edc1d6824b04ca18bc22884390fce1ffc3cb8239046e0c8405380a885d309fc5b487070e06180c17482df8c620b7a174c27f16d210d43838703076e0eb412582650c5e114421c87e70ffe1e5c11c8321014e0b4214fc5f70bd206dc25041f183e22d54040908e84ef29743588a6083e309fc5b487070e061c042fb85f1086a0a7c3188b5508d60ba40f886c50d860c842ae82ff04ee10ec3f387ff0f2e08ec5bb86410c7a2c1217fc27f16d20edc1d28b7705fe09ac14990e50c0a11d45b742ff8e0e1c0c3188b77086a09fc5b482ff060e0c245188b7486131904879862716e90c1e38387030c6209fc03343058426075a17fc70704721e5c3ff87e7087a0bfc31d8641145d0bfe38080630ac60e3c51941f180fa1c1c381863104fe07c45b442e980fa1c1c381863104fe2da430182df83e20b4e3c98b6683e310d41d68067074a0cf421a85f10bd216343838703170207c45af83230ad22b741148ade83e310d42f885e90b1a1c0c0f882a1946e1acc523429f849609fc5b487070e061c041db83ad04ca18bc22882a1053e1b1436183210aba2d8c11c429f80fa1c1c38183b704fe0eb4132862f08a20a7c1258b69074a0b4c1358293046e18143cb87ff0fce10ec21c907b0ad206a2169c5f100fa))) (q (q (ReplayFast.packedGroup 6 0x30b41cd806d05fa00dc2928153825600241fc84d500ca0f340a9406d80ce0ee4030808b04920cd401f860104ea30b41cd8705085a01b487681de885b180486083eb0a4a08fc1788bb680db0ee4030808b00ce092419a803f00d90e6e03082750c02022c033870507ce0fd421681ed00121a2c87682ff040e08145a6801b17a90c2e86087030e02160c36141438482050c33a8bec828709040a1839a84a3005c1e3421b84820e6a0a1c3b900c2022c0338249066a00fc86087070e02181c32882450e0a17dc2fa85f10bd20edc1d983a50436142426a84d90216050c12882fd046607b4185868b0a0e110c01480d5020e0e62221c00901de04aa128c25103da110634b823e84a3430428484d500c2022c03387050bee17d421483cd001209440efc1df0d161e120efc2ff03be2684046887085ff261c0468860843701842fb808b0bd21c1c38086070ca2127403387050bea086c298823305fe0b8c08f8127001243b403c843f020e0e6434c8c13169e081c02a443fa18e43ba17fc1ed00c2022c38283b90bee0edc11f81df0d1a261c046886101aa00a402f421b8e0a0ecc1d2811905fe08cc17e821b03be1a3450c44338e0e1c144e58a810c1a29fa217c7050e022a143458a80814f029c62340638e0a1c04165827517c62fac5f686e500c62c5c3068a14885b01840458605074a0edc30082990bfa1c041f383f102322f8c6168c3104ea2a3437282411865106611481ee882b00ac00443b5981e11fc616406d80c2022c03690ed076a26cc0468878876b0244049885a83df1c140f741f18e0e1c140f8421b8e0e1c1410d418f8e0a063c4fc439797be11fc5f342e98bd217dc030808b0946019c3818701089e0d0c5428a8314fa41b43588c4480db022c38387050e020ee42fb83b714f62a245468a8b132618ec0478c2d10d60ba430580d500da29aa1a1c3b5072e30420f7c1ef0686274430589c8872b0e54136827517f10e563758bda82331c1408c839488130f8c1f4d0750f210efe1db83ad04c10ed623d847f18150906381870104810ec63598a20873719d4619436b801203cc06241198e0a0dac5eb8118873326bc538808d10e90e5e23b8c1a872b0dac57b860d14090dce21980190a0d09fe37282ef03da2f8c1788bb480c309fc030435187c6190c1a6c3070f950c2e87783d4814b02941f143079056205a150d0630f7d08362b4843c83df1c1c382830a833f000438b8780831f183456740a9805e0c1a052c7cb0dca20ac40b864480c308340528b8517fa018433b8bf480c30d343808703033e18145f88bfd0c062fe42ff8bf70d86160c1508bf30152018423a81f903de0dcc0c7434d833e2ff43028bf10c062fe42ff8bf700621c0438186c30d8a019c2fa85e90b1205b42c382a117ea14a405c850f03f20d320cfc3b707660eb41d2879317b1029610682d30bfe180c302819f01490d3601880670e0a02e40f782ff069a18ec55d868d16190d363838705163e1a3455e419f8c0a17d42f4819f0a5200c430185ff0e0a02a46128395072e0d340fc81ef03da08fc34b8350869b18141a682fb03e60e6c1cc8c0d0a262eba1cdc1ed05d218f41b543998a1e14645d9436b8e0e0daa1a6c06706990e5e2ff867718450e5638087030d8a1b0c30186050672067c61285ff015217a42f8858b0e0e0edc1d68c31182a0e5421f862f21aa30e432a8afb15ce189c1328a3e872b1c0438186c506720c8401880670012002c030838f84d630a20cfc7010e061b1419c86050c0617fc361855d064217dc2f48583093602a40cf806104d607e40f7837906e607b21bccc190c4a4392030c03100ce00241dc85e9076e0ecc1d280b9016606b417d82c303fa073c03086be833f17dc2f487010e061b0c2c1849b0aba1b1419080670e0e307c61890b3187e3054867819f21c9029638087030d8617dc2f48b95171a2e442518b87014a2e242c186771715029638087030d8a0c84383870508ea02945c7865500c61a1c58842d385a608321b9c693047d02ae0f687070e0a02ac35989f915c2184456640ab8e0e1c1438180aa86d7285c5eb8af483db1c1438080630b3e07b43078b0086a31a3450c8bd715ed0d3600482c3076e0ecc1d681fd039e1afc1a5c01905c10ba6383870505d10d0e306860f14e10c2e54a89cf0c2229ba184c58509b10c1e0d2812e85ff1c1438080631646183450d42eb8e0e1c142fa85e915c21a343458aaf15b60bec29842e9951627343068a8885bf146416742d18a120b3e1f1827780021f2441c870a847f1c1c382823f15822adc3068ab88147028c619423f8e0e1c144f689ef0c162792119c6010bf608a603385f70bea10a421880ed803a42fa02fc06700120ee42fa83b3058604a4076805f0295086e55e89e90c1a2afa105c7030e022a1454186b30d6243920f8ca111426182c50041ed8e0a1c042cf8a2283531b9432241378e0a1c0409b418f8e0a1c042cf8b16826f04dc0c7868d0d1629520c7c7010e0a04dc177868f151905a63f0864502cb20e440a414988de10f208dd0df03d104663058a1881572cac50e861115f502a603385f70bea10a48668430814f19c462140a58e0e1c0c317863108a2092c85040a38cea30c202bc5f10bd216341d683a5067a1c0c051805718422f0c19180a5183202a413b80a68153306c1db83a50526) (ReplayFast.packedGroup 6 0xe542f485f70116128c02b8bf9039a2ff2046c05f0bf62dca02fc609076e0e9401c806101160a4486080670bee17d42f8805f0c020e54047405fa1820edc1d2803900c2022c14880670bee17a4046805f09460e540a2843280bf017c30483b7074a00e4030808b052243042fa85e9036e2ff45f5830904da1064298408d8c12181c01c8061011606dc185808c80bf18241db83a50072018404582912182019c2fb85f50be2017c0be83950c0e023e0f783ef07d6002426a83cd06e5017e1db83a5007201840458291053e017c30083e7072a07ba02fc30b218218241db83a500720184045829100ce17d42f885e9075a023418485850a62135c11481ef011e017c092812702e6002407a80c480bf430430485e90bea0c24298822903da019c2c2844d09ae00e43838703058608fc34680a70156017c1e7863121e2041a055c0672182161426b8309077217c41d690bf0012041c09184f7032205ca053c7050e062bfc3588af8811b18241db83a500720184045829107720ecc1d6803f067a0b1c17e822903de023c876808c811f2ffc1368bec811b07bc38280ab011a182c30782fe811b02ac0f687050e06063c1cc405f83a20efa01cc0390c0a17a42fb80610116180c25185ff00f2017c6188c15187e11fc0a9405f848200e430285e90bee01840458603094617fc0478c0f185a0ed461986e500be09ac0fc864505de206c85380d480bf018430285ff0c060ed42f485f70116128c0338701077209245428335007e2f144de808d032a21ec5da803505f6017a047c039218201e430285e90bee018404586030946019c3838703077217d41d981ed02a60d0c225806d007e023c0fc81fb05860b1c11f823d0d2e18c408c8531025243c40c3814a811f0ee4030808b00ce430401c86050bd217dc30184a302a60d0c036803f0e0e07bc87680910126217442c860f10ad01e630285ff00ce17dc2fa84290862018e01590d08073018404583a5076e00e414c85fb00c62f8c5f5860117be193486080670e0a1c0c1dc8241014e2fb40f6814302a611dc5f0844b00da00fc03c80ab21da023c307860b01f1023e05581ed0e0a1c0c047407984822fb4030808b074a0edc14c864d014e17ec5f18beb0c022f7c03387070e0a1c0c11e863117ca43c45f486cd167a1a642018afe80c701e4031408f811e063e0c7860d0d66282a07cc3b113f501e63c9806101160e941db8039053217ec03c80a281ab1c14380908b07c5029e1d983a50466029c17e821480f3018404583a5076e00e414c86010bf6019c2f883b3075a01e419a82c7058a0bf411480d502320494093836b02e1035634881ec80f31e4c030808b074a0edc01c82990c0217ec326826b00ce1c141dc803f014e050c0a981f10a12035412382c7058a0b8c093811f03d200243c090ed0ffe01e43e780f9087e041c04783e10d32304a07cc0670012074486087930be217a41d983ad0b1a135c07c82e081ab07c4284806101160e941db8039053219348608793014e054c3008143077200fc13580670e0e1c0c11e863103ee112c22790f109a6035417181e90f021ffc3e7827f0cea305a13fc3e1080619bc5a740d58e0a17dc030808b07720edc06a81ed0c0217ec1d983ad058608fc346808f020e0f5c011802105c107de030908d08ee439a0f8c06101160e941db8039053219343c980a703da1a4408c408f935e023c43a41538e0e07c40a986110c1a2bb20a9c7070e0a2c443078aee828707b42fa85e907660e9429882fd08820462053d0c10c0217ec03385f70bea17c42f48429046614c426c84d50b1a0f2422540398072029c5f54137840e079a053c03900c71e4c053403980c600e42fe8143026e07dc1f5879303de2f8a0a1c3b3074a0bf48608525006e019c124824500c2022c1dc8335007e050c0a941f78bfa1804860813707d614940f78c2d04fe30ca0a1d0c10c02018404580670bee17d42f885e907660e9425083f107ea135409b800905fa10fc0a1403980c6018404587010bee17a401c81f70bf6128c5f38397150a1b941208bec828b0d0c036c585089d00e6860879300c2018c03382450496092404587070e0a0ee42fb85f10bd20ecc1d683a5066a00fc0fb86090bf6187425183fb00720b8c17e82c103d21e043bd82e90ffe20e42c687cf0ee2112c27582a50a12047c09384d301fe00241e5806d07c22f44609814517490a9686080670bea17c426a8043079200a40a1c4430a0d00e62f485f700c2022c25190c10f26019c3828701026e050c0ef834308fe113c60b84d30dca00e454e8a870cfe304a0efc21b14a5050e09b85090bd217dc030808b094643043c980670e022cd46088c4107c21f243e788390ffe1f843c0814303d2079422782ed05ce134c61e821b08e6077c34680390cfe2a1a0efc7070e0a1c0c54a8a9b054e077a10dc7050e022a143468a8083ef018c1d983a50c0e07dc17e823303de086a0fbc5f50bd204dc10d8531046607ba031c0630bfa17a42fb8061011617ec251806704921c041dc8241066a00fc1528be7072e2fb40fb86e5011a43b443d42a580c2018c2fd827516ed077e36790fe82870d0c60d82a5087901b62fb85f1217611b2031c1430c020184120806d17ce2f8c5f680630dca0f9c0f6406d87720184045806704920cd401f90c1028618041d983a504ea)) (q (ReplayFast.packedGroup 6 0x30601c80c08caf00e43d042a580720a922fcc0390bf10eee01c83ba8cab1a5c322464f88a211bc22544e9802e13a41e2464d891e113a31ec02303ad18de191823a81ab15a406a4627849e071a1a7c34f001e4202312c08302f10d2e127834a851b0bf4146462381120022310c2fd0585171600985c48c33005c1e1461189ba0f12306c19502b617de89d81148beb02142c2844c886710cc04d45f1810e091a2f5c087049117a601083d4860b006c18245e1840a07922efc0230011171616681c88b830b8c16482c28b7b065404d45bb840a079a2dcc27503c916de01680688b6b2a5c3cb45a188ea177a2cfc253109905be0b780088b3b41c411d459b855e034a2ccc007000a034c06882b900ed062e0c5831d06ba04020c0c5ed0bca154c2a681808b2f16bc1ab831c8b23168c2c6458b810200222bfc02307a915d61c6818e8adb161c26b427784ee0f7a2b5c2c505860c8417190688ac70abc06b455588ea10e22a2c54d0295150e22b83c70a7f10ec26d855d09ad14f616e82c48a77136c26a45378802364229ac58709b112b662a8d7b040e100c25681e6872b092c1ca452d835a02e2295c35b05560eea25ac6cb0d8a169c25a45298d32184a27fc02309fe0aec1ea84c10e31145e16c83728a2b143c1f0450b862a08b227fc0230bd60aec15b81d689fb130c0b343f588460fd2276c4d709aa147422d44eb8d921b141c5813889cb1b2c361835903a112d61af81d086270c4c0db42eb88ee0bac1ef44b384d607a2256c3e10d1e184a255c155013512a619086ca80b305542de8058881f103c1ea44a589b6127e1d283c688fb13d426b44738aba142426c445b8ae215e42fc44598d9207441ce81ce888b16b43644441a14e0f8a21fc00d015510ce0308796885f0bc40f4442d803a10441eb434f84060d3a20cc273046d0fd600e83d6879f12e41ea43cb801e43a21e0c46f032602e21dfc55d08790ee613681e8876f419c11b43b58a9606da1d9c78f046d0ec609d83ad803201da1d2c7bd00010e6e136823687330d7c88c439788060f821cac1ff03ad0e4e23b909708710de6099800d022643d40554373865a0b121b2c5b506ca03121b6c38903610dae104834f801e071a1a5c70f000241c43b783478472072c165c32105950d0e17d82c686170bec0e942ff827603f2177c33905890bb603e908485d710e4174c3fb08a20f52173c1c120ea0f82169c411005a01ca165c2c9058906d623b83e280b306cc02c40c186b60302020c1b500810a9e1c9895080db021403640df8dfe037a08ec01d02390a9618a912e830b06d40c242a38df21b9a14fc6f90dd1031e0dc80c685371bfc32e41ef8f5e07ba14ac7af0e9509fe3d7872e84831ffc3a4423f8ffe1cb211ec8310fed08ce41887d6845f20f43d4422990321d6a10dc8190e81082e41c880e83f720e439541f7906e20320fac8050bc107c63fc854480031c2400041ef8e3600020e0c70b000106860d981a08217172c08541398e0204e206ec70301b9059e0e0816681c7070407141bd80460f5a023c01b008d06ee37f83468087153c021410d8376043206bc1c101ad03460e080d0831b06f40c640d38382034a0c5c1bd031506c60dd81b0835b06ec0d641ed8e0e19aa0efc7070cd106fe3838666829706fc0a54147837e051a0e8c7030dc5073e38086f4839b1c1435541b78e0a1aa20d7c7050d4d06ae38286a4832306ec0d5418f837606ba0bfc7010de505f638086f082f71c0c37041538e061b7a0a2c7030db9050e043844e824f00a42c84123834a05fa08fc27504e63daa08cc4a50bce127a083c29507420a6a07cd0750ee103d60108008817f01fc05f40e181060cd41244053806a014a06ad095087902ae3898000814f0db41ef40a3802e0f12047c34f0785023603f80b880f30ffc1e04067a22a07a2030c7ff0e69017e00c90be80af005c285403f8a320f8a01cc03900ce0edc1d983ad05a617fc0fa81f300120b0c0e7834b045d00e602b86050bd217dc030808b0c06128c2ff80390e061c0403c803f0d8a1b0c18583210aba0d0c0a98bf7185a09cc1bc403f80ae01e41db8039074a01840458603052e18142f485f7094617fc380803f03de30b41da8c3118661b94542403f80ae180c2ff803900c200fc5fb8273185900fe02b90c100f218142f485f700c2022c30184a30072019c1dc83ad074a07b40a98343012602ac165806d054630fc01f833d05d627e430789a280af017c02b85fd17c61e4c051405780be00e486080610116019c38187010bee17a404684a300ae01b404785870d85023e2f485f700c2022c25183b7074a0a441ca8343011e307c623820b17f9023e2f485f700c2022c25187051502430437b83b3074a077c10d842f05fa023c53d81050582047c174906d149e236c269817b01c229e202bc061007202341ca85e90bee022c25183b7074a0a443818701075a015c185833d058e0b8c0538a851506296c04786b3188d029e0308395072e07a43bd88390f22029c60b847f1881029e05583ad074a0cf405382a3064611fc5e040ab97e211fc5fc40a7872a0edc1d2808b05221c1c3808a5f14c618ec11d8bf8811f1c0c3808a851506296c21786b317da046c60b405780c200e404683950e061c041a180570d8a1b0c3c983210aba2f6c8728be080af018404683430072) (ReplayFast.packedGroup 6 0x2ca42dc03103f907b626481ec8b5f16bc0c64857806a0bec0fe46e984aa09e4374473f8266003407240dd8c6618bc1b180dc889b1cfc226467f8a8e19fa426c40304ed212e1eb83d90d52135a423c5cb0bf11d8626e8760908b19dc6bb48438ce63712420c0851a6502b6056817881e703cc2d940b7843a02da0dcc1f9037102f637f80bc85a7007416947d9810a1f623d0c0850f4109ee13d83ba907f0a8439e41c7840a071a3a3c7470bda0c7241ec2231077006c0ec434d922e0d341ef465d8cba02ca3afc2c90ebd20e617883b8906f0b8c40646df8eea1e0436f48358f0216e2419c6730cee3cca418d077038120be2b2843c905b42d46f0482b8ba605f21c8c391039d20a603b8073104f0ae41154825849618ca411c19f216920860cf83b8903f105c1fc4819832a056a0e3c33f038d205e0e786c2902b19cc7e246df840a1b7a407c26f0fd520360ca8809901202aa3ebc1950fae02aa405c6770ce63d8a404d0f502291ac63398cfa84ff005420282070e7a09fc358439584de08dc1ca81e4900f0c8c3fb4385870a073a402cf950cde3e4a401cfd10cde3f3a400cdb30cde36c23ffce7d0cde39ea3fed0370cde40d23fdc19f085d1fe623d87e68fef43ac82f47f5840a1f72313c2050c4d1fce13a809a8fdf1e4411d47ed8cde33623f5c24f046d1d862738e5a846708cc3b047e784e6066a3f1c27304751f760cf85b88fb7125c24385f88fb31624226479fa1d21e7a3ebc22902b51f5610381e48fa70054273849e8f9f11dc83747c9870606b23e1c47721311eee28481b48f731fa42aa47b7802e35323d1c1950f451e4e00987928bb317640d64699840a1a642f047b5802a340a3d9c6731b711ec63398d148f5f362c00a8d188f5301c407180768f4f137c3d344959b6e125467b47a789ba397a252c45109491e9623f827503351e8e28c81148f4316242274723849e1c8a3cfc79707351e7623f82ce86a309cc23f83508f37093c1cd46df838e1b7c2f04793859a41fa3c7c0bb01311e361ff8c988f1719cc663478988020f7a3c3c337048d1e163398c8a8e771cec03a47838bc617bc24d47698ed201c23bdc401014d0e961d2873c871b0e340d6476d8a1e0f8a3b4d12d028e155c03a47678b9616423b2c3170a9a1d1a274c405041213a23b1c5470a0d1d7e0ff81c88ebb0d6c170471185c20cdc388475b81f20f7a38fc38700711b062f9853086b31b041ac817a8cff113c38f867e8eaf178c2f285068eab17bc2f985068ea7173c0c847518622051a3a7c4d509b2168c283474d8b4e05123a5c5a30b5611320d5c55103551d261ff83e08e87147c26a4741866e0b1236fc24b0dbd19ee2c1867b0e7f1a042274505866a0b12281c5050bda140a39bc0fb221a040a2b5c26f0ad508860088220816f006c05b41b9861e1cda05ec1b90179096600882588e1b0dfc38646a388161a8a299c30f0a651b1e23186c68deb107c37a41978b92065a312c3350c490476016811c824b0e24092424980fe09220bfc39102fd1976264865c8cd719ac309473d802210141e2473b8636051a30cc3ff0c311ce623f827502351cde1c382ad05260a641dd807f06520b1415282468e6b09d485a8645060e1df230dc5a702f502f615484b70179146e12d8242847b186c06341f583ea08f428d47338b520632397c32b05891cb601381628e570c5c07887298aa6052a393c2730c85049609285d503591c96231844c84930a241244723a18a08e2390c195021d10ce219823a8e3f113425c844e8e370b64162471788f641ba0bfc5db02fd1c4e1628711861a0b1a0a7c5e50bce053a06ac47501aa4182206c40d07ad1a0625c852b09b21a0426b46f589de0f5a363c6670b96113234ccb71038d09662738221880a1a641e286f50c2502de11083bb04b21b1c12340b5816a001c05b470d86560eea091c07d034a048c385c1710b520312384c07100ee131c0b3426785860d4c163426384c60ea4133470788ee0b3a299c30d03b114be29985e50a5d1c1618782ad03d608b2381c029025d1c0638182c70acf159c1c1818f0a461c02381c3890d3e063c380c5cf09b1097e12f825d07751be61c585d3039d1bde1af80dc8deb0c0440846f38102123c22546d18da207b426480748de3125422541bf897a06fa375c7cb07bd1ba6122800503ad1b9e1c3837f0bd51b8e2e485f90a92151c0de46a98b921aa2370c4c301ad15d62ea85748dbf09ac12245b38b66031236ec5af01891b5e0ed831503ad1b5600d822103b11b4e26c84d70a8e14c2368c4c503d91b3e0eb835b03b11b36043844a8d8f0d4c0ed46bb86ba076a13fc27f0f891ad6015821903f91ac609980508d5b160c26c435584920d5412246ab89920af406946a98a920422353c47b08791a962d284688d47118420685f88d43092434e82448d3f0e2409285d50361143623d843d0a1a026a34ec2b306aa0eea34bc6350c6213040f6468f803213dc2e183d709aa135c21085c902111a2e2ea81908d0f04541f18683852a1f42340c5470cff17442fc467b8b06113233cc3830b9e05b40d6466ba0c641d41f0868f03cd19a62a581cc832f151c0cb466788c6112a32ec2bd01ad04362ea810c8cb7160c26b46598b5e135a295c5a50b56135a01cc0390a5513b601c84ec88b700e422d41098072042202dc03900b5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ca4b0c2030412394246cc00511b1241e63f890718e9191e32381ce8f4f080c1028ca889c313843d38fce8e330df415140f386ba03ca0efc4c9057a1c642fd81de92bf1f04864855492bb121c019840b07f1255e22e85f8904b081419f467f800600142e585cf017116c6240882481ff16c407d80ff000a134c33f495585b60dca4a9c0810cf525462928037108e13524a7c4d909ae2526290894789e617e234ec02105ba1a724a2c01303dd250e09c86c2928319cc656493f87fe193c3a4488d827622322a4c54909a924f616282c306420b8c456493b85ba24e6162869d8d3a0b0a487c017121d24de0ca9168926b0b74035468b8d161362499c67718c524c60088c610cde318a497c67118c90d3623f834c925b130c319492b843e075a493c927125300540088c4a924f34240068c54924b0bf410783ba845b0e8417b822c8fcf11fc3f349238ce63ee2451c2f31145193616a803882d305a435342eba14e427c874800b05d5155e040864c84e3155c2a985f30bda09c234ec37f03b60764187869c8ea309f40fe40eb913e154c3a880ea90db19bc65b4743866e17ae16285eb058d1b9e27887428be3161422e8461010a13dc27785f902e60d5e2ea830882e705e40b983570b650fa620c847f07d20f7a2f5c30d0bd617c437380388eb70b04275404f809e07920dec86d00ee0a1c0de436b88061d6c1b5492180420f541eb84b911510ec601483b0898f00a400c813b098d0cfe19f81c88ecb021c33d44c780ee01c42638428870705cc1c181768c9f142429d83c4893b081445a43c3a14e0c041ef864f0785062e2b9847c8217062c07e40918eca03f2027c091009d016e2e5800302160f4c25d849d09aa15bc02d491d858a1c4c01c491b8106074c38f850492330ccc365838b058d222e1ce83a9052d12862e584a0892f13cc26b442b857a222a20fc41f07ad053e2158497029d063e2e7818e87070e0c0d849178b5612fc2fc431f8ab20c7c0db49159a9635ac1278d9282c312e40b0491389de17e2487c011189d243625d85f8921339241038e4c920f081463b478d992a1e3464949059d4e3ab42878ea88ec3080c00788308677005c19d81ca832306440c744e18ec23e9c2708e568f4f1e9c7d649039a7e093c69a49019b0e19cc6bf48ff862e44b247ec02109ee212a47dc58703a6220417748f98b96053a32bc42f032a44521e7c5cb0b4613bc3ed85f90cae0f3a423c12b025e154c42348f7805e069409548f38b9e175426c48f183d243dc08a48ef827604aa10cc21704320eea476c4b90837106c1ea476789aa1d9c26c48eb8cee3812425c84b09a923a686f81e491ab081c110477b80221dea425c8d5109509ee46a827a91532354454489391aa224a33fc8d50cfd113646a844c8e3f235438f47db91aa1f6a33dc8d50cf506e646a81b88e1b235438640b791aa02da12fc8d504bd1aa646a86a88d032354340468f91aa1a3a350c8d50d411a7646a869c8dc7235437146a391aa1a8a01cc8d5007113b646a84ec88b7235422d410991aa042202dc8d500b5030646a80c08caf235432b42a591aa0a922fcc8d50bf10eee46a83ba91cf12d4162482588ba2094002844a904b102c22e83d48aa3008c0eb886d0afe0f5c315861d0aa20c640db425d84ba0aec0eb4653860e41c423f82730e4e08dc329882491cb04ac423c31102950f9e46a801d082214941fc83e707ae41ac29584b909de211a471c477087923864a483d887cf0f9c1ea41498e1e43240a448df88c6199c00283d491bb00742c548db88ee10e246cc00700e5235e23d843891ab2de43378b7c8747006c1d148d388a2127a3fbc7f704de0704190909c91a30c8461448cf8ad242a2378c0810de123361398c289197006420a48c984b6075a36fd0e90dbd231e27b84d4918b0cdc16348c388a215fa460c47b105d22fe8758636917b1f843f4906311771c7445cc3b921f62fea45bc01503dd22b64568bfa916b005c0e448b388c60f52458c00f0406420a02ac1ff07f60152457c6751b510e6e1cd88ada0ca0ee22dac5b5046d21ee838887b047122ae23f83e290cf09b40f2485990ce024c42c48a989f213ec2fc48a7856608b22c5c0270b1514062d58500914b151443748a385aa0b0a450c1f305851afe163803507420e0409a885702761afa1bbc3ff06ed227e2a68146913b173426c489b89b2135c2a385d10a61054e0a981d10ae216b426b48998a621d3a334c081017107360e686690aa2135244bc5ad0d8504e60e781390ba613622a6c54d0aa61352143c553050d22562148431003a0f62449c5470b5a17e20c8c389025a0642447c02f02592236014812891170abc328415d82ba063a444c4c308d1221e15a8260910b0dfc17e488384aa08740eb48818582136426b80f702ea05dc03e869e90ff0d74062487d86ba1b722d8c3110b611e1e13781e48e3f0c343c3871f2215040607d9165020121ee19082c484ff139c13f4259840e09622d8c54d0b6121de1bc843f05c6086c16182c90e7d10960678225084a01ea143c0f1028d09ee143827a90eb0bdc17d81ac90e3021c197913890df00d4094486d80460762435c4d90a460bf23a5c2f703f919fe3a5867e90cb021c122486385e600d442e82c290c3094c3d5485f858e4444162485d85ea0c5c09446e9841e1ba22ecc0af0bb2) (ReplayFast.packedGroup 6 0x1166272838508b11aa6016801d12fd0f5e1ec86a907ad255e20e85f8921b11842798971121a0f52296c6010709035e05980d70ac60e84296481985e222b23cac2f111e1118623089568c6f0c8c31b8795103127c62e485d1088d27be233841d21a5169637985a50aad27b6279857109ad1bd637a89eb0837119c20d49eb8bf2116c29184d893d31c4446289e786be1d6a4f2c63304be0e1c1c5865093c7155484a90608a871fa42a14829804200b4208842d01e220a245dd0e11175278604285850899277e1278d6e879315dc1e4446588ca117c2fc49dd9cd619bc73449db9c7619bc71e47ff8f621ffa4ecc2f1101925f62fc846d0b92111a4b0c801125719dc4b048b59a9221ee0078c548f8319bc70f470592560eea37fc20311691bf64be8cee8df708dc1278d4882ff05fc3284211841e08441dd4341878e0d043e082c910f5152e6ab824f1b810c7e0db831f0a9604b2375c6ff0df61bf4595450187ae14041ea40b7861e1c1415683870dd608ac14c807f016d23c60ca826d11e1275e337867720052756764866f1d951f2647987c893a719dc6d3432986520d6c12149d18cea36624e7c80d08e61f5a4e6cd770cde35d24e4cd59138f19bc6ab49c58ce219d46e549c38cea35da4dfcd89136f19d46c549b199fa19bc67d4967929634ba13cc27906520eea1d9cd770cea35e20e5c3b303952416435866f120921ae4358dca9277007c49d494b8cea34c249fc66f1a5924863378c60910319bc6d2487d8cde21aa25cc4b908d121ae33a8dcc84430824110467d858a0b1c42f830d073a0b821cbc5770ade244c26a40f9930e03e41cb46138cfa184a067c00711b20eb4067822a8fdf19bc6c447d98802317201fc03f1b751e66043844c8dcf358c2cec66f1ac9164e3388d628acb19c46cd44098b3a1dca1f0cd9702bb19bc6cc40fb83fe420a04ec13b00520e3403b82b9013a08ac1cf831502ba03ea1b7c32110310abe10280171242259c071c7d1127d027e003800500ee01c404f82af01c505de0a9835f06e503ce002833905de1f642c480f302ed085e10b8750846b1a8419780be818300cc0b1405989ae0b1c1628177110221f2022c47f08121f8a01fc231007e19d46de403f807e08d46cf403f9ae209b423b803f01820c8419c90e51a7a01142ae85650a1213646d5403f88ee1abc6b8826d0f020f848538061213e0f8c01f809b087210f4287836f0b2601621f0c94b1ae108d6373804583ba35c4022832101821e048538241036a0f8c6cf846f0f4234f416282c705c60c3433b87a31b5634a432d85830d5a25c417c886b131e1b241d4815308be224a060c26d212101166b880c104da1e6413681b51b3e1fbc373826d20ea418c1f0883903ca34a461481ff07f6002c0228c5d0762344400981d71aa103066b8826d049608d43c8879720ea418c87483e103d220e40f2800b07f601141718d2903fe317416182c700520ccc03a82b501811b9e284850f0d5a36aa263c6e7098d26be19187d6935b19bc6dd49ab83de1fa421e8473059d26a600b8001800207043b790630b8207224d3c26d21d21e04468c1e905c623441634921a1c21ddc49045c18b82079a4d1c70f03de43242a1c7c50a85268601780b8933f130c068483184da20c2428c8510585266e23d827321c926560cf81e893270dcc16182f30775264623a803e931f0b1c36482c506be0c341dd498d92aa0eec16b82f585ea0b0a249c4930bf11e1e1038786931319dc8184491892217e248bce5f0cde3982335d0810b8910fe33986772021040e21f821b0e7d02460488102879315bc2fc420b8806081c105866a867f003c101833e829f169402e858c8087245c1e480430066053a4c3c209001e07220dec01d0379053e2f3814e8d7f0be435f4925861e24920b4c47b02d108b61cf822c839b228c0e64851862a214238cc5c70e311d46018875082c316940b048ef805223ba1f3c02d07cd0976011825c9107006c441471b86521c6a48bc54f122d0d662d383588723176c1c843a580220e924c2c03505f604b24c1c02d003617724c0c2c301e204a240bc919102d25fe2c580090b3201ca4becced049e33e24bdc013002a3522496cdd50cde374a264c4c9125925e66f9826f1bf925de637866f18e125d6714866f1c55221e36d888692e7370c3378dc083db0af40f649618ce6372a484c2051b7524163398db28a2724142898f870a223e52289c5130a323e0a483c0cd015d23d622d84d890ab16042fc43858ba60e122e6c6c90b9a1b12429c3810071214615988f4854f241c4b0890881270a9c42a88510126214a3efc94f0af617e21a3c7e90e3a1f7c3b7824f068d17b62e485310bda163238fc8c50e3e1d0248ec083066a038448e824683130bec01a807d034a218c0c482c706620eec3a8827d057202ba0c4c189065605c2048c09109a9193e0f782e70f8a193a32bc2750cad25c62c184468cdb118c33688b2895711ec25586a68b87118c33386c70b8617a425d88a892df19c4755496d80f60a1e18b828692d73aac3378eac92d30cd42f549678f8a1ddc3df90631243079c2e088b48dd70ab41c381eb0525154611184230aa11a8e28c82f10e71122e2458481004222a449086a307b1194e23f80051166118c1fd86530dd5230e1fd88c292c71adc322438d82762362059c0b1071a)) (q (ReplayFast.packedGroup 6 0x34ba112c5fb135207fc2138673044a19dc82a4427884e17cc002800712fe01d42ac85e58d561872112c3db0bf617942f984a3084e005c339844b08a2127c26f8cfb0f4a208c33b82e31d0a089477943858d860e1436446298cee338a2cdc00f126503fe49580fe887f005c21f45978ce63f92294c0171b0113a63558633110e18ba270c3fb0a5112fe1028000891728b4458439b8ce62622160c205106103fe07f82c10c0217f41cd8081010e36ac6d78cf50fea005c009800f1afe35bc6878c5b0b6210b420886a901e215aa1cdc60107361d0c24584e10de612fc6d744e19b5e12fc2708d6f04de316c516898a89c311442db88dd0fee3e9c270849e897f1fd467a448b8bfa36aa1cdc0170026003c6bf8d0f18b610b4208848b00be00b41fc8197089d0c7e00b87f480d3009c03442c181fe209a159c58312e2120c3248896823f1ab4291865b0a8e19ec00382310bf6160c4f584590cc61194317863312e21b6c1258261056612ec1cd83af0c3a0b8c18f40ff8b06136426b854701fe18041f88521088e205c232817681ff160c3cc8d6b01fe254c6ca8153023e33ca0a9c2910b06136426b8547089a00144868a370dda139208fc26d0b06254c07f811f09b2135c2a3814d0e021e640ee860702a6148c14884830a0e11944aa84e5063a192c48a42918b06135c29585ad12e219243614251800a11f404e84bf0905054e0ee86070b06136426b854709b614242268007000a24643cc8953029a14c444d885f0bc6179c4f886ed0eae165c27284290d8618a432882910b360ebc15680750e6e0b240a987951da63b0c2748c8482a740a466484e91fe5047e2fd8d9481ff160c26c84d70a8e142422680071232254c0a687010f32077431c810702a6047c51a81390d961b0c2cb85ad122a28dc28382511bfa256c7dd89d91d6610944c082c101fd0946190814d0e0208ec3cb83010ad60b041284a378b06136426b8547089a001423189f1121909462a384db0a0e260429889f108a209446bd491584c6245251ac1dd0c72181a0a9c58303ba18e426c84d70a8e246483583f10a42217c2238817065a11940a9483584060f2c41a4a2d859215aa296c65b0d5a160c290852c9317003c1018c1c92b7005c6b44915922a256c5168151131514b622c85ad0d9214b43614827a04a1a163379022823b19bc7dc4073805a0f9c2168411003a13bc0758073023a1a144134a3386be0b82105c20b038128c634a83e2945f27a43a04a2b8026261a514c6751e3d289e6f3866f1bc9257e26a895f09ad28963388f368627146438341b7836e0c4c18c82c29447143c3834a2189ee13543bf895f8a12157484d47939e66391c127879287630ec4788461992be18624c3c4751355204623a8613a0c211ce239843c841308243ba88110c26261a50fc57108f9287623a82de811f10040478788943705dc3a0875b11890efe1ff83df014e1f2c26d90c9077e135a50cc85d05c1285e45e843c8bab093c2ea433f85c60cfa473c33711cd285623981b480ef108c03b44cf9d2619c47474437802e137c0f7849f099e1f4421b4a13864242423dcc1ef0f71284679886711e59175613790b90f22418c2f0450185c623121e9c26f05410bfe2808f028573284417f409d85720272093c45100dd027644681270baa027217fc02109ee1dfc26a85ed0a3e148c2c685ef0a5616a41e982ff0861284650584f70efe14ac26a85210b19242e3388f32905b081469e469d8496090a2bac24b218514fe33786751e690d061278457002e0d02165c2cb047510de21b83e28a7b350c3378d4086830d1c29f83408a4f20b478645018cde3c021d8c66f1e1d0cfe164833e871b04a42ba812c861f1a7429e4077803a0ec403b813f0a01089e208822685b711fc13a88e885730e3415c83b0844f0e341d8822705730ae4187822a844f16dc00c8127111a149c04e422587620b0c4468227044a0b6c48583ba941f20f41fa8287044601bc211855100ba244c261807a941b1004051498d842600ac182885303f9255e233857e884b147c4f5898d0276109241fc07f0e3d1f5641f813685431cf415087d4928f1f6c1fc491f8eae16421d6cf210cde3c8a188c2c3058a0dfc17e830f06220eb239dc45b129d10862108956813f085c10c801d082a0eec42d8317013d01ce39d80728aa7154c2a78072880b100c2028d7a91bf17442f984870a611d4e7e3826f20851d3686f81e68e4b3c1433a8f028d171d4c345464d832204aa30dce5b00263d0224bcf411d2a41ac79e4145828a1d3424b45cf923e1932248c0370a4a0fe4835840b0b9e251c26a4483888e120c24844c5897a131446f4363a16e1c941b1863284d30d6c17083af04d1124e242849286c70d8c30d4a0b918e008427b83eb07a525e64bc827504e63db24bccdf504de37fa08fc081010e047c4bc45498a9e1522504c56f092d281e27983c90bf227c426c4a05806e211c2e7906a91cb23940974a038cde3862500c601094241aa489c5ab122527fe48881ac897f12fc2144173810a23f40b94077805201da4fec547128d0f5e269800507ad27ee28e852108c227ec28e848112920f2426b49fb8b620f2422349df9b5a277c6a749f9881615fa4fbc081079217e4295844893eb0074013841d019601ca4f9c4f7085904ce76f8cd1026639d21dac3190769) (ReplayFast.packedGroup 6 0x208a241c6b1007e02b487487810906145619b88c5058a13a617182c903d209ac16d4483a1d215640f787e9102a11dc417445da0561e6c7db4441934e248a20bc5fb0ab23eda203c7c11c4101e62fd901910461564171807884a319bc7d740ad815a094401f83750d6207bc3f48673118218046e2437593a6367216dc69d20fd094667a86010bfa36bc3fa8daa81e722c424e8406815b0e6c6c74079918a3eca01fc0ad12a601e401f80ad108219ea03cc0f305b601e40568583007e136426b850909de13cc22e8971090611bc2208d5480f30b6c1ed80f3015a160c01f81dd09d233b420b847d09b2135c33d850909b6151c28a8079116a0dd47a382511d2e1e547a540799aa20dd43a48d550f8e120c3de845100f114560568583007e13642848ced05b603cc1ba85fb1aa913a601f84e909f73d243378f4a89d302b428a82da888311040a942db85b602b4270c58309b2148426b860108cb205c1f8889312e2117c29642db807e352a079c0ad007e1d946a340ad88ca00fc07982db015a3bea232c03f01e60b6c0908efa807f1194056846512a600fc0798d3a88cb0484232803f01e6138469d8ceb0b0609b469b84d909ae19ec22e850913f6151c0028d3912e2281c23788ed105a23a2232c12109d200fc07984651a7633ac2c181dd1a36246442f8d4306422062232c465007e03cc32484fa88cb005c01f80f309f61d0c2c181631e0e378413a84d90a3a14842fe83f11e1625c434c8465120513a609084e9002e00fc07985151a75138601f84e089f71d0c78444e9824200fc0798d3b0b0641ac69c443f815a04821bac73921f60112100c79f08fe093c05ec26f0f3e06640f7883103821fd4411824d06ea207410090db0e4e02f404c42b39e2a180478b41639e0e180478640f3887e0acc056c5890f4202040798339015a058a19fc2ef067e074a21fc12105670acc4194121810a16243d08121087d13863a18d34892b0bc4411443f867210fc2eb86ca887f074c19c836d02f106661368198824302142c480f303a60ce4004812102f1105e3da8d488213105c08443c3989e0034681434f84de234216dc03f05660a461488f56856700fc40542918cde3d620fbcdef0cde37b208fc2f10a321d3207fc7810f2e22e47e6408b86660b1a01fc743007d01a60098d16807f00fc07f80690102254c0458d0f11ba170c62d89df069d022e01f895300d2022c00990e90eea047c6d582050b8a36c208fc5fb0449022e4a98d6e80d303fc01f8081108a047c04585c300d2166c87486770eea07da045c11f108a03fc01f87b1002643a433b8775011607de6dd86271b85022e87480810116199c25f81530929047e422803f010217ec0fb80690b36047a0fbc7b10026047e874867702a6371a07fc03f01fe24ac4a98d7f1ade07dc00b89530102343c08f806918b507de00b90e912a607dc112c1531b5d07de4a986f108a21f4c6d841538f2e1e041378a1320bd047e101840107861dd43c085c10dfd00fe3a1811f044a00fc67b8cf1040a054c67a85830efe339c3088cfa82a71ac401fc11f01fe13a414882b304da0f6c0ee8607007e08142f087790efa07dc83887eb1062002c0a98db31b5a22cc2708db0856709b43b0826d07b6077430382b30016004c01f85e10efa41c433b87eb18c6345c6e1846313de22cc336889509f622a42be8482856720c433b8908852313a4136811f044a03fc6c082050bc21df483886fb1b0610fc6bf86ad0cb614242a382db1b0a0a441598d8908be1e544f58d20887f09b46c085e10f0210fc87444e9823e13a46b88205108a35bc2c1877f1a0e35d4308c0130cd513a608f822512b612fc7d4445d88ba16ac23186fc823f0894495811f059e17ec67a84dd8b0628dc27442cf9c1619bc706411f925603fc16784dd04da18443b085fb18b6318c62f865b0d4613cc08f8c4c8c230894136876118a9137616785fb18a620d46b942cf9256089407f82cf134e004c26e806f07ea17ec23185ab08ba1bf43088dae8dfb160c35684e513f913766bf8d090b061ab423e89190a12109469087951b110b3e495822501fe0b3c009895b1ade23f468342cf859e01bc1fa85fb08c616ac22e84dd1f9a160c48984d909cb174c27244dda1d21e5c0f787d109b90b3e7d3858309b21424167847f0bf63eaa355c00f040643a43c086a983ce0b8c1618663859222c2112c22501fe198c00b851503de43a40e087d10f0207ec67a8c5b009f005c10187890802013a331c2251352080c499464b8a322762112c7430449192600b85148c2309b423f88bb0fa220741f186450d2236ca112c225002e03fc28a8cf5139a179600b89a68ab31e5c3c088b88a2b160c26b84db09b21424167849f08de11444b844e982ee24644a144dd89ba11fc518882289bb070486d81ef0fa2371c3d2847f104609d41f182e3013614240c987031dd6203c75f444f90460ee47e94225935208143d982250bf6210a213c5e500e9089611280ff002e109c37e907f059215ac475422581fe26a40ff801703de17ec1128559089e005c0f787c50fa2001400384dd08a213a403a83fb0a2a184482a44dd802e127c26e8dc4889f1f44339844f0c92112a227c4650afa113c324d05508de1db22acc6b1084f005c0e090db03de1f443d2847f104609d41f1876d01360b8c28481930e06))) (q (q (ReplayFast.packedGroup 6 0x3ea20d9c1c120c606cc10186a8836716ac0d980d9194906ce10085fb199d02f6056805f007e0ca410181b30382418c0a68701097e109c05e844f11620b2416182c505c60c840f089cf04da3ae2194c03f00be06cc08f8421084a12fc3008cc083670ca40d984af084f198c3a04329836617f421c88c505c6208c2fd8cc480f30ca405685ab00f1105e06c84bf195101e602f8079015a109c0a68701097e080c0e0906321d2131c4a888b105920b0c162874105c60c844e78416898f15640f385011f69109e03c805f015a053438084bf1982254464481dd19ba0bc44e783210cf9109625f8cda884311ec41187dd03320b8c46287a6865300fc02f8079023f43a43ba811f0406072416481c120c612fc161874105c625347e0411f897e333203cc079015a16ac03c805f0bf60704831803f023e080c41a8867084a3f0a08fc03f199e10941008ca480f317f401f805f00f2109421c40798bfa39b465e820307961dd42e2901a80bf017c03c80ad029a00fc38088c50652287c213801711fa35f423b84210a5201541028d21023e3622210c2e303a217ec6908d85032a09d40334329815a017c3a088c5061a0b8c38f8007000a0cdc03c803f03ba109c00b80131a12343423b8711073a0ea4194835f131e09ac14c85cd0ae207a42fd84210f0208ac03a80610f1d109e06c805e813b1c24121405f80f202b401f855f00be005c04e85b508ee053447e84271d6206547d7851905e21a1a04ec05f002e02b401f868f0b81017e05685ab00bd01560ee88ef00aa1454291842080bf02b447e814d015a1c0401f85c300aa12fc30d405580320f6c0ee88ef00be22342638509013a0b8c02a45c3829a109c2e1455f80f202b401f855f0026343448b85b58b6a15642ae90a70f7613622afc0ad00f216ac2af8079007e070425f90631f820ee417182c304ce175c30dcedd0c9640f22ebc14d015a1c040148a188abf01e4056855f0b5600fc2e1c5fb21d2156475a87a51f85157e05680790abe16ae23b89aa8abf00a40a6803f015a1c040e090630ac20ee4171855e8ac318447e3455f8586099c50c4079815a01e400b80130ac2157c0a6803f03ba1c043a0833708ba217c1ce86010e2223f46c28d211afa07d46c4456180f215840a6803f0016175a2b0c0790026005c056855f9a1623f47f9866f1fe113a611587a888bb1d0411b860113d101e603c80d98e82231419b81c120c613a203cc079015a03640a68701097e1174227c1c120c6436430082e3089d064601681908a7342d484986a688bb43a420b845d0ab23f5a22ec1c120c60bc4300844e882f156475c4191a0d6149409d82370af2064211bc52511dd036603c80bda1d212fc2ac8fb480f302b401f80bd11fa17ec51785fb00de14ac22885fd003a01e40f7870f0fd241c406c88d708b9036687486f50ab2105c11b8eb2817b00fc05e853901b2109229cc1b3095f17f421cc1ef103a43a420b855904ea11ec32288230d263eea05ec5fd017a02b4685814d0e020744462874105920cdc0ee885f070e0b6a212c7410bf627a205ec03f015a17f405e41559852055483740bd8366109405e44278112017a212c14d0e0207444d38eb321d2105c11bcfbb03eb11ec32b41d1943e00a40e840bd9cc639641a085fb1ce211ec05e41d1827604d421288ee836717f403cd0e900f102b605681659256101a07fc4750b86054a076d09f02a502b649580ad001e316c0568013125603b4687803f1b3a005c6bf800b01fe363c0b288c505c636ac2dd82eb0f0105962fd83f509f201bc2d584230e3e0cdc4628955036e001c275842703a218b40dc824281ff07742fe8d0f066e2314162830d105103b649580ad001e00fc31380ed194e332c5a28b4304da16d423b85610abe15648538061213e05940da91210b7a236c257853903e903b601f80ad1256189c0098d9d01da3f4413685b50ac2157c0d98e7c81db24ac313803f015a188c6ce80ff0bf60534076826d0b6a08dc0b2c26d08ee429c03081b50136055434a88ac81db11dc01f8fcb040a047c0768eb681ff00fc056892b0c4e188c6ce80ff087209b42da85610abe05940d9c1b3046f1e043cb823710cd06ce23b90a700c2427c0da91210b7a026c46d8509095e14e40c981b303ea23bc5d8416585d6059221cc0ad1256189c31180ff1fa108de0e2823682cb156430d40ff807e36741ed81dd0c0e11dc03782eb08a210e43f0816501fd189e49580ad001e053431386490c0232fa324c013007e192473e86552049192601f86490d0a195604485b68c93002c00986488c4f00fc056892b0c46003c31387ed19ad189e0a6800b01da19ac0a6800b001e189c13a847b0caa16f488990db0efa1e443f085b90bc210e40e28451083201bc7e5466b8bae408232ac5d71da119262eb8e6e8c4f405c2eb8cca8c47005c802801713ad16d623b826d0b6903b604480ec8c2319bc7e245b58b6a10f40e287e120c6219a2ebc02d0c45170e84f882e8b833ff43378ffa8b3717f481545898bfa36522bec8811b4d14b62fe8d8c890717f47d940ad890602b420345158042027402f419984da41bc0cc8155185102b624180ad097e36aa056c0ad007e120c28a87fc82cb09d423b907520c605940da8655216914560f781c121d2207483185150ab21c1c23b8fd10bf615647e682750caa) (ReplayFast.packedGroup 6 0xf4076807d0032433401f80a30016004c00785fd05da31ec63c8c7d1a1631cc0e985fb0a220b8c04e8d1281470064072803d01da01f486682ef03a617ec19f80a306961fdc66f40e5807a03b403e8019219a039419f8ca681cb03b419f8019007a03b403e90cd1281006600c80171201006600c80ed01ca039e19f8c5a81cb03944a087f70ce617ec67040e5867e03b2051c30d0bf606cc3ad409d88ea09bc08d4019807a03b404e80190e590276112809d0146240442287f703a2137c21b8164814703b401e807d014616dc0f440a3813a028c2fe8d8e8147028c2fe8d7a814703b417782c9029a03fc26f82cf03de02ac83f849f21d21f1410d824d08aa114c3ba80a301ca039c2a08185046603ca07fc5fd1a1503b601e883f047e004c07f803f01da0dd42fe88fd0bf6341c6868d0b0546344a1bac23f02a7005c05640ed801e004c31185fd1b1e17ec1ba8ca718fa332c66a847502a603b4853845107be0fec2f4437580de11446ce8d6f01da36ba1b8c5fb069f261c6b942cf8bfa35aa076c0ed0aa908fe01e883f047d0a8e23a8153214e427c309423f847e0b3c15189870bf60bae6e282e58cde371a167d0e9007e17ec16790410cde410a167c1530ac10a8e01e883f01fe08962fd90e9044a200a128cfb90cde3eea11fc03d107e17f40f4c5fb21d21e046ca834f1ad50716337901a83671b6c17040ff807e14f40d981c50bf6274c07f884283a317ec68941c58bfa0e6a0d9c03d107e21120b2c1ef20de1fc43e284d107ba028a05ec9871c0102b63f78d8680cf1c2c0bc403d807a14f406c8165007a14f417781d3061a0b8c06c81b3002e07740338609040a079c3c08901015a0bac00780bd1256363c4148c5a817b004c3ff40ad81b2027601f837480cf00fc01e853d01b206cc0078013013a019c056852905de074c18681dd0ab20bac6888d9110523172056c91b1ae1019e01f803d0a7a06cc06c809d03a60b8c007800b015a019c13680bd0bf608fc2ac909f05d6166c46b845100de103c66140bd84da074c1718017047e360a033c03d0a7a074c17180d91236003c35780bd00ce35ba05ec5fb123635ca033c47b04ea42d439a80670f021df41be85c700c2427c183809911ae190c33b84b105520a8c06382e5109d02b601f803d0a7a06cc06c809d05de074c18682e3123607742fe81d104da02b42fd88bb020e04643ad8559076e1fa436d82eb038a0b842c4847b11ae272c22886150bd102b60e985fb04da17f430f82e3002e1abc1dc8559015a1df40309001017a3fb2056c26d002e0ee42ac877d00c241c41838673201602b47f841d1807a14f406c891b0bf6200c48d85fd03a2248a04ec1d305c6246c6cf81e9013a09b46d0823f849e0eda04ec6af1f7e120c04e85fb1f8507a648d8d6d04da187c0e982e30d5e14b40f487810efa01848388307015a17ec6d141b3847e06cc01e853d01b2094420381b3047e1ac4128c03d0a7a0bbc0e982e30592036448d882504a220847e54251807a14f40e982e305de0b24412891b04a220845118fd684a300f4128853d03a60b8c17782c9104a19dc300902884a314f40e982e305de0b24412891b1042208c7e9423f836600fc01e853d12360bbc0e982c905c6209470a88211f8106ce0d9803d0a7a036420386b1036717ec01e853d03a60b8c0d9882101b2246c401853d03a60b8c41081d0840309447d641d183a60b8c48d81d10a1e165a0e8c6730e723f7a0d9c03d0a7a246c06c85fd0882209a06cc58705de074c19c88fb0d920c3417086db02ed02f68388307015b11fc3f184190e4e02643228371049a06ec4308326813b11fc13a90b50e721e043be850f00c241c41838fc70f361c9c04c80670c8a06ec2cf871880ab0b8c411403d8d5600f2028c401001e07bc17387c50a1214ec506404f9406386a01ec03d002e013c056805111fa0b3a01ec03f015a013c01e8201036602f2028c04f047e013c100803f015a013c01e8055036631a487480510f021c7c3a08337118a001400382e3061a07a40f3889f04d607fc04e4055815a036450f803d009e05343808421002e074402a897683a323f40e88c66884302b406c814d007e1c0450f803d009e108402a84bf18d510860a6870103a231a44c385fb18d9102627789ea81b3013c11f804f01b20802180c013097d036601e804f015a03640d9823f8026339a0d9c987036507863378e0a836717ec4ba40d9807e013c6e88013017b0364028d0e90f0237fc1a785fb1c2d00f602780ad007e102402f81b303c210840078203006e149426a814d20d615e4326813101e218042ae803d0e020b0c17181e70f0208fc180909f00a20fec1fc846f087a02f470b41b380be06cc0a6803d031e10860078203097e43a46ed8781210e389a0c7c03720d614942bc84d50c9a211c394839f031d102602784091892004c00b804f015a017c49689f3059d105e0cf90868813013c0f0820086530e842744201897e389c3378e2483f7377c3378ddc83c3013c0d9c5fd00bf38443378e12809f013c02f80ad036623f400b887a8367017c027811f8026003c62540bd806e149447e84d50256136c395856b0e823e9439e8fc080f30b0c16382c9064210240e4404f8382418c0fd81ef0fa201e402f80ad007e02f40d9811f08ee06d40cc8509118e105c027884d084e)) (q (ReplayFast.packedGroup 6 0x3f6c4d18faa81e3149401b906b0a6a15e4326854d01e2063c3a740f1a0d615e401b85250a6a193426a85fd003e064409e80f103b110be349864483b3076445381da83a343a42ac81d0879f08cc0508601085e043c1e7421b8046212c26d84ef03de02ac3f4821b09163a0c39f8ce2892f19bc74043cf879e109c4a583cf879e008c42584ef03de1fa4169848b8e2e235c2ae845113f2253a169d0590ce241520c1c02d0822060c169800909861662217c233014224ec3008435085e1176292803709aa1d3c3aa854f14020fe2217c967079e103e4e28dce879f0bc441183b78cea37220fbc66f076d043e01b852500460f9c26c83cf10950286119840f003207dc3008233081e006406c8701021e028474d842f098d0286087840f01b21c04119853d0032132c1ed847b0332028474a849721b215741718538885f036429e80191d36149401b90d90256135488482e30a9a136c3ea88f5193611742098f4307f211bc0cc410f8466103c06c853d032a1c3c88984df038244dc87487810c0200647af855905e210bc8438f43021e09ac0ff83370e3e04c41218005000e17f4384848a89bf11ec3f944c7831e3d1a258c6711c1d11068058671201d03de2bd80f688430b242ba440f88821084220840e895f3ebc4d18fdc89170bc487488230f02326c09b8f5a888317f41198601091612bc0708440895f14f426384ae89233bbc3fa8ee6888311042588490898f07bc3f484c720b21fd482744c78ce215a43539054891708cc2fe860109be131c24581c8898f10d426380e106c6140428644c7886a131c07083631295137e26f81c88a1b19d4750450185e219d44118f6089bf08cc2fe84df091719bc24582c10cea413226fc2330bfa180421a80e10e02131c4a584d18a4a00dc835812b09aa15342c8874f046e0b2a263c2f10cea43a441187810b76412a258c671209e0b047f444af9ec612463388f668883416c7f2905504da11ec50b84410d7a1c745fd448b8cea3f9a241ce9d0ce23a8222acfad0ce23ec2229c6751de1113e33a8ec0888311ec3f4881d12c61a9a119c605046510e617982f7059e279c1dd44378ce23a22218c6e90e360eea213cef70ce23bca212c40f084338cc3388e2e881f19bc33a8e3087c319bc76443b78cea3a1a1cdc6750cde4142119c227073608cc0c7835f9efe19bc7be4233846618041db82268467089c19b88c510be0e1c12189190aba1d04300875b06be0e6c50d851b0c5a1c44505823287371804113839b0a4a00dc20487010256153426a83bd086a1d3c22180f10e8202221cdc601044e0e6c1f083b792d610241db82fe8813161c29a833903a61be436543e18e82231419b82c910be24641c3855d0486146c12583e1080f37e43378dfa87c31c5c83f8f3a873725ac11381770c02286c1cd89a31df90ede1db866f1bf63dcc3fc8f9a876f3dc46fc87f91f310e6e30083bd0736268c1db43dd84e614321b1c52509aa41ac2c882b907ce0d8a1e7c8fd079e13bc24888e4831f14941f3853511fa063a0bbc587067205dc36443b989b6142443b43b79f2e1fe46fb439b9ede268c7b4438389de24321bac4ef140d03fe2f180fe86c71494502433f88c60d8a18ec9350d7d08962f182248507256c6a3414582ee05120f5c5cf058902de0f580b684f30a0c13c430189de25220b9c58502e50b3e8a489928087153c02142cb8b9223e2151c0170f69070e48788b48033070c00c426f9d96091e33a8ecc847f0b841ad824681c3085448e838701c103de19a8505042a03dc1b6817084673dec38b8df0844f164c6b342258b4e224c26b41e99dea19bc77b41c98cea19bc7b241859dce39fc1bc8cdc82a71f7c2b9894e81ff15cc32c838281cb006414840a180aa231204ec55301420fe200cc01907b60614082896101b202740058017002607a407280ac81e719bc68b40e58efe15e427b84d5143e0394085409d897e03fa048c5490861006604e8185020a00640ee896101b212fc00580170026003c0e48955143e03cc18e815309ee27cc04840f383ba006400580170026003c0e4895501b2287c6bd831d09ee1dfc07e84d50af203962a68530813b0064079809d044a039400785291b2227cc62e4225803208940098d10844b006404e80e58fee03920c2c96100f2061447e80ff060207a668b81e38cde34520c2c0ff055e02b204ec03d107e00647eb883f013901e603c818483a319bc75e418587c21804175411b8cde3b5a03cc0ff040a046c0c2801903ba122c03c80170026072447e80ac8393342c6848073189506ce83585710a4a25742044185807a20fc4e641658cde35da08dc0ff040a24ac08d8827007a00cc495801903ba122c03c800b002e004c0048d7f1a1e349c1138c5a823700f4495883f100503fe00c80a3814636ea079c019125636aa076c66f1dbd039e20983f880f309bc03c82e303c61de43be876f20e20b2c0e440e59b2218046db40a38cde36e204ec66f1fa90066076891b01da036401e80ed0032027403e90cd01cd0276051803d01da006401f80e5001e03fc03e90cd01e6074c17185fb001e01f401090850bfa433408d81650a2202743144165801e1e1208dc00f0f1503fe03e90cd18a5039600c803d01da01f486680e501da00f403e90cd05de17ec16488b10fee18a2079c33f18b1039619f89408147) (ReplayFast.packedGroup 6 0x1814089803d02b6009433a87990aba17ac197832101c2005c300816f02fa3ba43fa8ef082fb03840b787d705e23c9c41281c70592092c161886505fa0ebc14c416f9d5e1f5c782415b8cea04c40ad85e50c0a044c6b3415b82261814098867502b3005c3008fd91fc61fd47ba4157905622740be4141833e20e2098c1311b11009601e80e1006e00942ee4131936e044e270803c81fb03f47e440e7a092033e3389046807b180401e405581da3b8201ec03b01ce00f47a78f451ea6044c01d85250c0a3ce42fe8f4d09aa136c6f582750542325c06c81910e02392c86c801500a900f6302803b007a410c7c5801901dd00f6302803b007a181401d85fd019e03640708073026219d47c7903d05823f1a098cf91207e0b047e440cf8c0a17f401d80cf1f1e3ff418f903c819f039c38090d905c6149426a84db0c0a00dc01d80cf002e04c43b383f907f60f143df90630cea42d47c841318076039c2fe85250c0a033c26a84db00323e2409880190076327c1108f8c8263064422e41138cea3d5207ec6711f8903be33a904481cf00ec0738f4f1bd63d4c74c86051e720bc4039882281cf00ec30280e701de00f601e8e1d0ce23862077cffd002e410c7c787f50bfa40f2073c6050076039c01e86751c39039e302803b019e005c01d80df0cea411477184951f21037e01d80190081033e7bc8019017719d47ff4025800a11342bb80030a4a193426a854d01de0f24012848101cd02862c186ad0cb6148423240738f6e35f2030cf8f008319bc7c6403d9bea00f46f5403b8c020284005804100e6043c49d884b01d6060c1c380cf017603c430286e705e2036c23d90b504ea1e043be8061060e02640d4803b18c9036e689800d18bd02ee0398041086a043c30280d307de05dc05d40d383b2286a05dc701086a0284020800b00e624ec087884b01d6060c49c86050dce03c406782f1070e13bc1f78107028a02ec26c88f50aba102c2bf845108761d6c3f087e5117a0b1c831822906de149a05dc00b086a02240048183019e14240cb83ed07e61b242bf8321133e02ec04940cf833233fa05dc0f105e222b41d8815703ea036c6894073814201042fe80bb023e181403940bb91fa010204ac8bb13850106300804080f302541634041808201e4050893b138a1eba03cc0410a2e01e447d856d0b0e14d419c81d30dba025634f817480f310d402080a10016063c49d8927005a00240448a1b03b2096c18240418c0202840e88079008218142fe82a30316070c2db802d0016025426c84d50af605bc0b584f10bf20b14389823708260a1c067409583860a8c0c585b701060a0c00585090a3a148429285f9090600b42db841306220b5c0678131098e135c0b782c705c6044c1208559044d010603c80a1038600b415181d100161c0429e82370c0a120c0ca804109b213542fe855d098e0254190871508f6025e1db82d2812b0b1442f82d70651010605081d1086a14f40e1802d00f20a8c38082370c0a120c0ca897b0016142428e8521036e02542fc85fd0b1e089423e84f50b52157407e8131028204443a2875902b60c84163885f05c60e8411586d101a61bac03a83fb0c1a06543908745052a1d6486481590d4e10f41a2847108f201046e38d851b8a36dc271869b03e1025601685b70bde104c2c6831109ae0b5c14385fd019d01e605081c3005a0a8c2db81d1001610d41ed86af143e23ec30287010a7a02240c882310e82231450d82d705c60bf42fe861f06d20e8448c838b09d208ac368855d0af204c40c084c70bf2135425384130a1201d405d809512d601e468e40958c1a0654390874522261d648648095012e05643538479068a0c943d5822f04a6212406f829f13810dfe286837f05fa0e9c19e450d8586099c170839f06790f0e49483c282af06542fb81568a0f136448f84d48a033eac00a8e5c89bf394c00a8f7a899737bc00b8e0c898f050414384af85862214162448384de005c24143c39cce003465a411f823e0f0a217c7e317f63e6a1fbc9291922003472143cf9252320c0068e36872b24c46ae42a392f60a8c684438791fa31240068ce6846733c400a8ce683a333b400b8cf08333003462640f198c6003468b40a181420664078819b8a4a14d40c740f1833603c40fd419b8142066408280f10466077430081d103b2066a0e8c2330332180450d80f10337066c3378e050fee38aa0cdce290fee380a0ccc0f1084904f63c08797072903c630083cf014208cc0ee813d03a203c40ec8409033611ec1c381991d210fbe204802310960224277800907ee0fbc4ab88f4870f09d423d90e91046206c21741d184660f3c300813d014205dc0e8818f1dde286c748847b0333066475f41d1879e05dc09e8601014208cc0c78a1b03a1063e3808525006e063c835812b09aa24ec2b8821b8a9a141a0cdc9a71d7504f630083cf014208cc0ee8105027a10240ec821b070e11ec13a819b09171fdc7884387934e3f8210dc23303ba02841e78105027a076430082f1104643a42ac8d7283b31d04462833705aa0bf41c3851a827b041430083cf0466028450d893b03b204f4011884b127203ac16481830435076611980a1079e04143008a1b12760bc40ec8023109624e426d80eb0592060c4118497020643a42ac8caa827b12bc3fb813c83b3125409ed0e90ab2)))) (q (q (q (ReplayFast.packedGroup 6 0x9426a895d09de054a0adc1490c0a034c06581310032347408f815b082d03ae300802509ae136427983010a420fc4075845882b735441038c4e8263032c09841498c0a1b9a075c4c90169034e0658025006600ec216841109e613bc07587db13ea0c041fc40cb91fa00ee2fe803b01a6032c49d81491b1234bc6dd8c631a2e09fc6e540cb81a600ec065840e82b310dc7424149807618146b240d3807618146b2840f007600646ac40b3995e1fdc67140419aee1fdc6e3403b8bfa21f4059803b01a624ec494804109c205240ac8c871dba38e412c8ede82b30bc487487810cde40ec09b8cd0829324fc012803301a602cc01d893b125201040a4810f85e224841bc81e28167034c065887c808317f4059803b01a6181449d8c511abe34140208d628167034c30280cb044d00ee2fe803a807b0bc4404403b81a6056c49d803b007a3b140b18308807b043c0ad81590166034c49d803d0076249c178817d0c0213642c28fa50fee3fe20bec50902c632cc1bc8e6482c7148428e8025091e27dc2c281418eaa135a01ec03d017500ee0ac80d3016624ec0878141004a136426a85070ade1bcc3aa803b08d902ce0ac815b021e034c27080b31d8a3fdc6598207082d05262848148828314244ee824705e20de40a0415b82b2009401980d3016624ec0ad814989b215743a7854902920fe20adc0d312760564087850907c20bc44ee837910d9056606989b701970094019801b001224ec49c82d5113e032c26a809d8e9e152404e40cb803624e416a8517004a00cc004851d07d6011c46c83bb0196050e22d8918821f18146ae40b39276249a01ec025006601fc24786cd028600ec2f580e10aee1f240598669098600f42b140d381a6043a0a0c675197504c61bf867c821f19bc3028d62807700ec01240d390fa00644e3403b810200ea01ec02500fe00f4019848f0de6155c2d2857700da11b406580b280770094019848f00da00ea01ed0cd004900ee225855708be15dc1e480d70a3a207a016c21d21ad0096012803b022600f40a0802d02b200ec0898601004a034c09885eb0f32043c4c183210aba24ec6f18e8d1e5e0f0c04a413181a600b401d81130c0200941ed810f1bc60acc0b1860512763bfc7228559002a43a2069c02d02b2043c2678131004a00ec30280d302b224ec0168113021e260c1fb815b0cea242a069c02d021e289c302810f005a0564267802502b224ec016803b0226034c1fb815b03020bfa0adcf37092a3c12069c02502b224ec016803b0226034c0ad817d0e4a060633a848a82fb19d46c480151c8d056e7898f050f5e1fda016c03b007a044c012802d0283149401b906b0256135449d856f043500b601686010282056471686751c550506012893b005a00ec0898601028217ac3cc8983064215741e187d71a55050601686011a5600ec300811302b200b43028025127605040838157007a056c874879713860c8c33a842e82b7065428084df04da062a0a0d0591de23e743d781411fc500b60ac8425004a0564302893b0076044c01685eb0f32260c190855d124e1f5c69885fd0aba249c3eb896f0fae1f7462682071a5100b62fe802502b2181449d803b0226056c01683cf02fa05bc3fb8eae82fb3ae4640817d1d4500b60ad802502b2181449d814d005a006c09981e901421e44831896b216a15ac2dc82e305aa0b640ff82c7113e0cf41d087a882b7065401d86010c0a041c0ac8157004a24ec01e811302b60604139818b8c6e1adc4cc41819386056e3d7870f20e2056c19082c705c6208c113415b8fc635e20acc4e1007504ce2278ebe8263379c33a8de882130fe42bb8108821f278401d40d3805a006c1bd404189ce0e9201dc03b009e009401d8041021e01540128041021e008c01d88fd1272212c164828709b6060c0698cd3020639da069c03b115e00940208023021e212c49c82870306181447e803b0c02034c0838409075a1c040ca866f208204cc4bc889081db03b433a80ce81db22bc82440df9dc619d477040418bfa010407680de808303b40ac86010262041402081dd01a600920acc03b02b63b82098c0ed0082009401d8ffd0c023f1c821893d0fee0b7409840ed8c02056402081dd004a00ec0ad8409075a1c0406980ed032a0bc40ee81070c2209b4478850909aa06ac344899682b7066c0124131802a39da06fc03b01cd01060ad803b0c0a0102012c0250226037c01d813082fb081c3ee40df804a044c06f803b02fa0064073417d8076037c00c88ae81bf009401d811301be04c67a8813081bf009408980df02b700ec3028f8e822716c44fd839709b1037e302803b0226181406f4159807622ba098c03b1ea5044e33a8f9081430c8c3f14025804a044c212403d8e0224441ab858520d606c2012c03d004a18046ac80a1039100962fe8024812b1f5c29f4025807a18043028131002e056c04a85eb01c21e640128321065e15740ac817d0fae12420bec0e1002e3cbc79282750bc21a643bc824b0ede219424e829905920ebc31041599e061f5c7564095807a04c40ad815902fa005c0c085850bea135c22884db078e02543e24181802e060413682c1117e3c920c0c0170c023f843fa8fd682fb1814089822682df0c8c466415982b604c4302811302de05648278131002e0b020b7c15b0c0a044c7d0415b8262) (ReplayFast.packedGroup 6 0x9160128d9882e72584122802502e6091e33a901e82e7041401282470b0a0214369889b089223cc0b9825b8cea3fd2123c24702ae00943808d39032a096c13683231b2a09cc3728999134a222c398426d804a366a12dc0251ad5096687487970142366a115c0250455091e01287990bd6021c070855d0642091c3eb800b001e105462b4247804a28a2122c245004a3fcc26e901c848b00940e28241804a13746bd423f804a23143b2833708723fac0fc84eb0486095c0a242378842090a11ac6052039082648d8209118907f64b481fc83e309cc0f788cd103a07c2117c8cb1c7907f601a82fb0bd601ac10d822f062a07f2117c17d05f600d4043887104361a840fe422b8cea3ef2113c7070f3a3fe2112c4051b0106de0db82e084430b1c16483210e45032e139847f06860c8421980cb0089086e17d803504f20c5c1c642178e0e1e747e141bb84e60d4404c809b0c8a06ec2e3837d0c2e06820f2c79d0e0e0b9c0f28cce841b09e41634209906e14f2071c7c501c507d627985830d5a13941c141f18d7219120f4c4031fed0796201903883c718e41ed8a370ca605ea0ecc4770419072670c89871c51071e0f787d1036a1e7482141b7875e0a5a0d9c017001e32c20d8c0171a4106ae00b8d8a8353004c68641a78796100c10441a380d61d7c42b419f8026344a0cdc0131a3102fe03f8285006203840cd85ff017e09141aa832f0bb20ad41dd82f30d6a21440fe419b80fe0a1442b88a1062a08d20ccc8750169065e28c82df078220220c9c217077506460c88a6f14ea18ec0d1419184d6068c320863f15f9063e12f8632831716bc26b418989b20ee426b4181862a0b820bec3350685035628480d481eb215c431827881a7020c19a85050e2608fa02dc8fd00d60bec163821504ce159c0694043810e008427b80f514121dfc02d8577008505ee33386c7067e131425141639176285c3e88a14825b0a0c096415b89b2054e26b83850b5a1d8a0a4c19508fe09cc24683e280db161426b84d90a8e14c42e8806c827f0d740b8410985f6014c1638509021104c601a82fb00d62784380805310c604a428f872b0296196c17d806b058e099c16b831d067904b6284879c82270014001867f13fe02e2085c06b05f6099c47e82e1073e0ebc35a809f052d0426190804481a7218c17040cb8326142402940a983120bec0d280a910c62292052c47f04e60292060c2e904ed02ce4058290813b1434163408d89de23d2032c50906ed010e366810b0a9a118201dc58509ae13642a3808509e617c401d403d87fe193a01dc493089100ce20182e6804b0094019803b0a4a135401e848f0de6030402183f8807b00ec29284d5004a00cc032808d00ca00ec2fe852509aa136401e8025006602ca032c03b0a4a136426a85a3007a00941f380650139030601d8525004a00cc247855702121bca059c36305961642032c03b0a4a009401982ed11ee04fc0328946813b16440d384d0811b069403e844312a100f6012883f004a00ec29284d50366136c27085fd0c0200f42e080b30032445c04e808d207a334c3a982a0811b009401d85250c0217f427084d509b600f40d985c1011a02cc00c9117013a19bc81d904107a63342059c4e1007a1814030408d804a00ec29285fd09c2181426a84db036600f42e08fc51f823db47e388d50032329404e8f3e807b00f4046809d139a052401d852509aa136c2fe8601016619bc6dd8c6307a6371a059cdc51b720f4c630408d8292010600c89c8807b009401d852509aa06cc26c855d0c0a17f40198601007a0104046809d12761d3c2a4854d07f204b423782e3087a1f8483180b30cde402409b8cb8816732dc803878720150276012803b0a4a13540d980330036002449d809c811b00ec292802509aa06cc100404180761494012860509aa06cc1af403d86be006427d403b807a009441f80b3084e009401e883f016600ec2fe803300fe002401180d30c0a0384065867d0f92002c87487810082136c27984ef079a089c3ed83f9011a142413581e5054e21dc64e86df19b902ce012803d107e252c01d8025006600f403f800900461814070883f019619f43e4800b008213cc27787db011a09ac3fd8226808300ec089803d01a60094019807f01c220fc26a84d70a420fc42c685ef01ad00f601d85fd007a04c4011884b0c0224e430282c909b6009406080d30196010407880b31d5a3afc77b8eef100e3a42059c0b31caa040c65140b38166040c73087f71d0501062fe803d026201044a541318076008c425860109de24e4012873b081625742bf819708ce0e641c24041807617f401e80231096180449c860509de009427982c909b6034c0658041129e116c087810303c5043e63280eb8ce23182020c5e7081625742bf8509032e119c22c810f044d00f601e80d301960094019803b01d601f406c81630a1214740a986010bde121c302867d06560cc40bd828d075e09841498697017219e426b84db00823ab475f8e9f1dce3bbc2ea8eea8083047c0208e5510ee328a075c0cb0076181409886010cfa1f24199832d051a0ebc130829301d615e42b8815b0bf213bc276415b804a00cc243895d07ae02e201ec0d301960094019803b023e1814300814902b601f406c867d06560cc414683af0526058c28483f10172064c01e894a82c7)) (q (ReplayFast.packedGroup 6 0x3fe480780a58ad21f0a04ac4970bfe0ae2039c149038e1c1c07740638142010c29e81491b8e0284021806d0a7a05244b08073001e018c7fc8477036a1a0c05d4063846202240318c5e80e708c411385ff03ca0224031406d808604140508961004a0254036801700e6142428c84d90d5a15740528f2f135e4162052c47f0fce07c479b4073802e08c4039879d1422203417182c3058e099c1648321067a420c3eb838103fe15743a58007089902560218105014225840128095024202142c284d909ae1b4c44d84490a1223cc2f88179064201142204095808602844b080950a12146426a86ad01fe029406e900c81ff1ab478c812d09ee1e4a052c2730a1213642ae86ad0a3218dc6e74095812a029422080dd81ba03fc47e819e81ff0d2c6df40a588fe09cc45587cb222641c42de87eb025a029479581e31e3502568a4858309ba04e43658321008a3612021c10501422584021809502ae03646bb8335042a141404180ff02de0454073416f8a12135426c857b01ee0db443f817082af258401280950232010c05087010a7a055c00b90e90eea05bc11b8fe1130e3f1a0b7c1c70a12135426c855d02f5055e0ab8fe11f8e3ebc5108a2b1cc1055e0ca80cf02ae05bc28484d509b215740bd80130276369c23b8715137a0c8435982c50dee26ea0bdc157032a07bc3eb87e906420b1437b817b03b2410c23f89bd0d6626ea0bdd0490e2e41620b7c195020a00940e380130276369c23b8569136617b44da413ba092416480a8a211d1102564b089e1012903ae22884db0d9a135436084a2812b25840508043012a03ac6bb412d9e32037479440eb92c217ac19087990aba021c6e7890b0fae002c007841501d502563a186ad09ba04b47f04043814225840128519008610d423b81b502321f3487a80bb02ae025408285190275045610a81150f8504ee01287c30cea19bc2ae86d311e618947f340958a321c0404a853c8177009408c8519020a03648a4868b0a7a04e404ac1950f4626f44d982e30d1a0b0c1da89b88087010c04a80a1002e05bc4574095802e02844b08073020a00940368675002e146404a879d1fc5025600b87990bd61574190809480e7041411f4043808604ec03980bb12c201cc021813b0142146447e8675208a39e4009879c80e7010c09d80a112c205bc03988fd035105be28c8209042d04ee050851912c204ec28c816f0cea403c0d5879c82df0e6c06ec02502f6118c00283d901ba13141ba413b8e861374141879d1f55010e0508961008622bc01281190c3e041406c91490d1614f409c81950276286c7e1413b8a3211fc4de86930d0d010e30f810512c204ec4f080a112c226dc28c816f0cea00946bc8043033505be3ce83b6827700942c1865b0d5a1374369889b0a8e178c2f3897c8143180c050411d84420b0a050c0a104e9046e00b82fb10c608340d140a1814205ba08ac55d09b21a7c31240a18276005c4b08025014210d408c80d90e0214f408a822b050a009406c853d229240bc09c8154822b009408a8d95077a046c01a834300a60c8408e899b0aba071626b825b07090476115811c8237009408d4115a29204e400b8025032a071423d8115137908ae8a48139002e00944628337046e1b2c21c87750eee07e42ae909f0a86090c3538257205506ce38081738bfe042c17d805310c621bc28f82b9029504ee4b0813b02e609b44b080250ce240c20b9c13b02df258433a826c8277258405080d90e0205bc09d822b004a3fcc13b8ed882772584050802501b21c040b7822b02763fbc13b8ed48277258406c8701014200940b7822b046a004c007817303663b0c731813b05f621ba0b9c66f02e508d6050896101b21c040b7822b046a452409c81550a7905ce0128ed70216331a0aac27308f605540b94235804a3acc13b8fa2845700944628741066e0bec21c81f91d86090c47e825704d105be06c853d229206540b7822b004a40bc09c8172845700940678fba82df036429e8195229204e40b78173004a0716337902c82e711ec13983dd08661574254416f819e0476012811c822b02ac87a86910d260452067d149027223143a08337087207e41218257096902864b0802502e6071406780a1048e4072050c24513c2009413c8017045605bc17d82c704ce0cf41c081a30ee641c46cd8d95014234e2115c2790455033e0e28961004a08d412080cf203d090611a81c502e6005c4b089e1004a0904142902f04b23c72142c0251f75090601287990bd615742c283210fae3c7211ac1c502e625840128247020a005c01282350482161404284d71136129422442419b2a09645144235802e08ac01287990bd60cd42ae83210fae28a20e2c17312c203643808241038a0a1411a41c5848200940e28285877a00942c1867b0cb61ab41c280071a46096e2d682fb13021d8a120c02504b6090480e425b804a09040e24237918a1d0419b81f9046d09060828017047f00942c1865b0d5a1b4c26d88d313e105ce4b0802502e608fc80e8ff312c20904012827f1db1090601281fd1db108fe11f817312c200941238961004a09e412d8961004a09fc120416f804a3b5476d816f1d1509fe085813084f300940fe82418cea3b6a11fc17312c203643808025047e09047f58ecf04ef042c17d805310c621bc47e851f029505ce0b9827592c2) (ReplayFast.packedGroup 6 0x26608087470e6d01161ff85a0802300440228136812b04f4853909f1021023e3c084b28113097c0eb407391fa01ca042c02109f21032039c07300320c3c40580e4810711d409e90a7213e0f7c461855480ef097c382407391fa2412036c9d11b35013620d8021009901a61118423004e06f2031c22300ed017e00e818280b707dc0ac4055804a1b4a029c8a30861013e012889a809b22a420f85f8808b4384071404388ee058a007c9c912c2003c022800f084a180c4b0800f009a1c040278231008602240fd4043809a25843808043001e160c0478ce8809f2584007804d00861c0402d805500a6013a02dc5830e86023c6eb404f804a37f46ec82fb118901363018961001e013c026804300b6005c0f084ca80b707bc2ff805b01c638544c38e2280b7381c4c38e0880ab003c0e8405380a602f46ff40538e82231419b82c903f20b6a027c00f084a010c00781d1020a258401285830cb6226c22384db08a2127c67840438c06010a026c961001e0132021c96111fa003c021804d009e014c3378e2b14563752029ce29039228840098dd2809b009402f404581b21092021c00f12c21374212400f8c0602844b08043009a053406c805500b60bec02989e1058e1424198804505f60b1c190826700d6018c3e181b5072615743e387cb08a2135c3b790710dee08ec11c826b0496093c42b81a30c6a08640078cde80c703bc821405b80aa258402680d9008602840a6805b00e6011428484d90aba09cc06f899b02d21ae43488ef6808b09cc23f8351008a22ac19087cb058a444c83883070592026404d87eb0c8a12dc15485c706fa06840dd876b01f208f202dc0250b0a021426c86d30a1223cc0bc8321008a01ca02ac961009a036402a817d00a6142402d809480a70bec16384d902da014a02dc0a111561f2c18387c70ede11fc4b0804d01b2278402a817d0bfe016c22a8017034609ac32280fd0f860efc35b8fd880b7028445587c70ede01344b082fb058e0cc4035826702fa042c47e811f036e068a02ac0430142258402680d913c20154284813309b215ec26a808301ee0cd410a850501061c4c1b6813f05c10156099811501bd01364b087010086028402680630a7a0154034805a80ab0284031853d009a08c44b08701008601540368089806a0bec035886310de099c1708089030d023e0298035038901b6777866f1dd901568a4813908fe032c02a801702aa1e7428484d509b6029c1ff85ff1db9015602a801300da142426a89d509ee276a036c273008a22ac3e59113219212ac692405582aa0152031c04d0462258438080430142018c0368073006a0bec098806b04fe0b1c133888d05920cf4151838101f61d2a036c70100d304244b34063804a45242c1867b0cb61ab426e8139070a001c26d85470d96142412d8531064206c44f8804508a2127c763404d92c21c0402180a1009a14f4031806900b701cc029850900b602ec00b80530a120bec13382c70bfe023c3b8877720ea038c0da903880b71c0402d817280d3258405080430e0201340318069002e01b417d8053058e099c28488ab0f8e1dbc047c11b0e62068a036c79d0a1213642ae87cf01bd01a64b080a100861c04026853d00c601a409981b300a63ec406a8fa480d3258405080430e020134031896700b60bec0358053058e099c284821b01ea0cbc45582190f8e070c3b781a280c7018c036801700d23f0c23b85ff077e3f4a036c063019e3aec13b8faa80c7018c00b806900da014c284821680db261c75a4069802e420411b4063819e018c01a82fb00a6218c437851f00d23e944af825b09a60e12034c8fd0216052a031ceb51d6228845158e34809b010c4b0870100c61424029804d026634c433a806880c7258405080430e020134031806d011e02567f086751fc5023e0fe807388a63bba036c0170e02013445587c70fa21dbc3de806d02660bec0d182c704ce1cc2036c47f03fa021c03680730cea323445b822e80e7323c45b88cb1c7d01b63cc8577002e009450680eb011d018e021806308aa07f4137406392c2018c034827f1d7d01a60fe842680c719d4031827f1d81018e0fe894a809b160c33d865b0e861ab426e8007070a096c68f4043808602844b0806d00c6005c02680d900d2142428c84d90aba01cc3e7904280e7258428484d90aba028406c8017018d01a60a680731b8e053403983b6809b018c00b806d008602844b0853d03de1f9c3f4804d0a12146426c90430aba238a026c017038244dc0f787c5032a0ef40828025101a0444171830305860b1c164832120fe1f5c026824d0aba165426c84d70da6136c2a385e3078a28341fe83490b7d018e03680430142258403180d9012a142428c84d509b21574169851904e601a47fe901513361ae40b440698a3213dc03480c78a321c5c0734095808601b44b0806301b20534050807305a6031c0098d851b4602543e140c7862603ba04ac55d0efe125a039c47f04e622ac1a880450f960c848899071060e0b1404d809908321fac32282c9033a093403986b9064d01ce25b82a90f5a1eac14e8253018e03e414d406380da010c05089610a7a018c284851909aa13642ae8073208640343e784f700263a0a039c19507ba369a031c0a100da14f402189610292018c0398013012a410c09d8477064624da04ac0950177))) (q (q (ReplayFast.packedGroup 6 0x4aa008c40b08ce17a2004c2ef03a60c3419c80a10eb61b6c07886d9123610fc17080230086004403284670c5a029c08384a101de075c3718271009217f4004805f045a2492024c4070046181c06780590c2a087c03b80c70dc20be41c48513012621e40248aea81e3003403982e08087010c1ec85a3088903be4ac885480b3154402c40cf819e3e0423d8f84819f11fc23b8f8a80f3228c17d806b131a0b1a023c10d058d00ae49c88a300560c14109885710a607aa015c8a3042600ac058830505ba011a00ac015134500e68a485170422228c01a806b068624d417d88570072263403c40b1842620ea044c8a30bfe033c0444079825204bc2a2831700f1020604080b10ac619a2034c0eb00d2097a05ec09b0179038e23782d10ecd031e0638ca081b7050406d40dd933a25940a88aa881b7135c26c87571125011e3b48709008e059a067c20f04be084436d8696819703ac1a1806b06a60842046c08d09a902fe05f800e818f19dc65140bb801a3d7400c904c8167201433980ba8143180c050800d018d028606580a10165032e30180c7818e180c339866f1f29031e7cf86771f25030e2c1802509b2196c2a385310bc6139205dc6771f3d02de00c80ec814b00344e440a180322412047c2f121d2023c0cb403f801a00fc05b4087803226fa041c0b700830034020407b88ee1f443f4847303690166111883d0846016418c83170c3a077c03d407986360752037c3bb0cc2063a019c03301d6145c016406985aa0bd2004c02312b2145c07580370776002412e816b031e04ac23386e280cb0ce428b812300fa0192033c033005a097c19682d90db60d9a031c2d50a660b0a02cc06300b1019628b81d305de0ce403382d507120bf2006c92b001a200202cc06900dd011e2f98146808723841ea403385aa1b52008c6dd0b660f62006c93b001a004405b8029867215b42c3853500b21b7403e807880230b64397400d801a00946cb802502ba0036008802312720b5416c884b09de24ec0ee80b7001a1c7c19b88c5107e042c00380870e02051447386c90716134c05288e510bd003600880b7127600cc68a80291276008c05e8da51aea372c6dc80830086371467d80c3008e3184006820a805324ec01180bd1b4a17ec0148e5f01063a02014c023017a00a42fd86091b4a019405d80fe8067004405b802503ba00cc04a8607002202dc0198023017a030c05081648187008c49c82d505b2212c27784f30186197c2338489031e022e4f2808a818717e422d88f309321bb448c80ef07750256011893905aa0b6442584ef0836050c03b4033802202dc07981650046025405e80c30066008c04182e48067059401180bd1272212c49d8033008e02860508043018719bc6d340a18cde33f2023c02312720b5416c884b09de13cc050889f01d627ac1dd841d008d0286013802300e227d427f821d0bf2033c1dd40338592136c395866f1b4e010c05080f118c633f48748033040e040c3c0850903ce34bc171888e812b008c05e85fb00520b9404a8d6d00ca0d3a04ac023017a02543fb800d18b102de088886a8053030c0148a0e80cb008c49d800d01b6020c6294011818e019400840a58036220c49c82d50775004600880fb01f20046063801100cb145c38f8337118a1d0400282d502160292008c06d018e24ec00880650a2e1c7c19b88c50e82001417182d50196042c04388e707160eec12a824304d62652032c86b0023031c49d8011003603740328517066e23143a082d5014b021c473838b07760954121827b1435021e464851b04f602da032c93b0242038c49d80c70022037400d84cd002a019404385eb0f3242fc190855d007a33dc3eb8d2880cb038c27380151276031c008801b099a037403284350a0e1424052812109ce19c41bb8dbc81c7031c008801b099a24ec08084350a0e14240528707096102963d780a504650376012883d0216220c16c82d507760cbc16385eb05f20372008c0fd1276031c08a801080cb141c0328d9e8023249c07b88c505c6038c62580111a21038e45b864f01c61f6207ec115127603f2098c1e9196503f6493802503de43a43e888130f0203f2096c22518a9045608a80c6824319c468c411582160446338866f1b9d042e2fd871f066e231450d80050a3606e446441019afa1e642c189be818f04040128251024224ec08080c7021604b408885fb022a35b2096c10107650486085893b0202031c1b88111807a35c2085c201020300940808d9702020426012815c82030424085893b01960402085cd87021304243f7810b0221046e3378e76822b160c0a986ac82231fdc172410b821217ec0f780e3135900b61dd825f005904263f7801501e504060f787f701c603fe6e285fb1b7103ce49d80f281fb36042568d8881ef249c07b40fb8a7e3cca07cc53f144903de3278401125d03d62f980e481df0a0421580b481d70be404540e78e66062a072c0251131037e26b875700a9037628380dd0bda135a06ec75701ab164402a40cf851e1264377865080db009403640cb9b0e005468a40c79ad2005468340c38aa2030a037c223074620f4211806f07ea13f44b640c38036088c1d184230d9e030c03a40c18a1618f205eca3703ea196a05dc47501821ee2053c6cb072205d2050c5fb1b75026e002867a80e3075c36780c300e1) (ReplayFast.packedGroup 6 0x560418d628017028c0138039001615f41a08033139224ec00a8d128017009c04183bd0032002c01e40198072020c1ff89b1006e358400780970086006400f40398002273201bc273069900ce22b8044804f001c4b9401f800e030a00cc343065a03ac451803901960eec380827d10ad005e4c380ec800f001c43e8007081d00460138766801b36946e58dc5143a34b2005c00b0756162c1ca4009801201ac17d80a9034a2174133819280130cc48a34007801a23f4004801f0022001c00b83af059e006400489c8802f00244e48017003100b60128090802f003447e8009003e0044003830d017a180c2ff800f1392027c08f8025005a005c6cb402d821219bc63181a71b7500a601281091b2d006600c86e68007001400180b880230dcc19686db06b6173436286470c61001e00688fd0012007c05e80070a7a039c17083bb058a0b0c17180290a12049400886030bfe003c03581f9139200b42bc85d1016a0ad415e80c90c66047c2288033002e00dc16680dd05ce420c337860f030900de68989e3023500ce47e802502123b5c7398189198d00b6012802d13fa015424d8113109500b62f386c08053003426c808d06b2119c332862e803f0e741cf914901d60b842574009801a27b447e80070046212c01f84ef003e002403389ef0285007e04a800c8013003400f802300c6145c42584ef004a181c00488f508ce197c1ea806f0976022a004c00d003e0094303802300c6145c42584d31232097c03783bb0c7a119c48980090d020ab42e98650803f0034011860300a500360038025005a007c49d8033001a180c2ff88a32292056c029811704be160c2bc8029000a000c1ac8343058e016400e81f90936035c4d880d1006e24a4012805100c90036016800d1ac600b4006859c806700b400385171276039c0339149001a1b9a00fc01f005a00cc2ff802500ae045c0268007114624ec8a4851701be014c02c8927003a0eec2ae85830ae215e4002800308d2126c06b818f136203441588d7b006e1f3c098401f805a00cc026805f0136007c0ad834300d20d64014405f806600b4026805280af00cc026802d0036014e8a48088806700b4006804d1ef600947bb8f7f1276056c2ae858300c211d421e87e120ea26447528033072a26aa026c02d001a180c1af402d81061b9c8a4802d0c0604e2016d149001e254c2ff80250c0601341d4827d00be00b40ff88a103e60a9410c818105760b2416386330c62045c50f845109720d6426b84db00a606446c280571391017e4a981ed056a18cc2958888805b001c8a4800f009a09f442b801d10b60ebc1d4860312a600b42ff80250bb2001402f8075038602d4237804f0f06172c24d84bd0972237c2f9863309aa039412584db01320b24012806500da36046a88051067501b6012840500da27241b58d7a80db0cec3bd8d4a80cb009462e8c57007a315202fc0250a9210a42f384bb0331014e096805118ba1e3462f8c590c32315a028c4050a6d013630191490bfe0004167843904ce0b1c1dd82d702b60d641308696802f005c6d2403f831a0d8435d402f84fa0a2c1dd4027804a17b4027401d91e606b2000c00100a6017c0098027003a00fc00bc9871b890006029805f002601444d8807f002e009c026801d0002006401f843501c20a24124853d064202ac07184bf045200bc7649013134215a4865402f80fe43342fd802f1dc9014602f803f003a0144029405f802e0134029801900ca26fa00bc04d003a014c1578017004e00fc4c380fe80a3251403d4027809a014c00c81108003009c000804d010e014a013c05f009a04140298019007e10d400e806d01c207bc02880e300f626c403f828904921f2405c8027021d01b6036804d007e007402f81ef130e01ec4d8807f004e023c6e3406d803a017c0268053003200fc028898719ca19d4671401d809a014c00c806c800301dc338804d00e6017c029803f001a009400081ef040a021400e84cd1362034c03d853d204e049c467408580a6013402f800104060064087407780ee017c0268053003200fc012808520ae261c819408580ee017c0268053003200fc012866f0aca261c82c407780be013402980190bf612fc05d866f209d017e02680530032004c02f806580e6016a02fc053002e021c0264053814a0132017c28900fe2684017865d02fd00fe01f804d001a272405b804c807f00fc026c04d00a61b9a02cc5e701e9014e02982f7065e0b1a026c0bf0dcd012600d802a8087001c0bb4041875e0e9c13286d6806f057c42c8872805b00c4007401180821b9a004c02304ba18ac06081da800f0024003860308122582004c00911f62582004c2ef03a60c3421f8009002228cc3ae80298c6a18c426086a480130024281851705de074c1868339005200dc30185ff229210e430284eb035e00b412f82110a5e1b641b288ff022e029c2ad85810bf207e433284c9057d00de0068009016500a6004800d061602ca008c00906721b2c36489190db21b6c062833902ea176c05081ce80130ce42c380db0d91001e00388fd01b2145c014400785de074c186833901421d6c36c800900420044303804d0b021b2c48c80a70722174c17e80e90256001c0bc40118012008417781d3067202843ad86d9061a021400880ef0bf21b2c48c80a70722174c17e80e9006e)) (q (ReplayFast.packedGroup 4 0x28240408493009e058427783d08007000400a801b000a006400f8009013a0bdc00e800d005a07e4010801100050086003802100aa01741ea4021800e053c1ea401f80420f941d582b8801b179c00a801b000a006401880010012015400682c5058619e4179801f00fa0cac386802f120d007e00a85e70002006c002801900120034162832100aa047c2f780390b1a0eac242838f0225002601882fb00120272006c2c9002a006c0028019023e179c00389c905d600e400f82e104ce0bec02a855d001a0eac01d8485022609ac088854b03950036006800701da11d421e86710cde0d1c829401f873e0bcc01340198062228c011830f00320eac1f2884b12721ca416c802f003e179c06a8857026a084200fc023109613cc003802d08d615fa002c015003602f4021801f139200e48a48031004a23f401382fb003a00cc002843904fa02bc05c80cd009e15e424d4033802a00e400d9149003e272447e802703e6006c47e801500724524021801f1392001c01382fb10960bcc277801d0002098c09c81450eb60dcc167802f0d86116c06680b5037e0afa013c0070586099c04f811f023a25ca00fd149000e051445180230a2e24e41dd82110eb61d4200dc00b0159006645180070002006c10980b100f201c416e889e802b005433780831ac9) (ReplayFast.packedGroup 3 0x258404180011ac61674000c603000217fc00a400180520054001800f05d600e40128001136209cc23f801b017a04648a488a3039a145c10883bb0c7a0ad4155804904960adc4348a81139629fc1f4860b00963172000c00b000223f44df4001801626fc00a80030002003c01180070082212c277802b0296001401a82fb130a21bc02385de800b008c49c82c91096136c4b3810f0206016a001c01b000a000c46e80ed002a006c002801f0032272417589870026016a001c0150036001400c801f05d6047c001803b002d000e00a801b000a007c006802d0002006400480070062027417b801d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31039 : (runProg 6 (evenMask 217) (s31039,get4 s31039 0) p31039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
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
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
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
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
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
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h50 h57 h70 h73 h89 h115 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have good : Claims4 f s31039 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3758,Z7750,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z991,Z5374,Z991,Z991⟩,⟨Z1822,Z6536,Z1822,Z1822⟩,⟨(R u115 (R u113 Z2613 113) 115),Z7114,(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩⟩,⟨⟨(R u65 Z233 65),Z4903,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1184,Z5563,Z1184,Z1184⟩,⟨Z2004,Z6767,Z2004,Z2004⟩,⟨Z2959,(R Z7287 u122 122),Z2959,Z2959⟩⟩,⟨⟨(R Z509 u73 73),Z4996,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u32 Z1414 32),Z5787,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2185 u122 122),(R (R Z6902 u6 6) u70 70),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7420 u122 122),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z693 u6 6),Z5198,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u96 Z1600 96),(R (R Z6100 u6 6) u70 70),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2337,(R (R Z6995 u6 6) u70 70),Z2337,Z2337⟩,⟨Z3505,Z7597,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,Z7778,(R u65 Z70 65)⟩,⟨Z1029,Z5415,Z1029,Z1029⟩,⟨Z1859,Z6628,Z1859,Z1859⟩,⟨Z2748,(R Z7156 u123 123),Z2748,Z2748⟩⟩,⟨⟨Z330,Z4931,Z330,Z330⟩,⟨(R u32 Z1215 32),Z5610,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2027,Z6811,Z2027,Z2027⟩,⟨Z3077,Z7319,Z3077,Z3077⟩⟩,⟨⟨Z555,Z5021,Z555,Z555⟩,⟨Z1466,Z5859,Z1466,Z1466⟩,⟨Z2226,(R (R Z6922 u6 6) u70 70),Z2226,Z2226⟩,⟨Z3333,(R Z7465 u122 122),Z3333,Z3333⟩⟩,⟨⟨Z747,Z5255,Z747,Z747⟩,⟨(R u96 Z1645 96),Z6194,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2364 48),(R (R Z7011 u6 6) u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3533,(R Z7632 u123 123),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z153,Z3877,(R Z7812 u122 122),Z153⟩,⟨Z1076,Z5470,Z1076,Z1076⟩,⟨Z1901,Z6700,Z1901,Z1901⟩,⟨Z2807,Z7188,Z2807,Z2807⟩⟩,⟨⟨Z372,Z4947,Z372,Z372⟩,⟨(R u89 Z1281 89),Z5702,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2070 112),Z6850,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3141,Z7342,Z3141,Z3141⟩⟩,⟨⟨Z605,Z5056,Z605,Z605⟩,⟨(R u32 Z1520 32),Z5996,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2260 48),(R (R (R Z6943 u6 6) u70 70) u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3417,Z7505,Z3417,Z3417⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5309,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6316,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),(R (R (R Z7028 u6 6) u70 70) u122 122),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3635,Z7661,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z179,Z4796,Z179,Z179⟩,⟨(R Z1142 u70 70),Z5540,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1955,(R (R (R Z6728 u6 6) u70 70) u122 122),Z1955,Z1955⟩,⟨Z2870,(R Z7236 u123 123),Z2870,Z2870⟩⟩,⟨⟨Z475,Z4974,Z475,Z475⟩,⟨(R Z1359 u122 122),Z5747,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2146,(R Z6878 u122 122),Z2146,Z2146⟩,⟨(R Z3207 u122 122),(R Z7375 u123 123),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z648,Z5111,Z648,Z648⟩,⟨(R u96 Z1559 96),(R (R Z6046 u6 6) u70 70),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2310,(R (R Z6967 u6 6) u70 70),Z2310,Z2310⟩,⟨Z3454,Z7563,Z3454,Z3454⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5349,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6420,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z7070,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3663,(R Z7683 u123 123),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3763,(R Z7757 u123 123),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z1005,Z5379,Z1005,Z1005⟩,⟨Z1844,(R Z6564 u123 123),Z1844,Z1844⟩,⟨Z2628,Z7133,Z2628,Z2628⟩⟩,⟨⟨(R Z244 u70 70),Z4911,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1190,Z5573,Z1190,Z1190⟩,⟨Z2013,Z6773,Z2013,Z2013⟩,⟨(R u57 Z3002 57),(R Z7292 u123 123),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z519,Z5001,Z519,Z519⟩,⟨(R u32 Z1431 32),Z5815,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2189,(R (R Z6907 u6 6) u70 70),Z2189,Z2189⟩,⟨Z3317,Z7427,Z3317,Z3317⟩⟩,⟨⟨Z703,Z5206,Z703,Z703⟩,⟨(R u96 Z1604 96),Z6140,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2341,(R (R (R Z6999 u6 6) u70 70) u123 123),Z2341,Z2341⟩,⟨Z3512,Z7606,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3832,(R Z7785 u123 123),(R u65 Z116 65)⟩,⟨Z1036,Z5422,Z1036,Z1036⟩,⟨Z1865,(R Z6648 u123 123),Z1865,Z1865⟩,⟨Z2774,(R Z7167 u122 122),Z2774,Z2774⟩⟩,⟨⟨Z340,Z4935,Z340,Z340⟩,⟨(R u32 Z1221 32),Z5643,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),Z6823,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3101 u122 122) u123 123),Z7325,(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨(R Z559 u73 73),Z5031,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u89 Z1497 89),Z5868,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R Z2236 u123 123),(R (R Z6926 u6 6) u70 70),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3341,(R Z7481 u123 123),Z3341,Z3341⟩⟩,⟨⟨Z771,Z5270,Z771,Z771⟩,⟨(R u96 Z1649 96),(R Z6224 u122 122),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2378 112),(R (R Z7015 u6 6) u70 70),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3591,Z7646,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z159,Z3882,(R Z7817 u123 123),Z159⟩,⟨(R (R Z1094 u81 81) u117 117),Z5505,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R Z1919 u97 97),(R (R Z6713 u6 6) u70 70),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u115 Z2830 115),Z7202,(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨Z385,Z4951,Z385,Z385⟩,⟨Z1307,Z5711,Z1307,Z1307⟩,⟨(R u112 Z2076 112),(R Z6854 u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7359 u122 122),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z616,Z5074,Z616,Z616⟩,⟨(R u32 Z1531 32),Z6008,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),(R (R Z6949 u6 6) u70 70),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3428,(R Z7528 u122 122),Z3428,Z3428⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5330,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1749,Z6336,Z1749,Z1749⟩,⟨(R u112 Z2428 112),(R (R Z7033 u6 6) u70 70),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3644,Z7666,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z184,Z4818,Z184,Z184⟩,⟨(R Z1147 u70 70),Z5544,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1972 u70 70),Z6740,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2890,(R Z7254 u122 122),Z2890,Z2890⟩⟩,⟨⟨Z497,Z4978,Z497,Z497⟩,⟨Z1370,Z5760,Z1370,Z1370⟩,⟨Z2158,(R (R Z6885 u6 6) u70 70),Z2158,Z2158⟩,⟨Z3235,Z7387,Z3235,Z3235⟩⟩,⟨⟨Z658,Z5138,Z658,Z658⟩,⟨Z1572,(R (R Z6056 u6 6) u70 70),Z1572,Z1572⟩,⟨Z2315,(R (R Z6972 u6 6) u70 70),Z2315,Z2315⟩,⟨Z3462,Z7568,Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5357,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1798,(R Z6440 u122 122),Z1798,Z1798⟩,⟨(R u112 Z2475 112),Z7081,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3670,(R Z7687 u123 123),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3799,(R (R Z7766 u122 122) u123 123),(R u1 Z39 1)⟩,⟨Z1017,Z5393,Z1017,Z1017⟩,⟨Z1848,Z6588,Z1848,Z1848⟩,⟨Z2648,(R Z7142 u122 122),Z2648,Z2648⟩⟩,⟨⟨Z310,Z4923,Z310,Z310⟩,⟨Z1195,Z5579,Z1195,Z1195⟩,⟨Z2017,Z6783,Z2017,Z2017⟩,⟨(R u57 Z3011 57),(R Z7305 u123 123),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5010,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5832,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2204,(R (R Z6911 u6 6) u70 70),Z2204,Z2204⟩,⟨Z3322,(R Z7432 u123 123),Z3322,Z3322⟩⟩,⟨⟨(R Z723 u70 70),Z5227,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u96 Z1608 96),Z6156,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2349 48),(R (R Z7003 u6 6) u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3519,Z7611,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R (R Z7794 u122 122) u123 123),(R u65 Z126 65)⟩,⟨Z1042,Z5429,Z1042,Z1042⟩,⟨Z1869,(R Z6668 u123 123),Z1869,Z1869⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7171 u122 122),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z348,Z4939,Z348,Z348⟩,⟨(R u96 Z1236 96),Z5665,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),Z6839,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3108,Z7333,Z3108,Z3108⟩⟩,⟨⟨Z565,Z5035,Z565,Z565⟩,⟨(R u89 Z1504 89),Z5872,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R Z2240 u123 123),(R (R Z6931 u6 6) u70 70),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3384,Z7485,Z3384,Z3384⟩⟩,⟨⟨Z775,Z5275,Z775,Z775⟩,⟨(R u96 Z1653 96),Z6267,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7019 u6 6) u70 70) u122 122),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3614,Z7651,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4734,(R Z7847 u122 122),(R Z165 u3 3)⟩,⟨(R Z1116 u6 6),Z5520,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1924,(R (R Z6718 u6 6) u70 70),Z1924,Z1924⟩,⟨(R Z2837 u117 117),Z7221,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R Z401 u70 70),Z4966,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R Z1329 u25 25),Z5715,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6860 u122 122),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3177,Z7363,Z3177,Z3177⟩⟩,⟨⟨Z622,Z5080,Z622,Z622⟩,⟨(R u32 Z1535 32),(R Z6024 u123 123),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),(R (R Z6953 u6 6) u70 70),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3436,(R Z7543 u122 122),Z3436,Z3436⟩⟩,⟨⟨Z926,Z5337,Z926,Z926⟩,⟨(R (R Z1759 u97 97) u114 114),Z6368,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2432 112),Z7045,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3651,(R Z7671 u123 123),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z188,Z4846,Z188,Z188⟩,⟨Z1162,Z5548,Z1162,Z1162⟩,⟨Z1981,(R Z6746 u123 123),Z1981,Z1981⟩,⟨(R u57 (R u49 Z2898 49) 57),Z7261,(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨Z501,Z4983,Z501,Z501⟩,⟨Z1380,Z5767,Z1380,Z1380⟩,⟨Z2166,(R (R Z6891 u6 6) u70 70),Z2166,Z2166⟩,⟨(R Z3258 u123 123),Z7394,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R Z665 u73 73),Z5164,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1576 32),(R (R Z6072 u6 6) u70 70),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2327,(R (R Z6976 u6 6) u70 70),Z2327,Z2327⟩,⟨Z3489,(R Z7575 u122 122),Z3489,Z3489⟩⟩,⟨⟨Z970,Z5363,Z970,Z970⟩,⟨(R u115 Z1808 115),Z6460,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u112 Z2479 112),Z7097,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3706,(R Z7738 u122 122),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3823,Z7772,(R u65 Z63 65)⟩,⟨Z1023,Z5405,Z1023,Z1023⟩,⟨Z1854,Z6608,Z1854,Z1854⟩,⟨Z2673,(R Z7149 u122 122),Z2673,Z2673⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4927,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1199,Z5583,Z1199,Z1199⟩,⟨Z2023,Z6800,Z2023,Z2023⟩,⟨Z3054,Z7312,Z3054,Z3054⟩⟩,⟨⟨Z544,Z5016,Z544,Z544⟩,⟨(R u96 Z1452 96),Z5837,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2209,(R (R Z6916 u6 6) u70 70),Z2209,Z2209⟩,⟨Z3326,(R Z7451 u123 123),Z3326,Z3326⟩⟩,⟨⟨Z737,Z5234,Z737,Z737⟩,⟨(R u32 Z1636 32),Z6174,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2360 48),(R (R (R Z7007 u6 6) u70 70) u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3525,(R Z7627 u122 122),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,Z7804,(R u65 Z130 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5462,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6684 u123 123),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2787,Z7180,Z2787,Z2787⟩⟩,⟨⟨Z352,Z4943,Z352,Z352⟩,⟨(R u96 Z1244 96),Z5669,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),(R Z6846 u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z3118 57),Z7337,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z591,Z5046,Z591,Z591⟩,⟨(R u89 Z1511 89),Z5960,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2247 48),(R (R Z6937 u6 6) u70 70),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3394,Z7493,Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5289,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1657 96),(R Z6284 u122 122),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2402 48),(R (R (R Z7024 u6 6) u70 70) u122 122),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3618,(R Z7657 u122 122),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z175,Z4774,(R Z7851 u123 123),Z175⟩,⟨Z1126,Z5529,Z1126,Z1126⟩,⟨(R Z1946 u6 6),(R (R Z6723 u6 6) u70 70),(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨Z2864,Z7229,Z2864,Z2864⟩⟩,⟨⟨Z459,Z4970,Z459,Z459⟩,⟨(R u89 Z1338 89),Z5731,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z6867 u123 123),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3192,(R Z7368 u123 123),Z3192,Z3192⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5087,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1549 96),(R (R Z6035 u6 6) u70 70),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),(R (R (R Z6957 u6 6) u70 70) u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3445,(R Z7550 u123 123),Z3445,Z3445⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5344,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R Z1763 u97 97) u114 114),Z6402,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2436 112),Z7059,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3656,Z7677,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z192,Z4877,Z192,Z192⟩,⟨Z1175,Z5559,Z1175,Z1175⟩,⟨Z1992,Z6752,Z1992,Z1992⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7271,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z505,Z4992,Z505,Z505⟩,⟨(R u89 Z1398 89),Z5780,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2177,(R (R Z6896 u6 6) u70 70),Z2177,Z2177⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7401,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z670 u73 73),Z5194,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1580 32),(R (R (R Z6090 u6 6) u70 70) u122 122),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2333,(R (R Z6981 u6 6) u70 70),Z2333,Z2333⟩,⟨Z3498,Z7589,Z3498,Z3498⟩⟩,⟨⟨(R u115 Z980 115),Z5369,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R Z1813 u97 97),Z6480,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2487 112),(R Z7104 u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3732,Z7744,Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R Z7751 u122 122),(R u65 Z19 65)⟩,⟨Z992,Z5375,Z992,Z992⟩,⟨Z1828,Z6548,Z1828,Z1828⟩,⟨(R u115 (R u113 Z2614 113) 115),(R Z7115 u122 122),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩⟩,⟨⟨(R u65 Z237 65),Z4904,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1185,Z5564,Z1185,Z1185⟩,⟨Z2006,Z6769,Z2006,Z2006⟩,⟨Z2962,(R Z7288 u123 123),Z2962,Z2962⟩⟩,⟨⟨(R Z510 u73 73),Z4997,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1419 32),Z5788,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2186 u122 122),(R (R Z6903 u6 6) u70 70),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7421 u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z694,Z5199,Z694,Z694⟩,⟨(R u96 Z1601 96),Z6112,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2338,(R (R Z6996 u6 6) u70 70),Z2338,Z2338⟩,⟨Z3506,Z7598,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R Z7779 u122 122),(R u65 Z71 65)⟩,⟨Z1031,Z5416,Z1031,Z1031⟩,⟨Z1860,Z6632,Z1860,Z1860⟩,⟨Z2749,Z7159,Z2749,Z2749⟩⟩,⟨⟨Z332,Z4932,Z332,Z332⟩,⟨(R u32 Z1216 32),Z5611,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2028,(R Z6816 u123 123),Z2028,Z2028⟩,⟨Z3078,Z7320,Z3078,Z3078⟩⟩,⟨⟨Z556,Z5028,Z556,Z556⟩,⟨Z1486,Z5861,Z1486,Z1486⟩,⟨Z2228,(R (R Z6923 u6 6) u70 70),Z2228,Z2228⟩,⟨Z3335,(R Z7466 u123 123),Z3335,Z3335⟩⟩,⟨⟨Z749,Z5258,Z749,Z749⟩,⟨(R u96 Z1646 96),Z6196,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2375 112),(R (R Z7012 u6 6) u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3564,Z7643,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z154,Z3878,(R Z7813 u123 123),Z154⟩,⟨(R (R Z1090 u81 81) u117 117),Z5480,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1906,(R (R Z6704 u122 122) u123 123),Z1906,Z1906⟩,⟨(R (R Z2810 u51 51) u53 53),Z7192,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z377 u6 6),Z4948,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5706,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2071 112),Z6851,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7353,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z612,Z5057,Z612,Z612⟩,⟨(R u32 Z1521 32),Z6001,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2261 48),(R (R (R Z6944 u6 6) u70 70) u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3424,Z7508,Z3424,Z3424⟩⟩,⟨⟨Z883,Z5311,Z883,Z883⟩,⟨(R (R Z1735 u33 33) u50 50),Z6320,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),(R (R (R Z7029 u6 6) u70 70) u123 123),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3639,Z7663,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z181,Z4798,Z181,Z181⟩,⟨(R Z1144 u70 70),Z5541,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1956,(R (R (R Z6729 u6 6) u70 70) u123 123),Z1956,Z1956⟩,⟨Z2878,Z7248,Z2878,Z2878⟩⟩,⟨⟨Z478,Z4975,Z478,Z478⟩,⟨Z1360,Z5749,Z1360,Z1360⟩,⟨Z2150,(R Z6879 u123 123),Z2150,Z2150⟩,⟨(R Z3210 u122 122),Z7376,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z652,Z5114,Z652,Z652⟩,⟨(R u96 Z1560 96),(R (R Z6047 u6 6) u70 70),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2312,(R (R (R Z6968 u6 6) u70 70) u122 122),Z2312,Z2312⟩,⟨Z3455,(R (R Z7564 u122 122) u123 123),Z3455,Z3455⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5351,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6428,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),Z7078,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3665,Z7684,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3764,(R Z7763 u122 122),Z35⟩,⟨Z1014,Z5380,Z1014,Z1014⟩,⟨Z1845,Z6572,Z1845,Z1845⟩,⟨Z2645,(R Z7134 u122 122),Z2645,Z2645⟩⟩,⟨⟨Z300,Z4913,Z300,Z300⟩,⟨Z1191,Z5574,Z1191,Z1191⟩,⟨Z2014,(R Z6776 u122 122),Z2014,Z2014⟩,⟨Z3005,Z7298,Z3005,Z3005⟩⟩,⟨⟨Z522,Z5002,Z522,Z522⟩,⟨(R u32 Z1432 32),Z5816,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2193,(R (R Z6908 u6 6) u70 70),Z2193,Z2193⟩,⟨Z3319,Z7428,Z3319,Z3319⟩⟩,⟨⟨(R Z719 u70 70),Z5208,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u96 Z1605 96),Z6144,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2343,(R (R Z7000 u6 6) u70 70),Z2343,Z2343⟩,⟨Z3514,Z7608,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,Z7787,(R u65 Z117 65)⟩,⟨Z1037,Z5423,Z1037,Z1037⟩,⟨Z1866,Z6656,Z1866,Z1866⟩,⟨Z2776,(R Z7168 u123 123),Z2776,Z2776⟩⟩,⟨⟨Z342,Z4936,Z342,Z342⟩,⟨(R u96 Z1229 96),Z5649,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),Z6825,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3103 u123 123),(R Z7329 u122 122),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R Z560 u73 73),Z5032,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u89 Z1498 89),Z5869,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2237,(R (R Z6928 u6 6) u70 70),Z2237,Z2237⟩,⟨Z3352,Z7482,Z3352,Z3352⟩⟩,⟨⟨Z772,Z5271,Z772,Z772⟩,⟨(R u96 Z1650 96),(R Z6228 u123 123),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2385 112),(R (R Z7016 u6 6) u70 70),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3594,Z7648,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z160,Z3883,Z7839,Z160⟩,⟨Z1095,Z5508,Z1095,Z1095⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z6714 u6 6) u70 70),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u115 Z2831 115),Z7207,(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨Z386,Z4952,Z386,Z386⟩,⟨Z1325,Z5712,Z1325,Z1325⟩,⟨Z2083,Z6856,Z2083,Z2083⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7360 u123 123),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z617,Z5075,Z617,Z617⟩,⟨(R u32 Z1532 32),Z6012,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),(R (R Z6950 u6 6) u70 70),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3430,(R Z7529 u123 123),Z3430,Z3430⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5332,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1751,(R Z6340 u122 122),Z1751,Z1751⟩,⟨(R u112 Z2429 112),(R (R (R (R Z7034 u6 6) u70 70) u122 122) u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3645,Z7667,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z185,Z4820,Z185,Z185⟩,⟨Z1148,Z5545,Z1148,Z1148⟩,⟨(R Z1974 u70 70),Z6742,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2891,(R Z7255 u123 123),Z2891,Z2891⟩⟩,⟨⟨Z498,Z4979,Z498,Z498⟩,⟨Z1377,Z5762,Z1377,Z1377⟩,⟨Z2161,(R (R Z6886 u6 6) u70 70),Z2161,Z2161⟩,⟨Z3236,(R Z7390 u123 123),Z3236,Z3236⟩⟩,⟨⟨Z659,Z5151,Z659,Z659⟩,⟨(R u32 Z1573 32),(R (R Z6062 u6 6) u70 70),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2317,(R (R Z6973 u6 6) u70 70),Z2317,Z2317⟩,⟨Z3464,Z7569,Z3464,Z3464⟩⟩,⟨⟨Z967,Z5358,Z967,Z967⟩,⟨(R u115 Z1799 115),(R Z6444 u123 123),(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u112 Z2476 112),Z7087,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3672,Z7733,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3800,(R Z7767 u122 122),(R u1 Z43 1)⟩,⟨Z1018,Z5394,Z1018,Z1018⟩,⟨Z1851,(R Z6592 u122 122),Z1851,Z1851⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7143 u123 123),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z320,Z4924,Z320,Z320⟩,⟨Z1196,Z5580,Z1196,Z1196⟩,⟨Z2018,Z6796,Z2018,Z2018⟩,⟨(R u57 Z3012 57),Z7306,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5013,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z5833,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2205,(R (R Z6913 u6 6) u70 70),Z2205,Z2205⟩,⟨Z3323,Z7433,Z3323,Z3323⟩⟩,⟨⟨Z724,Z5229,Z724,Z724⟩,⟨(R u32 Z1627 32),(R Z6160 u122 122),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2350 48),(R (R Z7004 u6 6) u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3521,(R Z7615 u122 122),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3862,(R Z7795 u122 122),(R u65 Z127 65)⟩,⟨Z1044,Z5430,Z1044,Z1044⟩,⟨Z1870,Z6672,Z1870,Z1870⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7172 u123 123),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z349,Z4940,Z349,Z349⟩,⟨(R u96 Z1238 96),Z5666,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),Z6840,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3109,Z7334,Z3109,Z3109⟩⟩,⟨⟨Z567,Z5036,Z567,Z567⟩,⟨(R u89 Z1505 89),Z5930,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R Z2241 u123 123),(R (R Z6932 u6 6) u70 70),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3385,(R (R Z7486 u122 122) u123 123),Z3385,Z3385⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5286,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1654 96),Z6268,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2389 112),(R (R (R Z7020 u6 6) u70 70) u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3615,Z7652,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z172,Z4737,(R Z7848 u123 123),Z172⟩,⟨(R Z1121 u6 6),Z5524,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1925,(R (R Z6719 u6 6) u70 70),Z1925,Z1925⟩,⟨Z2840,Z7223,Z2840,Z2840⟩⟩,⟨⟨(R Z403 u70 70),Z4967,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1333,Z5727,Z1333,Z1333⟩,⟨Z2110,(R Z6861 u123 123),Z2110,Z2110⟩,⟨Z3181,Z7364,Z3181,Z3181⟩⟩,⟨⟨Z628,Z5082,Z628,Z628⟩,⟨(R u96 Z1546 96),Z6028,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),(R (R Z6954 u6 6) u70 70),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3437,(R Z7544 u123 123),Z3437,Z3437⟩⟩,⟨⟨(R Z930 u81 81),Z5339,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1760 u97 97),Z6380,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2433 112),(R Z7050 u122 122),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3652,Z7674,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z189,Z4860,Z189,Z189⟩,⟨Z1164,Z5549,Z1164,Z1164⟩,⟨Z1984,Z6748,Z1984,Z1984⟩,⟨(R u57 (R u49 Z2901 49) 57),(R Z7262 u122 122),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨Z502,Z4985,Z502,Z502⟩,⟨(R u89 Z1388 89),Z5771,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2167,(R (R Z6892 u6 6) u70 70),Z2167,Z2167⟩,⟨(R Z3260 u123 123),(R (R Z7395 u122 122) u123 123),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R Z666 u73 73),Z5189,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1577 32),(R (R Z6080 u6 6) u70 70),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2328,(R (R Z6978 u6 6) u70 70),Z2328,Z2328⟩,⟨Z3491,(R Z7576 u123 123),Z3491,Z3491⟩⟩,⟨⟨(R u115 Z971 115),Z5366,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1809,Z6464,Z1809,Z1809⟩,⟨(R u112 Z2481 112),Z7098,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3708,(R Z7739 u123 123),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3824,(R Z7773 u122 122),(R u65 Z64 65)⟩,⟨Z1025,Z5407,Z1025,Z1025⟩,⟨Z1856,Z6616,Z1856,Z1856⟩,⟨Z2674,(R Z7150 u123 123),Z2674,Z2674⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4928,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1200,Z5584,Z1200,Z1200⟩,⟨Z2024,Z6802,Z2024,Z2024⟩,⟨Z3060,Z7316,Z3060,Z3060⟩⟩,⟨⟨Z545,Z5018,Z545,Z545⟩,⟨(R u96 Z1456 96),Z5849,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2212,(R (R Z6917 u6 6) u70 70),Z2212,Z2212⟩,⟨Z3327,Z7452,Z3327,Z3327⟩⟩,⟨⟨Z739,Z5237,Z739,Z739⟩,⟨(R u32 Z1642 32),Z6176,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2361 48),(R (R Z7008 u6 6) u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3528,(R Z7628 u123 123),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z139,Z3874,(R Z7805 u122 122),Z139⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5466,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6688,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2795,(R Z7185 u122 122),Z2795,Z2795⟩⟩,⟨⟨Z353,Z4944,Z353,Z353⟩,⟨(R u96 Z1245 96),Z5681,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),Z6847,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3121,Z7339,Z3121,Z3121⟩⟩,⟨⟨Z593,Z5050,Z593,Z593⟩,⟨Z1512,Z5964,Z1512,Z1512⟩,⟨(R u48 Z2248 48),(R (R Z6939 u6 6) u70 70),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3395,Z7497,Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5290,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1658 96),(R Z6288 u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),(R (R (R Z7025 u6 6) u70 70) u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3620,(R Z7658 u123 123),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z176,Z4778,(R (R Z7852 u122 122) u123 123),Z176⟩,⟨Z1128,Z5534,Z1128,Z1128⟩,⟨(R Z1950 u6 6),(R (R Z6724 u6 6) u70 70),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2865,Z7231,Z2865,Z2865⟩⟩,⟨⟨Z470,Z4971,Z470,Z470⟩,⟨(R u89 Z1339 89),Z5739,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2136,Z6870,Z2136,Z2136⟩,⟨Z3193,Z7369,Z3193,Z3193⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5088,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1556 96),(R (R Z6036 u6 6) u70 70),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2292,(R (R Z6958 u6 6) u70 70),Z2292,Z2292⟩,⟨Z3446,Z7553,Z3446,Z3446⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5345,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1765,Z6404,Z1765,Z1765⟩,⟨(R u112 Z2437 112),Z7062,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3658,Z7678,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z193,Z4882,Z193,Z193⟩,⟨Z1178,Z5560,Z1178,Z1178⟩,⟨Z1993,Z6756,Z1993,Z1993⟩,⟨(R u57 Z2947 57),(R Z7275 u122 122),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z506 u73 73),Z4993,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u89 Z1400 89),Z5784,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2180,(R (R (R Z6898 u6 6) u70 70) u122 122),Z2180,Z2180⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7404,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z671,Z5195,Z671,Z671⟩,⟨(R u32 Z1581 32),(R (R (R Z6092 u6 6) u70 70) u122 122),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2334,(R (R Z6992 u6 6) u70 70),Z2334,Z2334⟩,⟨Z3500,Z7593,Z3500,Z3500⟩⟩,⟨⟨(R u115 Z981 115),Z5370,(R u115 Z981 115),(R u115 Z981 115)⟩,⟨Z1818,(R Z6484 u122 122),Z1818,Z1818⟩,⟨(R u115 (R u113 Z2602 113) 115),(R Z7105 u123 123),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,⟨Z3733,(R Z7745 u122 122),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R Z7752 u123 123),(R u65 Z20 65)⟩,⟨Z993,Z5376,Z993,Z993⟩,⟨Z1834,Z6556,Z1834,Z1834⟩,⟨(R u115 (R u113 Z2617 113) 115),(R Z7116 u123 123),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩⟩,⟨⟨(R u65 Z238 65),Z4905,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1186,Z5565,Z1186,Z1186⟩,⟨Z2007,Z6770,Z2007,Z2007⟩,⟨Z2965,(R (R Z7290 u122 122) u123 123),Z2965,Z2965⟩⟩,⟨⟨Z512,Z4999,Z512,Z512⟩,⟨(R u32 Z1420 32),Z5792,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2187 u122 122),(R (R Z6904 u6 6) u70 70),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7422,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z695 u6 6),Z5201,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1602 96),Z6124,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2339,(R (R Z6997 u6 6) u70 70),Z2339,Z2339⟩,⟨Z3509,Z7601,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3830,(R Z7780 u123 123),(R Z87 u70 70)⟩,⟨Z1034,Z5417,Z1034,Z1034⟩,⟨Z1863,Z6640,Z1863,Z1863⟩,⟨Z2750,(R Z7160 u122 122),Z2750,Z2750⟩⟩,⟨⟨Z334,Z4933,Z334,Z334⟩,⟨(R u32 Z1218 32),Z5612,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2029,Z6821,Z2029,Z2029⟩,⟨(R (R Z3099 u122 122) u123 123),Z7322,(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨Z557,Z5029,Z557,Z557⟩,⟨(R Z1488 u25 25),Z5862,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2230,(R (R Z6924 u6 6) u70 70),Z2230,Z2230⟩,⟨Z3337,(R Z7477 u123 123),Z3337,Z3337⟩⟩,⟨⟨Z761,Z5267,Z761,Z761⟩,⟨(R u96 Z1647 96),Z6200,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z7013 u6 6) u70 70) u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3566,Z7644,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z157,Z3880,Z7814,Z157⟩,⟨(R (R Z1091 u81 81) u117 117),Z5484,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1912,(R Z6708 u122 122),Z1912,Z1912⟩,⟨(R (R Z2813 u51 51) u53 53),Z7198,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z378,Z4949,Z378,Z378⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5707,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2073 112),Z6852,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7354,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z613,Z5063,Z613,Z613⟩,⟨(R u32 Z1522 32),Z6003,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2266,(R (R Z6946 u6 6) u70 70),Z2266,Z2266⟩,⟨Z3425,Z7523,Z3425,Z3425⟩⟩,⟨⟨Z895,Z5312,Z895,Z895⟩,⟨(R (R Z1736 u33 33) u50 50),Z6328,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2410 48),(R (R (R Z7031 u6 6) u70 70) u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3641,(R Z7664 u122 122),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z182,Z4812,Z182,Z182⟩,⟨(R Z1145 u70 70),Z5542,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1958,(R (R Z6730 u6 6) u70 70),Z1958,Z1958⟩,⟨Z2882,Z7249,Z2882,Z2882⟩⟩,⟨⟨(R Z483 u9 9),Z4976,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1368,Z5751,Z1368,Z1368⟩,⟨Z2153,Z6880,Z2153,Z2153⟩,⟨Z3222,(R Z7385 u122 122),Z3222,Z3222⟩⟩,⟨⟨Z653,Z5123,Z653,Z653⟩,⟨(R u96 Z1561 96),(R (R Z6048 u6 6) u70 70),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2313,(R (R (R Z6969 u6 6) u70 70) u123 123),Z2313,Z2313⟩,⟨Z3456,(R Z7565 u122 122),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5353,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1796,Z6432,Z1796,Z1796⟩,⟨(R u112 Z2473 112),(R Z7079 u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3666,(R (R Z7685 u122 122) u123 123),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3793,(R Z7764 u123 123),(R u1 Z37 1)⟩,⟨Z1015,Z5381,Z1015,Z1015⟩,⟨Z1846,Z6576,Z1846,Z1846⟩,⟨Z2646,(R Z7135 u123 123),Z2646,Z2646⟩⟩,⟨⟨Z308,Z4921,Z308,Z308⟩,⟨Z1192,Z5576,Z1192,Z1192⟩,⟨Z2015,(R Z6777 u123 123),Z2015,Z2015⟩,⟨Z3006,Z7303,Z3006,Z3006⟩⟩,⟨⟨Z531,Z5004,Z531,Z531⟩,⟨(R u96 Z1440 96),Z5825,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2202,(R (R Z6909 u6 6) u70 70),Z2202,Z2202⟩,⟨Z3320,Z7430,Z3320,Z3320⟩⟩,⟨⟨Z720,Z5212,Z720,Z720⟩,⟨(R u96 Z1606 96),Z6148,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2345,(R (R Z7001 u6 6) u70 70),Z2345,Z2345⟩,⟨Z3515,(R Z7609 u122 122),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R Z7791 u122 122),(R u65 Z118 65)⟩,⟨Z1040,Z5426,Z1040,Z1040⟩,⟨Z1867,Z6660,Z1867,Z1867⟩,⟨Z2780,Z7169,Z2780,Z2780⟩⟩,⟨⟨Z344,Z4937,Z344,Z344⟩,⟨(R u96 Z1232 96),Z5652,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),(R Z6826 u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3104 u122 122),(R Z7330 u123 123),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R Z562 u73 73),Z5033,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u89 Z1499 89),Z5870,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R Z2238 u123 123),(R (R (R Z6929 u6 6) u70 70) u122 122),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3357,(R Z7483 u122 122),Z3357,Z3357⟩⟩,⟨⟨Z773,Z5272,Z773,Z773⟩,⟨(R u96 Z1651 96),Z6240,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2386 112),(R (R Z7017 u6 6) u70 70),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3595,(R Z7649 u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z161,Z3884,(R Z7841 u122 122),Z161⟩,⟨Z1100,Z5511,Z1100,Z1100⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z6715 u6 6) u70 70),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u115 Z2832 115),Z7209,(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨Z389,Z4956,Z389,Z389⟩,⟨Z1327,Z5713,Z1327,Z1327⟩,⟨Z2084,Z6857,Z2084,Z2084⟩,⟨Z3163,Z7361,Z3163,Z3163⟩⟩,⟨⟨Z618,Z5076,Z618,Z618⟩,⟨(R u32 Z1533 32),Z6016,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),(R (R Z6951 u6 6) u70 70),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3433,Z7540,Z3433,Z3433⟩⟩,⟨⟨Z920,Z5334,Z920,Z920⟩,⟨Z1753,(R Z6344 u123 123),Z1753,Z1753⟩,⟨(R u112 Z2430 112),(R (R (R Z7035 u6 6) u70 70) u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3647,Z7669,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z186,Z4822,Z186,Z186⟩,⟨Z1160,Z5546,Z1160,Z1160⟩,⟨(R Z1976 u70 70),Z6744,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2892,Z7257,Z2892,Z2892⟩⟩,⟨⟨Z499,Z4981,Z499,Z499⟩,⟨Z1378,Z5764,Z1378,Z1378⟩,⟨Z2162,(R (R Z6887 u6 6) u70 70),Z2162,Z2162⟩,⟨Z3251,(R Z7392 u122 122),Z3251,Z3251⟩⟩,⟨⟨Z660,Z5154,Z660,Z660⟩,⟨(R u32 Z1574 32),(R (R Z6064 u6 6) u70 70),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2318,(R (R Z6974 u6 6) u70 70),Z2318,Z2318⟩,⟨Z3467,Z7570,Z3467,Z3467⟩⟩,⟨⟨Z968,Z5359,Z968,Z968⟩,⟨Z1800,Z6448,Z1800,Z1800⟩,⟨(R u112 Z2477 112),(R Z7092 u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3675,Z7734,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3820,(R Z7768 u123 123),(R u1 Z44 1)⟩,⟨Z1019,Z5396,Z1019,Z1019⟩,⟨Z1852,(R Z6596 u123 123),Z1852,Z1852⟩,⟨(R u115 Z2664 115),Z7146,(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4925,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1197,Z5581,Z1197,Z1197⟩,⟨Z2019,Z6797,Z2019,Z2019⟩,⟨(R u57 Z3015 57),Z7308,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5014,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5834,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2206,(R (R (R Z6914 u6 6) u70 70) u122 122),Z2206,Z2206⟩,⟨Z3324,Z7444,Z3324,Z3324⟩⟩,⟨⟨Z735,Z5231,Z735,Z735⟩,⟨(R u32 Z1628 32),(R Z6164 u123 123),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2352 48),(R (R Z7005 u6 6) u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3522,(R Z7616 u123 123),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,(R Z7800 u122 122),(R u65 Z128 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5454,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1871,Z6676,Z1871,Z1871⟩,⟨(R (R Z2785 u114 114) u117 117),Z7176,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z350,Z4941,Z350,Z350⟩,⟨(R u96 Z1241 96),Z5667,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),Z6844,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3115,Z7335,Z3115,Z3115⟩⟩,⟨⟨Z588,Z5042,Z588,Z588⟩,⟨(R u89 Z1509 89),Z5938,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2242,(R (R Z6934 u6 6) u70 70),Z2242,Z2242⟩,⟨Z3388,(R Z7487 u122 122),Z3388,Z3388⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5287,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1655 96),Z6272,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2390 112),(R (R Z7021 u6 6) u70 70),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3616,Z7654,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z173,Z4743,(R (R Z7849 u122 122) u123 123),Z173⟩,⟨Z1122,Z5526,Z1122,Z1122⟩,⟨Z1929,(R (R Z6721 u6 6) u70 70),Z1929,Z1929⟩,⟨Z2841,(R Z7225 u123 123),Z2841,Z2841⟩⟩,⟨⟨Z404,Z4968,Z404,Z404⟩,⟨(R u89 Z1335 89),Z5728,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6865,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3182,Z7366,Z3182,Z3182⟩⟩,⟨⟨Z634,Z5085,Z634,Z634⟩,⟨(R u96 Z1547 96),(R (R Z6032 u6 6) u70 70),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),(R (R Z6955 u6 6) u70 70),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3439,Z7545,Z3439,Z3439⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5340,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1761 u97 97) u114 114),Z6388,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2434 112),(R Z7051 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3653,(R Z7675 u122 122),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z190,Z4865,Z190,Z190⟩,⟨Z1167,Z5550,Z1167,Z1167⟩,⟨Z1989,Z6750,Z1989,Z1989⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z7269 u122 122),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z503,Z4986,Z503,Z503⟩,⟨(R u89 Z1389 89),Z5775,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2169,(R (R Z6894 u6 6) u70 70),Z2169,Z2169⟩,⟨(R Z3262 u123 123),(R Z7396 u122 122),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R Z667 u73 73),Z5192,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1578 32),(R (R Z6084 u6 6) u70 70),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2330,(R (R (R Z6979 u6 6) u70 70) u122 122),Z2330,Z2330⟩,⟨Z3495,Z7577,Z3495,Z3495⟩⟩,⟨⟨(R u115 Z972 115),Z5367,(R u115 Z972 115),(R u115 Z972 115)⟩,⟨(R u115 Z1810 115),Z6468,(R u115 Z1810 115),(R u115 Z1810 115)⟩,⟨(R u112 Z2482 112),Z7099,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3710,Z7740,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3825,(R Z7774 u123 123),(R u65 Z65 65)⟩,⟨Z1027,Z5413,Z1027,Z1027⟩,⟨Z1857,(R Z6620 u122 122),Z1857,Z1857⟩,⟨(R Z2680 u114 114),Z7151,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z328,Z4929,Z328,Z328⟩,⟨(R u32 Z1209 32),Z5585,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2025,(R Z6804 u123 123),Z2025,Z2025⟩,⟨Z3074,(R Z7317 u122 122),Z3074,Z3074⟩⟩,⟨⟨Z547,Z5019,Z547,Z547⟩,⟨(R u96 Z1457 96),Z5852,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2217,(R (R Z6918 u6 6) u70 70),Z2217,Z2217⟩,⟨Z3328,(R Z7459 u123 123),Z3328,Z3328⟩⟩,⟨⟨Z741,Z5243,Z741,Z741⟩,⟨(R u96 Z1643 96),Z6178,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2362 48),(R (R Z7009 u6 6) u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3530,Z7629,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R Z7806 u123 123),Z141⟩,⟨Z1070,Z5467,Z1070,Z1070⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6692 u122 122),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2796,(R Z7186 u123 123),Z2796,Z2796⟩⟩,⟨⟨Z359,Z4945,Z359,Z359⟩,⟨(R u96 Z1247 96),Z5694,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),Z6848,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z3124 57),(R Z7340 u122 122),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z594,Z5053,Z594,Z594⟩,⟨Z1516,Z5980,Z1516,Z1516⟩,⟨(R u48 Z2254 48),(R (R Z6940 u6 6) u70 70),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3397,Z7503,Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5291,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1712,Z6300,Z1712,Z1712⟩,⟨(R u48 Z2405 48),(R (R Z7026 u6 6) u70 70),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3632,Z7659,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z177,Z4780,Z177,Z177⟩,⟨Z1134,Z5537,Z1134,Z1134⟩,⟨Z1951,(R (R Z6725 u6 6) u70 70),Z1951,Z1951⟩,⟨Z2866,Z7234,Z2866,Z2866⟩⟩,⟨⟨Z471,Z4972,Z471,Z471⟩,⟨(R u89 Z1341 89),Z5743,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2144,(R Z6872 u123 123),Z2144,Z2144⟩,⟨(R Z3205 u122 122),Z7371,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z646,Z5092,Z646,Z646⟩,⟨(R u96 Z1557 96),(R (R Z6040 u6 6) u70 70),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,(R (R Z6961 u6 6) u70 70),Z2295,Z2295⟩,⟨Z3451,(R Z7554 u122 122),Z3451,Z3451⟩⟩,⟨⟨Z936,Z5346,Z936,Z936⟩,⟨Z1770,Z6412,Z1770,Z1770⟩,⟨(R u48 Z2461 48),(R Z7065 u122 122),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3660,(R Z7680 u123 123),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4900,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1180,Z5561,Z1180,Z1180⟩,⟨Z1995,Z6757,Z1995,Z1995⟩,⟨(R u57 Z2950 57),(R Z7276 u123 123),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z507 u73 73),Z4994,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R Z1411 u123 123),Z5785,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R Z2183 u122 122),(R (R (R Z6899 u6 6) u70 70) u123 123),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7418,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z690,Z5196,Z690,Z690⟩,⟨(R u32 Z1582 32),(R (R (R Z6094 u6 6) u70 70) u123 123),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2335,(R (R Z6993 u6 6) u70 70),Z2335,Z2335⟩,⟨Z3501,(R Z7594 u122 122),Z3501,Z3501⟩⟩,⟨⟨(R Z983 u81 81),Z5372,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1820,(R Z6488 u123 123),Z1820,Z1820⟩,⟨(R u115 (R u113 Z2604 113) 115),Z7109,(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,⟨Z3741,(R Z7746 u123 123),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R Z7756 u122 122),(R u65 Z24 65)⟩,⟨Z999,Z5377,Z999,Z999⟩,⟨Z1843,(R Z6560 u122 122),Z1843,Z1843⟩,⟨(R (R u115 Z2626 115) u123 123),Z7129,(R (R u115 Z2626 115) u123 123),(R (R u115 Z2626 115) u123 123)⟩⟩,⟨⟨(R u65 Z239 65),Z4907,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1189,Z5571,Z1189,Z1189⟩,⟨Z2010,Z6771,Z2010,Z2010⟩,⟨(R u57 Z3000 57),(R Z7291 u122 122),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z518,Z5000,Z518,Z518⟩,⟨(R u32 Z1426 32),Z5813,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2188 u122 122),(R (R Z6905 u6 6) u70 70),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7425,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z697 u6 6),Z5205,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1603 96),Z6136,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2340,(R (R (R Z6998 u6 6) u70 70) u122 122),Z2340,Z2340⟩,⟨Z3510,(R Z7603 u123 123),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R Z7784 u122 122),(R u65 Z115 65)⟩,⟨Z1035,Z5420,Z1035,Z1035⟩,⟨Z1864,(R Z6644 u122 122),Z1864,Z1864⟩,⟨Z2754,(R Z7161 u123 123),Z2754,Z2754⟩⟩,⟨⟨Z335,Z4934,Z335,Z335⟩,⟨(R u32 Z1219 32),Z5624,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2030,Z6822,Z2030,Z2030⟩,⟨(R (R Z3100 u122 122) u123 123),Z7323,(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨Z558,Z5030,Z558,Z558⟩,⟨(R Z1489 u25 25),Z5865,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2233,(R (R Z6925 u6 6) u70 70),Z2233,Z2233⟩,⟨Z3339,Z7478,Z3339,Z3339⟩⟩,⟨⟨Z768,Z5269,Z768,Z768⟩,⟨(R u96 Z1648 96),Z6212,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2377 112),(R (R (R Z7014 u6 6) u70 70) u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3589,Z7645,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z158,Z3881,(R (R Z7815 u122 122) u123 123),Z158⟩,⟨(R (R Z1093 u81 81) u117 117),Z5501,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6712 u123 123),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u115 Z2818 115),(R Z7200 u123 123),(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨(R Z379 u6 6),Z4950,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5710,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2074 112),(R Z6853 u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3155 u117 117),Z7358,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z614,Z5073,Z614,Z614⟩,⟨(R u32 Z1530 32),Z6004,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),(R (R Z6947 u6 6) u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3427,Z7527,Z3427,Z3427⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5327,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6332,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2411 48),(R (R (R Z7032 u6 6) u70 70) u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3642,(R Z7665 u123 123),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z183,Z4816,Z183,Z183⟩,⟨(R Z1146 u70 70),Z5543,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1962,Z6738,Z1962,Z1962⟩,⟨Z2887,Z7253,Z2887,Z2887⟩⟩,⟨⟨(R Z484 u9 9),Z4977,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1369,Z5757,Z1369,Z1369⟩,⟨Z2156,(R (R Z6884 u6 6) u70 70),Z2156,Z2156⟩,⟨Z3234,(R Z7386 u123 123),Z3234,Z3234⟩⟩,⟨⟨Z654,Z5128,Z654,Z654⟩,⟨Z1570,(R (R Z6052 u6 6) u70 70),Z1570,Z1570⟩,⟨Z2314,(R (R Z6970 u6 6) u70 70),Z2314,Z2314⟩,⟨Z3460,(R Z7566 u123 123),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5356,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u115 Z1797 115),Z6436,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u112 Z2474 112),(R Z7080 u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3668,(R Z7686 u122 122),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3794,Z7765,(R u1 Z38 1)⟩,⟨Z1016,Z5389,Z1016,Z1016⟩,⟨Z1847,Z6580,Z1847,Z1847⟩,⟨Z2647,Z7136,Z2647,Z2647⟩⟩,⟨⟨Z309,Z4922,Z309,Z309⟩,⟨Z1194,Z5577,Z1194,Z1194⟩,⟨Z2016,Z6778,Z2016,Z2016⟩,⟨Z3009,(R Z7304 u122 122),Z3009,Z3009⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5006,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5831,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2203,(R (R Z6910 u6 6) u70 70),Z2203,Z2203⟩,⟨Z3321,(R Z7431 u122 122),Z3321,Z3321⟩⟩,⟨⟨(R Z721 u70 70),Z5225,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1607 96),Z6152,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2348,(R (R Z7002 u6 6) u70 70),Z2348,Z2348⟩,⟨Z3517,(R Z7610 u123 123),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3860,(R Z7792 u123 123),(R u65 Z125 65)⟩,⟨Z1041,Z5427,Z1041,Z1041⟩,⟨Z1868,(R Z6664 u122 122),Z1868,Z1868⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7170 u122 122) u123 123),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z347,Z4938,Z347,Z347⟩,⟨(R u96 Z1235 96),Z5659,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),(R Z6827 u123 123),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3105,Z7331,Z3105,Z3105⟩⟩,⟨⟨(R Z564 u73 73),Z5034,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u89 Z1503 89),Z5871,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R Z2239 u123 123),(R (R (R Z6930 u6 6) u70 70) u123 123),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3359,(R Z7484 u123 123),Z3359,Z3359⟩⟩,⟨⟨Z774,Z5274,Z774,Z774⟩,⟨(R u96 Z1652 96),Z6260,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2387 112),(R (R Z7018 u6 6) u70 70),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3613,(R Z7650 u123 123),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3886,(R Z7842 u123 123),(R Z164 u3 3)⟩,⟨Z1102,Z5513,Z1102,Z1102⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z6717 u6 6) u70 70),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2833,(R Z7213 u123 123),Z2833,Z2833⟩⟩,⟨⟨Z398,Z4958,Z398,Z398⟩,⟨(R Z1328 u25 25),Z5714,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u57 Z2095 57),Z6859,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3165,Z7362,Z3165,Z3165⟩⟩,⟨⟨Z621,Z5078,Z621,Z621⟩,⟨(R u32 Z1534 32),(R Z6020 u122 122),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),(R (R Z6952 u6 6) u70 70),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3434,Z7542,Z3434,Z3434⟩⟩,⟨⟨Z923,Z5336,Z923,Z923⟩,⟨Z1756,Z6348,Z1756,Z1756⟩,⟨(R u112 Z2431 112),(R (R (R Z7036 u6 6) u70 70) u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3649,(R Z7670 u122 122),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z187,Z4837,Z187,Z187⟩,⟨Z1161,Z5547,Z1161,Z1161⟩,⟨Z1977,(R Z6745 u122 122),Z1977,Z1977⟩,⟨(R u57 (R u49 Z2895 49) 57),Z7258,(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨Z500,Z4982,Z500,Z500⟩,⟨Z1379,Z5765,Z1379,Z1379⟩,⟨Z2164,(R (R Z6889 u6 6) u70 70),Z2164,Z2164⟩,⟨Z3257,(R Z7393 u123 123),Z3257,Z3257⟩⟩,⟨⟨Z664,Z5156,Z664,Z664⟩,⟨(R u32 Z1575 32),(R (R Z6068 u6 6) u70 70),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2326,(R (R Z6975 u6 6) u70 70),Z2326,Z2326⟩,⟨Z3488,Z7573,Z3488,Z3488⟩⟩,⟨⟨(R u115 Z969 115),Z5360,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R u115 Z1801 115),Z6456,(R u115 Z1801 115),(R u115 Z1801 115)⟩,⟨(R u112 Z2478 112),(R Z7093 u123 123),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3677,Z7737,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3821,Z7769,(R u1 Z45 1)⟩,⟨Z1021,Z5404,Z1021,Z1021⟩,⟨Z1853,Z6600,Z1853,Z1853⟩,⟨Z2671,Z7148,Z2671,Z2671⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4926,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1198,Z5582,Z1198,Z1198⟩,⟨Z2021,Z6798,Z2021,Z2021⟩,⟨Z3018,Z7310,Z3018,Z3018⟩⟩,⟨⟨Z543,Z5015,Z543,Z543⟩,⟨(R u96 Z1451 96),Z5836,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2208,(R (R (R Z6915 u6 6) u70 70) u123 123),Z2208,Z2208⟩,⟨Z3325,Z7449,Z3325,Z3325⟩⟩,⟨⟨Z736,Z5232,Z736,Z736⟩,⟨(R u32 Z1635 32),Z6172,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2359 48),(R (R (R Z7006 u6 6) u70 70) u122 122),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3524,Z7623,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R Z7801 u123 123),(R u65 Z129 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5459,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1873,(R Z6680 u122 122),Z1873,Z1873⟩,⟨(R Z2786 u114 114),Z7178,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z351,Z4942,Z351,Z351⟩,⟨(R u96 Z1242 96),Z5668,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),(R Z6845 u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z3117 57),Z7336,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z590,Z5044,Z590,Z590⟩,⟨(R u89 Z1510 89),(R (R Z5956 u6 6) u70 70),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2243 48),(R (R Z6936 u6 6) u70 70),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3393,(R Z7488 u123 123),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5288,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1656 96),Z6280,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2401,(R (R Z7023 u6 6) u70 70),Z2401,Z2401⟩,⟨Z3617,Z7656,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z174,Z4768,(R Z7850 u122 122),Z174⟩,⟨Z1125,Z5528,Z1125,Z1125⟩,⟨Z1930,(R (R Z6722 u6 6) u70 70),Z1930,Z1930⟩,⟨Z2861,Z7228,Z2861,Z2861⟩⟩,⟨⟨(R Z405 u70 70),Z4969,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u89 Z1336 89),Z5730,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z6866 u122 122),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3184,(R Z7367 u122 122),Z3184,Z3184⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5086,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1548 96),(R (R Z6034 u6 6) u70 70),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2286 112),(R (R (R Z6956 u6 6) u70 70) u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3443,(R Z7549 u122 122),Z3443,Z3443⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5342,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6396 u123 123),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2435 112),Z7056,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3654,(R Z7676 u123 123),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z191,Z4875,Z191,Z191⟩,⟨Z1168,Z5558,Z1168,Z1168⟩,⟨Z1990,Z6751,Z1990,Z1990⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z7270 u123 123),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z504,Z4991,Z504,Z504⟩,⟨(R u89 Z1397 89),Z5776,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2171,(R (R Z6895 u6 6) u70 70),Z2171,Z2171⟩,⟨Z3264,(R Z7397 u123 123),Z3264,Z3264⟩⟩,⟨⟨(R Z669 u73 73),Z5193,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1579 32),(R (R Z6088 u6 6) u70 70),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2332,(R (R (R Z6980 u6 6) u70 70) u123 123),Z2332,Z2332⟩,⟨Z3496,Z7588,Z3496,Z3496⟩⟩,⟨⟨Z979,Z5368,Z979,Z979⟩,⟨(R u115 Z1811 115),Z6472,(R u115 Z1811 115),(R u115 Z1811 115)⟩,⟨(R u112 Z2484 112),Z7102,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3719,Z7742,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3826,Z7775,(R u65 Z69 65)⟩,⟨Z1028,Z5414,Z1028,Z1028⟩,⟨Z1858,(R Z6624 u123 123),Z1858,Z1858⟩,⟨Z2734,(R Z7155 u122 122),Z2734,Z2734⟩⟩,⟨⟨Z329,Z4930,Z329,Z329⟩,⟨(R u32 Z1210 32),Z5586,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2026,Z6810,Z2026,Z2026⟩,⟨Z3075,(R Z7318 u123 123),Z3075,Z3075⟩⟩,⟨⟨Z548,Z5020,Z548,Z548⟩,⟨(R u96 Z1458 96),Z5857,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2219,(R (R Z6920 u6 6) u70 70),Z2219,Z2219⟩,⟨Z3331,Z7460,Z3331,Z3331⟩⟩,⟨⟨Z742,Z5246,Z742,Z742⟩,⟨(R u96 Z1644 96),Z6180,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2363 48),(R (R Z7010 u6 6) u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3531,(R (R Z7630 u122 122) u123 123),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z152,Z3876,Z7807,Z152⟩,⟨Z1071,Z5469,Z1071,Z1071⟩,⟨Z1899,(R Z6696 u123 123),Z1899,Z1899⟩,⟨Z2797,Z7187,Z2797,Z2797⟩⟩,⟨⟨Z360,Z4946,Z360,Z360⟩,⟨Z1250,Z5695,Z1250,Z1250⟩,⟨(R u112 Z2067 112),Z6849,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3135,(R Z7341 u123 123),Z3135,Z3135⟩⟩,⟨⟨Z600,Z5055,Z600,Z600⟩,⟨Z1519,Z5992,Z1519,Z1519⟩,⟨(R u48 Z2259 48),(R (R Z6941 u6 6) u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3399,Z7504,Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5297,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1723,Z6304,Z1723,Z1723⟩,⟨(R u48 Z2407 48),(R (R Z7027 u6 6) u70 70),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3633,Z7660,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z178,Z4783,Z178,Z178⟩,⟨Z1139,Z5538,Z1139,Z1139⟩,⟨Z1953,(R (R Z6727 u6 6) u70 70),Z1953,Z1953⟩,⟨Z2869,(R Z7235 u122 122),Z2869,Z2869⟩⟩,⟨⟨Z472,Z4973,Z472,Z472⟩,⟨Z1350,Z5745,Z1350,Z1350⟩,⟨Z2145,Z6874,Z2145,Z2145⟩,⟨(R Z3206 u122 122),(R Z7374 u122 122),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z647,Z5105,Z647,Z647⟩,⟨(R u96 Z1558 96),(R (R Z6044 u6 6) u70 70),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2304,(R (R Z6965 u6 6) u70 70),Z2304,Z2304⟩,⟨Z3452,(R Z7562 u123 123),Z3452,Z3452⟩⟩,⟨⟨Z941,Z5347,Z941,Z941⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6416,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2463 48),(R Z7066 u123 123),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3661,(R Z7682 u122 122),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4902,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,Z5562,Z1181,Z1181⟩,⟨Z1996,Z6758,Z1996,Z1996⟩,⟨Z2958,(R Z7281 u123 123),Z2958,Z2958⟩⟩,⟨⟨(R Z508 u73 73),Z4995,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1413,Z5786,Z1413,Z1413⟩,⟨Z2184,(R (R Z6901 u6 6) u70 70),Z2184,Z2184⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7419,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z692 u6 6),Z5197,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u96 Z1599 96),(R (R (R Z6096 u6 6) u70 70) u123 123),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2336,(R (R Z6994 u6 6) u70 70),Z2336,Z2336⟩,⟨Z3503,(R Z7595 u123 123),Z3503,Z3503⟩⟩,⟨⟨Z989,Z5373,Z989,Z989⟩,⟨Z1821,Z6492,Z1821,Z1821⟩,⟨(R u115 (R u113 Z2605 113) 115),Z7110,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,⟨Z3756,Z7747,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31039 ok31039)
