import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s19824 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6346436649659320827928) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 1044940126038065160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 66526426882073) (lf 3318163)) (node (node (lf 1269899) (lf 8264916049926136627228) (lf 1269899) (lf 1269899)) (node (lf 4362461229) (lf 1044940128319766570) (lf 4362461229) (lf 4362461229)) (lf 1876069) (lf 3162443)) (node (node (lf 1253525) (lf 105564659515436) (lf 1253525) (lf 1253525)) (node (lf 11511308765289750265880) (lf 1099000919121363032) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 7986913395) (lf 878307490654584856)) (node (node (lf 86441664369572614215221262) (lf 12483166266) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 103359462211640) (lf 1630403) (lf 1630403)) (lf 1153058410180968664) (lf 6715317483540607893520))) (node (node (node (lf 1597579) (lf 8043555118842196099096) (lf 1597579) (lf 1597579)) (node (lf 57728185999397) (lf 122606686879780) (lf 57728185999397) (lf 57728185999397)) (lf 104575551798932480008470554) (lf 3490077)) (node (node (lf 774704907479498884) (lf 8265105201110486532124) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 7583834153) (lf 14965932088) (lf 7583834153) (lf 7583834153)) (lf 15638257863) (lf 3473761)) (node (node (lf 7896026202252887867526) (lf 9150566939844758159404) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029082) (lf 765686707202113544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1675405039932162148) (lf 864785697394393132)) (node (node (lf 1318945) (lf 117661569302606) (lf 1318945) (lf 1318945)) (node (lf 50033081278475) (lf 127550328799300) (lf 50033081278475) (lf 50033081278475)) (lf 70926889558109) (lf 774698308261478416))) (node (node (node (lf 2617368583) (lf 9150404799263056248856) (lf 2617368583) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 122609640030244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1827035) (lf 3309863)) (node (node (lf 10035389081661512728584) (lf 7084369471799921393704) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 16443220147) (lf 14965882948) (lf 16443220147) (lf 16443220147)) (lf 1117020816129425576) (lf 3342709)) (node (node (lf 119307817394313) (lf 864786793483468846) (lf 119307817394313) (lf 119307817394313)) (node (lf 12685107357) (lf 81369229721620) (lf 12685107357) (lf 12685107357)) (lf 8121147479) (lf 12886237248)) (node (node (lf 15100813465) (lf 16643981424) (lf 15100813465) (lf 15100813465)) (lf 12470512451469747699730) (lf 2105535) (lf 9297978747454954586128))) (node (node (node (lf 92918464454791) (lf 136349643374616) (lf 92918464454791) (lf 92918464454791)) (node (lf 12684992683) (lf 122606687125542) (lf 12684992683) (lf 12684992683)) (lf 942183) (lf 3506491)) (node (node (lf 14161436819) (lf 7084333445201925619756) (lf 14161436819) (lf 14161436819)) (node (lf 855784546461073558) (lf 1044943978019749958) (lf 855784546461073558) (lf 855784546461073558)) (lf 1876141) (lf 3506559)) (node (node (lf 12550627467) (lf 102266795671606) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 134148203872292) (lf 516143) (lf 516143)) (lf 66528306077753) (lf 1135026965952036954)) (node (node (lf 10773348923200854310916) (lf 860268901815189512) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 16376283284) (lf 8658034785) (lf 138548129792016)))) (node (node (node (node (lf 77978150488493595035746308) (lf 92369177608216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 860278798225293332) (lf 22542605918217) (lf 22542605918217)) (lf 14564384921) (lf 3260681)) (node (node (lf 10537279627) (lf 783712104586002460) (lf 10537279627) (lf 10537279627)) (node (lf 3154452497) (lf 122607492431922) (lf 3154452497) (lf 3154452497)) (lf 7852564549) (lf 3162451)) (node (node (lf 3691192343) (lf 9298023798844391161900) (lf 3691192343) (lf 3691192343)) (node (lf 32439015923739) (lf 1099005867393450088) (lf 32439015923739) (lf 32439015923739)) (lf 8255332435) (lf 1008895936929988632)) (node (node (lf 1564833) (lf 113262583201856) (lf 1564833) (lf 1564833)) (node (lf 1459221259480481796) (lf 127550328799288) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8389615675) (lf 6420223621556246741008))) (node (node (node (lf 1409359877) (lf 9297933715856727310360) (lf 1409359877) (lf 1409359877)) (node (lf 7046766601) (lf 12818251812) (lf 7046766601) (lf 7046766601)) (lf 1126021967331868826) (lf 3440927)) (node (node (lf 5301723143) (lf 7084324435803647606824) (lf 5301723143) (lf 5301723143)) (node (lf 1466419) (lf 127558314950712) (lf 1466419) (lf 1466419)) (lf 16577781959) (lf 3162467)) (node (node (lf 31337759285257) (lf 9298167914032467279916) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026797) (lf 846751501300236296) (lf 35738222026797) (lf 35738222026797)) (lf 16712114419) (lf 963877534184423468)) (node (node (lf 6509830173) (lf 136353267253326) (lf 6509830173) (lf 6509830173)) (node (lf 61028331806795) (lf 127550328897616) (lf 61028331806795) (lf 61028331806795)) (lf 14020102025499227422780) (lf 6862972500923845558288))) (node (node (node (lf 11208302727) (lf 105563317338136) (lf 11208302727) (lf 11208302727)) (node (lf 129204361732267) (lf 14966030372) (lf 129204361732267) (lf 129204361732267)) (lf 53332555800657) (lf 3195187)) (node (node (lf 1204243) (lf 102265856147496) (lf 1204243) (lf 1204243)) (node (lf 16376103090) (lf 122610042732612) (lf 16376103090) (lf 16376103090)) (lf 136355080077480) (lf 3449251)) (node (node (lf 972861642219094152) (lf 123156980039726) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559197) (lf 1044926379994693668) (lf 12953559197) (lf 12953559197)) (lf 16712130791) (lf 1008913531800387648)) (node (node (lf 8265006124671490523280) (lf 9298140911126400680014) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 14430134419) (lf 2023663) (lf 105562780467216))) (node (node (node (lf 92919001325701) (lf 9150566928849641881624) (lf 92919001325701) (lf 92919001325701)) (node (lf 1433647) (lf 1004418176765280294) (lf 1433647) (lf 1433647)) (lf 1990885) (lf 3408193)) (node (node (lf 1243008891927830546) (lf 9150368781461153497132) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 9076653868811560468630) (lf 127558314950730) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7584211023) (lf 774708755769425936)) (node (node (lf 51129237069845) (lf 864791191529979958) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564847) (lf 846767994779959334) (lf 1564847) (lf 1564847)) (lf 113643749955258445950812216) (lf 138551552344176)) (node (node (lf 88859811084653856798556166) (lf 1004393985495842824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 48934106488855) (lf 8657838145) (lf 9150593946049359642640)))) (node (node (node (node (lf 1335429) (lf 9150341748868272947224) (lf 1335429) (lf 1335429)) (node (lf 7046766631) (lf 105013293121556) (lf 7046766631) (lf 7046766631)) (lf 15101272217) (lf 3178773)) (node (node (lf 10537279621) (lf 102265050841116) (lf 10537279621) (lf 10537279621)) (node (lf 7583686673) (lf 1004421476105519154) (lf 7583686673) (lf 7583686673)) (lf 16443580645) (lf 3424599)) (node (node (lf 10268893319) (lf 123156845821996) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648939) (lf 747672307484622856) (lf 103916399648939) (lf 103916399648939)) (lf 16846332147) (lf 1008913529384468508)) (node (node (lf 1564827) (lf 12885819456) (lf 1564827) (lf 1564827)) (node (lf 12027736546106338197510) (lf 103359462277180) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16980598971) (lf 756683909751963664))) (node (node (node (lf 4630683653) (lf 8264925054926368129048) (lf 4630683653) (lf 4630683653)) (node (lf 15570641062) (lf 12818350116) (lf 15570641062) (lf 15570641062)) (lf 68725718605853) (lf 3195173)) (node (node (lf 11745222795) (lf 8264916056523206393896) (lf 11745222795) (lf 11745222795)) (node (lf 12550856883) (lf 122608163520572) (lf 12550856883) (lf 12550856883)) (lf 66528037642341) (lf 3309929)) (node (node (lf 84628054252200188107210772) (lf 6863008546213539004462) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723570860061) (lf 74772965359624) (lf 68723570860061) (lf 68723570860061)) (lf 139104933028069) (lf 13087653934)) (node (node (lf 4362346513) (lf 136353804124246) (lf 4362346513) (lf 4362346513)) (lf 122059683840142) (lf 17249050813) (lf 783705507516235792))) (node (node (node (lf 11208417415) (lf 864774698855563288) (lf 11208417415) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 134155384815652) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 141302345441441) (lf 3359031)) (node (node (lf 10134659219) (lf 123156577386536) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 127558314950724) (lf 1499191) (lf 1499191)) (lf 2056427) (lf 3375485)) (node (node (lf 3959660571) (lf 8265105211006091182126) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472861) (lf 127550328602660) (lf 139101174472861) (lf 139101174472861)) (lf 16577880247) (lf 15033720928)) (node (node (lf 417827) (lf 1008923971792142422) (lf 417827) (lf 417827)) (lf 8929206034056095482002) (lf 1958079) (lf 9150449830861283524624))) (node (node (node (lf 756683911430455428) (lf 9298167903037351002136) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384971431) (lf 1098983323579875366) (lf 131403384971431) (lf 131403384971431)) (lf 1990887) (lf 3178821)) (node (node (lf 86321931657363) (lf 100067101294636) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772715033) (lf 127556167467088) (lf 31339772715033) (lf 31339772715033)) (lf 16040943791) (lf 10939924496)) (node (node (lf 85837127663781805736280084) (lf 136351656640566) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115624304800) (lf 972870983906426922) (lf 106115624304800) (lf 106115624304800)) (lf 141303956283625) (lf 7084234350616960499728)) (node (node (lf 127005338443943) (lf 105012487815176) (lf 127005338443943) (lf 127005338443943)) (lf 119311441649815) (lf 17249018081) (lf 6862891440528599253016)))) (node (node (node (node (lf 1335431) (lf 7084324427007554584600) (lf 1335431) (lf 1335431)) (node (lf 3825541157) (lf 122605479362580) (lf 3825541157) (lf 3825541157)) (lf 1794139) (lf 3424537)) (node (node (lf 1417361) (lf 123155772080156) (lf 1417361) (lf 1417361)) (node (lf 4362444817) (lf 12818350136) (lf 4362444817) (lf 4362444817)) (lf 7047274535) (lf 3318163)) (node (node (lf 14429642899) (lf 9150512896649229615148) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 972852292208590856) (lf 138001260109995) (lf 138001260109995)) (lf 16309182643) (lf 864783498371137576)) (node (node (lf 1826967) (lf 9150548936441364922432) (lf 1826967) (lf 1826967)) (node (lf 963883583311200390) (lf 5369315396) (lf 963883583311200390) (lf 963883583311200390)) (lf 16846250171) (lf 6862963493724590800912))) (node (node (node (lf 1220741) (lf 100065759117336) (lf 1220741) (lf 1220741)) (node (lf 15570641032) (lf 12818399268) (lf 15570641032) (lf 15570641032)) (lf 778331) (lf 3326245)) (node (node (lf 13892968591) (lf 7084333443002902364200) (lf 13892968591) (lf 13892968591)) (node (lf 16308986035) (lf 1044940129527726140) (lf 16308986035) (lf 16308986035)) (lf 13282196222757368004648) (lf 3482023)) (node (node (lf 119307280507017) (lf 7084387489496965791790) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559227) (lf 81369229459476) (lf 12953559227) (lf 12953559227)) (lf 2040053) (lf 981891933633462330)) (node (node (lf 10805813393) (lf 138553095848026) (lf 10805813393) (lf 10805813393)) (lf 53331750412305) (lf 2105595) (lf 7084369458605781860368))) (node (node (node (lf 1122313) (lf 117657945423896) (lf 1122313) (lf 1122313)) (node (lf 3020251173) (lf 105014500982822) (lf 3020251173) (lf 3020251173)) (lf 1153045214564909216) (lf 3211577)) (node (node (lf 12013723795) (lf 1008898683024703528) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258023) (lf 122608834707526) (lf 65424633258023) (lf 65424633258023)) (lf 16980467885) (lf 3359103)) (node (node (lf 10537361547) (lf 9150593962542034059310) (lf 10537361547) (lf 10537361547)) (node (lf 9298023808194401632412) (lf 108857020432420) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 2039929) (lf 1008919579315667022)) (node (node (lf 10773096719422698307588) (lf 1135030259722092640) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 16443449493) (lf 8658067569) (lf 119856431841296))) (node (node (node (lf 1138699) (lf 92369446043676) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 122606955561002) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1925283) (lf 3342661)) (node (node (lf 86321931657349) (lf 9150404810258172526636) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524816023593) (lf 122609640112210) (lf 66524816023593) (lf 66524816023593)) (lf 1076488969238724782) (lf 89619862257680)) (node (node (lf 10805813397) (lf 9150593966940080570422) (lf 10805813397) (lf 10805813397)) (node (lf 565315) (lf 1098971775352045610) (lf 565315) (lf 565315)) (lf 1153058410315284712) (lf 684626315713904656)) (node (node (lf 6715398561535624495238) (lf 105012487864328) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9076798001593970114710) (lf 3162371) (lf 8264843990133075312664))))) (node (node (node (node (node (lf 155653) (lf 6420223625954293252120) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 1099000913752653832) (lf 1384489) (lf 1384489)) (lf 66526963769369) (lf 3326211)) (node (node (lf 1400971) (lf 9297933718055750565916) (lf 1400971) (lf 1400971)) (node (lf 3154485265) (lf 105015306289202) (lf 3154485265) (lf 3154485265)) (lf 7852597349) (lf 3244363)) (node (node (lf 1286293) (lf 8043645201829859950636) (lf 1286293) (lf 1286293)) (node (lf 11511308769138242289688) (lf 127558314950748) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 8255348851) (lf 10200834072)) (node (node (lf 1319067) (lf 136351925076026) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 5369266232) (lf 1728707) (lf 1728707)) (lf 2056315) (lf 85771570872336))) (node (node (node (lf 1335443) (lf 8264916047727113371672) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 105014769303588) (lf 57727112224777) (lf 57727112224777)) (lf 104576584825608357357961242) (lf 3522845)) (node (node (lf 1171471) (lf 1008892085954936860) (lf 1171471) (lf 1171471)) (node (lf 7583637521) (lf 122609640030264) (lf 7583637521) (lf 7583637521)) (lf 15638257831) (lf 3490145)) (node (node (lf 1253401) (lf 9298140892434703007788) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 74772159856648) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1675407238955417700) (lf 11544059948)) (node (node (lf 2214830105) (lf 119860592590926) (lf 2214830105) (lf 2214830105)) (node (lf 12175328513094792527882) (lf 134148203872324) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 68727329235005) (lf 9150359758868735950864))) (node (node (node (lf 4765048839) (lf 9297978751853001097240) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 118760074313764) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1827031) (lf 3162411)) (node (node (lf 9731956873) (lf 100066832859176) (lf 9731956873) (lf 9731956873)) (node (lf 16443138197) (lf 12818448452) (lf 16443138197) (lf 16443138197)) (lf 128108541542568) (lf 3252619)) (node (node (lf 720660063086346376) (lf 9150449847353957941294) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16980091067) (lf 972858889278717972) (lf 16980091067) (lf 16980091067)) (lf 8121147447) (lf 13087801408)) (node (node (lf 12953329809) (lf 16912449648) (lf 12953329809) (lf 12953329809)) (lf 12470512453668770955282) (lf 2056439) (lf 7084387473004291375120))) (node (node (node (lf 92919001325703) (lf 138548666662936) (lf 92919001325703) (lf 92919001325703)) (node (lf 12684992683) (lf 1004411579695415334) (lf 12684992683) (lf 12684992683)) (lf 106994141370981130044981282) (lf 3522875)) (node (node (lf 7748434236364146507923) (lf 95669054717996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161190) (lf 1099000917913403462) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 2072749) (lf 3539327)) (node (node (lf 14698111115) (lf 837769593765707830) (lf 14698111115) (lf 14698111115)) (node (lf 1581247) (lf 1044953867785797668) (lf 1581247) (lf 1581247)) (lf 66528305946681) (lf 123156241973344)) (node (node (lf 1368103) (lf 1004384089891045384) (lf 1368103) (lf 1368103)) (lf 16376332436) (lf 8658034753) (lf 8265105194513416765456)))) (node (node (node (node (lf 1106053) (lf 8043537104443686584344) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 1004393986301149204) (lf 57727112241189) (lf 57727112241189)) (lf 123709622509721) (lf 3293449)) (node (node (lf 1187979) (lf 7084369465202851627036) (lf 1187979) (lf 1187979)) (node (lf 7583686697) (lf 1004411580500721714) (lf 7583686697) (lf 7583686697)) (lf 7852564517) (lf 3227987)) (node (node (lf 5838675991) (lf 113261241024556) (lf 5838675991) (lf 5838675991)) (node (lf 67623924949035) (lf 666607514057605128) (lf 67623924949035) (lf 67623924949035)) (lf 8255332403) (lf 1008913529116033048)) (node (node (lf 1826977) (lf 117660629778496) (lf 1826977) (lf 1826977)) (node (lf 1459221259480481796) (lf 134148203872312) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8255135803) (lf 6715371526736136437776))) (node (node (node (lf 2483101701) (lf 7084333434206809341976) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 14965735460) (lf 57728185999369) (lf 57728185999369)) (lf 137453853434010) (lf 3490079)) (node (node (lf 5301985295) (lf 94569274638376) (lf 5301985295) (lf 5301985295)) (node (lf 11289920815357227327522) (lf 134153237332024) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 16577781927) (lf 3342691)) (node (node (lf 48929945329673) (lf 1116987273641852972) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738222026781) (lf 846751502105542664) (lf 35738222026781) (lf 35738222026781)) (lf 16712114419) (lf 1008913530458210348)) (node (node (lf 2214797329) (lf 119861129461846) (lf 2214797329) (lf 2214797329)) (node (lf 100949364644900102929465358) (lf 1099005860212703312) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980599029) (lf 7084333429808762830864))) (node (node (node (lf 13355786375) (lf 7896071238244798824472) (lf 13355786375) (lf 13355786375)) (node (lf 102816082649227) (lf 127556167467044) (lf 102816082649227) (lf 102816082649227)) (lf 106390194929471084095537184) (lf 3277107)) (node (node (lf 3422724115) (lf 105564391079976) (lf 3422724115) (lf 3422724115)) (node (lf 16376021140) (lf 12818546756) (lf 16376021140) (lf 16376021140)) (lf 1925227) (lf 3506553)) (node (node (lf 972865490711134344) (lf 11677859886) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16980123837) (lf 93463857414180) (lf 16980123837) (lf 16980123837)) (lf 16712130775) (lf 105564055928896)) (node (node (lf 303139) (lf 1008919573745631310) (lf 303139) (lf 303139)) (lf 14698569875) (lf 2023647) (lf 7600923328666862616592))) (node (node (node (lf 92919001391241) (lf 9298140881439586730008) (lf 92919001391241) (lf 92919001391241)) (node (lf 3154468903) (lf 1004421475300212774) (lf 3154468903) (lf 3154468903)) (lf 1876163) (lf 3440961)) (node (node (lf 1243006692703223812) (lf 9297942734051098345516) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 35737953558569) (lf 122609640030288) (lf 35737953558569) (lf 35737953558569)) (lf 7584210991) (lf 819744752043212816)) (node (node (lf 51131384569877) (lf 9150449851752004452406) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581121) (lf 91264834371622) (lf 1581121) (lf 1581121)) (lf 113643749955258445145505848) (lf 6198790635077291409424)) (node (node (lf 88859811120682653817520134) (lf 860280996443275272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 103367511432038939215151126) (lf 17249050873) (lf 1116971880479064080)))) (node (node (node (node (lf 1597573) (lf 6420241640352802766872) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 122605479165972) (lf 31338833174537) (lf 31338833174537)) (lf 16711884953) (lf 3277077)) (node (node (lf 1187973) (lf 105563585773596) (lf 1187973) (lf 1187973)) (node (lf 4362444841) (lf 122607492628530) (lf 4362444841) (lf 4362444841)) (lf 2007269) (lf 3391835)) (node (node (lf 12282175639) (lf 11543642156) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648923) (lf 74770549080072) (lf 103916399648923) (lf 103916399648923)) (lf 16443662547) (lf 783718705078321192)) (node (node (lf 1826971) (lf 136352327729216) (lf 1826971) (lf 1826971)) (node (lf 12027736550504384708614) (lf 1044938474622844988) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16846315739) (lf 9150341744470226436112))) (node (node (node (lf 4630814725) (lf 783709905562746904) (lf 4630814725) (lf 4630814725)) (node (lf 127554691580040) (lf 14965833764) (lf 127554691580040) (lf 127554691580040)) (lf 68725987057693) (lf 3227941)) (node (node (lf 13892706443) (lf 774711502401011752) (lf 13892706443) (lf 13892706443)) (node (lf 12282388627) (lf 1004411581171810364) (lf 12282388627) (lf 12282388627)) (lf 66528037642281) (lf 3342697)) (node (node (lf 84628054252200188107210760) (lf 7084369475098456277038) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35738221912093) (lf 1044909887320621064) (lf 35738221912093) (lf 35738221912093)) (lf 16980582645) (lf 878304194132918326)) (node (node (lf 6509830161) (lf 123159932829786) (lf 6509830161) (lf 6509830161)) (lf 130856783569038) (lf 16980549821) (lf 9150368766067990708240))) (node (node (node (lf 13355901063) (lf 9150449835259330035736) (lf 13355901063) (lf 13355901063)) (node (lf 8633913990596238000266) (lf 860280998456541222) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 140752589668568) (lf 3424567)) (node (node (lf 10403094675) (lf 11275206696) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 134153237332036) (lf 31339772796967) (lf 31339772796967)) (lf 1925291) (lf 3391869)) (node (node (lf 6107144219) (lf 9150548926545760272430) (lf 6107144219) (lf 6107144219)) (node (lf 12684992669) (lf 103359462211620) (lf 12684992669) (lf 12684992669)) (lf 16577781975) (lf 1335408)) (node (node (lf 1368227) (lf 1117010363386036310) (lf 1368227) (lf 1368227)) (lf 16443449555) (lf 9445859000902036996286) (lf 9298023783451228373008))) (node (node (node (lf 756688309476966532) (lf 1116976278525575192) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403384971407) (lf 1099000915765919782) (lf 131403384971407) (lf 131403384971407)) (lf 1892547) (lf 3195205)) (node (node (lf 10268876947) (lf 7600878308063751618604) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136297) (lf 127558314950736) (lf 66524279136297) (lf 66524279136297)) (lf 16040911055) (lf 13087408144)) (node (node (lf 10478164998020239958042) (lf 138550679928886) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 140750441922748) (lf 846770193803214890) (lf 140750441922748) (lf 140750441922748)) (lf 136905641238745) (lf 83572547584016)) (node (node (lf 127005875314855) (lf 122604673859592) (lf 127005875314855) (lf 127005875314855)) (lf 9076798002144061571270) (lf 17249018049) (lf 85772107743256)))) (node (node (node (node (lf 1597575) (lf 94568200896536) (lf 1597575) (lf 1597575)) (node (lf 2751766537) (lf 1044957719029415956) (lf 2751766537) (lf 2751766537)) (lf 51133398278219) (lf 3490073)) (node (node (lf 11611119749) (lf 10469900316) (lf 11611119749) (lf 11611119749)) (node (lf 7583834157) (lf 14965833784) (lf 7583834157) (lf 7583834157)) (lf 6912794663) (lf 3375457)) (node (node (lf 12282159239) (lf 8265105209906579554348) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109979) (lf 1044909887320260616) (lf 138001260109979) (lf 138001260109979)) (lf 9224480056519836713138) (lf 11275624488)) (node (node (lf 1564815) (lf 9150593972437638709312) (lf 1564815) (lf 1564815)) (node (lf 1035941177349128326) (lf 115454224498756) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16846119099) (lf 7084324422609508073488))) (node (node (node (lf 1105927) (lf 8043600154838469885976) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 14965882916) (lf 1400875) (lf 1400875)) (lf 778327) (lf 3162407)) (node (node (lf 7600842263877932630150) (lf 95668786282536) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16308920467) (lf 108864469516356) (lf 16308920467) (lf 16308920467)) (lf 136904835915945) (lf 3178869)) (node (node (lf 88520954912905) (lf 102266258800686) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115557187757) (lf 972858889278357524) (lf 106115557187757) (lf 106115557187757)) (lf 16980549861) (lf 1008913531397734458)) (node (node (lf 12953329821) (lf 15033303136) (lf 12953329821) (lf 12953329821)) (lf 62127843434513) (lf 2105591) (lf 100065222246416))) (node (node (node (lf 9740061023700435124228) (lf 119856968712216) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4094009387) (lf 122606687027238) (lf 4094009387) (lf 4094009387)) (lf 843877) (lf 3277113)) (node (node (lf 14161207443) (lf 1116985074618597416) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1004418178912763974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1925293) (lf 3383707)) (node (node (lf 12550643867) (lf 1116988373153480750) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 118753162035236) (lf 532543) (lf 532543)) (lf 66528440393833) (lf 113260637323342)) (node (node (lf 10773348923201055662114) (lf 1135043453861691504) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 16376332498) (lf 8658067553) (lf 123154966773776))) (node (node (node (lf 2885804043) (lf 6420241642551826022428) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664227982) (lf 1004411579963850794) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1990851) (lf 3162439)) (node (node (lf 10537345173) (lf 7084387488397454164012) (lf 10537345173) (lf 10537345173)) (node (lf 66524816023577) (lf 1044957723190165586) (lf 66524816023577) (lf 66524816023577)) (lf 7584161873) (lf 1134996725959720976)) (node (node (lf 12684894365) (lf 1135007169977909302) (lf 12684894365) (lf 12684894365)) (node (lf 581699) (lf 846774591849726002) (lf 581699) (lf 581699)) (lf 1153058410315284696) (lf 9150269686876188377104)) (node (node (lf 8486322024707362447522) (lf 105012487913480) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1777753) (lf 3187075) (lf 702645112269930520))))) (node (node (node (node (node (lf 286725) (lf 6715371531134182948888) (lf 286725) (lf 286725)) (node (lf 2751782949) (lf 105013292859412) (lf 2751782949) (lf 2751782949)) (lf 15101272279) (lf 3178761)) (node (node (lf 11476787339) (lf 7084333436405832597532) (lf 11476787339) (lf 11476787339)) (node (lf 7583686701) (lf 122607492333618) (lf 7583686701) (lf 7583686701)) (lf 7047258181) (lf 3359055)) (node (node (lf 1220741) (lf 864785693971841068) (lf 1220741) (lf 1220741)) (node (lf 1531963) (lf 134155384815708) (lf 1531963) (lf 1531963)) (lf 7852679251) (lf 981874339165716504)) (node (node (lf 1319063) (lf 138550948364346) (lf 1319063) (lf 1319063)) (node (lf 178127595151426) (lf 118753161936952) (lf 178127595151426) (lf 178127595151426)) (lf 8389615723) (lf 702640714223419408))) (node (node (node (lf 1597587) (lf 774702706307989528) (lf 1597587) (lf 1597587)) (node (lf 3825541129) (lf 105015306240036) (lf 3825541129) (lf 3825541129)) (lf 137453853434066) (lf 3359007)) (node (node (lf 5301739535) (lf 6420241649148895789096) (lf 5301739535) (lf 5301739535)) (node (lf 7583834129) (lf 118760074313784) (lf 7583834129) (lf 7583834129)) (lf 16040911047) (lf 3514795)) (node (node (lf 31337759301653) (lf 1008900882047959084) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227823600260169882) (lf 972852292208754696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1675407239156768868) (lf 11543273516)) (node (node (lf 2214830097) (lf 123159127523406) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519691862294538) (lf 1044953867785797712) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 14020102025499227619388) (lf 9297933711458680799248))) (node (node (node (lf 9597689991) (lf 102264782405656) (lf 9597689991) (lf 9597689991)) (node (lf 102816082665643) (lf 122610042732580) (lf 102816082665643) (lf 102816082665643)) (lf 1827023) (lf 3244337)) (node (node (lf 10805715081) (lf 819747498674798632) (lf 10805715081) (lf 10805715081)) (node (lf 16443220117) (lf 14965932100) (lf 16443220117) (lf 16443220117)) (lf 1117020816129425576) (lf 3375481)) (node (node (lf 7969714099905612644488) (lf 9298023799943902789678) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 139100906021037) (lf 91263223513124) (lf 139100906021037) (lf 139100906021037)) (lf 7986667575) (lf 927848738507571264)) (node (node (lf 15100813457) (lf 138555109113976) (lf 15100813457) (lf 15100813457)) (lf 14698602707) (lf 2056431) (lf 102264245534736))) (node (node (node (lf 84122371432581) (lf 963853890657894424) (lf 84122371432581) (lf 84122371432581)) (node (lf 1417387) (lf 105014501130278) (lf 1417387) (lf 1417387)) (lf 1892581) (lf 3350935)) (node (node (lf 1220629) (lf 8264925065921484406828) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161174) (lf 14966030410) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 138554170441900) (lf 734172510832263184)) (node (node (lf 14698373275) (lf 9150422830154240180278) (lf 14698373275) (lf 14698373275)) (node (lf 1564859) (lf 972868784883171366) (lf 1564859) (lf 1564859)) (lf 66527500640313) (lf 123158389456992)) (node (node (lf 88858040197222780681601030) (lf 105012487553032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1761367) (lf 8657969249) (lf 9150548910053085855760)))) (node (node (node (node (lf 1138821) (lf 8264898033328603856920) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 1004400583371014164) (lf 3825541159) (lf 3825541159)) (lf 136903762043033) (lf 3326217)) (node (node (lf 11611119755) (lf 100066027552796) (lf 11611119755) (lf 11611119755)) (node (lf 4362461201) (lf 105015306485810) (lf 4362461201) (lf 4362461201)) (lf 6778560549) (lf 3293523)) (node (node (lf 5838921751) (lf 117659287601196) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 6272559592575707807752) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7718199347) (lf 13087506460)) (node (node (lf 1269911) (lf 119859653066816) (lf 1269911) (lf 1269911)) (node (lf 1459221259480481796) (lf 1044953867785797688) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16980599027) (lf 7084306408210998558736))) (node (node (node (lf 4630585349) (lf 95667712540696) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402121) (lf 105015977410596) (lf 128104447402121) (lf 128104447402121)) (lf 68725987057755) (lf 3522847)) (node (node (lf 11745239183) (lf 7600833269868454576168) (lf 11745239183) (lf 11745239183)) (node (lf 11289920813158002606098) (lf 134155384815672) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 15503777959) (lf 3178857)) (node (node (lf 48932092846101) (lf 1135001672419770412) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723839311931) (lf 74772159954952) (lf 68723839311931) (lf 68723839311931)) (lf 16980549875) (lf 94568939651116)) (node (node (lf 4362346521) (lf 123159664394326) (lf 4362346521) (lf 4362346521)) (lf 100949364644900102929432590) (lf 16980598973) (lf 95667175669776))) (node (node (node (lf 11208351879) (lf 8043645190834743672856) (lf 11208351879) (lf 11208351879)) (node (lf 6862972516324592599178) (lf 127558314950692) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 106390194929471084095471648) (lf 3309875)) (node (node (lf 5570207763) (lf 864783494948585512) (lf 5570207763) (lf 5570207763)) (node (lf 134153036513428) (lf 14966030404) (lf 134153036513428) (lf 134153036513428)) (lf 7181262891) (lf 3187075)) (node (node (lf 972865490711117960) (lf 136351119769646) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115557073053) (lf 5369167908) (lf 106115557073053) (lf 106115557073053)) (lf 16712130743) (lf 107215269527616)) (node (node (lf 319523) (lf 8265123247394833252438) (lf 319523) (lf 319523)) (lf 133605361377491) (lf 2023615) (lf 8265006115321614434320))) (node (node (node (lf 6198790635083801870468) (lf 1008889886931681304) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154468879) (lf 105014501277734) (lf 3154468879) (lf 3154468879)) (lf 1876131) (lf 3506497)) (node (node (lf 1243008891726479364) (lf 6863008545114027376684) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 35737953558553) (lf 122610042732624) (lf 35737953558553) (lf 35737953558553)) (lf 7449731119) (lf 837759150552727568)) (node (node (lf 10478020867438799962132) (lf 123157516910646) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362575929) (lf 91265639776294) (lf 4362575929) (lf 4362575929)) (lf 136905775554793) (lf 6346364587667236257808)) (node (node (lf 100617059377319) (lf 1004400582565707784) (lf 100617059377319) (lf 100617059377319)) (lf 103367511432038939215052822) (lf 17249050849) (lf 1134986279256981520)))) (node (node (node (node (lf 1138823) (lf 6715389545532692463640) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 1004411578487455764) (lf 57728185999399) (lf 57728185999399)) (lf 136904298930329) (lf 3293461)) (node (node (lf 11611119761) (lf 113260167282716) (lf 11611119761) (lf 11611119761)) (node (lf 3020234769) (lf 1044957721042681906) (lf 3020234769) (lf 3020234769)) (lf 1892455) (lf 3440987)) (node (node (lf 14429659287) (lf 136350985551916) (lf 14429659287) (lf 14429659287)) (node (lf 103916399583387) (lf 846751500763168776) (lf 103916399583387) (lf 103916399583387)) (lf 16443662515) (lf 819747502097350696)) (node (node (lf 1237135) (lf 138551351017536) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 1044938474622943292) (lf 127008023109831) (lf 127008023109831)) (lf 16846315707) (lf 6420241635954756255760))) (node (node (node (lf 1122437) (lf 9150368770466037219352) (lf 1122437) (lf 1122437)) (node (lf 127554691580040) (lf 108864469516324) (lf 127554691580040) (lf 127554691580040)) (lf 1826911) (lf 3260709)) (node (node (lf 11745222791) (lf 9297933724652820332584) (lf 11745222791) (lf 11745222791)) (node (lf 16308953267) (lf 1004418178241675324) (lf 16308953267) (lf 16308953267)) (lf 108807751488355205487820840) (lf 3285391)) (node (node (lf 84122774184073) (lf 100067235512366) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723839311901) (lf 8560262102494514708488) (lf 68723839311901) (lf 68723839311901)) (lf 16980582645) (lf 1008913531129298998)) (node (node (lf 6510092321) (lf 14630649946) (lf 6510092321) (lf 6510092321)) (lf 1071978770998018190) (lf 1153060609606975676) (lf 9297942718657935556624))) (node (node (node (lf 13356032135) (lf 9298023787849274884120) (lf 13356032135) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 860285396503117862) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 123709958062240) (lf 3506487)) (node (node (lf 12013707411) (lf 136350717116456) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796951) (lf 134155384815684) (lf 31339772796951) (lf 31339772796951)) (lf 16846250155) (lf 3416479)) (node (node (lf 6107389979) (lf 8265123225404600696878) (lf 6107389979) (lf 6107389979)) (node (lf 16980091053) (lf 1044938474622779428) (lf 16980091053) (lf 16980091053)) (lf 16577781943) (lf 1597552)) (node (node (lf 1400995) (lf 9150593986731289870426) (lf 1400995) (lf 1400995)) (lf 14564352149) (lf 2105473) (lf 113259361976336))) (node (node (node (lf 756688309946753158) (lf 1134990677303492632) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 855780147877691534) (lf 860290894329774122) (lf 855780147877691534) (lf 855780147877691534)) (lf 1892515) (lf 3260741)) (node (node (lf 10268876947) (lf 7896026213243641315372) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136281) (lf 134153237332048) (lf 66524279136281) (lf 66524279136281)) (lf 16040911023) (lf 927831143100301328)) (node (node (lf 10537361557) (lf 927841586313281590) (lf 10537361557) (lf 10537361557)) (node (lf 1153027620231151776) (lf 93463857627178) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 141303956185305) (lf 7895891089861657165840)) (node (node (lf 100617059360903) (lf 891817738707189768) (lf 100617059360903) (lf 100617059360903)) (lf 9076798002144061571222) (lf 17248821441) (lf 7600761203478323494936)))) (node (node (node (node (lf 1204363) (lf 7600833261072361553944) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 1099000914557960212) (lf 7046766629) (lf 7046766629)) (lf 67626072694859) (lf 3375389)) (node (node (lf 1417349) (lf 136349911810076) (lf 1417349) (lf 1417349)) (node (lf 7583670289) (lf 122608834625592) (lf 7583670289) (lf 7583670289)) (lf 16040927463) (lf 3408225)) (node (node (lf 14429642887) (lf 9150548925446248644652) (lf 14429642887) (lf 14429642887)) (node (lf 7010609527555859234970) (lf 747672308692598792) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 2007157) (lf 1008913530189774888)) (node (node (lf 1826959) (lf 1116998268758130752) (lf 1826959) (lf 1826959)) (node (lf 1035945575395639430) (lf 118753162035268) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2072701) (lf 94567664025616))) (node (node (node (lf 2617319431) (lf 8264961083723387158552) (lf 2617319431) (lf 2617319431)) (node (lf 32438747504683) (lf 12818448420) (lf 32438747504683) (lf 32438747504683)) (lf 778319) (lf 3211559)) (node (node (lf 1187857) (lf 783718701655769128) (lf 1187857) (lf 1187857)) (node (lf 8929061901273685835922) (lf 122608834625604) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 136904835899561) (lf 3277173)) (node (node (lf 119307817394325) (lf 837765195719196718) (lf 119307817394325) (lf 119307817394325)) (node (lf 139101174472891) (lf 765693304271880212) (lf 139101174472891) (lf 139101174472891)) (lf 2072821) (lf 107214866874426)) (node (node (lf 10805780625) (lf 136354475212896) (lf 10805780625) (lf 10805780625)) (lf 62128917192721) (lf 2105583) (lf 7600878292670588829712))) (node (node (node (lf 9740061028098481635332) (lf 123155503644696) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538124898341) (lf 860290894061338662) (lf 33538124898341) (lf 33538124898341)) (lf 942181) (lf 3359035)) (node (node (lf 12013756563) (lf 6715398563727063498796) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 1004421477447696454) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 2072805) (lf 3408255)) (node (node (lf 12550627475) (lf 1135002771931398190) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 6174670884) (lf 516155) (lf 516155)) (lf 66528440393785) (lf 113262784806990)) (node (node (lf 88255274378863047984037892) (lf 122609640030271) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14497235092) (lf 8658067521) (lf 9664593936))) (node (node (node (lf 5033517067) (lf 94568469331996) (lf 5033517067) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 105014769713194) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1990819) (lf 3293511)) (node (node (lf 10268876933) (lf 102266124582956) (lf 10268876933) (lf 10268876933)) (node (lf 66524279021593) (lf 1098993770618060882) (lf 66524279021593) (lf 66524279021593)) (lf 13577380161132323209296) (lf 756694357796782104)) (node (node (lf 12684861589) (lf 105565599039546) (lf 12684861589) (lf 12684861589)) (node (lf 614467) (lf 97861904138290) (lf 614467) (lf 614467)) (lf 1121531563521933528) (lf 9297843639466133225488)) (node (node (lf 8486285992611741450374) (lf 1004421473286946824) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 66526963769431) (lf 3219847) (lf 9150287705672744402968))))) (node (node (node (node (node (lf 548869) (lf 7084306412609045069848) (lf 548869) (lf 548869)) (node (lf 31338833174565) (lf 122605478903828) (lf 31338833174565) (lf 31338833174565)) (lf 16711885015) (lf 3211529)) (node (node (lf 11476885643) (lf 95667980976156) (lf 11476885643) (lf 11476885643)) (node (lf 4362461225) (lf 105015306387506) (lf 4362461225) (lf 4362461225)) (lf 7047258149) (lf 3457359)) (node (node (lf 1237015) (lf 9150449846254446313516) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 1099005865245966440) (lf 33539064487979) (lf 33539064487979)) (lf 7852679219) (lf 981891931351760920)) (node (node (lf 1319055) (lf 1008908578629353530) (lf 1319055) (lf 1319055)) (node (lf 178125514752004) (lf 118753162035256) (lf 178125514752004) (lf 178125514752004)) (lf 8389615707) (lf 6346436645261274316816))) (node (node (node (lf 7158066364012550996100) (lf 9150359763266782461976) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 122607492284452) (lf 7046897705) (lf 7046897705)) (lf 122060489244826) (lf 3408159)) (node (node (lf 5301723147) (lf 6862963506918730334248) (lf 5301723147) (lf 5301723147)) (node (lf 11216124835161132335144) (lf 122610042732600) (lf 11216124835161132335144) (lf 11216124835161132335144)) (lf 16040911015) (lf 3539297)) (node (node (lf 31338296188949) (lf 9150593961442522431532) (lf 31338296188949) (lf 31338296188949)) (node (lf 1548349) (lf 1044909887320424456) (lf 1548349) (lf 1548349)) (lf 139104933028083) (lf 13087637548)) (node (node (lf 4362346525) (lf 13825343566) (lf 4362346525) (lf 4362346525)) (node (lf 44535523139655) (lf 1098997064119550032) (lf 44535523139655) (lf 44535523139655)) (lf 114852675792889672658288700) (lf 6715398548333900709904))) (node (node (node (lf 10134560903) (lf 837753101091291160) (lf 10134560903) (lf 10134560903)) (node (lf 96218878664843) (lf 12818546724) (lf 96218878664843) (lf 96218878664843)) (lf 1843297) (lf 3162419)) (node (node (lf 87970662170760) (lf 9150404808059149271080) (lf 87970662170760) (lf 87970662170760)) (node (lf 12617924756) (lf 122609640030276) (lf 12617924756) (lf 12617924756)) (lf 136355080093864) (lf 3424633)) (node (node (lf 972865490711134356) (lf 113261375242286) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12953559213) (lf 91264834125860) (lf 12953559213) (lf 12953559213)) (lf 16712130803) (lf 1008911880586788928)) (node (node (lf 15101075617) (lf 8265123242996786741326) (lf 15101075617) (lf 15101075617)) (lf 16309215443) (lf 2056415) (lf 837748703044780048))) (node (node (node (lf 92918464454789) (lf 8265123213309972791320) (lf 92918464454789) (lf 92918464454789)) (node (lf 1548461) (lf 945860936248999974) (lf 1548461) (lf 1548461)) (lf 1925349) (lf 3375425)) (node (node (lf 10182728842672787832836) (lf 783720900679024684) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1107989974220062870) (lf 127556167467082) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1957999) (lf 756694357259911184)) (node (node (lf 1286173) (lf 105565330604086) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 1044926379994841126) (lf 1564855) (lf 1564855)) (lf 113643749955258445950943320) (lf 1135030264486920288)) (node (node (lf 88859811120685952419553314) (lf 122604673597448) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 48934106587207) (lf 8657969217) (lf 1008885488885170192)))) (node (node (node (node (lf 1204357) (lf 756688307798474776) (lf 1204357) (lf 1204357)) (node (lf 2751782921) (lf 122605479067668) (lf 2751782921) (lf 2751782921)) (lf 16711950553) (lf 3490065)) (node (node (lf 1417355) (lf 819740901605031964) (lf 1417355) (lf 1417355)) (node (lf 7583834159) (lf 1004418177570586674) (lf 7583834159) (lf 7583834159)) (lf 1908965) (lf 3359063)) (node (node (lf 10268893331) (lf 119858310889516) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 666607517010395144) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16577896691) (lf 981891931620196380)) (node (node (lf 1269903) (lf 123158187999296) (lf 1269903) (lf 1269903)) (node (lf 47834057990151) (lf 891816085010546748) (lf 47834057990151) (lf 47834057990151)) (lf 16980599019) (lf 92368640737296))) (node (node (node (lf 2483200005) (lf 7895990173451506008088) (lf 2483200005) (lf 2483200005)) (node (lf 11342758024) (lf 122608163455012) (lf 11342758024) (lf 11342758024)) (lf 53332555816989) (lf 3178789)) (node (node (lf 13892722831) (lf 8043555127638289121320) (lf 13892722831) (lf 13892722831)) (node (lf 11289920815357025861650) (lf 105015977476156) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1908841) (lf 3211625)) (node (node (lf 48932092846089) (lf 9298276000423524368428) (lf 48932092846089) (lf 48932092846089)) (node (lf 33539064438813) (lf 972852292208951304) (lf 33539064438813) (lf 33539064438813)) (lf 2007283) (lf 11678277678)) (node (node (lf 6509830169) (lf 14362214486) (lf 6509830169) (lf 6509830169)) (lf 130856783569094) (lf 17249050869) (lf 8264925050528321617936))) (node (node (node (lf 13355835527) (lf 8265006119719660945432) (lf 13355835527) (lf 13355835527)) (node (lf 8633913991695816810658) (lf 134153237332004) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 106390194929471083827036192) (lf 3326259)) (node (node (lf 5570453523) (lf 9150449844055423057960) (lf 5570453523) (lf 5570453523)) (node (lf 16376103060) (lf 127556167467076) (lf 16376103060) (lf 16376103060)) (lf 1958123) (lf 3219847)) (node (node (lf 1269787) (lf 138550143057966) (lf 1269787) (lf 1269787)) (node (lf 139101174472877) (lf 118753161838628) (lf 139101174472877) (lf 139101174472877)) (lf 16577880279) (lf 13825761358)) (node (node (lf 352291) (lf 9150566962934502342742) (lf 352291) (lf 352291)) (lf 120410953375891) (lf 1958111) (lf 864770300809052176))) (node (node (node (lf 684626317392527492) (lf 9150593950447406153752) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 96218744414351) (lf 122606687322150) (lf 96218744414351) (lf 96218744414351)) (lf 1925351) (lf 3547567)) (node (node (lf 1243008891927830532) (lf 7084369473998944649260) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 66524816023607) (lf 14966030416) (lf 66524816023607) (lf 66524816023607)) (lf 16040943823) (lf 864780748316999696)) (node (node (lf 10478164982626875818004) (lf 12214730806) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 96718788228421268288241696) (lf 1098969576328790054) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 136905775456473) (lf 6420151563962208682000)) (node (node (lf 96218610196615) (lf 122604673761288) (lf 96218610196615) (lf 96218610196615)) (lf 119311441748167) (lf 17249050817) (lf 6346382606463792283672)))) (node (node (node (node (lf 1204359) (lf 6862963498122637312024) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 122605479264276) (lf 57727112241161) (lf 57727112241161)) (lf 1117015867454570648) (lf 3326229)) (node (node (lf 1286289) (lf 119857237147676) (lf 1286289) (lf 1286289)) (node (lf 7583670313) (lf 1099000916571226162) (lf 7583670313) (lf 7583670313)) (lf 7047274567) (lf 3539291)) (node (node (lf 12282159251) (lf 138550008840236) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 74772159692808) (lf 102816351084699) (lf 102816351084699)) (lf 16846315699) (lf 878304193193394216)) (node (node (lf 1564823) (lf 8265105220901695832128) (lf 1564823) (lf 1564823)) (node (lf 1035945575865442498) (lf 108857020432452) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16846250203) (lf 6715389541134645952528))) (node (node (node (lf 10000343173) (lf 7084369463003828371480) (lf 10000343173) (lf 10000343173)) (node (lf 127554691580040) (lf 122608834625572) (lf 127554691580040) (lf 127554691580040)) (lf 794719) (lf 3309861)) (node (node (lf 13892706439) (lf 6715398561528040243240) (lf 13892706439) (lf 13892706439)) (node (lf 12550824083) (lf 122608163717180) (lf 12550824083) (lf 12550824083)) (lf 13282160193960349040680) (lf 3457393)) (node (node (lf 119307280507029) (lf 819750797209681966) (lf 119307280507029) (lf 119307280507029)) (node (lf 68723570745373) (lf 81367618846740) (lf 68723570745373) (lf 68723570745373)) (lf 16712114405) (lf 927848738104918074)) (node (node (lf 10805813401) (lf 136354072559706) (lf 10805813401) (lf 10805813401)) (lf 62128917192783) (lf 115457138689183988937637950) (lf 6863008529720864587792))) (node (node (node (lf 7305658333200028598407) (lf 113259898847256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417261) (lf 1004400584578973734) (lf 1417261) (lf 1417261)) (lf 140752589668512) (lf 3522871)) (node (node (lf 14161191059) (lf 138549740404776) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 122608834658374) (lf 30239992635415) (lf 30239992635415)) (lf 2072811) (lf 3539325)) (node (node (lf 10537361555) (lf 1008901981559586862) (lf 10537361555) (lf 10537361555)) (node (lf 16980091037) (lf 5369266212) (lf 16980091037) (lf 16980091037)) (lf 16577650871) (lf 1008919577168183374)) (node (node (lf 1466531) (lf 1117015860944175200) (lf 1466531) (lf 1466531)) (lf 16443400341) (lf 8658067577) (lf 117657408552976))) (node (node (node (lf 756688309946753156) (lf 9298275989428408090648) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1071961176664260774) (lf 105014769516586) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1990891) (lf 3293509)) (node (node (lf 1220755) (lf 8043600165833586163756) (lf 1220755) (lf 1220755)) (node (lf 35737953443865) (lf 1004421478253002834) (lf 35737953443865) (lf 35737953443865)) (lf 16040714415) (lf 1008895936393117712)) (node (node (lf 12684861595) (lf 1008906379606097974) (lf 12684861595) (lf 12684861595)) (node (lf 140750441922720) (lf 93464663031850) (lf 140750441922720) (lf 140750441922720)) (lf 9445854497302812360920) (lf 8264825971336519286800)) (node (node (lf 127005875364007) (lf 1004411577682149384) (lf 127005875364007) (lf 127005875364007)) (lf 9076798002144061472918) (lf 1157563659344150720) (lf 8043483061248158040088)))) (node (node (node (node (lf 1335435) (lf 7895981166252251250712) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 105014500835364) (lf 31338833158153) (lf 31338833158153)) (lf 67626072629275) (lf 3391773)) (node (node (lf 1417373) (lf 138548935098396) (lf 1417373) (lf 1417373)) (node (lf 4362412049) (lf 14965882936) (lf 4362412049) (lf 4362412049)) (lf 16577798375) (lf 3440993)) (node (node (lf 14429905047) (lf 8265123224305089069100) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029098) (lf 8560036922513145774088) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 13724936103172250681444) (lf 92369916395560)) (node (node (lf 8191210140627507527822) (lf 1135012667536048192) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 6174670916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 68727732084797) (lf 8264916043329066860560))) (node (node (node (lf 4764803079) (lf 819738702581776408) (lf 4764803079) (lf 4764803079)) (node (lf 25841543503883) (lf 115461539381284) (lf 25841543503883) (lf 25841543503883)) (lf 1843423) (lf 3260711)) (node (node (lf 5435957257) (lf 9150368779262130241576) (lf 5435957257) (lf 5435957257)) (node (lf 12685041813) (lf 12818399300) (lf 12685041813) (lf 12685041813)) (lf 136355080093924) (lf 3309941)) (node (node (lf 119307280490633) (lf 105564793733166) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685107373) (lf 81369229623316) (lf 12685107373) (lf 12685107373)) (lf 2007269) (lf 1135014320964337722)) (node (node (lf 12953329817) (lf 138553498501216) (lf 12953329817) (lf 12953329817)) (lf 1728595) (lf 2105567) (lf 819734304535265296))) (node (node (node (lf 84122371432583) (lf 10201464856) (lf 84122371432583) (lf 84122371432583)) (node (lf 4094009381) (lf 105014501081126) (lf 4094009381) (lf 4094009381)) (lf 827459) (lf 3391803)) (node (node (lf 14161240211) (lf 6862972516317008347180) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730988573316399126) (lf 122608834805830) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 16980418733) (lf 3473791)) (node (node (lf 14698111123) (lf 7084387493895012302902) (lf 14698111123) (lf 14698111123)) (node (lf 516151) (lf 127550328799268) (lf 516151) (lf 516151)) (lf 66528306077785) (lf 1008926176385433690)) (node (node (lf 10773348921001831055364) (lf 127558314950719) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 134154915823764) (lf 8658034801) (lf 136349106503696))) (node (node (node (lf 1171595) (lf 8043555121041219354652) (lf 1171595) (lf 1171595)) (node (lf 3154485289) (lf 122606955757610) (lf 3154485289) (lf 3154485289)) (lf 8929278100447367282850) (lf 3342663)) (node (node (lf 10268876933) (lf 9150422824656682041388) (lf 10268876933) (lf 10268876933)) (node (lf 11511056563710617518104) (lf 1044957723592818776) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 1990771) (lf 878304192119652376)) (node (node (lf 846764701413228692) (lf 123157785346106) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 680003) (lf 945853783786258482) (lf 680003) (lf 680003)) (lf 1153058410315186392) (lf 6420169578360718196752)) (node (node (lf 8486322021408760414342) (lf 122604674056200) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 53332287348761) (lf 3285391) (lf 9297861658262689251352))))))
set_option maxRecDepth 524288 in
private def p19824 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ee01a817a8d4b00c45f046998bd62f8a0ecc1cb03b1113621b844c87270dec1c942dd86be0b720f5c1cd03d5079e0e681e683d307340f441e5839a07921d1c37d07450b7e1af82de83bf072c0ef41db8396076a0f0c1cb03c10abe0e882ae85570744155466f86b62eb21b7c35b06dd1996018838687830dfc1e0439186f60e42210c43908410eae21e83aa8c5319bc31446638cde198a32bc66f0cad060635281808c431a94310460f8d4a183a30dc6a50c35002633280088c73199431c460d8cca1832327c6650c9d1a3634c868c8d6f1ae435b46878d721a1a348c6c90d211af636a86d28cbf1b5432f462d8db618b2301c6db0c051a3e36d868e8d0b1b6c342465d8db61972328c6db0ca11ad635a86bc8cb71ad432d46458d86191232cc6cf0cb1118e36684628bf31b342fc46898d9a1a222dbc6df0b6d1b6637185b68d571b742db46a98dc216da316c6d90b6d118e35484628c571aac23141818c560602314c62d0301189631481808c0718940c040098c0600222fcc5f900110c361ae830c861f0d7418744238872108a1f5c43b07d50fb621d83ec875b10f41d643a586fa0e921e1c37f0785112e21b844a985306d4614431f86ca0c7a1bbc1c706ed309e0e98c26981f110c6074c2186ca3082600c1b31801090e266824297ef14645fb4bcd86f22f320aac35d02a92f761bd8bdc84ef0da413b427d86d209f2126c1d5049909460ea8250849f07541274425888210921d8c44507610ebe22283ae876b11141da42e386ce0b8a173c36705cd0ba61b382e8864b0d94192431d86ca0c720ffc1d303fd07ee0e981fa8403074c100425383aa094a5d9c08517650f461c183d083f3074c0fc439d87020e721fcc44307f10fde22183f687eb110c1fa42e186ce0b82172c36705c90af60eb82bc84ab075412a439b87020e6a1cbc381072d0e661c0839887e7110c1f9437386c60dca1b8c36306e110a62208428884f1104213442b888210aa22ac43f08a9114e21f845288af10fc22b439f87020e7a1a8c1bb06a12f2e2218bca97a30d9c5e84c37855a2ff40764c35818e01340fe4c33826230c634f86198d92186213cc1f903fe129c13c4c0b98160e32329c6c90ca530be0de80c6985b14841c686bf8cee1afa1cfc055095a0e7a2c6c1d70b22163415e4c2b816a02c40134c29886e17a4225496b852a0a5c3e748cf891e1312311c66f0c4523060de8142863f164418f444f886e113a41bc36702260b82403c69f0d8f1b2436342f385e620dc40382ef100920de17d82f511810bce17e82f305f220da463c4a309810e2e323867085e30de401880eb18160e2a175c2f105d50c861b2832085e30bc417b82ed118d0bc646782f112d520460c5819902850bae420881105d6214a613c04903fd309625584a70ba50ab60e882ac984706dc0a149438522250a610c59106411ac6358860b8d32182a60fc037027e01ca60ec38109420e6a60dc1d3094607ea191c365064530661b28591064509ee1b4827a982f0d8c0dd8370982b121425c4c1384ee304627a84f108fd2dc620083ff13790dde2fa8376967b12141c54b2196422cf40958b70981f04541fa4243839e01f412146778d3219da606c183031a052a30ac6990c29302e33c86178cca185a5dcc4ad1771302624784a30b1d301e2fa81c706e90d461a88c058bde0dd2601c5dd06dd300621b85e5077a11325ffc6430c5d2ff6323861097f7163c2f585d297f30e042228443073d2fb60e28bec829b17d40a6424180fa0902323c6cd0c8d116614582a10f55053621f81c708b105260a4818502992fde07083d085b70d7c16d45818b0219ca1c4c02d07112fd62218119004e055c0cf416f886e11340b78bf38d3a187e36a861e97e304540a54bc588062f122c7c58f0b1a11fa5f7c1c317db02b406341fd83a607f25dcc1d317712fae1b185f306ed2fa61b183768767111405c83b297cf19b4351c6a50d452f9601c80d1004d05562c5815506192f8e29985b497c3032c0764bdf890e077a5eec49b00860e4a303c6310b031b3c30344818902123c5c6457d8b0216ec2be4bdb8396088c0ef4bd984522c925e9c22303b90e161bc8384890312045c24601843a2d3a240cb4f0066072c240838d0cee180431b8bd297af072c12e81e0871b0de41c64bd5837e051a0bac0a102ea05e40cf417b82f603140504bd3843a077a2ffc5ff0d7a148a5e8c557023e0b925e7c13b026a067a5e6c48900620e325e5c557023e0fd2349c6350c271ad4309462783021a4c36a8626979315b42b885d2978f061c0c2827b0b920b9a5e2c35f0212150c16e856b1787194436d86c480ef020c050407580ee002c03a46af887e1162069c56f0aea174a002c00500061aba068c0d301a2067a1d9c4f707652f061b482788d5f141c1564681888a0eca33ec6990cf919ee36686808bf717ec33d46438d9a190a345c115033d001e0038001092e0e422fec5fd0d5d192e2ff864a8d071a0c361868a8c7b18f43678648977f1b3c31e427586d209d25dec5df0ad118ee366863a8233046408e80268237046c08b802697770444087802686eb0d8c1ba4bb980aa07fa5dbc65d0db61b425dac06100ce009a5d9c1d304de093228fc4830ac2147a0eec1cb03b92ec62e085bf009a01440cf4baf851e0a943d9438786f20e1a5d6c1b506dd) (ReplayFast.packedGroup 6 0x33960178129043e3392695c3d90afd34a6094805c9a4f020c12a4d2594aa0d9c1b48495092e080402489f49a4719e431c86b89a3b00ac35c4d1b8c5e076a689cc75096d312e015802914091956625865494e3100c4e64a5989062962532c48718ee1ae24eac3ff13a9297e24581de8fc7100420187e28fcb1f943bd83ff0fd1181e30381dc815710f4055818094bb032c6894a598a0e346a52ac36706d2287e25680550401282623780150401090e52f8a1f0066123468e8a0904860e3433c86750c721ad40ef81e114ca29741628a5914e20be452a85209a2f12340198d169a43012c1ce4d1f80fa13341d24d1d943e00bc1218a5f091a347431b81e10526077a68eca1f091a00bc5364d1b8abe148268bcbf503c129b633b838c94a70d9c1b4836312660bd44154243943e294c50f8243091a297a533c26706b1090e50f8243005e078431b86770486287c0178a6c94ab141c5338a549a030d941b380e181c2146415e4a6786ca0d9c27f8505057a038453342439412287c1218a5384ae345412c8a528487345c12182c514e2287c24581e10c6e19dc536c38d14bd090e50f8a5d14ca090c52a82c314e2122c68b81e10c6a1ad45368d009a2f287c0198a5e94db168c5364d0186ca0d9c06a82bd09fe287c1618a710916148a121ca5d1a02099452e8a65143e294c1838a5f091a00cc0f0862f0c86090a680ca6506ca0d8c47d8d151a01299650f825704ba345a121c24314c9346648382ed11f1345e5298d1586ca0da43454d1381d61a4c35c4d11805e343e075869303bd343624b8c149a1712841ce4d098a1a033c1e04d0783c234162908d038d6a18d2680c30714a533fe283852099fb04040a34cfb86ce0da467cc04903f1335e2008cd699ef0d742c4862c8fab33dc3ea89a507761f6a3eac3bd076e1f5267bc7dd134e0ee44dd4cf580660e1462a81dc99e707540e9827699e316242d44cef8576038c28982ca9907009c6158c8299db00bc0ec4ceb978209ec12481f108fd33a60c38680875706cc05283ab089d339e0df837099cb017430381de8a6717ac299857a97bf176c5ef4ce38be215ea670c06500be009a66fc15119bb16241864cdb83862faa666c337047a319265bc1c3015a333465b4cd9886605ca66bc10b0a820faa66ac1c306e10b36154851d059916de27e86b70b6d333604181c319992c9e593822904362d42593cb27043a2c4a32bc6570d4d334e08d802705660b925f2c08303aa2f924d4c9bd13522702668c3b7113532f617a8cbc988b10cc62242dd85ea04242a182dc999f2174491cb711359220e237846509c921fe43f8923085e220a43fc42d086621fa666c37106720d1c665c4d304a5332610c822716c5331e08f83f88fff10b43ff4cc58b0e3112099c1af0265330e66089b108062162660c3fd07fe218265fc5410ad132f60848c0081bf0d2460b40db81be036c0cf4cbb83862fa265cc00d002a01ca600c5e1035e100c6004cb7978232d62de8be899670d2c602415b86ca056c0cf487790ee10b443449a9876e26a2658c4f7195f02e41da4cad8fbe32b44e04c8f821a323a656c3bd137932ae04184c989a60942263c4c708ca132207fc0b503ea09ea07ac0f501fe009a654c0350141329e1e283f4994b00f40f54c9189ee3242651c275194306541744c9f8b0e16a264ec03700dd1a1e08b82e087570eac34386a09937047c1fb4c99822a0fda5efc44b17be169a64bc1ef18b931162ed8c44992b30ac13d4c938706109a648c0b904f5323e2a282da991b04342a28b3c991716e42de842b1913063c3404c8197d216ec2de8c80990f1b5c0b94c8580720282641c2471781041e1ae865d0c060c3408382a905c931fe0f6827704ea172463f4c8183da09ec63fc19505cd1a3e256805507390cee19d868e980702e46014c7d80b2078c257823698d700dc5e2802698d3063c0634bf598aa0e32347cc6b048a0dd40c1818718d10246347869b089d0226044809117e91af60a886bc82b3055c0ac802698f705740cf46bd86621af2602c1c3180931e62a785d298ef12e463ac5fd0c6131ce2de827a98e319b4625c6a3089d30661228c4b031e3062637c331189d31b621985db089931ae12285b90b7a0c8c0c78c4a98d3312c633c5c5064531960a886bd8b120c3a345c4d3049d19a6221868a81f31af433440f181f203c40134c6388162fc22fac5f5175930062278c3102652f862f28be11801318602c81e30465317e2f68c1298bb09d413d84f104a5316e2468c598066315e1c281df18ab18e433c4c53832a050a604c36f181204ca628c11b05cd313e2c484330bb62f82626c11305c9312e1228bc08daf188c36b4c4982260b9a623c04903f931165f0844c9887128c0fe4c4182ca166c2154c3f815a2f0261ecbe7089930ee0a8817298731afc1c24c13838a115a604c61b0cd9300e27b8bc097c7128c6134be18b522f7e35e869c86ef0d8c1bb4bd781ea051a5e3c1bb17d12f160228047033d2eb60df8be8967b0604354496b891230b2371c48f118d1b862ed86df8866112a36ec6630d4d05d601c817484f3074c13c46db86d2304a0b7c1a902dd1b5617a8bc48da70a4c4b542f3805a2cf2175c2f305d5116615184588d9f074c60446cd86b6300a1c4c3790711090626682408d9306245e346c389162f5a35cc1cb17bd)) (q (ReplayFast.packedGroup 6 0xc4065800705a6083422f8167012a03b468a8611144618ec323826b08c3079c23082ac88bf03941b28363058e0b2c29e8a66854f0ab4536864c83230a9c22f8a4f05860b045148a2d0cfe288c0c8800706ca0da41b1826b06da24e444283310a7a25120c8c189032205fa341c123025201bc4f2445f854e117c33f8a2288bf0a9c518845f0d060d941b382bd0192340451f850507491a0e6808a3f0a0a11dc3e18a2313ea0e965238a3900fa133420d83c30d060e924fac4770f86288c6808a3f0a0a000c6a18a05057e28a4516838d0cea1ad44fa8520949704a417849f98c7607a2360c00706d20d8c360445f854e117c2448a3088bf0a9c680836506ce28c45278515057a0b0c0648a3f08be2812360c25b0d81117e018848508ba117c00381cd06ca0d9c28a82bd002e0b045168a4b0cfe288c4fc86110d120f041f28a3900fa17e40218d0b146927e6076816b148d0a9e00382a7091a122c56982c1058619fc54c8aaf142229dc103802f13f209746768a558c6e1854076816b159519161c686790c7200cc32281de940301bc11749f981922bf2153c2a70c8a31623e5c67717991b0e24784be8c8b081400342a7854e2844322867f14ed19160038205005e191412b81dd0c5e190c3614645800e0da468a8a7704b209ac47142a7854e001c69a8477057e191454c8aaf0f86081c53b825d03b618bc32187c314ee001c361c1cd04d6090455f46c184d60db44704645800e00cc32286c10c7208140ef4645857e34d4234847709fe11c416186450ab21f0c3e585230d8629d42d18a7c8d87156423484710d8612fc55c46c380662fd436149f5800e0db4135810114a51f2e25f8b068f870d941b48d268c8b00cc0038645040e315a322cd3509fe0aa429087ca896b158429042a7896a0a9a319c4ff0a4112d60198007041627aa153c00704160a9c35c81db005e095c5088d15057e34da153c62f0c6618c431d86450bfa001c24c820b0cfe29dc3e184b5000e1264105825904d60a9c0f382ef15311f0e27d8ac28d6709ac53b467f86ca0da42698d2687471acc31c81da8487125c4fd40078cfe001c3e18487048629541d189f51576125c4fc89f119f6080c0ee86310bfa2b0c4fdc4fb096d27e63e1824314aa2aec24b8007090e088c01f81dd0c5e18dc31885fb0c1617f41c8805b096e0eec56149f5874619fc00387c3090e2fd400387c3090e07821d1c67f048628041d18cfb0406001c3e1848713d7348c1c643a38cfe280412182571412001c3e1848714aa0e34338867b150227d44f589f913f601f426683a707452a0633c86390cfe001c3e182230d7128061218d45000d19fe33f8007006634a233fc007005600cc3e184870486280433f863903b6080c67d89f09403090c3e1800700563494019800114aa2aec55f8ac3074e0e424a3c3d30afd1f0e4a380070f8600cc56749479402090c4a38cfb04061f0c00381d90c6e19dc6258aaa94031f0c121800704ae096454049478f86090c52a8ae1000e17440cd836906c628040158c4b159e0ed45738af118360e9c4a389890cf218e414081e098971f0c69c4a8194122a0260dc00700560e32555c38d159d125610d81dc800f12543e1824314aa292c51a84971462352c2428a39147a33ec1d38203000e13ec2fd86ad096d125624a8a3095070a0c14c894091f7012469844958f86090c1b3836911f633ec0248203040234e45258495071a19cc2fe84b709f628f24f0c291054a24fa415c291054a20aa47dc7c30486295469c8a4b146a279401f822911f51f0e121836706d2306c251822d0406080401d87c313c227945148a05189604a46a1805d0c12184c07549e18f86090c1b383691836080c11689e11506123469481d915562842694cd4504852aae12187c306ce0da460d8a831556123411689e10946080401d82030c6e27c43058d2895070d9c1218369183608b43e189e104062a0c0ef49e1805e312c4f04a838f86090c1b38369183608b431b867715062784017838d13e12a0e31b86770712090c3e18a831555339606680ea955734fc54c4a8386ce0da425182010076339450847c386ce090c1b48c1b040608b43e18a8309162aac4f88d4b18ad2aae541802b0f86122c121836706d2128c100803b1836080c0ef86370c1619dc02d83891a9d2a0e3e1824306ce0da425182010076306c101822d146227942448d4b11f70e3433c860d00b602fc51e47cb95560b0c54147c38f96090c1b38369183608b451889f115322b4c6a282c3150e0b14557836d0f860d941b18a0911f60c1c53b47c386ca0d8c04c8d4d0f86353e05f8ac29a9b0c1c69ec26514ed1f2e3e5848d06ce090c1b48c1b045a352c69e47cb949e1f2c1628a2c8f970d9c1218369183608b44f28a55146a28a42e8819b03120d8c1b683b5147a031c05f87cb074e28e26a5c033005a27926a4c96705ea264a6a3c47704a9351612b8259141229da57ec0cd06ca0d9c68082bd0a2a2bf26a1c0cb019a28946808a3e9a8300b41c6858100b534fe1b38369183628a4019848d1a7b080c62b4c15845600b433c86730c1a17f402e82f5182934ee17a82fb11dd28261b2836706d2093c504824c9a7334e42438485146134e6567848d149534de53b825d155d34d61b283671a67035415e4d31806e04fc0374d2f8d6a1482696c03f00b9) (ReplayFast.packedGroup 6 0x1c1e2438bd28e0b0b4c53046c58932125c34bca21073e28da34ac443088a126424b8a0b073e2852346c68d113a10bc4de468d888226da2d2c441088a0e9c4d1450b8b4a142c58046638886111424c84970c4b29841cf8abc8b6f040420b45a58ac2157c553457788861114535839f15b9142e2b28aac8847110c2228a73073e2b8a1d4c44308821a321c3c4d309c9079620d81e485d7106c338868903ca0b0c513400980120bac57f83a906f310fc22181230a72105a175cad106f219e431c8387149a00cc175438788460ea2175cad1091a00241d48123033216fc0c585cb058a0b0c29c81df15520dd4172820305d50de65688379070d0e46021849b072100260048ad08847286c0968aa8801300241bcc033149900262d28577161212241c686750d6a19c432386790752277c221843508822bec1c18bf7152a141c0048a1b07aa2bfc2908b031612141c1d48401080610fc22185230862040c45040098a0e185c24483790d4a032c29185210346054c28582af055a10c4211833102121a5434b86530cc618a416e800918c915de5848489071a19d435a86790c2e19c432383790752277c22184410b4a2bec1c18bf7152a07442838b030aee0f5450d86a5019614840d18169055a16dc21985228b6f10fc2218435088211144e689c7021a335c05386910c4915de1d485bf087e110c2e5844115fe15dc2db89d5139d16de21f84430882100453845a596120efc1ed8489071a141433a86b50752048c21f84430a42159e2ac84168abb012c5fc450981920bc21e1c443088a166a1d4cad10b6e1474574855d0fca277c21f8435088211142d28aff08260f4c1ec8afb14362c0c066803108360e1c4db89b3134619c42a085e10d122bcc2b383c307521b14284862c8b4b110c22085a5143600c4382838317ee2a5406587f88e0b0fec1ee45b78aba04045688b090886110450d83e100622f341c18bf70cf22a5430b80cb01d51696080855c83cf00c40f38bcc8153005405040a7814e02a42fc40f981f216922c5c44308821a0a2aecb030b8e16fc2e58441155220142bc877d0b6a0d5c1a587090aba21a421787fc8abb2c0c55485bf0b9620142bc877d0b8e16d41ab834b0e120d0c58489df033211042f0855d0b161c1c382884d05de0be441d88411015162e21a8445085e1fd43f8858b0b6e1fea384c199087e172c385870910de213c17782f9107a2034420c4dd09ae1ffe17282e7056a07cc23f45b789d20edc2db477d960610fc2df85cb100a15e45848aa9088621043be87ff10dd1df621f84410c7a062c0c9842d020605fc04f8097069220a43be829910a9210621f84410b7e172c402857916122aa422188690fff158c3ff4805960610fc22088050a7a18f631e884110ce10cc4354841885e10c4438480595522c0c0c58193100a040c0bf48058332172c220835705820d24172880510762134177853910d1201621f8441100a213c41e82ef0a7221ba402c42d10aa210c177853910ed1ffe20b8afe8ff319940f3c1e70cf11fde34183e08fcb10fc22189ad15e6110c22287e5088626ba3f2c3b713411f8e2ac843f0886100c49147c3809201ca359c26b03d11a3606b83d08d070e0c5fb467f8ce617f433c860d092e00fc25b829d00b5166e025839882cb166c0b283228a17142c2c482ae8cb3074c118464f86863082322ccd1112918f63fb87ff0ff118ae065850701d62ff41574461890a159410a84b888bf17c4609445d8fc61f92224c30504a50f0602181e8874b31d40ee438b89323292153c4970971079e30b80ea83b3155c66341cd839a065c00241cd800a06440038a87142209740038205005e079c55782a7039a0762153c0cb14a9079e01780cb000e0a9c0f342ff8916141c0ef82ad0c8e18ba0f3c2ff0c5e077c22e845b055a18f40f342ff8c76191c23042a7847a1aca12ec2d3153100ee01d8a76847b098468a41e5819e07920f0c48d006607820f2c50d078502ae05586a8839b095c12e8d1514ed065e019848d0c890256246807b80660e32020c2af0c9e18aa01dc26b000d00160c88a31000a28a2004c1cd00f601040044005944a001c169800508ba1224527867f144600ec04a8197140a0f5c51f80cf0749065e065803101d62ff415640958cfe288c00382d306ca0d9c1b1812305f6294c4af823d060e23bc1338a2c807719fc511836506c600ec1838a2d0b66099c1ac82c502ce28140658031186d00ee1b283670a722592002ca2500762814002800705a6065c52781e5147e025451e41e58a0e001c169836706c6033c156864d0c8e1a3435d83c30a46148417d8103111610c45234197800e0b4c2e0818906ce0f5c1ec8a3f14861abc28680cf055a193434683c107fe25b2002ca05000e0b4c2e083670b9a00140678a3f07ae293c1ea8a430af6158c0808840812b293c2e0818906ce17341ea8a4708ae290c2bd8563089225e2002ca05000e0b4c0028197012a293a0cbc00705a6141c1534005800e0b4c1b380011a9602545278507000a19243238bbf0cb21aec290820d0ac6079417f8a4304d60a041b6813f144620541308a2c812b0f5c51f850d055a0e2c1c2403b944a025401880cb000e0b4c1068197006a0bc4341803b009628d424d81eb14da19020cbc007041a03940f1819703120d9c4f28143045e04a44024095944a))) (q (q (ReplayFast.packedGroup 6 0xc5618a808718b927f60d689fc94371db4151880093bf277c3ce4a17810609d250acc33089d284640c82a50ed92816502828f05422292502c8a9051623824fec40313d527ee5f780c7015e13e24facc2917ce19ba4f5c5e918e219ba358c6b100b527a6480828f11c5279615287a293bf0a4447149dd852223a24eac01d01411e6e4ea8291051e1e6a4eac8e1054a1e524e7c11f03da0b9a4e6c1ed189126c62a1856a92f3012c60e47cb85320a5446646a18d421e6c15087868d6f240415088aa8d430a8c15288a88b0316041c4464d815a09d227ec6a10d6e13f2157c305055e1f2c3264965851a239a4afc01500dd1c2601685a5807a1c242d2805a927313ec489492380960e6a477c4f70c492286065837c912b0a7c482488b8516244a442c485149521de6798c8290e33044675486b885a3312433c48d19e9216e0178a5c87570ee41d5485983523362313c49d0c4d0fa621783e881230ff40484857805e077a230c49908c121562098cfc8dab178436a47e3845a1f8a383c02b0e0d0e2e10b838a909b0cc466f4843835231b2120c1c118c5073e0e782408cdf17a4337484184ca32aa41ec25f04b22dca41dc48507111fd65938219044e2c6a126cc5d04991fc605983b08fcb155c64d47e3892215cc4634703893a127c2e946c588662f8216dc54305b51ae612281648d2f020c03f8bc08d27014c1cc4627899e123c23f4625894a0e6a2bbc04f033d157614e82a51201142622280af033d1336277847e896b322c22b8183030e10ac2e28680875b02941dd84e9075911ce0418252884717cc5d644218a7215f21f4c15306ff06a40b9437d8a0e0ab2161c43f088226cc44b8433137102462f081af0122335a053c4af0586108c2428031071a19e431c80a706fa162c1bf80cd14821ae41108aa286ff1214178437d814e108c24282f101920794179c0cd01962a3a0f2c4430882039e28983d0814f0df4053804908460794179848500620e3433985fd08861104073851307a2003c1bf81230fc601cc1018d0c87430124037437f890a00c41c686730bfa0dfc27d8aec81cf108c0f2848500620e3433c863901ce11cc522437f85d612dc10e8a4481cf108c179848500620e3433985fd01ce10041f3837f1a19039e21f8443135a110c20185391361029e21181e5090a00c41c686790c72029c07389fd17b62912073c12d025627ba053c0e503ca062c0cc814505e6108c2428031071a19e430686170ce210fc2218441088a216442d885710ba1c0c25a84cd014e033457b85391981029e1c7837b01ce029c2fc81a902a60e841f489fd045234b21f4c43507d20f9c4ee86270841133622084430a2614241e844b581ca110c220842f07ba039c28980c907a1108e21181e5088611042668ac70a260f4451980c9090e00bc25a8ac9025a2a6a266c423019a28cc017848705e6079456483e7088614e44d887e3096b0874687442383ca2b2417984af0d2a0f5c56383e7159216fc22185cb095e15fc54d85651361079625782c303ca28cc01782eb0db22b121bfc21d1481079617983d303ca0dfc0188423090a0e3433985fd044e090c575442383ca0f4c551437f895e0f6434a41e5895e0b0c2428031019a0e3433886790d12185c31c80ed06fe077c51d8a49084607941608a2688e708740ef4423949205ac517437f844e0874515437d9442121c52d822114c2315c0198a2085e70bcc22184450d2d0bce1be87e50056121c5ed84230fe20dfc1be87e50c6e19dc179847288470df43f2802b0446110c22084af07062fdc3fa84b508460f5c1e9869514ba04ac2bb44b5888611041c18bf70fea12d41be87e50446347431a86b514b215dc0158507090e10fc221852114ba1564265c123082d12d61be87e50446110c220838317ee1fd468e86350d6a141c24384af0d2a0f54290855f0aed11ce22184450c49118e349845a86fb0f0c56c83c3146e0f0c1be8ab309f60bac243821d04be344c0ed437d87860df451b82eb095e0b1434a802f0db111260be8c8486fb1124239842308c60f0c1be44638886110428285070fe22fdc3fa437d946e072c53180490846120c224847508e611c417584af096a132c34a821d006e0ea43f88ad706fe118c2668a7b0106009c06480d506fa1fd2265ca370846120c01786c50ac2088468281de896b1aec24184b50d8911262ae8a370d8a0884243855d157a00cc4f5437d95ae0df415481d1010620ec130864703a2118c15784cb089120ee0418ad706fa171c0c98ab30642097c0ed862f08c6132c13282528db3121c10e86d918ea077a406cbc104011fd622184450fe9198e68181de88b700bc07542eb8932125c36282eb0442116c62c8662900b00cc61647f595160e7c52b47f188861114534839f15b51f96221844513ee0e7c4f446c58886111454e839f14b518161118d1c8b4b18ec30242eb8886111436242c38d2a00241eb82c3148228ec5198a49090a0bac1c242c38fe216943f286950012121c1eb8663158e298454d82c31512143406782d3055a19243258bbf0c6a07ac00081de8b4b1a541eb87f1158e1114221839f0fe22b0455e8acd158a106c2d247f18fca00242438c588fcb0874004469580121a545038487142600cc1c686730bfa285c36cc487043a27ea311c6230db11df663b81dc8e13126401e821703d1) (ReplayFast.packedGroup 6 0x1adc48946018c022e3235bc6b7196e25ea1f6c38307021cac1f983ff0e510e3e0ea81d30c99016e0d787fb0d3e1a4430c84030a82042c1f68c0102620e3c014805a93fb04641fb49f5878e303a4bdca3512251fd63fa8225164d02ee05d819e92eb24fc14c87ac84a3021412846d78c3e2bfa0b8c6d702e1258e17d89fc91b308741028b1e90eb311c61a48478452083c10d8b488ff7100c362c5e1089d186e1588bd082b72de41358b6e8113056c04485bd17590a564fa88d882b71b1430d8089091e124c2de882514aa21cc65d85bd09ce1de45258295101e27ac1b98377107e0c9c19c834b069221b41af8543108e21d43fd85e102a216240ad46c5811216f45d6861b0112123c24984690b7a32ec4b1823904620dcc1bb804900de0c9c19c834b0692003c01b86c505960a1414e82bd13d61dba4b1ca1b052e0a743b5488f8f7e25d44bd89631566223a2d2c5a51429299e6308cbc947728ec495492594ce24924fac7e7052a24924afcbf30895186e04483770c36048c044848f092611a42de89f512be0dcc11c8231009201bc007803706720af4165495f891e257c30d89f5122608c40f68a4694cf1f9c141895693eb186c4af8123091e1e1c03a84f70faa2bf4469495f93ea257c51aca35112b0a5c44a495f8112048c4fa81c308ce119465b84f9015e257c01a807300960ec24fac48f0926186c4fa8a5502ad27d630d86510112123c1bb805913ea277c27b87d514ce0a744888cbd11e1299e3dd8cbd0fb527d611881ed13bf277c3cfc285053a1eb2365c6cb053a0a4447246cb8f5e0a143cf461b8b7a32ec04441338212177c65e813309f6186c36589b085270a743ed41578fbe0a7448a40898112055c52b891281130a4c0ab89f5011228f4035885e81130224247849314ab17242de8578811327d4533829902ae16f40448a5518261f72044ca6713ea055c04482990fb902262de8c13160e27d45338157052602244e082fb0901022605680610246016420b8b031382174417d896f0212293c199808911352c1e53389f50502055c4a54a6782ae26424fac157122506e6219833513e9055e0dc829b02ae1ada0dcc15714ce1ada044c1b901112b4e1db8905835e2b820abcad302ae115e0e285bd08ad055e0ab8a3d02ae0a6c4828a7b131d24160ab829b131e0a4c0ab848f092616f42e4857900d601644824b03891e27ae0f68230920b297414d848f046207b4424829b132632f44b34157902e055c337c91108d70edc4f484f71215055e249848f0b7a17242bc8915052624040ab84dd1222069c5128917080628b419a89ea82af27a448880ad00ce0164236846b144a21f465e81b911e207b450b8156852724143378651052619bc48949058cde194452b890495fb2bf4114821d162d0b6e08482da95ff06a41978c3a95fb2d7c10d8b328cdf194452b86b68bd317a461e866e95f717845614651891e08e216ec85f138225bc4dd889b05ba0ccc32886670cdd2b0e0d7865492cb0424098408988da11ac044465585ba100c32a47a18f561e6c3d08965120928165618a39140a241414388e695ef2974579c9e912252bc640c8813051e2092575c11d04012ba614d884895cf03440904ae38a860bd42b54a7b85360edc53d84f713112b862f284fd089d142606e819e87e302bc040850907e20ec256ec8e105f6204a56dc11f05cd2afe55f83c095b30ce462e49f993f218ba56bc01700dd2b4e51e881695a30ddc3ea4acf947a2b3a1e0c49b07812b3e40b89129237246c3ca4acb8d6e244a561ca39140a22ca55fc63b1a352aee1db88b09573054c6438c9e8c4716f465d415b886e188c42c41578ba2173c08d815b033e31740ab81f5004d2ace1dc8a538b12311244aca5311551e1e3e5878711661e8414488e68d431b4c35088b3112a1e82555c39b016a09d2477ca5b00aa23ba554c33904a5274e4eb88730cfb0ffc4e941e98936010c33e81e8952b26444b782ed10bd2a3e14d829d0fa12a2e0ae8bb495070c441654a4f8bc6293a51dc95b05061faa3d5ca3b05360a7414287aa950301440ff4a7d844a08345884a4f835a302251eca4f147905de0408176949b011c1fc486b835e21aa3e5ca4d053a0a1414b87888da71f2c369829b053a1e3252eca5d14f70a6c142893e94eb270442f89bb0806270c4c889bb113610cc4fa4a3994720a6c1428297117129c62ce852294db29b4469827f129529b61428297117529ae5f78a5794ae29a614d8a67852e232a52ec94b0502264251cca39119a0a0445e4a5b80aa07f252ccb1104222c6a149c29311a5295e4698293132129564e084031375294e14e878e942f02c450b4a4f853a0a6c3e44315831e0c5413a4a4d949a1e4413f87b0949b0a0c14a88bc94971de4141883287e3014c1f8839c948f1f74141894a947f234c14a87dc947b1f7414c899094772a0c3e782810f6128e6149827f12811f2e3e586d30f21169601485a493f710cc627844a8153002c054491b8806100448d4795904e249c1ff891c82ef05dc05047878f0e0a2c151879492bf119c23289fa8f0f1e1c14888a4905306d44f548178aba1e723f7c00d12bd1b163b6881710521fbc3628822946b22ac151879c8d8b16243624a2f88163262516c91505f62402512c55d103601ac3ce4a2385de20521c9c5fb072519f6320867d17b9)) (q (ReplayFast.packedGroup 6 0xcdc02d85bd1976295a19bc13300b616f45d68a3d011204cc035879704710b7641682811091055e0c18c688267016c2de8157197604cc52e4295831a0b9212dc83d16a6096c5a54157852a055c02d8283050a1de2149c43305250a56099815700b61dbc14e883285270cdc66681a1976e33c20abc13302ae0a4c0d08a3a8527016c149828305021f22149c97500b506861bb81a10b7a17fa0d0c1a102ae04cc2de8cbb1249068602d81a1050616f41498cbb0b7a2f1c3c142938342055c2de8cbb080617840d7805b050616f43f6843308960dcc34d83390cba33343e341a18b7a17fc0ab8133034106ee219895f10b106862de81a10346016c2de895712ba1784201843308960dcc19c869d0dae24f20d0cbc71111055e099805b14ba16f465d879f00b504ce0998457037504ce0ab81331375055e0d081bb18be016c14d81570266263a0ddc05b02ae28f20d0c0890b49055e65b81a10266055c1bb886c834304cc0d081bb06ee275a0ddccb700b60a740d0813306ee1fa20d0c5bd178e0ddc0d081330b7a32dc2ff84f70b7a139c14a88a3139627643f383cd034610f42eb80a512ee0dcc1af854302120ce41f58986834332dc0abc13306ee0a4c02d41338266217c0ab813315d2016a0abccb70266217c099805b053a1dca099c133138204cc02d829b132632dc0ab813380b602240d0813303761e0410183ed0a321ef41c7840309ee25bc4c887550212304416e8059149e0ccc04b864485bb26440568447018e025c0c180930116191416e86550666078c53a864f18b9146613485188f7b0bd417d89688a3302f44b782f50a3225ba1f6c78101120fb40d0478183761a4652b805a8267022402d81a1037629a414d813305ea259c1f6c38f015a17241f6413380b606ec53d829b052e068405e82690d2204cc4b346918112016c0d0838f03761e043488a688f030a6c3a18c10837732dc0d0c05b147a13dc22387d5080606bc044879709e213d42de85c90f021ef41e681a117d20dcc20b81bb064e0ce41a58b8705ea223a3dec781147e016a3c0c4f7088e1f5420181af01121e5c27884f500b616f42e4829d0f7a0f340d08be906e6105c0dd832706720d2c5c382f50f011ef644a805a8cab11f423d82bb0572325c0134519835e1fec34f86c70806178408486550a3232f23dbc5c50b7a16d2099c1af0ff61a7c36384030bca04ca304c2f50c111e063de87810f6e1f041db8a5291ef07540e981d7194523d6393872308fd23ce080814891db2f0c4d8405b80b6244a410c1d3045d207e0d983b9089d201e0ca80c68c1306bc3fd880708061784304481783060dd2395c40f0a72338a02dc05b0b7a32ec3954815899e13923ccc1d303ae0b8a3cbc49d097d016e02d89e88f2b14e42bd472b80b6277a266c4f309991ca614887988d9310244fa46b785720c82348c5c90121016e02d89128cdf11ac23f45a589e2139220fc52b19c5071e0e38bea87db07b420f82e280b7016c22b83ec848328bc491824087db016c1bb881680af07bc02b409183da02421e3c5290af5016e02d891081230ad4171405b8122016c40b80ad0d6e206c5128c2e80b70f1c20e805a878f024427884f509ee02242e4805b07f60fb440b838f08fe0f1c1f9c3f507e604741cd405b8122016c04488170cde1692342c90105da23c22d2c38f09e213d42de84e70b921c9c23f852b0af212bc482446b87060e041f9405b80b602442f286b709ea0224478846b097e24545338ac28abb34ec68c4133821204cc56185198b4a26c202dc1af0bca024435b820309e213d427b808909ce17240f689010e4e1c8c4858a2d08d6157448a835b12c611fc27f8adb00b6243220fc2b5056230440108c5c83d3075c1c1851908fd06861b98be90cb206140c3868507f20e0c1e3847e812313dc1d681e9012224442de8bad0bca206c0d0841d87fe24320d0c6b7079a10dc5f581a1089e1a6c47885bd06e6139c1a58339121a245c47e854519ed0246048891087d716240a88b3c812307a427b86b7075a0f342de8bad09ce10dc2f28091123a209c48c879511f2042c0d7835f0a8a113c34f869b0d2218b41f583bf083a32ec3d1441d886e171427380a50756180c20f814f08522482048ccb70bca07a427b86b7075a0f342de8bad012210dc2e284e7103a20543b6881f06be04342a181b3014a0ff422783ab0d3e1a6c348862d0c060fac20f814f077e10a441040918bca07a427b86b7075a0f342de8bad123606bc227869f0d8e0dcc5f481830e5206bc22786a3086e171427388f311ea1e5c048854107560efc21488f7083a1aa41ae833911d90f3664081ed0d9107a627b86b7075a16f45d684f109ea02242e489cf03d2336c5f581a1030a061c0dd83730d0a24442f283cc8d0b0e6c00a81ef15b10f3621b83f707f20fec1c1844f0e46242c40d88f10f3a21f434d847f06be042405283cd0c06054c48741e9922a13dc0f483ad92220edc48541e9922207a42e486b7139e16f45d684f7103632ec20185df035e113c34f869b0d8e1a141d6872985ea18265618cbd18fa26c21d6c797075a23ca0f4c1e9122117fe1a5837283d30f9413486b7040607a42ef85c9139e16f45d6881b158623c22cfc2b505c915ae01a807280b71fec34f86c70d36100c21b854100b632fc2b5862d0c12120c2cf85fe8d6f) (q (ReplayFast.packedGroup 6 0x57c54983111995057e1558b0502be268412b82af19950aae4d18b0504ae173c0ce818b14321b6400484d3010605f44208473190a09ec182831115262b34063822d17c6025416886710c8e0aaa331c48b0cc6241236cc2eb159a2bbc01986d89347097c55b415f819a032c0af49a18a0e14140afca930b162be2071c15f01c507764fc81dc8b4f24fc05c899e8a6f10cc0d48bde8a5314dc294847e8b2f12841cb44b582c6165a22ac1b7028910e664385a687df128469043c587de0f1422983ef08720f1425a85bb08aa329a25ac43d087626841e284b50871165e0af8026878b10f421b89a50872165c1e289aa8b2f165c21c4455830a115221cc9fd07de26b422985bd087a10e434089a2935b0fbc0c38454935710ec21b89ac8b2f109421385c51911101625083f887df101421c84371366101421e8437134a165c4d58681075e063c1f784269357165c2e283c50849165e21d8437135a101620289ab096a10144f445938b26165c23f4a1b8916168c4824a15815e0ed24fec439086e26ca2a7c49f0a9e11fa4fac4d1084926ae21c843b135527a621e843b13410aae28382aa93c302041f58bcf018a1ee24efc07f0d01275e110885693a7035c013450d8a1a0ab24e8c5ef06e5273e24c803d0ce2305431d8ca4939710343c845e9836a17a24cfc055133d26c60e08454933f12b41cd499d8aa60fda4cdc48b1a0d1446288850f0ba521465538aa5033d15262a4854708fd136626c8850919b17cc5e348bd8a9a2732227c5e503660ef422747918a960fda3c4c789117a1e4414688cc93331c0c25f48b992d2131a3c6c4a3045d1e263c682a5051e1e223c6c8b905221e323f4c68f04f613dc3f4499799e6009c615804904f5261e102821916cd25de0e9827c80af018c02b497588f611f4677802692d308bc25184be92bf025c04f85f5159d0a663f5829912551c9e4838a8f13391c8e3918727004d013e238804e81cf0f8c07383dc92a7134427240a7814e0022077c1c1082a03a62f886ae800703bc00180e892a312842614945868e301a36bc5910dad17fe2f785fe8b3f15442cf40918aa2024216dc2f505b51b262a786c89287155c56d493f895a296a020c1d1008124de0258a4c91df129c477444b8bc2112a039c00f002e01ca2d4c5a9182124ce1db8752924b127427c4827904e24944a582871321249614582a1127d248668185248d231a44459491d97b22e3246cc8cb11aa0bec404413389c604ca27ec5e509fa11321d6c3ad12251a4655d88ac826732cc099869083c331540f0470984d61c22460cbbb1181211e42388d914b1246e016896a8e13085c38449058a0a148a16ec2dd103523e625989bc9123127441fc48f0985209e45d88cb051e234a40cc8d511a2100c4044509967604a45a7432f83ae1422194c32911262404197897c8abb157440c474d93820bbc4b7432986520ccc19588fc865321f419488908e93157451188268daf0d0c191465585de0bec41f4133923602b427185c50b7a1b5c099822d0b4a14d432a802118ba0d0c2da46558266169429a86d71236138c1c784dd0caa3042380c98f120a2642099c6d700d6138c099465580ce02b41c785d10b8a173c2e4808b018a2ed432a80db0a351b5e48d80ad071e13dc26e84e318be16f465d84e70b9230bc0ab86d70116024c09984af0b4a14d42bd87b707f60d0c62e81ef11f21c0402d874585361d52380c7450e021d34569874891f317142e48c11004e195428d80d719dd04ce47c81329237138c2de8cbb14ba016a48cc3f70f0124161db898891f316f42e488a38a6a15e23ffc7990ffd2256488840310350f261e4841682e316240a881708b530d5412282b9063d05c60b885a890e713d429688728dbb210c36e86bc911f01a411c466f8d92102433747bf911e0a943df484b808607aa36fc5d708061b7a0d0c1a10d791e9e42587a68817102c0a3488f8f7e0a344ae455f9712157c5c54833970e2e9c2b08ba48fa720cc3e94873899e214626f847e90972144152884a8a131424013486d847208c40318200874308c401a83a090a321444b44865868e0dca429c0fb18450a56158829506411efe4cf829112891ee601a806e8f4f1ee43d387be90a30a44499484b851a24da3d3c28f0f4d20ce3da828f0fd920ae41589e1109520ae3ee87c9051e1eb23e8c7d110562674146895a90572ebc4a147d18fa21faa303c60700b91de63bc882b0ee20a3c3b7477990a21de41468832905b1dcc42f829110591f465d787d087ff0ffc4a94401880610044a8445d82461172403cb2f100e2e1a36ac4fb0da9212e4a5828d132120f619a8ab88a1317442e780d90a111f060b08a8a8f7b179c1b7467d83ae03745da45e38bc60dba327c32d112114664e985190cfa21b228cc4030802274222bc64f0a32115c3de867d87fa219228cc64f0a3219f43e0464f8c9e115c3de83fd10960a3c41744578806100422b464f8a321f041ff864e871718ec1c5480782522d0a3fdc7e50f011fa625283968f8321cc429828f10691ef6436884f051e20c23c0ccc3199d11ae23589fc8daf0614403464f92a60a3c4cc445788ae2542322c5e30bce27022d2c48f0f2d14664eb899b051e256222bc9d1051e265a1f5c08100fe067a19bc3eb066e04cc02d85bd175a1b4a1f6ca35147d013e027839a87d7) (ReplayFast.packedGroup 6 0xb9a02ec02d00b902ae1b080aa889b170c2da444b8cba213415482ca887b04cc4d643e9869616d21c1cc3108950b8e12b84e4815713b40554095834e179c41e4025876e13a427e402182020b1a00dc54d05c5004e1c180950e62009400d802100260fa439182850ea90fa61f480990de50fa61c180950e620a443aa438387061bcc04c80250036008400987450e450e0e15287548377176c0dd4381805a121433f883a80bb160402e437f8b8616e42bd41738936212a0b7c16f06220dc204ac095196e1d0a0b7c1bf022627c4172414f8672301a04ac6f30e86037c3a18021002602840b983770e1a053c0b7809509c619a43b340958e86008400980a10e1a053c1bb817302de0e043ae8b9f09c62d7404a876882df0e043ae833b0c3605ba0b9c70f04c20e0a0b7c1a502de05cc38b82a30e7905be30f869d10861c741518764829f25141e681a506760e043ae843d02de1cdc39980a5029e17fc39f414f886e210c34e86a70c3e053c1938ce70e1e1bfc39c81530c51053e42c83e9029d05be1c0875d0cae05bc21785ff068e1c3c3b0416f82a20cec012847b079a0af41bf83270c3a05bc07282c686ff05440d2837f0c3e1a74226861d8baa219221ec3cd034a0cec1c087590e761cd421e80a506ba05442ff87670c4a05cc30e86030212274c385475d8eba1d941dd87588ebb0ee41de875c8e2317cc43243838706324c212818f0b8a2f02387c383192610940c185b906e9068619881a08cd310bc3b0414f8e72053c649465798de210a312c38310ca16e4212861b8c3610c4219875e8c371c44216870e8b4f08ec36e438189ee0e04657453f8a9a0b940c28bea873706bc36f865705b50a5e54182ce83c3078413fc48f12a1078613f81e100ea02b402588ef0766267a0f0c27f00960e041cd8c910172300c0e9868f095a2ee44d182970cd201c401b85a70d4209240f082630a7d169e025838104fe0e6c64881d301721a3c5dc8297180619a4038800d0c36274c665439b84fe169c025839b133e189423788ef04ee02c4056880313a62aa4673480391a6232c152878e8cd30da40de80650cd2021c4018c4c91df3244312827a8b4f169c025856a8e33124c4f446c9880e1a3a29fc53f059d169e108868f0812169a14fc7190fba0a7c4c845a784221a3c5dc811f052e09fc4cf8c0311de169c1e1804b07020fd451480710d9200dc5ea4a2986d206f4032819f01b6021c4cb46c984221a3c25681d307021a8436489fc8e330a8415187c884ff09fc03a871914521e1a3d6c28b0f5928a64e98458944b001c106820514511c6613f878704fe1e2413f89d300e9155e46984a5852222ea13fc04b04fe15aa14bc4a90aae348213fc27f094a026438c829711c51c664a5827f894a09fc14580991225129651780af00961c641ce84a50d011c6638c893f144a16ec04c8cbb13fd289608a81bd145e02bc03283c300960e04518836307d6289406d871b004d28c638c893f013227fa517c82700960e6c5d685ef145b274c4414a258812303a451c5eb1145288e254854b1a411c6666d8826838b071407447138e3e1c4c14787189433133c26885d293ff27fc50240bb87d602ea401c0dd004d1dae40182910ed527fe3508337135927f627084db08fd27e61378c7b199527c62dd8be893d3304423f84d31781279626784d3187d06862ed84330341261e0c385bd178114c6293853108fd22fe1a68c168e4f1a5c65442998e4e0a6454789e48f2722fc148879285d315341744211930e089c108498793d2261c5a449e9841a08424bbc27b1283022440a424f89a6093a3e7c47712ed116622c894105120a1c3e749418f620a7c4a049d3868e339a0f0c38103a612b40f08bb88423261c5a2821116a1261e10e8986849f332c127808504f507862cf847e812b316c04a829703c126c6269826509c926b6056827a881b04542a5840d07e926ae269826508e51b160d986c4934b10444d849a382262a024d0cc0b000525de12486da926304bc696490588e211a425f417382a20cc40b948e788622ae20cbc03b032e290a470c44318f1237623884690989229619c83728b53137c2d4431386260af22d2c22d0b4a09ea35cc33f0d71204e01b89d28c530d7c08486288f3717cc1b946b78b2a1ada1a7c34f13a11d261a383708a1b220c46740cf819e143236cc48703b50bfe06782fe8d8312ec25e847e8b372b9c0cf459788ea11b425f455d873e1572260c47508da130225bc46f08ce12fa183c1d512ed0ace3f2893f1285097615982e0847b103c2be403b847a00ec68a8a770d822a6201dc25d04ca00ea12ec23d1a7a001c1b2836706d20644543830704ba24c211ecaaf04ce2abc11e8a77096e096451844b786d22abc11e803b000e12dc4f8820f114a078c11744b7955e08f401d8a77000e0d9c1b4836304ce28c41028259114a238446e8a9905da204c035879b11cd0e7e1b58748872306b40d8877682bf057c52442ab888611142cb415f959a345c155815f13fe2b3424685cf033a110c222884104f6086c1cf8adf007e350405f8aee82bf11140af8adf0886166a0afc15f0722029c004820b05d62b3424680950ce219cc31d85fd07820a1425b439195de057c2488acd15ca0e9c04a86710bf60e4453782af894608b4261415f82be0aae12c8a7e82bf020c4d18257159a))))) (q (q (q (ReplayFast.packedGroup 6 0x12245e681e70cea0bd4697407d8332172c03c83e10b160b94155837b1536284c56a8a8903a2032c0e580cd13e600fc094862b01d60c1430885f9158201f44d58a78819b032c54d82ab0c3e298424d804305a60df43248bbf041a07aa03cc079019a072e509802f146503360188033140d00a60148031005a278a014ca13005227ca03cc2c314660b0c509839f07a62b1c0668a9b0ae60aac1bd843f0886072c20b81231022116c3f186110c26298431d86350086081c1e08ced0bf209a411f825700f2132453c42c3858617ec246807b18b219e430b8203073e15cc24883d3087e110c20b88c702460f6c160c45b05820bca2fdc39f0ae60f4c21f84431482281c066841702461fe21edca0f040e282a001c45b000603341ed44579482339450342c38a7a062c0c9817f05850aae1558a3705562af42468c59073e0aac54e81990886172c2208203040e087c53189f70fc6187c02482e5183e1fda1e3c2d3019d0ea63528a44873f17ec1e383a9033a173c13d85bf03162fa42e5819905ce10fc221870d0e1e1c4c22b843f088a2bb43ea89a90e02026432a829b073d1c4e0cc818b19f91c3e0ce8199087e110c0c58193088a21443c0806b0faa2a82386c5bf0b961e52352cc5b159117ee1d4819d0b9e09ec2df818b17d2209a1e3c3a9033a173c13d85bf03162fa411780c708b10ea61d4822d078d0ea61d485bf0b961e5446343a989220ea21e3c48f033a062c06385bf17d2128c0e985fb097e16fc2e583c68bf71bd456743a988d20ea2291c4a309850f5e10d8c5a87870e1433a86b50cf2185c28386a50a46059c2ce82c285e30f0c51b8485070a19c42fd870d1482079406483d7140e2f7421f8b7105e11c361f38bdc8e17134c2d9826309c90b0e21f84410c360b0c217842d113d1bfe28285071482162c51346fd84163162327c64f113d084e00480a7042620ea37dc48910091bc600a807087b705ac55a43a987c60ea41ed44838906121c52846698b162a22277c5c90b7a13cc27785290af5193e327889285ab19a414a82e50b720b52358c4d709ba15222bbc23100e9059615e82c102c90a3605186f105220a0c39680a30de20a3400c83470e810b5e0eb81d305ad051623c814487d3123c272405380a615da121c5ef0a7a0fa205bc0b7004d02fe10e8487005600fc05f86b104851be62df85bd03c6001c0cf8bb1022611e434b82008db700641b286db08a6031406182b7058e0c842e380d08027004c4f446f780261c62298c0130a611bd600989fc8de7004c64a46ef802621ca376c0130f9d1bae00988128d83004c3604529802614a226cc01309b1164e00985928a9f004c2a744b5802612d2374c013132d056600981588a93004c2a446e780263142372c01311810cbe009832e8dbf004c3ff46db80261f0233ec0130cf9133600984cc8c4f004c31346cf80263382353c01310ed1a7600988708c53004c66940f1802603c207ac01301e9180e0098be48be3004c608458f802631aa2b4c0130db5130600986ce88ff004c5fd447d8026163a08dc013023511e60098bba8233004c08c445380262ed2013c013004d107e009847e87db141c4cd43bb8e9e24cc3a840418196141c02042e983ae074c174430b83520c2a0ddc1a903750d161a28c1882df06fc0b742138426273a02bc0b500ad0ede2f88452862703741894391890e275a12ec1b50721045e08b825c86eb004c13480a3185505c619881708617176c4fd430984ae0fb2149c5db05250c1e0d186de8043151c20f40198032025c0104287815e1a02036c2f50ad21a7a010c06d0bfe0a1c0108099050e028c171c721051e1cb2010c0a300421c8414686e8850f01b41438c050503028c14082850e950a1e12b801f00220282036c46d08f20b8c23e802180da00840e9822f013218a2036c06d060e1d0414380a2860f028c134871280db335400cc02100da00640e9801114010b560c2837480db01b418381d305aa1304423430781461b9c148871e80db0064008802100d90b660eb81d3106d0b5e37e88370e2900860eb802085ab075c29c82c8846704544e540a38e5e08cc051838f076e0b641dc86f8814708cc397830703ae074c0ea838f19e609d42e484e70b7a171437c80a3031e061c47b832517d2179437782d505361ba216ac6ef036a1bb4375843706120b5c1aa86fb05aa0d4c37242d58b1206d41af843702a2210c219869b0bd2197430182d506190b5e1af81d703a607545bd8b7305ae2da2184c09f0d390c1e39783070e8233cc0ea81d304ea061c65a4307854a1d4a16cc3070eb508ce119872f0ec6074c0ea838f19e609d437b85bd030e0a945f4874685af0c2418582d705b22cf21dbc2330e5e0c1c1dd83b70ded0eee119872f060e0ef41dd87568d3b1bbc376832b0dc90ede1db86f488a7103c229427d832a09f2183c0b909ee0c1a23ec47d08da11e423a88f484671cbc1c78cf303a6075413a81870b7a1abc00c846d03a6004420784110f2e01bc42382330e3519fe20783de863f075c0ea8343063d19a62e185bb0672205c19045a9802616a2314c011003201ba312c353059d15a62a181090c32194c363813105b615a4166c0e50599187e251822d184d187620387908c3726fc44c84311365160624c8487041612e222cc4590f1113f60f6822e89db14e42bc447b8a9a) (ReplayFast.packedGroup 6 0xe7e2318cec871b12d421443858b5a057a17fc2ff0f390df62c9842485830b04070437b843233b2188c311008e044c0374379868e3352188c47b05ce127c25f42ff92160ee448842f3876e1f52178c2cb03ae19f422980d901550bae177884885ab17342e0857a85a7152c1f942c3969e08145b242c198821a0a156c915121a0ff448842ab886610b444b416182c20574013423f832a215210bcb83025a2d0210ac18718a503f61b38113015503ce07980fd06e9084e0de80ad015508362a7846a84170ac419c82d4840f092c0b08c67178107ae2f686ae83cf070408a840a809b014402680aa83cb088c62d41d192da0bd442e41cb8b220cf42da41bb97a2287a0cfc087015506762c483310a6d066624784c112a5014e0298199025e04ac59b4199962604b458540538a122c62001c00300a5064e00189f88177000c05d418b800628620bac0030b35034e00180d282e7000c4f0416b800626620b4c00307d5059e001851082bf000c381414b8006180a06dc00301b5049e001858e824b000c5e240ed800605d2075c00318490346001847e819f000c5e440cd80060342065c0030ba502ae001819e814f15242bd407d8006074c2d585af09ae309420f407b86220ac44064079809208b46214031866a17a2014c4930e1500263bb877507fa1dea001c15f00f200a40538009000628ac54d84870df9000e0148079014e00c41ec80ab0006048c004843f088608540654079806202ac0018123087e110c20b8031005200242858103006202ac21f868c8063000c091803100f2162c165403180620de4001403180521a540018031025a291400180290d2a00c409680a7001208542438c59159100c601480091536121401883e3014e1bf451540318006048c21f8443082e00a42df85cb09d9000e01480030d2a01ec21f84410a7a0404081863c800700a403d80a7001200c4105848710ae344431b80c90c2a0794160800280f700a40048031090e01ec110807d01ca216c1f08c590cd101f6014869500520024018807b0442172c2df8579090e10fc2208c5915aa158408081030ffa21a4217886e80f700a40048031090e2a6c556803300f619e431c821d14bd00c6519807d0052002424280cd0062279c07583850d7e033a075c0290d2a02ac00480a707b20bc452240cd80520024242838d0cea19cc35a85fd1456033c05380cd08c20f6452240cf945600a400485bf087e172c220857914a2158437f89b7137a10b428f40cd945600a40048485071a19cc2fe86790c2e0bac10a8461097229142b08a5107a6115a03ec02900fa1a5421f80ab088616dc014807d00121a540668483015601640cc843f0886062c220814b0a161e04434886f148a2c0421689210c0903360558059005200240cc843f0886062c05383d9042e052c065c781075102ae01485bf0b9634ac2bc407d805216fc2e580e500fa02ac06589470af1032e072807d0156162c0c5819900b2050c0148009033a10fc2218193082e1e0454888510196221456440ab8316066402c8143005201e45518213158d01f60c5819900b203940a1802900120efc03c80a7042e01f420d8029153e084c560407d833200a405381e3031603940a18441046e202a03cc0290b7e10fc22185cb0af2105c1ef4029873e10fc014807d027e110c20b855907b201e456a83d5158e141415585c70b7e11042228a330916148435d864701560afc2da8ab10b462b14560841b074e2722055ca9b0332172c1728a890c3e1c14067407d873e00a41ec807915aa0f545638505153610fc22089f300fa040c519802b0916087c05581df0b3a168c31a863d15621ad415f852115120bd417f40ab8056087c331407d820200a203cc029020201e4055839f00520f6421f8443082e156452886ff1236279a03cc07d040602ac03c8029073e04fc01b87c3041a288203ec0ab005201f406686ff09120e7c21f813f0886105c2ac8521091230e2066c39f07b2294203ec0ab073e00a41ec8a5101560e7c155843f0886122437f89e7005a0e244b586790ab2183403e40ab891a316410c807880fb132c6964079805201e44f783d7145501e61cf83d9155a0f545518505087e110c09f84170ab21bec5154029855601e41f0858b00fa00a40b381cb02ce00c40cc85cb0b160b9430f80ab152e29cc16980cd071a123452840cd8196110c22086710cf218ec323861702e60ab4075820309fe048c03983d0815706642e5858b05ca187c1cf8443088212245e686750d6a033405580c907a211c427f84690a421564262820318b2289a055cbcd0cea1ad433c8617091200c41fd85cf033a10fc2218435088211140f380ed02460494093816902d6105c2ac85210a4a09ec28185010b4206ec47389550156271a066cbcd0ce2191c06580cc82cf06642e5858b05ca187c5078a1d141a282c24482d302ce01ec50341678a0e110c22086710cea18ec32386b502e60df429082030192156446e83d0805301f40cc807907c2162c1cf843f0886062c0a1802902ce287450685070ace25aa0b3c58b02ce072e5568a8509120f0a0b3c58b087e110c22081cb0192032c1e889ed152e13fc0948489179a268433a81670d6a29c431e41cb83a2072c308867101d62f340948a0283a327b454b812903cd072e32381cb019b141c06688a08397280c09487f8819b)) (q (ReplayFast.packedGroup 6 0xd42b580bf004d0a4e30d82ab113e10bc4dc42838636037415e417d82fa0afc192416182c20d62140c2fd05ee264a139c479004e03340a3425989aa032a115cb6304562c6203dc07b10c20bac41c41798a2e0b2203dcd4905da0bec4b8406f818a1092029c25900a605e412b806f00f60e1436987cb0be62fa40c3889117810966029817904ae01bc03d83850da617cc3e58369091e0a3426983870a9210e2029c07b091e05e4146806f04ae014c1168259062a0cf425d828300c601a4139827704ea15a42e485bd1282065405885b30af604fc4ba427386d2134c140827301d90a0e12b806f02f2014c12c8369052509660bc807b00de095c3d0836304b2014c12b81790f420d8c149806e80a701ec247825700a60a0c2208bad0b7a17bc1c3814317810cf61b482288507014c03d817900de095c3d0836304b3108c11440a182d21122029c07b00de095c19e844106c608a45f5818700a62f041a5894080a7095c03d844100de0d8c114822f038e12ec19e817904ae01ec0378363045210fc02983fb0141014e0bc828300a6096459080a1025a04bc586433d80f6123c0bc828d00de095c2698387067a0fac117433d8d160cf43d040a1814201ba139c273027111060bc8a3c887f112415f80150a7e0802050c34904ae05e43d0806f06720d2c050417980f601bc12b8179091e0e1466d8a3906d2279427285b10b5a057c2614385891e143446385b113fe0d8c1c24253810e094a1c2c3850a1910e62d68891019510d624783c2870b0e14467442b906210044ac44298bc2175c4ec44258186033422940938126022c372417982f2336c1b1807b00de095c114428189a60e1c38585490b6215ea114c48f0d86220c2d885ad02d505e603d848f050201bc12b8a5d06d202b44f284e50b6216cc2d6815f002608a41168178845301bc03d848f04ae29744f284e50b620da42d6815f050210942a48228884b01ec0378257091e12fc44185b10b5a06240b5441b8b9216f42bd440b8dd6073406d43d78b2a166436043518942267219bc0f7004d02fe23c80be80f701ec2054293806a05dc3f7829286672e0c2b08ba280f70cdc199807b06a10f0e0c584e486a3336c52e433780f61e7c03d8a468667095c03d83370f42106c03783330b620d445d683c28667095c441807b066e01bc20d87a1006a0a34118804904021ee41998bad00fe16ec31443378836019c030806b04ae0cdc03d80c501860f5c1b1865919760ddc2f7888301160a1c0138923019a036c1ee8231082e07641004325864a0d62141ca4b053a0a143b740a180de0c9c21280a10506255c4ae8889061624f2212c06f064e0a74142877f0f6a1ea418587ae8007000c1ce441b8472102e03d8a6c87af01ec52e430985da20a203dc07b061232dc1eb4089802a02221f1c3fb0ff50f5e03d8a568113002c04443d191c2154c20f43bf96b6316c5ce43a9835e1dc21d3c623187d0e062aa8551083d0cce01a87b902ee2eb40df86f880131174004429b896a10aa149c17b024a1ee212fc5290595093e127827682ff134c20f4179935a17142e4806100ce02b413480a306d2285c0628453065e036c28d407b82f208e412b823103de01ec56784230f7101ee0bc823103e2095c13480a302fe08e44f2852900de0da40f881ef015a01ec61f417984ae0cdc11c8179159e037c393417984ae08e419b823103de07c413480a306d201bc05689e5187e05e403dc0c51356052c03d82ca84b71b5457d419b8b5a16c40654143830e06540798142826704cc40a41898312066c06342298316139409980ec83270dc41b9818718e502863c287c70fce1fb414987b081030204050417f89ea0f5a076c3db09c902fe0ae80aa8113005c374406f84ae0e9c037825f07a22b3a037c0bf00920e9c12b80890d2e03b401a801900de02840db80f102fd03b634b80350dd201241b4801904ae031461f89ab032611e436d856a817f02fc1d3801904ae03b40448c0304b630fc1df40bf817e0a6c58a8b5316aa08a427d823911a50a6e12b8089017e0e9c1d9899f05360efc5ab8afd162e2d7c1c08b5885370ecc12b89e5012e30fc5f68bef08e60ccc620829b0e02263c4c68893085e2d7212fc0ad04bd014604180511909022600c8089066e133c1d443d78b9216f40448337099e2054298857886db0db4465433391360ccc4c8417986d2124c37b816709c903b624784d307c5014604180ed02f201440a543b98a5e0b3a05fc3b909a60e9c00c825707ae02b412f80bf091e0f8e1f584e484bf00641f140bf874e097c1dc83d70816080c1d9899f0836316c5c88b93165202fc5c7441b9356020c36d440b84e2020c1b4801904ae29ac01a80c5009215ac374847903250fae1b4827109460f7a1f1c97704f6137419b85f10a4e1eda1efc4bf07b7152406843d784ae0e9c12f8acf180e0c241018c5b17220ecc3ea41678b5e059a1e8c37113a2061c4bb43b9874e006412b83b9074e300c12b825b077f1f546038ace8773279461f864d01120cdc1d4c815094e14c43db41398272050405543a787720ea41d383bf04710f0e3f78ca8877f08bc25187ab06e617cc36143a784ae00d43d58ce7182e0e9a0bfc15902fd0ee666a8a5c87530ea43e543b781aa009a1d4ccd51471054e0a9858708710e9e3f780a085df1eec3ef82ef0f91) (q (ReplayFast.packedGroup 6 0x17e0de809306ce044c0b480ab00be019403580c301ba131c05f40dd82260d9c20982e904e502fe05580c30126044c0de836702d203740e980ab018606f402f806b0126044c1b38169017e019401380d904f20b942e489ab1781037603582d1037a048c06e821105ae1b3a109cb9509aa2d4a055c10108d9024e04c8093018601ac032805f015600640de8313010602fc23c821304990c4e049806b09821102170c0531595024e05580190202024a055c1010155056604581d681570264055846d00d6115a09cc409022a051a055c09908da030c09c81cd015504e603581bd028e043c170808b0d9d02ae035806500be104c09c84c702b2309c055415988e211d4189853d02b111b610a8c2e84d72d2c1358b4685c311d40e9846d0986084438d427985c20b94255887484bb097446840ab842207e2043c0ab01b2021a109c06b19f2309c13c821308de094a15ac87f0569097647c89ba836709740d9440b84ba102c0d587cc897322d421988b0881709740d9884e87eb07b464843a98f46014c4ee892a836706cc1d443a591d621ec46f821b11c90d661d2835887d7061c0ca80f3028d0e8e24383a309710ede28a86f4862f132c337414583a60512043c087062d0e162f685b486cb111c1c241f783ee0fd20ebc1d7076d05fe0ea817e817f0d9405f43818046102a1afc1d307d5054e218815282e70d7c0b941e983d2250a15ac929123e10c4440427d856a0e0417385f104f914fe1b9898706e112d617a84b48a6f0dcc1b885bd19d1149e493821b11fd149602988eb0f4a0a44496412d825a04bc58741f583da250a07fc0ff03ea172419e44cb8b76132a28fc8330abe158c2b28baa8a330ccc5d0451782260e0436f439d8d020ec4279839c84e307bc138451183de1a9a285c7e1132a0a944e14509801e2b5a283c24709fd0ff605b868080130ff400482910a31140e4e9829e8857316c5c8440181461d4c147874087331efc3e9404f9806013a05cc7e9016a02e41cc404f809e267c2328aaa87ff153c64c43fd88560ffc1fe883487ff10ac20083fe89cb06141fc431b86361392280c5ab0b5e05aa27fc37504e909c613886a68887110c46243fd87fa100c4174345813a009a18fc31f06890a7e14f880287b707540f8827107b51366046809b004d03c6046809b01e105162d585af0a5a1362078c1b701e20512027cc03133e0e3c027827488bb0dd45e0431b8c9e0c6c22e83050662193a27dc99113860cd444d44f98f1e234c1de88d089db13ac3544385870a176c2f289da819713b406540b7816602da226c5bb0899136600384d889db001c27c44df8032137c23ec47d0b6913965c8886716a513561118b2a86370c6c4ca44cb8b8617242e682f88843234446488d70dba21e21cbc0fb0136023423c8c22833f02140cf4315801e275209bc13705d705a464242258d0a206a0bcc17904490a86029879c84b3345412c847284572e0c62d8b4c844b0b2469982ce823b014c08e83771595083e150890082572c8c0958b3e83f7267c1cb41f980a622aa08ec8f300a622ac08e822b023a014c21080ea823b047402988ab055607e411282aa823b014c45581fd00a603ac0b084a3023a07ec17583b3062907f610781fd14f912a61c082e6872f250c1cb869309520b9a159c4cb101108ae48e822b04420aca265c8c305ea235219bc58d04850af606c82bc820b041419b42b3843e2cd20fdcbb915021e420fcc2191631047615981f9127e07ec08e899c84a302b412844698b92328222dc47708b501ce03a809900e632e401a805b08d1039e10680e681bb0d9c34380d981b20372262c4870ef9130613c864c88ff11fc5ad44b58ed6203a253c05b187e2812241cba310ce2d821d2c22704322d7a0cdc581090e0e92068c0d1033600621acc359169911fe4338b9c88f71e440b04317862e351c15e419d91ae2324468819d10f111ae294841a843b125c10e42a18542244a1a0c341039111a6374844088c71724230c5c50a36133222ec33512f9116e23484e488af32dc220c05311c6222c455443b888210ea224ccc90c01111610d88a688870a4445b444188820a2c15187b28883256c14487ea887f2e7468b8b5a88771e4c46d4439899a0ed2140c28111b110be1ea893684f333ec0248cf9015a09e2214c59f0de9087610e8a6480a32824028407d89ba01f2009c1f70025109e0fb86f6802b01fc00a41658a2a059218fc31f0b51109667986f2883b07dc37743f588ce1bb21e8c1f70d390e3e0fb8568870b177c21441a983521b820b1c163084d081e058820684270da410941cb8bde072a02bc11100ad0a0e28b828283ef0e3c146400783c6001a0b9c43b1919005600a8172812b10c404a405b80a6016a0f4cbd103ee07a2161c2c306150c4e1658313059d0d8e00686f082370b943cc811a86b308745c4433d8f321b9a18ec3fb12310bb64b6885d05da263a06ec0dd01550ade15b831c81f3177407c86cc864b04641fa431b8656261218ac99f0942250c1cb430b970a219c5a742fd8c1223c217cc3d10195086e198830a841f07f4589820f168908165b48b5304122caa0fec2050436086458e404d809a07f217bc41707aa0762175c3fb0fca0582155cb2504362d3a0b0c81b083a24420acc15902c103ae44a8914800f001c07542818502212417c8860817f) (ReplayFast.packedGroup 6 0x10dc2ef82f50736150c084825b15c633dc5de817d004612642588585008101de101807705461eb20c8c005091e15c42b684bb031614c41e1418d80b62b3c61f806e831333c40b886d101ca112a0bfc62714a905f61b084ec82eb07bc27f416f80c601a401340b7816e0ec20b3c4cb0649000624b82a7098a1ab4000839282c70b6428b4015800a00520b0c36b00dd04f62a982d6826f057415b41338816111c0d940e9803e0c4206dc36907b5031e00282ea8143001405040c5874208e2056c40f01d101be029882b01322bca012c059072d001e003802504ca02b41c38c0515ee134c132806f023a09440638183015a0e1c21e81f102fe1adc4d540ad84ca00941c383431355009613284d309ba0092041c8ed05b501be03789ab0b22210405684e300b609ec029836900be020c06d80c31155020e420806f000e0312037c00709a60994012c3e904720092003c841000e0da405681d5010601ba06dc0d30dc503162698239045e123c1af406f80be01cc062845300de036c1f0407d92d208e2003c4931362124c26981d5000e14b420f40078b5e16ac003807d00be007c06c407d80fa14e4066c4c701971e34361407d892609941c3853518be017c09985af0b56345424984d303aa059c17c807d082e04f2055c09900a60eb2054c98f077a264204ac09516be12145ab4095890e12345d0409381ea327203fc4f3075e12842568287076601fc118878680ff13cc3408187050e0ecc03f874908b101fe279807f075d02062bb823680ff12b4250823080ef1f744a5828911a500e6165829701c1006e081803900ee020406586d7003601fc1bb832880ff040c64283d900360c9c065828d07aa01fc01c808100ee0c5436b80a90592033419b832880370a341ea83d9020632140028095019601fc00d81370fde02aa03fc4dd00fe024c15f816081571f54567834b0156080c10986e30409032e065813786ee2b3a065c0050296040c6428005012a1fbc01c831507aa058c14680cb0faa016c1fe40a98036040c0028095082d006e0818c85000a02541ea816300fe02a420784070fde0e743ea801b0296032e14981368037040c0548c85080e01fc1ce8005012a103c01c8081051a135c35884dd0bd6228c00d81990196148c12181ed02e9006e1468103190a1ac40028095081e101c01c831500fe020405488a309ba135c03b83d902de0afc1a5801b02e905be14682c90d3205a42c6827d0f0d046608c806482d315d425d847d0295058623189de8077110c3c54005800a014c51288670075056e00f822e82b31ee402480d882af124c280414b891e220c0a584be81e3017c14680f0829715d42b78434827b08d408e413797522cc45ae81e5173d04c60c38195028d02be66d8cd506ee32cc06f8339015d0486245802b043e077a07ec265009d025609e8094817f121c11180bd807e0b9204ac05f026d01360298938804b016c0128787009a2f040c386a117d61434601805306ee0bfc1ac88aa809b009435087871106016c26983e9009a01cc04481bf012a07e40b781ff0421025603984d300b6093c5d9825301fa309a026c4d307d202fa012c05300be025c039887d004a134c420847317de31040de88b5116622a404a88ae804b017c039818902ae220c253804d03fa0092026c05b094e30fc0e1804c804b014c02f880100e6016c61f81c3017a220c459809710fa21d414383770972068c45688b10d2200945b68b9f16ee1c24598403d807a082417240d9846201ca066c1fb03b1030e10180730fe902be43e8527125d028e1168c90811701a41ba403380e60472011c403035e0e0c098401f81b214e400f897900be01cc06c84bb039208b4011808b015d008e0cb802300be01cc03383d5018603140cb803300c2052c66d80a300be01cc101805300be02640b083be81470f541bf854b0c3a14cc0c68159059202640be40238066008c20382d28047017c039806100ce056402980c50186033402f807300c2052c2ac8203003604840b4806f014609ac011815a8067156401d800503222bd4546803300a60fb20cbc05f00e6018404580af07760412057c0c50186073417840238916076c31a86b50a4233fc2828b7e803f017c03980d9097a018403380af018a065c2b9856d003e00740118381064a0fbc01180af0a5610e20cbc0d9032e174416a8a15080e0fba0cbc05f00e6036466d84bb032e019c03080c50626009c04c80a300a60b8a189c9df07e2106a0cbc05f00e602bc03080c5003a0e0406c8067097a008c14385c9065e118200fc05f00e6019c030801f004e036466d8400803f017c03980d900ce007c3f883fd07de101c27740d98116165c0e4805f00e60184033802701b20c4c20b40d986ce065c04c859700be01cc0338061004e030c062806f01b208a416343678b2e017c039806700c2009c0e4878106270464361805f06260f241a843138b2e12dc24786c30a9e10120e4c09918be0fa422f84b682eb07240ba42e9891e0f7a028c26f00a10b96015860680e3244c3ce83bd1221003e007801700e10b5e1ca83f684f3226c3c182a5112505ce2c48172849b081c013420f80a6017c57841bd80a6083a087c10f17ad044e4e184b31389037643c889d0966226a05fc7f503f102ae2158b5281271edc340405583a60154013406b8ae6131a032c4cb07f1)))) (q (q (ReplayFast.packedGroup 6 0x3a666a8ce701a20dc40c38185029a0064270820301b2012464e8169077212b44ce80e7887203a2068c65100fa17cc13e8be9030e32ec3288821014e11bc23b84db00260752053c0bb003e029a067c6c3029a33541b88537010e061c21381d4817717cc06840a78be6029a043c7d500a6147c48a407f928a0d1c20b84e506e1007e04380f1003e033c44184a3097611c4237849104060264132808f071e22e403f80e707b2059c05d80e98f021f541df40e7810e03c400f80cf1106026424884bb11721424251809d01d211c4132838f011e099c250846f058e059407383d30232105c05dc37700dd021e00f80cf097603c444184a308e211bc248805f134a04040b189d30bee04941328267011e02741c78087058e22e423c807f02820a0c03180ba810f04040b18087058e0b041ee40cf8d8614ac067401f851a007c41040fb87de090a078c15709c616cc00c819080db175c0d18307080601b2046c05f051a03c407d81b700c604c4046819882f309c4117417589d217941d5416b80a6244c3d085ff01be0ce41bb852510fa0e9436586570e5105a616783b7058d04fe1a3812c824f014c483828f04b500f6110802b0e0e00f40cd862f05ea0e2a088c27508d209da07fc4a10d85034e4e082fb132103462a4857e816f1c444e98cd505110116022820c810f1024111400b801603fa041c00b02e90196029837a809700ac0884047835a0722022c147041d00de0228037052603dc0238263068e34c40ba806e808f0f5402282bf058a0a3409f8293008e34c402480d9091e052c2b784bb0b5a034428d817e808f011409f8d31009205ac06c40458096011402d829c808b0f6401b8d3100920a4c09f80d9091e03a43f780470096095c269828d059201143cd85750d8212ec15c84df04aa3244101810305e60c6a022c48f05260114269813f0b4a12fc12a8087093e0c640938451085e105a025c28d006e04fc14983fb07aa23ec0b48d31008e142406c804b09fe0f6427184af091e03a426d80b70592019449282a901a6105c1bb87d10ef21e9c17a808281a709440bc80d282d323ec1ea828d006e04fc14980d91a62142424780e902960f6422682c902d224dc2c68385082d0a7609f8d310fde02242644293846a01cc02f85028023301c1a38234801b002c008800d02090a2e11d8420851300ec25a843a850b270c3f08291129d0a060a3806e84fb08bc12e8238831f014c1d44113831e044c0984135826a011a139c339068109663c0841704e50816102869a841b014c508882482ef15d4128856f04b1051e02d820c80030f9c00040b7875e02dc06a8462815702ac3ea4139809605da096c2ad020204e208ac115028e0fda095c807025a04aa026c7df13820a944c9404180822e345c3804d04e72e140208449169e095c433426b81de1f52020c041164a120415780530585010602c804084bb128c361425b95ba23a2129c18707a1020e1cc87790f4e175c041425187ae034a127c711098d090e347822e846f05440c08661061d08d602988ab0486093c11b824305c2017c0e1807306e2047465983fb046a0944145805306920ce41d2425180be01cc08e83fb05c2070c1b88cb3046e014c45888b506920ce4222887c849f0a8c150424380a6244a11bc37705c108d665b82e0845312841da422380be0a3418b84a107fd08360038c3e828f017c146811517e2303c0a3804b06c61baa0bdc78107c62bac18e4177808a0ed20b3c037041a059c02586ea81bb1fbc01a87b902ee05ec06e421f903624544788afb122107fe29e81fe84270f1459e420b878a33da083c3c5020d06061e2818084130f143554205878a18b208dc1d70235011e0238c9c83ff040c1ab82ce83fb0fec23d80ea81270a3404940cf8c4e1244361841f09a2033a088c053092903c607d8455022203c20fcc347059d079601383cf0719077e29d852d07a107662718ace839b054418641b981ca079a002c0050579052e002814a82af00140ab4169800a05a20cfc005033d067600282e8810f001404340d1800a03420c5c00504e5000e002800282d7001411440ed800a03b205dc0050175057e002818a81a700140694127800a05aa092c00502bd044e002812681bb001409240cf800a033a03ac8d3022603743c780751192014c0ce407581ba13e403a419d91560cec25240dd8226235446988d704ba0d9421b805f103220240dc80dd03521a7c34d86190d8e32dc45d84eb033a0ce410588c305660e6c2a18bbd059a07320cec8d7119206742ad8cf68373044c02988ab069a3352089c8d704ba232c14f805f10320a040dc809701b901d646a88d704ba01d4465832d12c6202402f829e80eb097446b865701ba234c03a88bb050a22ac1a6829119aa1e3a03ac25d11ae195c06e80970f1e234c03a829d12f501d6263833b00ea097408988d703be2322089c33b022607640efc657013e03720ecc9830966260203ac09f03b2274c03a8afc83b3235c43c88c906620d1c5ca41d580a6238c3ce8291122504b60968806839b068c4b2401d801a00740be41b3801a06ca0e4c2fb0bc506f60f68c7f048e0cf20d9c01d0a0d0666002814900d209ca0cbc3550a6a0b3a0bec5110849022e4e681ed0b9208bc13d8117011500c621980308083014c155830a8047100c0d4869f0d8e13ac351869b0866) (ReplayFast.packedGroup 6 0x26000806f170600541018001172e000c029802b0e220d1c1b98b5706e216ec0c2803500f200dc5b582e703b6126c021862f0c761acc5ba800907f20fdc1ea8033007100261bb8029001200ba01acb5700061c445cb80531742125c1d185190aca2e741e9807e805f105c5ce402b93a6000a00ac239172e2cb41018029051a194400f8b8317462d5c11788b9005601d401b84a30ab218dc31a860b0d6a24c45ce85750ade057c319841e800309a45cb8029051a014c5ab8045040601440918057005e2e8404a80bf165a2e0c01a8b41026a34c400a86eb173a2e6c2b28000806b2e84001805300920e42017cb57008a00dc02880570246080c5cb8053005e02f4596402f96ae00dc101826900520a340018053006a08b45b581b30936010c23c81dd007600bc09d8b4080a301141018b5704d22e5c014805300a2056401b822d157e2daa028cb8316ae09a40018053165a08e403a80498c5e190c1328b75039e2e62022cb57170608645c1800304ce09945c8853f06d900de245807280530264001400783c608d402981d503da087a001c003000e0634001814700be0114014806500a208d411c804900b6014c1bb8cb301d6220c5ce8201050e07ec17b4003808a00a4028823504722e0c5d08037173a15940018298808b00a40288235047201941018053008a15645ab8ba1172e125c1d14045801a01240e9805b095a1a3c49183fd01ae035420681bb028e3272014cb5700a6019c43e8051174201945a0802f005201ac03e8559008a085c5ce86c9174208745cb407d80a62e0c0e982350aba07b40f982dd042e2e7403e8127122501f65c1833305f614f424983d30a5e242420f8b9f13ea10c4481406b80d6019c0288ba100ca074c029837706e22fa42d88883000601f4199849307a62e7c1be82b480fb014411a800307f600a403282390092014c05787b880d700a40288065046a08e4024806b03861ee2035cb8300ca01bc11a805303da0892014c05117422e0c5ab8b41072218c42fe86350cb6019411a8239012a080c091802902822e742b282a706022e5c16884ad143e0ecc491402980a2017c5d08b8316ae2d041c886350cb600a45f58ace8053014c02f805117062e8411a820300d60ccc56781d519ce09a4014406b80be048c11a820305320dac181406781be0a04567402980522dd45cc8b57039e2ffc36c405180ce2dd4028823500ca2d5c5c1822d165a01d4317867b0946074c0298b9f00d60fa45cc8d1f083201f404b814b096e071415a407d80a6244c3d0852506ee10b4365406b80b6135c0ce40679082014611a806516ae2e0c1168b2d00ea18dc305802b0946074c101805b00a607b40338b9700a201ac4988b9d0066123c1c384d301da15740e589aa80eb0484039c01f174501ae02d8bc1032a061c5ba805100ca08d41168b2d00ce2e5c658814704d22d5c0158b830406014c31786370c6a190c30586b5039e24c45ce8033174601ac010800d08ba035c5cd80a11722286c5cf406b80a6244c022876d103a0ddc0ba882280a3019411a822d028e016c0288bc1030e065410a8853018d01460328235045a07bc0e9806b00ca08d4116814703a6016c02884730292119c0bb807c80d7092c07a829700660522034c18b001a0522033c3b3133e019611a805b00ce01a413b827b030e065405a808500773244134815b051a2d5c5b58203170608bc4bc8b97078218fc31d864b0c5e01945a0800d00761bac5be83c7173501a611a806702b60752033c231046901862a182048083037c43e40098f36339c004403b81aa075c0cf84fe8067007c0354021965a04a45a04019882a00841f583d0802714d429d80f1028a036403e400f83e23242001c5ff0006019c06880870032018440a82870272003c0df87b8801f000c068806700c20064043881502720a1c3dc8be90b76000c068806700c20064043881502720e1c60180130d8601a434081310166046c436400380ce018401d811d0066017c0df828d001e0d8c5f485bb0b7a04540018113076900ee01d874880073484606800280770d1c1b985bd037e061c0c2806700c2026414684db09c220fc05d814d076a01cc108827b0952234c46a881900761dac17a804080e724fc5dc868f03d22f2a033c46508de11c423a807300ce133403a8beb0176061c114407580e6019c4418a2d098e11d42388465029a0d1c1b88373030a061c2dd813d04b210e425680b904220b9c05b40738032220a033c14d046a274c11a83790faa1c4403984c70fea131c40c807517490186030823500c2053412b84db09c20de43ea883f051a02ec37a89d300e6019c28f85130a1e0fcc061878108fd019e3fa88d480c3014c00986c301a219640438019029a254c05580cf00be33540338061064e0a6c05340cf8032004c101814d01ce0344009801908b6037406740e785fe339c0df813f08fd029e4888917103621ac487408780260064101814d08ca124c2478231010e017c0038cbb074e16ec2de8287133e02ac0bd83be810f0534043805300e2147c1d9818e8027004c24984bd0af9004e5f58187030a336c14685f308461e6c00c80d1029a029c2378477099e057c0098a23076a02ac02981fd02d5006626d84e10032336c14680a680330d1c2708203029a006466a837119ce06140c380e9120a1b0c07f835101cd)) (q (ReplayFast.packedGroup 6 0x31fc5e08a950e9a061c11f402d84761af401b400f86d6324427b800f07ea300c0f7801d152a1d34124826101ea14a4167402186d6003400b8007054a004c4e18589003e058401c830f0476300c4d380a502c20dac14f800d002e001c152801f0026270c2c48039061e08ec63f8c03009e337415481b10bba0dbc3368acf06b6060401d8021003626bc119802d058e079c1a989bb0faa00c413c403b83020c3c084823b18fe25ba01cc00d054a0dac00b8007159e054401bc09f113500ce0a885890d7a08dc330810d0c4226bc42c816d037226ea015ca9501a627ac013c0910d81008600682a506d60a7c0b0810b021a006c045896e803f0cb419589c303fe226a00bc00d054a0dac567829f02c20a34010831f004e13ea006c36b159e05843ee80330bce007c13c800d0f8a0c7c35c87e10fb20cd4473401386d60762006c01706d62b3c14f816100561f841aa801305920b3c3db80d5001a05f2015c36b003e09e43ee85e7002e006c2c4832b006600ac01b804d05f6011c07c86670a3a112a01bc3050a720b2c0c484330fb61cac33f854d01c100ae00680e506d6007c13c87dd0bce00cc567829f02c205c421980f70fb605f42e481bd0e5600b2013c09b0055005e1b5829f159e058404e809f011e09e401b8027002e018c0bc402786d62b3c01b826102c20a7c045828d01ea009c167853905dd00de146816106d60a7c56780350f8a022c0278c0300ae03d401382ef032e09ac3f0865701de1f6a013c28d004e03d40b0836b053e2b3c01a87c5065611e404587bb00661f743de866b0cce194c32e80370552323c0aa81cd0fae1f642c181e4806f0a340b0836b053e2b3c01a87c506561f742f3803300520b2c3f0851d02a61f641e580e2806b0274015403386d606d40d681a70fb6006c4af8782805f08cc4d7402d86d6013400680e5159e0a7c0b0828d005600b400381b1054a1d340818279065605442f1866d0c4205b2016c36b0f760bbc01681030f0500b6146816106d60a7c567800d00561f1402685430c8a069c19585e30cce00b407b817c805b139c2de84f504161f841aa841d09bd00ae122833f026e020c126402986aa0b2416380f303bd00861b58acf054a058401086b9136900861b58acf067e0dac00f8279054a0584567829f048a06c4146820700420c8c0ae8083068900862c889c30bba239a00fc36b002b027c567400792fa0a944c04003800e2b44010800300a6007c00a81c70be62194488402180060f341bb8028803f053c02980290676244200ac003002a014c1bb891112fe26f406f85ff068e074444c89bf06622e02001c0350006001c22387d5002a00ac41680df0bfe21941a38021050a16ec2dc83710cae060c00f8295064200cc154802f052225bc30489c08057111c3ea833b0056211406f85ff005a1fca015c4470faa00dc19d83cd01be17fc1a38609005614fc44e85a7138900de19d83cd12c2037c2ff888d0cae25ca01ac003000e111c3ea801500a6075440d8915079a0bf2001c007088e1f540298beb119a17cc0c3871100b6075443e8bc10bfe229411d8002805b195c4314007802a037c2ff8377000e1c441a3886506e216ec2dc8183076620b41428021005200b400f829506420aa40178033052227041cd896e80671eec03687de805f25341cd8934805b195c10d8403195900ae42289830c122582003c3770bfe037c00a805303aa01c4488891710fa3244601800704761e6c5f586dd04e623f200ac05319ce2eb42fa85ef002a037c4e9833910fa07540388911122e23f42d38c02805326ec3ed8291129100863c1889b0522221a00fc9810f8a0a4449d4015975a17bc2ea85f5037e339c211805313a60ce409681d51226242c488879d122e245447e83cd09d2113c1ae858900c223c2000c009045a000400a801f0826052200fc001159e00540cb8009045a01bc27e87d5003604ac1fd8033059e1894193833f0a16007c449898f0cae25f200fc01f054a26ec44d86571301007e3dd83090fb5006e424885f054a1dca00ac009045a032a000c7d50002014c101801f0012120c4cf822d091200541018c5b087e08ac58b8b59025e00fc02e8489003e2d8200ac7d50406316c58b83890cf21834016828d0012267c5ac8d2d024600540f7801b011e041200ac1d500de1c4443283d50b7601fa004c0530faa08bc4bc800903aa01bc38889d3068e21941b885bb030a0c7421f803300fe0f540fc40098faa08bc4bc82030002316c5ac8b4704560a3425782690782190433b800903ee06cc00a8b390126018c044800b09ce16f424e886505da2a54099807b08d60fec57040158cca0002004c05b159e09ec13b8193067202c46654003922e1b7447e40018002000c13f800880072e0c000800901f60054001802f1806091c000800900522cb40158b57006e012c317868907ca00d402a802101aa035c5be8d09173500860158015000600bc6018247000200d402a80c900122d5c014820300a62d04010839e806b0274001402f8002267c015c001001200541178029814625e200ac06f00120004001871101fd0026001800101fa00040048231143e000c347811f03e600a4146842880132e84000805303c224fc5968b6b17062d5c04a803c800300540018009000200a41278458802b2e0c004800100522e8411385570f1d) (q (ReplayFast.packedGroup 5 0xa7c56787c90016259c000804d0bbe001401a897d001e0fac0468279034a0544008898f0152002432b899503be097428f401180de0fac01a897d0382043c00881f103de004c00e816f00d1004e0e085c909ce13dc4c481eb048202944ca8173131500460d9816f045d003e1fd8003000e0a34037829f159e001401a897d0016259c000804d0a861f2420881010812263c054898b0d8a043434f86530012078c16f82a900520b1c4ca83530cae09e2004cc91001208c2002c003159e0a7c005800100de09940628905091e033430f838e8003000c56780070022000c0028279000e000400d87c90356004c4be800d0bb20cc40078003000a09e4567829f00de001c219898f0a721cac11e80ad0a8e12f4129400f8a720622000c001000b000c00a40018006001c009897d0016259c3e48acf00de003413c81a502a200040278c03046626244c580a509d2138c4ca85d902e50006001829f159e0004447801300de003c0f781f100160924123826f04e20a3411c8529012615f412f814105760012000c00700061f2413c801312fa003c567829f00de08b425e814300320f444c780a9000211dc32b8c0301b62652009c00300de2b3c14f828d0069003e001829f0462000c0378c91159e07dc14f828d0d82151c39580008017000c567829f00de0a340f681f7001622f401380808017000c567806f053e07b40d9828d001e045c00584d8801f003c001829f011601ba007c00304f2001c007897d02a20d743e481a5001a01342ef829f00de0fd44c484e9014a2b3c00d81f51316042c2a082130b1200462718994801f000c567806f053e07b412282b10221000e0068003046a003c3c7829111760cec00884f90bfe0d1c60b828b0a7d003e00682a3000608d403b833b0f8a0ddc1a788bf0fb61f843c1800f04760682007c3470a7d003600380531226264400188d300ee0cec4c0800d18060d3c4e18377117e26ec3ea865711350036003899100a6244c00188d300ee0cec4c0823b00a6244c1bb834f117e26ec4e181a11135001e146836b02c20a7c567800d03620a9400b8007003e004c4e185dd0b120084330865d0cbe183c33386cd001e00b411d8249004a00ac00d4025934e029400f81b106b60a34045896f0e9a00cc135889b004a0302016c9a7014a06c41ad836b18fe00bc54a874d041209ac27380c1178201640a14021801a0a9400989c30bba0dac00b8007159e0a7c0b0828d0042003c4d3803109ce13c427a802d18fe00bc54a874d041611ac34d80ef07f6207c4dd402f86d6013c63f896f152a1d342a2802e806305841b5829f159e00341528021002e001c00989c3005a) (ReplayFast.packedGroup 2 0x40018cd50009000e0008003000b01bc04c81468007000402983790082000402f805310360ddc48881af028e238c66d89151966245c07589130e4a32ec2dd83270352008c34d88f1067223f42c481a102a209b40834001851a001c006800300de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19824 : (runProg 6 (evenMask 217) (s19824,get4 s19824 0) p19824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h70 h82 h88 h90 h92 h100 h102 h106 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u118 (R u102 (R u70 Z1960 70) 102) 118)
  have u104 := (R u118 (R u102 (R u70 Z1966 70) 102) 118)
  have u98 := (R u118 (R u102 (R u70 Z1969 70) 102) 118)
  have u110 := (R u118 (R u102 (R u70 Z1970 70) 102) 118)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19824 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4921,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z969,Z6018,Z969,Z969⟩,Z2252,Z3326⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z5084,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u24 Z1184 24),Z6338,(R u24 Z1184 24),(R u24 Z1184 24)⟩,Z2541,Z3661⟩,⟨⟨(R u106 (R u90 Z501 90) 106),(R (R Z5363 u36 36) u100 100),(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨(R Z1418 u26 26),Z6688,(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R u49 Z2914 49),Z4080⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5669 u36 36) u100 100) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7636 u92 92) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z3123 u92 92),Z4755⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4947,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z985,(R Z6172 u82 82),Z985,Z985⟩,Z2317,Z3456⟩,⟨⟨(R u70 Z294 70),Z5179,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R u24 Z1200 24),(R (R Z6468 u92 92) u104 104),(R u24 Z1200 24),(R u24 Z1200 24)⟩,(R u113 Z2623 113),Z3761⟩,⟨⟨Z562,Z5410,Z562,Z562⟩,⟨Z1496,(R Z6781 u92 92),Z1496,Z1496⟩,(R (R Z2989 u26 26) u42 42),Z4270⟩,⟨⟨Z758,(R (R Z5762 u36 36) u100 100),Z758,Z758⟩,⟨Z1886,(R (R Z7751 u98 98) u104 104),Z1886,Z1886⟩,Z3189,(R Z4796 u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4989,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1046,(R Z6212 u82 82),Z1046,Z1046⟩,(R u127 (R u79 Z2443 79) 127),Z3505⟩,⟨⟨(R Z375 u6 6),Z5236,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R u90 Z1321 90),(R (R Z6540 u98 98) u101 101),(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R Z2695 u120 120),Z3849⟩,⟨⟨Z609,(R Z5461 u120 120),Z609,Z609⟩,⟨(R u90 Z1532 90),(R (R Z7130 u98 98) u104 104),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u63 Z3024 63),(R (R Z4514 u36 36) u100 100)⟩,⟨⟨(R u79 Z791 79),(R (R (R Z5786 u36 36) u100 100) u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,(R Z2107 u42 42),(R u127 Z3252 127),Z4837⟩⟩,⟨⟨⟨Z173,(R (R Z5019 u36 36) u100 100),Z173,Z173⟩,⟨(R u70 Z1110 70),(R Z6256 u98 98),(R u70 Z1110 70),(R u70 Z1110 70)⟩,(R u49 Z2515 49),Z3595⟩,⟨⟨(R u65 Z452 65),Z5316,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1388 u92 92),Z6590,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u118 (R u102 Z2798 102) 118),Z3885⟩,⟨⟨(R u79 Z658 79),(R (R Z5588 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7277 u82 82) u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z3086,Z4708⟩,⟨⟨(R Z889 u26 26),Z5958,(R Z889 u26 26),(R Z889 u26 26)⟩,(R (R u106 (R Z2187 u98 98) 106) u110 110),(R u63 Z3270 63),(R (R Z4867 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4927 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,Z6106,Z973,Z973⟩,(R u106 Z2272 106),Z3355⟩,⟨⟨(R u70 Z275 70),(R Z5099 u120 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u24 Z1188 24),(R Z6412 u98 98),(R u24 Z1188 24),(R u24 Z1188 24)⟩,(R u49 Z2549 49),Z3697⟩,⟨⟨(R u15 Z518 15),Z5372,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1464,Z6708,Z1464,Z1464⟩,(R u49 Z2929 49),Z4106⟩,⟨⟨(R u79 Z745 79),(R (R Z5709 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7670 u92 92) u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u63 Z3128 63),Z4769⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4951,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z989 24),(R (R Z6186 u82 82) u92 92),(R u24 Z989 24),(R u24 Z989 24)⟩,(R Z2344 u110 110),Z3463⟩,⟨⟨(R u15 Z318 15),Z5197,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1235,(R Z6484 u92 92),Z1235,Z1235⟩,(R u113 Z2634 113),Z3765⟩,⟨⟨Z579,Z5414,Z579,Z579⟩,⟨Z1502,(R Z6829 u98 98),Z1502,Z1502⟩,(R u106 Z2994 106),Z4292⟩,⟨⟨(R u15 Z762 15),(R (R Z5766 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1980,(R (R Z7827 u104 104) u110 110),Z1980,Z1980⟩,(R Z3201 u54 54),Z4801⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5002 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1053,(R (R Z6220 u82 82) u110 110),Z1053,Z1053⟩,Z2465,Z3555⟩,⟨⟨Z406,(R (R Z5248 u36 36) u100 100),Z406,Z406⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z6552 u98 98),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,(R (R Z2699 u100 100) u120 120),Z3861⟩,⟨⟨(R Z615 u92 92),(R (R Z5469 u36 36) u100 100),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u90 Z1538 90),(R Z7185 u82 82),(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R u127 Z3049 127),Z4540⟩,⟨⟨Z810,Z5831,Z810,Z810⟩,(R u106 Z2113 106),(R u127 Z3257 127),(R (R Z4849 u36 36) u100 100)⟩⟩,⟨⟨⟨Z181,Z5049,Z181,Z181⟩,⟨Z1129,Z6272,Z1129,Z1129⟩,(R u113 Z2527 113),Z3615⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z5325,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1393,(R Z6620 u101 101),Z1393,Z1393⟩,(R u63 Z2814 63),Z3986⟩,⟨⟨Z678,(R Z5605 u120 120),Z678,Z678⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7346 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z3094,(R Z4728 u120 120)⟩,⟨⟨Z940,Z5968,Z940,Z940⟩,Z2198,(R u63 Z3274 63),Z4899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4935,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z977 24),(R Z6130 u98 98),(R u24 Z977 24),(R u24 Z977 24)⟩,(R u106 Z2281 106),Z3412⟩,⟨⟨(R u70 Z284 70),(R (R Z5128 u36 36) u100 100),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u24 Z1192 24),Z6432,(R u24 Z1192 24),(R u24 Z1192 24)⟩,(R u113 Z2569 113),Z3719⟩,⟨⟨(R u79 Z543 79),(R (R Z5378 u36 36) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1478,(R Z6748 u82 82),Z1478,Z1478⟩,(R u113 Z2943 113),Z4176⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5714 u36 36) u100 100) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1788 u36 36),(R (R Z7690 u98 98) u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z3154 127),(R Z4781 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4962,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R Z6194 u82 82) u98 98),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,Z2358,Z3489⟩,⟨⟨(R u79 Z340 79),Z5204,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1262 90),(R Z6496 u98 98),(R u90 Z1262 90),(R u90 Z1262 90)⟩,Z2658,Z3799⟩,⟨⟨Z588,Z5431,Z588,Z588⟩,⟨Z1510,(R (R Z6865 u104 104) u110 110),Z1510,Z1510⟩,Z3002,(R (R Z4332 u36 36) u100 100)⟩,⟨⟨(R u15 Z766 15),(R (R Z5777 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,(R (R Z2025 u101 101) u104 104),(R u118 Z3218 118),(R Z4810 u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5009 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1072,(R Z6232 u82 82),Z1072,Z1072⟩,Z2499,Z3572⟩,⟨⟨(R u65 Z434 65),(R (R Z5273 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z6560 u98 98),Z1341,Z1341⟩,(R u118 (R u113 Z2731 113) 118),Z3873⟩,⟨⟨(R u15 Z621 15),Z5495,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1542,(R (R Z7235 u82 82) u92 92),Z1542,Z1542⟩,(R u127 Z3057 127),(R (R Z4574 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5857 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2135,(R u127 Z3261 127),Z4857⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5053,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1168,Z6290,Z1168,Z1168⟩,(R u113 Z2531 113),Z3632⟩,⟨⟨Z486,(R (R Z5342 u36 36) u100 100),Z486,Z486⟩,⟨Z1402,(R Z6642 u104 104),Z1402,Z1402⟩,(R u127 Z2847 127),(R (R Z4010 u36 36) u100 100)⟩,⟨⟨Z694,(R (R Z5615 u36 36) u100 100),Z694,Z694⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z7429 u92 92),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,Z3108,Z4740⟩,⟨⟨Z950,(R Z5990 u98 98),Z950,Z950⟩,Z2224,(R u127 Z3296 127),Z4909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4941,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z981 24),(R Z6156 u110 110),(R u24 Z981 24),(R u24 Z981 24)⟩,Z2295,Z3434⟩,⟨⟨(R u102 (R u70 Z289 70) 102),(R (R Z5153 u36 36) u100 100),(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨(R u24 Z1196 24),(R (R Z6454 u92 92) u98 98),(R u24 Z1196 24),(R u24 Z1196 24)⟩,(R u49 Z2598 49),Z3756⟩,⟨⟨(R u79 Z551 79),Z5395,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,(R Z6759 u82 82),Z1491,Z1491⟩,(R u113 Z2958 113),Z4210⟩,⟨⟨(R u79 Z753 79),Z5741,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1813 u100 100),(R (R (R Z7741 u98 98) u101 101) u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u127 Z3165 127),Z4787⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4981 u36 36) u100 100),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R Z6202 u82 82) u101 101),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,(R u63 (R u15 Z2417 15) 63),Z3496⟩,⟨⟨(R u79 Z346 79),Z5211,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1268 90),Z6522,(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R Z2671 u36 36),Z3830⟩,⟨⟨Z600,Z5443,Z600,Z600⟩,⟨(R u90 Z1527 90),(R (R Z7046 u82 82) u104 104),(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R u106 (R u90 Z3007 90) 106),Z4496⟩,⟨⟨(R u79 Z786 79),(R (R Z5782 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2039,(R u127 Z3248 127),Z4827⟩⟩,⟨⟨⟨Z141,(R (R Z5015 u36 36) u100 100),Z141,Z141⟩,⟨(R u24 Z1077 24),(R Z6246 u92 92),(R u24 Z1077 24),(R u24 Z1077 24)⟩,(R Z2505 u104 104),Z3582⟩,⟨⟨(R u65 Z446 65),(R Z5307 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,(R Z6576 u104 104),Z1356,Z1356⟩,(R u118 Z2788 118),Z3880⟩,⟨⟨(R u79 Z646 79),Z5504,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1550,(R (R Z7258 u82 82) u104 104),Z1550,Z1550⟩,Z3071,Z4636⟩,⟨⟨(R Z885 u26 26),(R Z5870 u120 120),(R Z885 u26 26),(R Z885 u26 26)⟩,(R u106 Z2178 106),(R u63 Z3266 63),(R (R Z4863 u36 36) u100 100)⟩⟩,⟨⟨⟨Z194,(R (R Z5063 u36 36) u100 100),Z194,Z194⟩,⟨(R Z1179 u88 88),(R Z6312 u98 98),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2536 113),Z3641⟩,⟨⟨Z496,Z5350,Z496,Z496⟩,⟨Z1412,(R Z6660 u110 110),Z1412,Z1412⟩,(R Z2855 u120 120),(R Z4038 u120 120)⟩,⟨⟨(R u70 Z708 70),Z5648,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7473 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z3119 u92 92),(R Z4748 u120 120)⟩,⟨⟨Z964,(R Z5998 u101 101),Z964,Z964⟩,Z2241,Z3317,Z4917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4922,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,Z6028,Z970,Z970⟩,Z2261,Z3327⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z5087,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u24 Z1185 24),(R Z6402 u92 92),(R u24 Z1185 24),(R u24 Z1185 24)⟩,(R u49 Z2543 49),Z3665⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z5368,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R Z1420 u26 26),(R Z6692 u110 110),(R Z1420 u26 26),(R Z1420 u26 26)⟩,(R u49 Z2917 49),(R (R Z4081 u36 36) u100 100)⟩,⟨⟨(R u79 Z742 79),(R (R Z5670 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7645 u92 92) u98 98) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3124,(R (R Z4758 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4948,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,(R Z6174 u82 82),Z986,Z986⟩,Z2318,Z3458⟩,⟨⟨Z300,(R Z5187 u120 120),Z300,Z300⟩,⟨(R u24 Z1201 24),(R Z6472 u92 92),(R u24 Z1201 24),(R u24 Z1201 24)⟩,(R u113 Z2624 113),Z3762⟩,⟨⟨Z565,Z5411,Z565,Z565⟩,⟨Z1497,(R (R Z6822 u92 92) u104 104),Z1497,Z1497⟩,(R (R Z2990 u26 26) u42 42),(R (R Z4274 u36 36) u100 100)⟩,⟨⟨(R u15 Z759 15),(R (R Z5763 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1894 u38 38),(R (R Z7753 u98 98) u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3196,Z4797⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4990,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1048,(R Z6214 u82 82),Z1048,Z1048⟩,(R u127 (R u79 Z2446 79) 127),Z3517⟩,⟨⟨(R u70 Z380 70),(R (R Z5237 u36 36) u100 100),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u90 Z1324 90),(R (R Z6542 u98 98) u104 104),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R (R Z2696 u100 100) u120 120),Z3854⟩,⟨⟨(R Z612 u92 92),Z5462,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u90 Z1533 90),(R Z7153 u104 104),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u63 Z3025 63),(R (R Z4516 u36 36) u100 100)⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5787 u36 36) u100 100) u120 120),(R u79 Z792 79),(R u79 Z792 79)⟩,(R Z2108 u42 42),(R u127 Z3253 127),Z4838⟩⟩,⟨⟨⟨Z175,(R (R Z5020 u36 36) u100 100),Z175,Z175⟩,⟨(R u118 Z1111 118),Z6260,(R u118 Z1111 118),(R u118 Z1111 118)⟩,(R u49 Z2524 49),Z3596⟩,⟨⟨Z455,(R (R Z5317 u36 36) u100 100),Z455,Z455⟩,⟨(R Z1389 u92 92),Z6600,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u118 (R u102 Z2799 102) 118),Z3886⟩,⟨⟨(R u79 Z659 79),(R Z5595 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7284 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z3087,(R Z4710 u120 120)⟩,⟨⟨Z917,Z5960,Z917,Z917⟩,(R (R u106 (R Z2188 u98 98) 106) u110 110),(R u63 Z3271 63),Z4890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4932,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z974,Z6108,Z974,Z974⟩,Z2275,Z3357⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z5116,(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨(R u24 Z1189 24),Z6416,(R u24 Z1189 24),(R u24 Z1189 24)⟩,(R u49 Z2550 49),Z3701⟩,⟨⟨(R u15 Z519 15),(R (R Z5374 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1465,(R Z6731 u82 82),Z1465,Z1465⟩,(R u49 Z2930 49),Z4108⟩,⟨⟨(R u79 Z746 79),(R (R Z5711 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z7672 u92 92) u104 104),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u63 Z3140 63),Z4771⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4955,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z990,(R (R Z6188 u82 82) u92 92),Z990,Z990⟩,(R (R Z2345 u101 101) u110 110),Z3465⟩,⟨⟨(R u15 Z320 15),(R (R Z5198 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1257 u26 26),(R Z6490 u92 92),(R Z1257 u26 26),(R Z1257 u26 26)⟩,(R u113 Z2635 113),Z3774⟩,⟨⟨Z580,(R Z5415 u120 120),Z580,Z580⟩,⟨Z1503,(R Z6832 u104 104),Z1503,Z1503⟩,(R u90 Z2995 90),Z4300⟩,⟨⟨(R u15 Z763 15),(R (R Z5774 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2001,(R Z7831 u104 104),Z2001,Z2001⟩,(R u118 Z3208 118),Z4802⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5006,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1063,(R Z6222 u82 82),Z1063,Z1063⟩,Z2477,Z3559⟩,⟨⟨(R u1 Z414 1),(R (R Z5258 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R Z6554 u98 98) u110 110),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,Z2700,Z3863⟩,⟨⟨(R Z616 u92 92),(R (R (R Z5470 u36 36) u100 100) u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u90 Z1539 90),(R (R Z7195 u82 82) u104 104),(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R u127 Z3050 127),(R Z4542 u120 120)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5832 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u106 Z2116 106),(R u127 Z3258 127),Z4851⟩⟩,⟨⟨⟨Z184,Z5050,Z184,Z184⟩,⟨(R u24 Z1130 24),Z6276,(R u24 Z1130 24),(R u24 Z1130 24)⟩,(R u113 Z2528 113),Z3616⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z5326,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1399,(R Z6632 u104 104),Z1399,Z1399⟩,(R u63 Z2815 63),Z3998⟩,⟨⟨Z690,Z5606,Z690,Z690⟩,⟨Z1606,(R (R Z7355 u98 98) u104 104),Z1606,Z1606⟩,Z3096,Z4734⟩,⟨⟨Z941,Z5970,Z941,Z941⟩,Z2212,(R u127 Z3291 127),(R Z4901 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4937,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z978,(R Z6132 u98 98),Z978,Z978⟩,(R u106 Z2284 106),Z3417⟩,⟨⟨(R u102 (R u70 Z286 70) 102),(R (R Z5138 u36 36) u100 100),(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨(R u24 Z1193 24),(R Z6436 u110 110),(R u24 Z1193 24),(R u24 Z1193 24)⟩,(R u118 (R u113 Z2572 113) 118),Z3735⟩,⟨⟨(R u79 Z544 79),(R (R (R Z5379 u36 36) u100 100) u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1479,(R (R Z6752 u82 82) u92 92),Z1479,Z1479⟩,(R u113 Z2946 113),Z4194⟩,⟨⟨(R u79 Z750 79),(R (R Z5715 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1789 u36 36),(R Z7694 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z3162 127),Z4782⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4963 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z6196 u82 82) u98 98),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,Z2364,Z3491⟩,⟨⟨(R u79 Z341 79),(R Z5205 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1264 90),Z6500,(R u90 Z1264 90),(R u90 Z1264 90)⟩,Z2665,Z3800⟩,⟨⟨Z590,Z5432,Z590,Z590⟩,⟨Z1514,(R Z6866 u104 104),Z1514,Z1514⟩,(R u106 Z3003 106),Z4424⟩,⟨⟨(R u15 Z767 15),(R (R Z5779 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,(R (R Z2027 u101 101) u104 104),(R u118 Z3221 118),Z4811⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5010,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1074,Z6234,Z1074,Z1074⟩,(R (R Z2501 u104 104) u110 110),Z3575⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5274 u36 36) u100 100) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R Z6566 u98 98),Z1343,Z1343⟩,(R u118 (R u113 Z2733 113) 118),Z3874⟩,⟨⟨(R u15 Z622 15),Z5497,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1543 90),(R (R Z7241 u82 82) u104 104),(R u90 Z1543 90),(R u90 Z1543 90)⟩,(R u127 Z3061 127),(R (R (R Z4578 u36 36) u100 100) u120 120)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5860 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u106 Z2165 106),(R u127 Z3263 127),Z4858⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z5054 u120 120),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1171,Z6292,Z1171,Z1171⟩,(R u113 Z2532 113),Z3633⟩,⟨⟨(R u90 Z488 90),Z5344,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1403,(R Z6644 u104 104),Z1403,Z1403⟩,(R u127 Z2849 127),(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R Z695 u6 6),(R (R Z5616 u36 36) u100 100),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z7437 u104 104),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,Z3111,(R (R Z4741 u36 36) u100 100)⟩,⟨⟨Z952,(R Z5992 u98 98),Z952,Z952⟩,Z2236,(R u127 Z3297 127),(R (R Z4911 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4942 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z982 24),Z6160,(R u24 Z982 24),(R u24 Z982 24)⟩,Z2300,Z3437⟩,⟨⟨(R u70 Z290 70),(R (R (R Z5154 u36 36) u100 100) u120 120),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u24 Z1197 24),(R (R Z6456 u92 92) u98 98),(R u24 Z1197 24),(R u24 Z1197 24)⟩,(R u49 Z2610 49),Z3758⟩,⟨⟨(R u79 Z555 79),Z5404,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1492,(R Z6761 u82 82),Z1492,Z1492⟩,Z2961,(R (R Z4214 u36 36) u100 100)⟩,⟨⟨(R u79 Z754 79),Z5748,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1814 u100 100),(R (R Z7748 u98 98) u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z3166 127),Z4788⟩⟩,⟨⟨⟨Z88,Z4986,Z88,Z88⟩,⟨Z1023,(R (R Z6204 u82 82) u101 101),Z1023,Z1023⟩,(R u63 (R u15 Z2420 15) 63),Z3498⟩,⟨⟨Z349,(R (R Z5212 u36 36) u100 100),Z349,Z349⟩,⟨(R u90 Z1271 90),(R Z6534 u98 98),(R u90 Z1271 90),(R u90 Z1271 90)⟩,Z2682,Z3842⟩,⟨⟨Z602,(R (R Z5444 u36 36) u100 100),Z602,Z602⟩,⟨Z1528,(R Z7048 u82 82),Z1528,Z1528⟩,(R u90 Z3009 90),Z4500⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5783 u36 36) u100 100) u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2040,(R u127 Z3249 127),(R (R Z4828 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5016 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z1078 24),(R Z6248 u92 92),(R u24 Z1078 24),(R u24 Z1078 24)⟩,(R u49 Z2509 49),Z3585⟩,⟨⟨(R u65 Z447 65),(R Z5310 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,Z6580,Z1364,Z1364⟩,(R u118 (R u102 Z2789 102) 118),Z3881⟩,⟨⟨(R u79 Z647 79),(R Z5506 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7273 u82 82) u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z3073,(R Z4638 u120 120)⟩,⟨⟨(R Z886 u26 26),(R Z5872 u120 120),(R Z886 u26 26),(R Z886 u26 26)⟩,(R (R u106 (R Z2183 u98 98) 106) u110 110),(R u63 Z3267 63),(R (R Z4864 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5073,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1180 u88 88),Z6316,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2537 113),Z3642⟩,⟨⟨(R u90 Z497 90),Z5352,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1413,Z6664,Z1413,Z1413⟩,(R u24 Z2878 24),Z4046⟩,⟨⟨(R u70 Z711 70),(R Z5651 u120 120),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7581 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z3120 u92 92),Z4749⟩,⟨⟨Z965,(R Z6002 u104 104),Z965,Z965⟩,Z2242,Z3318,(R Z4918 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4924,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z971 24),(R Z6102 u82 82),(R u24 Z971 24),(R u24 Z971 24)⟩,(R u106 Z2269 106),Z3351⟩,⟨⟨(R u65 Z232 65),Z5091,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1186 24),(R Z6404 u92 92),(R u24 Z1186 24),(R u24 Z1186 24)⟩,(R u49 Z2544 49),Z3680⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R Z5370 u120 120),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1447,(R Z6700 u110 110),Z1447,Z1447⟩,(R u49 Z2920 49),Z4102⟩,⟨⟨(R u79 Z743 79),(R (R Z5671 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z7647 u92 92) u98 98),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R u63 Z3126 63),(R Z4765 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4949 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z987 24),(R Z6182 u82 82),(R u24 Z987 24),(R u24 Z987 24)⟩,(R (R Z2342 u101 101) u110 110),Z3460⟩,⟨⟨(R u15 Z309 15),Z5193,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1202 24),(R Z6474 u92 92),(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u113 Z2632 113),Z3763⟩,⟨⟨Z568,(R Z5412 u120 120),Z568,Z568⟩,⟨Z1499,(R Z6824 u92 92),Z1499,Z1499⟩,(R (R Z2991 u26 26) u42 42),(R (R Z4275 u36 36) u100 100)⟩,⟨⟨(R u15 Z760 15),(R (R Z5764 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1896 u38 38),(R Z7824 u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R Z3199 u54 54),Z4798⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4992 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1051,(R Z6216 u82 82),Z1051,Z1051⟩,(R u127 (R u79 Z2447 79) 127),Z3547⟩,⟨⟨(R u70 Z390 70),(R Z5244 u120 120),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u90 Z1333 90),(R (R Z6544 u98 98) u104 104),(R u90 Z1333 90),(R u90 Z1333 90)⟩,(R Z2697 u100 100),Z3858⟩,⟨⟨Z613,Z5463,Z613,Z613⟩,⟨Z1535,(R (R Z7176 u82 82) u92 92),Z1535,Z1535⟩,(R u63 Z3037 63),Z4524⟩,⟨⟨(R u79 Z793 79),(R (R Z5788 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,(R u106 Z2110 106),(R u127 Z3254 127),(R (R Z4839 u36 36) u100 100)⟩⟩,⟨⟨⟨Z178,(R Z5044 u120 120),Z178,Z178⟩,⟨(R u118 (R u70 Z1112 70) 118),(R Z6262 u101 101),(R u118 (R u70 Z1112 70) 118),(R u118 (R u70 Z1112 70) 118)⟩,(R u113 Z2525 113),Z3613⟩,⟨⟨Z459,Z5323,Z459,Z459⟩,⟨(R Z1390 u92 92),(R (R Z6616 u101 101) u110 110),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R u118 Z2801 118) u120 120),Z3978⟩,⟨⟨(R u79 Z660 79),Z5596,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7338 u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z3091,(R Z4712 u120 120)⟩,⟨⟨Z938,(R Z5962 u82 82),Z938,Z938⟩,Z2189,(R u63 Z3272 63),Z4892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4933,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z975 24),Z6120,(R u24 Z975 24),(R u24 Z975 24)⟩,Z2278,Z3359⟩,⟨⟨(R u70 Z281 70),(R (R Z5117 u36 36) u100 100),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u24 Z1190 24),(R Z6422 u104 104),(R u24 Z1190 24),(R u24 Z1190 24)⟩,(R u49 Z2551 49),Z3704⟩,⟨⟨(R u15 Z531 15),(R (R Z5376 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,Z6733,Z1470,Z1470⟩,(R u49 Z2932 49),(R (R Z4152 u36 36) u100 100)⟩,⟨⟨(R u79 Z747 79),(R (R Z5712 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z7679 u92 92),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u127 Z3151 127),Z4773⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4956 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1006,(R Z6190 u82 82),Z1006,Z1006⟩,Z2351,Z3467⟩,⟨⟨(R u79 Z334 79),Z5200,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1259 u26 26),(R Z6492 u92 92),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2636 113),Z3793⟩,⟨⟨Z581,(R Z5416 u120 120),Z581,Z581⟩,⟨Z1504,(R (R Z6841 u98 98) u104 104),Z1504,Z1504⟩,(R u90 Z2998 90),(R Z4302 u120 120)⟩,⟨⟨(R u15 Z764 15),(R (R Z5775 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2002,(R u118 Z3212 118),(R (R Z4803 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5007,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1070,(R Z6224 u82 82),Z1070,Z1070⟩,Z2478,Z3560⟩,⟨⟨(R u1 Z415 1),(R Z5265 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z6556 u98 98) u110 110),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,(R u49 Z2719 49),Z3866⟩,⟨⟨(R Z617 u92 92),(R (R Z5471 u36 36) u100 100),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1540,(R (R (R Z7231 u82 82) u92 92) u104 104),Z1540,Z1540⟩,(R u127 Z3051 127),(R Z4544 u120 120)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5853,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2121,(R u127 Z3259 127),Z4855⟩⟩,⟨⟨⟨Z188,(R Z5051 u120 120),Z188,Z188⟩,⟨(R u24 Z1132 24),(R Z6278 u110 110),(R u24 Z1132 24),(R u24 Z1132 24)⟩,(R u113 Z2529 113),Z3618⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z5340,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1400,(R Z6636 u104 104),Z1400,Z1400⟩,(R u63 Z2826 63),Z4002⟩,⟨⟨(R Z692 u6 6),(R (R Z5613 u36 36) u100 100),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u24 Z1617 24),(R (R Z7379 u104 104) u110 110),(R u24 Z1617 24),(R u24 Z1617 24)⟩,Z3099,Z4735⟩,⟨⟨Z948,Z5980,Z948,Z948⟩,Z2214,(R u127 Z3293 127),(R Z4902 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4939,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,Z6136,Z979,Z979⟩,Z2287,Z3418⟩,⟨⟨(R u70 Z287 70),(R (R Z5149 u36 36) u100 100),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u24 Z1194 24),Z6440,(R u24 Z1194 24),(R u24 Z1194 24)⟩,Z2594,Z3737⟩,⟨⟨(R u79 Z545 79),(R (R Z5380 u36 36) u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1481,(R Z6753 u82 82),Z1481,Z1481⟩,(R u113 Z2947 113),Z4202⟩,⟨⟨(R u79 Z751 79),(R (R Z5716 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,(R Z7715 u104 104),Z1808,Z1808⟩,(R u127 Z3163 127),Z4784⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4964,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z6198 u82 82),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,Z2401,Z3493⟩,⟨⟨(R u79 Z343 79),Z5207,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1265 90),Z6512,(R u90 Z1265 90),(R u90 Z1265 90)⟩,Z2669,Z3823⟩,⟨⟨Z593,(R (R Z5433 u36 36) u100 100),Z593,Z593⟩,⟨Z1516,Z6875,Z1516,Z1516⟩,(R u90 Z3004 90),Z4456⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5780 u36 36) u100 100) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,(R Z2028 u104 104),(R Z3226 u110 110),Z4812⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5011,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1075,Z6242,Z1075,Z1075⟩,(R (R Z2502 u104 104) u110 110),Z3578⟩,⟨⟨(R u65 Z440 65),(R (R Z5275 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,(R Z6568 u98 98),Z1344,Z1344⟩,(R u113 Z2744 113),Z3875⟩,⟨⟨(R u15 Z634 15),Z5499,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1544 90),(R Z7245 u82 82),(R u90 Z1544 90),(R u90 Z1544 90)⟩,(R u127 Z3062 127),(R (R (R Z4580 u36 36) u100 100) u120 120)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5864,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u106 Z2166 106),Z3264,(R (R Z4860 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z5055 u120 120),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1176 u88 88),Z6306,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 Z2533 113),Z3637⟩,⟨⟨(R u106 Z489 106),Z5346,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1404,(R Z6650 u104 104),Z1404,Z1404⟩,(R u127 Z2850 127),Z4018⟩,⟨⟨(R u70 Z702 70),(R Z5629 u120 120),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1656 u88 88),(R (R Z7446 u98 98) u104 104),(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z3114,Z4745⟩,⟨⟨Z960,Z5994,Z960,Z960⟩,Z2238,(R u127 Z3300 127),Z4913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4944,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z983 24),Z6168,(R u24 Z983 24),(R u24 Z983 24)⟩,Z2312,Z3451⟩,⟨⟨(R u102 (R u70 Z292 70) 102),(R (R Z5155 u36 36) u100 100),(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨(R u24 Z1198 24),(R Z6460 u92 92),(R u24 Z1198 24),(R u24 Z1198 24)⟩,(R u113 Z2621 113),Z3759⟩,⟨⟨(R u79 Z556 79),Z5406,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1494,(R Z6767 u92 92),Z1494,Z1494⟩,Z2965,Z4240⟩,⟨⟨(R u79 Z755 79),(R Z5750 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1815 u100 100),(R (R Z7749 u98 98) u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3177,(R (R Z4789 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4987,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,(R (R Z6206 u82 82) u104 104),Z1025,Z1025⟩,(R u63 (R u15 Z2421 15) 63),Z3500⟩,⟨⟨Z353,(R Z5219 u120 120),Z353,Z353⟩,⟨Z1287,(R Z6536 u98 98),Z1287,Z1287⟩,Z2688,Z3847⟩,⟨⟨Z604,(R Z5451 u120 120),Z604,Z604⟩,⟨Z1530,(R Z7070 u92 92),Z1530,Z1530⟩,(R u106 (R u90 Z3010 90) 106),(R Z4504 u120 120)⟩,⟨⟨(R u79 Z789 79),(R (R Z5784 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,Z2050,(R u127 Z3250 127),Z4830⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5017 u36 36) u100 100),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1081,Z6250,Z1081,Z1081⟩,(R u49 Z2511 49),Z3589⟩,⟨⟨(R u65 Z449 65),Z5314,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,Z6584,Z1366,Z1366⟩,(R u118 (R u102 Z2796 102) 118),Z3882⟩,⟨⟨(R u79 Z656 79),(R Z5507 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z7274 u82 82) u104 104) u110 110),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z3075,(R Z4640 u120 120)⟩,⟨⟨Z887,Z5930,Z887,Z887⟩,(R (R u106 (R Z2184 u98 98) 106) u110 110),(R u63 Z3268 63),(R (R (R Z4865 u36 36) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5078 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1181,(R Z6334 u110 110),Z1181,Z1181⟩,(R u113 Z2538 113),Z3649⟩,⟨⟨(R u90 Z499 90),(R (R Z5353 u36 36) u100 100),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1414,Z6670,Z1414,Z1414⟩,(R Z2880 u54 54),Z4054⟩,⟨⟨(R u70 Z714 70),(R (R Z5653 u36 36) u100 100),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7590 u98 98) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z3121 u92 92),Z4750⟩,⟨⟨Z966,Z6012,Z966,Z966⟩,Z2248,Z3320,Z4919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4926,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z972,(R Z6104 u82 82),Z972,Z972⟩,(R u106 Z2271 106),Z3352⟩,⟨⟨(R u65 Z237 65),(R (R Z5092 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1187 24),(R Z6410 u98 98),(R u24 Z1187 24),(R u24 Z1187 24)⟩,(R u49 Z2545 49),Z3684⟩,⟨⟨Z512,Z5371,Z512,Z512⟩,⟨Z1452,Z6706,Z1452,Z1452⟩,(R u49 Z2921 49),Z4104⟩,⟨⟨(R u79 Z744 79),(R Z5702 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z7668 u92 92) u104 104),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R u63 Z3127 63),Z4768⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4950,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z988 24),(R Z6184 u82 82),(R u24 Z988 24),(R u24 Z988 24)⟩,(R (R Z2343 u101 101) u110 110),Z3462⟩,⟨⟨(R u15 Z315 15),Z5196,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1204 24),(R Z6476 u92 92),(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u113 Z2633 113),Z3764⟩,⟨⟨Z577,Z5413,Z577,Z577⟩,⟨Z1500,(R Z6826 u92 92),Z1500,Z1500⟩,Z2992,(R (R Z4276 u36 36) u100 100)⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5765 u36 36) u100 100) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1978,(R Z7826 u104 104),Z1978,Z1978⟩,Z3200,Z4800⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4999 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1052,(R (R Z6218 u82 82) u110 110),Z1052,Z1052⟩,Z2454,Z3553⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5245,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z6548 u98 98),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,(R (R Z2698 u100 100) u120 120),Z3860⟩,⟨⟨(R Z614 u92 92),(R (R Z5465 u36 36) u100 100),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u90 Z1537 90),(R (R Z7181 u82 82) u104 104),(R u90 Z1537 90),(R u90 Z1537 90)⟩,(R u127 Z3045 127),Z4538⟩,⟨⟨(R u79 Z794 79),Z5828,(R u79 Z794 79),(R u79 Z794 79)⟩,(R u106 Z2112 106),(R u127 Z3255 127),(R Z4846 u120 120)⟩⟩,⟨⟨⟨Z179,Z5047,Z179,Z179⟩,⟨(R u118 (R u70 Z1122 70) 118),Z6270,(R u118 (R u70 Z1122 70) 118),(R u118 (R u70 Z1122 70) 118)⟩,(R u113 Z2526 113),Z3614⟩,⟨⟨(R Z481 u42 42),(R Z5324 u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1392 u92 92),(R Z6618 u101 101),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2806,Z3982⟩,⟨⟨Z671,(R (R Z5598 u36 36) u100 100),Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7340 u92 92),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z3092,Z4720⟩,⟨⟨Z939,(R Z5964 u82 82),Z939,Z939⟩,Z2191,(R u63 Z3273 63),(R Z4898 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4934 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z976 24),(R Z6124 u92 92),(R u24 Z976 24),(R u24 Z976 24)⟩,(R u106 Z2280 106),Z3397⟩,⟨⟨(R u102 (R u70 Z283 70) 102),(R Z5124 u120 120),(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨(R u24 Z1191 24),Z6428,(R u24 Z1191 24),(R u24 Z1191 24)⟩,(R u118 (R u113 Z2568 113) 118),Z3716⟩,⟨⟨(R u79 Z539 79),(R (R Z5377 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1471,(R Z6741 u104 104),Z1471,Z1471⟩,(R u113 Z2940 113),Z4172⟩,⟨⟨(R u79 Z748 79),(R (R Z5713 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1783,(R Z7688 u98 98),Z1783,Z1783⟩,(R u127 Z3152 127),(R (R Z4774 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4960,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z6192 u82 82),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,Z2352,Z3488⟩,⟨⟨(R u79 Z335 79),Z5203,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1260 u26 26),(R Z6494 u98 98),(R Z1260 u26 26),(R Z1260 u26 26)⟩,Z2647,Z3794⟩,⟨⟨Z585,Z5417,Z585,Z585⟩,⟨Z1508,(R Z6864 u104 104),Z1508,Z1508⟩,(R u106 (R u90 Z3001 90) 106),(R (R Z4330 u36 36) u100 100)⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5776 u36 36) u100 100) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,(R (R Z2024 u101 101) u104 104),(R u118 Z3214 118),Z4809⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5008,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1071,(R Z6230 u82 82),Z1071,Z1071⟩,Z2479,Z3561⟩,⟨⟨(R u1 Z426 1),Z5266,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z6558 u98 98),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,(R u118 (R u113 Z2727 113) 118),Z3868⟩,⟨⟨Z618,(R (R Z5472 u36 36) u100 100),Z618,Z618⟩,⟨Z1541,(R (R Z7233 u82 82) u92 92),Z1541,Z1541⟩,(R u127 Z3056 127),(R (R Z4558 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5855,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2122,(R u127 Z3260 127),(R Z4856 u120 120)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5052,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1167,(R Z6280 u110 110),Z1167,Z1167⟩,(R u113 Z2530 113),Z3620⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z5341,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1401,(R (R Z6640 u104 104) u110 110),Z1401,Z1401⟩,(R u127 Z2846 127),Z4006⟩,⟨⟨(R Z693 u6 6),(R (R (R Z5614 u36 36) u100 100) u120 120),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1629,(R Z7382 u104 104),Z1629,Z1629⟩,Z3105,Z4736⟩,⟨⟨Z949,(R Z5984 u92 92),Z949,Z949⟩,Z2217,(R u127 Z3294 127),Z4905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4940,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R Z6144 u104 104),Z980,Z980⟩,(R Z2293 u100 100),Z3420⟩,⟨⟨(R u102 (R u70 Z288 70) 102),(R (R Z5152 u36 36) u100 100),(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨(R u24 Z1195 24),Z6448,(R u24 Z1195 24),(R u24 Z1195 24)⟩,(R u49 Z2597 49),Z3741⟩,⟨⟨(R u79 Z550 79),(R (R Z5381 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,(R (R Z6757 u82 82) u104 104),Z1490,Z1490⟩,(R u113 Z2956 113),Z4208⟩,⟨⟨(R u79 Z752 79),Z5739,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1812 u100 100),(R (R Z7734 u98 98) u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u127 Z3164 127),Z4786⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4980,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z6200 u82 82),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,(R u63 (R u15 Z2411 15) 63),Z3495⟩,⟨⟨(R u79 Z344 79),Z5209,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1267 90),(R Z6520 u110 110),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R Z2670 u36 36),Z3829⟩,⟨⟨Z595,(R Z5440 u120 120),Z595,Z595⟩,⟨Z1520,(R (R Z7041 u82 82) u92 92),Z1520,Z1520⟩,(R u106 Z3005 106),Z4484⟩,⟨⟨(R u79 Z785 79),(R (R Z5781 u36 36) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,Z2038,(R u63 Z3247 63),Z4826⟩⟩,⟨⟨⟨Z139,(R (R Z5013 u36 36) u100 100),Z139,Z139⟩,⟨Z1076,Z6244,Z1076,Z1076⟩,(R (R Z2504 u104 104) u110 110),Z3579⟩,⟨⟨(R u65 Z441 65),(R (R Z5276 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,(R Z6572 u101 101),Z1355,Z1355⟩,(R u118 (R u102 Z2787 102) 118),Z3879⟩,⟨⟨(R u79 Z645 79),(R Z5503 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1545 90),(R (R (R Z7250 u82 82) u98 98) u104 104),(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u127 Z3063 127),Z4634⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5869 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u106 Z2172 106),(R u63 Z3265 63),(R (R Z4862 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z193 u100 100),Z5056,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1177 u88 88),(R Z6310 u98 98),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 Z2534 113),Z3639⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z5347,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1411,Z6656,Z1411,Z1411⟩,(R u127 Z2852 127),Z4034⟩,⟨⟨(R u70 Z705 70),(R Z5647 u120 120),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z7470 u104 104) u110 110),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,Z3118,Z4747⟩,⟨⟨Z961,Z5996,Z961,Z961⟩,Z2240,(R Z3316 u120 120),Z4916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4946,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z984,(R Z6170 u82 82),Z984,Z984⟩,Z2315,Z3452⟩,⟨⟨(R u102 (R u70 Z293 70) 102),(R (R Z5156 u36 36) u100 100),(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨(R u24 Z1199 24),(R (R Z6464 u92 92) u101 101),(R u24 Z1199 24),(R u24 Z1199 24)⟩,(R u113 Z2622 113),Z3760⟩,⟨⟨(R u79 Z557 79),Z5408,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1495,Z6776,Z1495,Z1495⟩,(R Z2986 u42 42),(R Z4242 u120 120)⟩,⟨⟨(R u79 Z757 79),(R Z5751 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,(R (R (R Z7750 u98 98) u104 104) u110 110),Z1817,Z1817⟩,Z3184,Z4795⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4988 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1026,(R Z6210 u82 82),Z1026,Z1026⟩,(R u127 (R u79 Z2437 79) 127),Z3503⟩,⟨⟨(R u24 Z372 24),Z5220,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1320 90),(R (R Z6538 u98 98) u101 101),(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R (R Z2694 u100 100) u120 120),Z3848⟩,⟨⟨Z606,(R (R Z5454 u36 36) u100 100),Z606,Z606⟩,⟨(R u90 Z1531 90),(R (R Z7111 u92 92) u104 104),(R u90 Z1531 90),(R u90 Z1531 90)⟩,(R u106 (R u90 Z3011 90) 106),Z4512⟩,⟨⟨(R u79 Z790 79),(R (R Z5785 u36 36) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,Z2083,(R u127 Z3251 127),(R Z4835 u120 120)⟩⟩,⟨⟨⟨Z172,(R (R (R Z5018 u36 36) u100 100) u120 120),Z172,Z172⟩,⟨(R u24 Z1087 24),(R Z6254 u98 98),(R u24 Z1087 24),(R u24 Z1087 24)⟩,(R u49 Z2512 49),Z3591⟩,⟨⟨(R u65 Z450 65),Z5315,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1367,(R Z6588 u110 110),Z1367,Z1367⟩,(R u118 Z2797 118),Z3884⟩,⟨⟨(R u79 Z657 79),Z5587,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7275 u82 82) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z3085,Z4696⟩,⟨⟨(R Z888 u26 26),Z5942,(R Z888 u26 26),(R Z888 u26 26)⟩,(R (R u106 Z2185 106) u110 110),(R u63 Z3269 63),(R (R Z4866 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5083,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u24 Z1183 24),(R Z6336 u110 110),(R u24 Z1183 24),(R u24 Z1183 24)⟩,(R u113 Z2540 113),Z3651⟩,⟨⟨(R u106 Z500 106),Z5361,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1415 u26 26),Z6680,(R Z1415 u26 26),(R Z1415 u26 26)⟩,Z2912,Z4076⟩,⟨⟨(R Z720 u110 110),(R (R Z5668 u36 36) u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7612 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z3122 u92 92),Z4753⟩,⟨⟨Z967,(R Z6016 u110 110),Z967,Z967⟩,Z2249,Z3324,Z4920⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19824 ok19824)
