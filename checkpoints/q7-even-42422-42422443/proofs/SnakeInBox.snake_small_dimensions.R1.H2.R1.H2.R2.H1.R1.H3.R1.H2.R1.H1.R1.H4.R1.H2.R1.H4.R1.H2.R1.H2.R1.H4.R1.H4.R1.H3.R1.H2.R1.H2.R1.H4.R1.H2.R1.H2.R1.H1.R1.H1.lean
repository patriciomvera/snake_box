import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s29983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 8707836070477622345764) (lf 57349)) (node (lf 221207) (lf 1135039060579942512) (lf 221207) (lf 221207)) (node (lf 16980091037) (lf 138552693194796) (lf 16980091037) (lf 16980091037)) (node (lf 2040049) (lf 1004418177570586674) (lf 2040049) (lf 2040049))) (node (node (lf 84122371432581) (lf 3539297) (lf 1062952873400959036) (lf 84122371432581)) (node (lf 127005875364007) (lf 9150593946049359642640) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416439435) (lf 1008919572671742016) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880275) (lf 122609103241290) (lf 16577880275) (lf 16577880275))) (node (node (lf 87970662170764) (lf 1008913529116033048) (lf 87970662170764) (lf 87970662170764)) (node (lf 3154485289) (lf 85766202261532) (lf 3154485289) (lf 3154485289)) (node (lf 1098995421161226388) (lf 1004403881100640264) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389615675) (lf 8707691939896383438856) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252200188107194376) (lf 1008913530592428078) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 31339772796967) (lf 100059853537320) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555735073) (lf 1004403882979688484) (lf 53332555735073) (lf 53332555735073)) (node (lf 8658034785) (lf 7969759133148945661972) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 6936804527508742930474) (lf 7158066364012550996100)) (node (lf 1826967) (lf 819734300642836496) (lf 1826967) (lf 1826967)) (node (lf 680003) (lf 837765192497971246) (lf 680003) (lf 680003)) (node (lf 68727060930667) (lf 122607895281720) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476787339) (lf 3252619) (lf 1099008059235991632) (lf 11476787339)) (node (lf 1400875) (lf 963853888912687128) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 1117024657037197376) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549875) (lf 118753631895640) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161436819) (lf 1116999920441557020) (lf 14161436819) (lf 14161436819)) (node (lf 4362412049) (lf 6862972507520915324956) (lf 4362412049) (lf 4362412049)) (node (lf 53332287348761) (lf 860268902083624972) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727329366109) (lf 6936642381429482881036) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7969714099905612644488) (lf 1116999922454822970) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9076653868811560468630) (lf 123159530176552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 105014367060004) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 6567806592340562624548) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3244363) (lf 828760193340211250) (lf 11074117765)) (node (lf 10805813393) (lf 963849490866208784) (lf 10805813393) (lf 10805813393)) (node (lf 12027736550504854511682) (lf 9150548926545760272430) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584211023) (lf 122608163717180) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537279629) (lf 3441023) (lf 10537279629) (lf 10537279629)) (node (lf 8633913991695749628042) (lf 7895990173451506008088) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 9150593980134220103758) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 7969624018563054534664) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537345173) (lf 95668450738220) (lf 10537345173) (lf 10537345173)) (node (lf 102816619585683) (lf 1116978477548437532) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101272217) (lf 1098955282677751820) (lf 15101272217) (lf 15101272217)) (node (lf 1153060609606975676) (lf 9002749775282748817420) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12550627475) (lf 138551552344128) (lf 12550627475) (lf 12550627475)) (node (lf 136351858475160) (lf 116559909863468) (lf 136351858475160) (lf 136351858475160)) (node (lf 7852630117) (lf 1004410480183771174) (lf 7852630117) (lf 7852630117)) (node (lf 3195157) (lf 7231952429390097743908) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355835527) (lf 3539287) (lf 891813886658396216) (lf 13355835527)) (node (lf 10773348923201055662114) (lf 1008885487811166224) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1777861) (lf 8043744286519220420662) (lf 1777861) (lf 1777861)) (node (lf 1974385) (lf 1062972120760156228) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 1116999919636250640) (lf 13892706443) (lf 13892706443)) (node (lf 7315234829) (lf 7896134288639582126104) (lf 7315234829) (lf 7315234829)) (node (lf 8043744303020015894674) (lf 9150666042126304673878) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259286072) (lf 7231871349203642138632) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10268893319) (lf 123158389325868) (lf 10268893319) (lf 10268893319)) (node (lf 12685090965) (lf 14227439656) (lf 12685090965) (lf 12685090965)) (node (lf 53332555816989) (lf 122605479264276) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056439) (lf 846753701934104588) (lf 2056439) (lf 2056439))) (node (node (lf 86322065875085) (lf 138552693776508) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227823600260169882) (lf 1135009369000722476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 1004403883382341674) (lf 6912794663) (lf 6912794663)) (node (lf 3260709) (lf 8707709969688055742500) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155655) (lf 3506487) (lf 6936741474914936373286) (lf 155655)) (node (lf 86441664369572614215221262) (lf 6715299469142098378768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516155) (lf 1135024762163740716) (lf 516155) (lf 516155)) (node (lf 7315742763) (lf 1099000916571226162) (lf 7315742763) (lf 7315742763))) (node (node (lf 684626317392527492) (lf 3178861) (lf 909834882237677636) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 6862891440528599253016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13624713357) (lf 131955623329856) (lf 13624713357) (lf 13624713357)) (node (lf 16309182643) (lf 122609640030288) (lf 16309182643) (lf 16309182643))) (node (node (lf 1543675923) (lf 89620667007004) (lf 1543675923) (lf 1543675923)) (node (lf 4362461225) (lf 1134992876326158364) (lf 4362461225) (lf 4362461225)) (node (lf 103367511432038939215151126) (lf 1004411577682149384) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599003) (lf 846751502105542664) (lf 16980599003) (lf 16980599003))) (node (node (lf 119307280507017) (lf 107214598045750) (lf 119307280507017) (lf 119307280507017)) (node (lf 93696104730989123407757334) (lf 1080966172666970152) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106390194929471083827036192) (lf 882795693293994020) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8657838145) (lf 972858889278717972) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 7231970447087142141994) (lf 2483101701)) (node (lf 1318945) (lf 116557896548368) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 116559910010926) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314407980) (lf 1098983324787834936) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13624500363) (lf 3506553) (lf 13624500363) (lf 13624500363)) (node (lf 32438747488267) (lf 783709901133545496) (lf 32438747488267) (lf 32438747488267)) (node (lf 999912930287337614) (lf 981901280824475726) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641205973) (lf 1098997069152944216) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15944596496389) (lf 4496654376) (lf 15944596496389) (lf 15944596496389)) (node (lf 1466419) (lf 954863187030097948) (lf 1466419) (lf 1466419)) (node (lf 123709622509781) (lf 860280996711710732) (lf 123709622509781) (lf 123709622509781)) (node (lf 114852675792889672658419804) (lf 6272631652368769122316) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7969822190145161560200) (lf 14227628096) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524816023607) (lf 1008923970718318632) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876131) (lf 1062972118612672548) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 7305676355290286866468) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 1062947375842721842) (lf 13221798021)) (node (lf 15100813457) (lf 1116971880478507024) (lf 15100813457) (lf 15100813457)) (node (lf 14430101703) (lf 9298167915131978907694) (lf 14430101703) (lf 14430101703)) (node (lf 7449927727) (lf 1099000917242314812) (lf 7449927727) (lf 7449927727))) (node (node (lf 3154255887) (lf 123158389325859) (lf 3154255887) (lf 3154255887)) (node (lf 7315234859) (lf 7600878297068635340824) (lf 7315234859) (lf 7315234859)) (node (lf 12470512453668770955282) (lf 1008926177526284378) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880279) (lf 6125057697579801018376) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312389) (lf 102265520603180) (lf 10537312389) (lf 10537312389)) (node (lf 8929061901273685835922) (lf 981901277469032476) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 860278798225293332) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 8707628891700623392780) (lf 1056887) (lf 1056887))) (node (node (lf 14698373275) (lf 963883583041880142) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 1135002771930857516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564517) (lf 105014501179430) (lf 7852564517) (lf 7852564517)) (node (lf 3375385) (lf 7748461263454904713252) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7305658333200028598407) (lf 3440987) (lf 1062950674377605176) (lf 7305658333200028598407)) (node (lf 125355399856260) (lf 954876380364521488) (lf 125355399856260) (lf 125355399856260)) (node (lf 118760544960648) (lf 1008908577555349562) (lf 118760544960648) (lf 118760544960648)) (node (lf 17248952557) (lf 1004418178912763974) (lf 17248952557) (lf 17248952557))) (node (node (lf 1187857) (lf 89620398571544) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 981901277200597016) (lf 1433647) (lf 1433647)) (node (lf 134704738771155) (lf 122607895044152) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712130745) (lf 6936741458422261956616) (lf 16712130745) (lf 16712130745))) (node (node (lf 14429642899) (lf 136352529055788) (lf 14429642899) (lf 14429642899)) (node (lf 16443187349) (lf 131948911886376) (lf 16443187349) (lf 16443187349)) (node (lf 1567320846287716380) (lf 122605479362580) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2023663) (lf 8707745985290935238668) (lf 2023663) (lf 2023663))) (node (node (lf 103914654638221) (lf 1008923977362178134) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311931) (lf 119852807749676) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892519) (lf 1004410480452206634) (lf 1892519) (lf 1892519)) (node (lf 3211559) (lf 8707745998485074772004) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 7969822193439333613606) (lf 1138821)) (node (lf 1564833) (lf 9150269686876188377104) (lf 1564833) (lf 1564833)) (node (lf 1564855) (lf 1080987063388209196) (lf 1564855) (lf 1564855)) (node (lf 15906726091) (lf 1004410481391730744) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033271307) (lf 3285391) (lf 1062957271447371844) (lf 5033271307)) (node (lf 22542605918217) (lf 8043483061248158040088) (lf 22542605918217) (lf 22542605918217)) (node (lf 13557596300) (lf 1008923970718318656) (lf 13557596300) (lf 13557596300)) (node (lf 68727597867109) (lf 134155384815696) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10134659219) (lf 878304192388087836) (lf 10134659219) (lf 10134659219)) (node (lf 7583834159) (lf 85766202294300) (lf 7583834159) (lf 7583834159)) (node (lf 118211661586583) (lf 972882532000006152) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 972852292208951304) (lf 16846250203) (lf 16846250203))) (node (node (lf 101715094446217) (lf 1080971125167358006) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107859607) (lf 119852807749672) (lf 101717107859607) (lf 101717107859607)) (node (lf 1153045214564909216) (lf 909832139095752740) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249018097) (lf 6272640672762163413028) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 7969840210036866383914) (lf 4630618117)) (node (lf 6509830173) (lf 1116971880478474256) (lf 6509830173) (lf 6509830173)) (node (lf 1459221259480481796) (lf 1080959575597252654) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175177963) (lf 1004411581171810364) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887652990688889487364) (lf 3375485) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90068884532266470469812234) (lf 116558433452056) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62128917192783) (lf 8043744299713359953998) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549845) (lf 134155384815708) (lf 16980549845) (lf 16980549845))) (node (node (lf 1243008891726479364) (lf 10939269160) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11289920813158002606098) (lf 8264979100320919928860) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709622509721) (lf 882810539720867852) (lf 123709622509721) (lf 123709622509721)) (node (lf 114852675792886373586534460) (lf 7231862344203410636812) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3959660571) (lf 119859854393408) (lf 3959660571) (lf 3959660571)) (node (lf 35737953443865) (lf 1080987063388209192) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892515) (lf 860280998456541222) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 8707628904894762926116) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 846777890384609336) (lf 4764803079)) (node (lf 352291) (lf 819734301314039824) (lf 352291) (lf 352291)) (node (lf 14430036103) (lf 116560446881846) (lf 14430036103) (lf 14430036103)) (node (lf 16175194319) (lf 1004418178778546244) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154239495) (lf 89619861700624) (lf 3154239495) (lf 3154239495)) (node (lf 33538124898317) (lf 9150404799263056248856) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605361361107) (lf 1117015867118256224) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577650871) (lf 7231862342004387381256) (lf 16577650871) (lf 16577650871))) (node (node (lf 7822122132367603810436) (lf 13086752812) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16443187379) (lf 1135023664799907868) (lf 16443187379) (lf 16443187379)) (node (lf 104576584825608357357895706) (lf 1004400583371014164) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974959) (lf 828739302619283468) (lf 974959) (lf 974959))) (node (node (lf 51129237020685) (lf 1135020368882270286) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001394393259) (lf 1008906378532012076) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876165) (lf 972882534013272102) (lf 1876165) (lf 1876165)) (node (lf 3490077) (lf 9002839860469435924516) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9739988966106397196292) (lf 3277149) (lf 8707836081472738623544) (lf 9739988966106397196292)) (node (lf 56628540153895) (lf 981901276663726096) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175328513094792527882) (lf 1008922877246570554) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679219) (lf 122608834805830) (lf 7852679219) (lf 7852679219))) (node (node (lf 5435957261) (lf 89620398735384) (lf 5435957261) (lf 5435957261)) (node (lf 91277957943849737030778894) (lf 8855401009271242670104) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704470319253) (lf 1004384089891045384) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712114361) (lf 801715505831755784) (lf 16712114361) (lf 16712114361))) (node (node (lf 1253401) (lf 95668450885678) (lf 1253401) (lf 1253401)) (node (lf 16443023509) (lf 95661806960680) (lf 16443023509) (lf 16443023509)) (node (lf 778327) (lf 1099000914557960212) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 8707836057283482812428) (lf 1958079) (lf 1958079))) (node (node (lf 846764701413228692) (lf 1008926174237950042) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738221912093) (lf 138546787123244) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577781927) (lf 122606955757610) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 7969903257133114802212) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 8707709970787567370278) (lf 1204359)) (node (lf 1564827) (lf 954848892573417488) (lf 1564827) (lf 1564827)) (node (lf 1597507) (lf 1135039055815114796) (lf 1597507) (lf 1597507)) (node (lf 16846250187) (lf 945860937456959544) (lf 16846250187) (lf 16846250187))) (node (node (lf 9597722763) (lf 3228021) (lf 1098987168514834502) (lf 9597722763)) (node (lf 3825541157) (lf 83565836828696) (lf 3825541157) (lf 3825541157)) (node (lf 1695823) (lf 1080983764853276736) (lf 1695823) (lf 1695823)) (node (lf 139104933028083) (lf 1062964968028889170) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 116561320050716) (lf 12013723795) (lf 12013723795)) (node (lf 7583670313) (lf 1008892084880769052) (lf 7583670313) (lf 7583670313)) (node (lf 9076798002144061472918) (lf 1062924286098661384) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 972852292477452296) (lf 2072701) (lf 2072701))) (node (node (lf 119307817394313) (lf 107214866481210) (lf 119307817394313) (lf 119307817394313)) (node (lf 7010591510958326464662) (lf 138546787123240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 827459) (lf 945860936114782244) (lf 827459) (lf 827459)) (node (lf 3162371) (lf 747687703466000420) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 1062942977796210730) (lf 9463472261)) (node (lf 4362346513) (lf 837748699420786704) (lf 4362346513) (lf 4362346513)) (node (lf 1876165) (lf 1008922876441264174) (lf 1876165) (lf 1876165)) (node (lf 16980517101) (lf 945860937725395004) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731940491) (lf 3539325) (lf 9731940491) (lf 9731940491)) (node (lf 837765199679471754) (lf 1116976278525018136) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1513271053890756686) (lf 9298122896727891165262) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8121147479) (lf 5460866824533992112136) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 123158389325864) (lf 10537312403) (lf 10537312403)) (node (lf 16308953267) (lf 116558702051356) (lf 16308953267) (lf 16308953267)) (node (lf 123709622493337) (lf 1004421473555382284) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304224653501) (lf 7748371178268217606156) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10537361555) (lf 131954482479168) (lf 10537361555) (lf 10537361555)) (node (lf 11511056563710617518104) (lf 1135043453861691432) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1990851) (lf 1004403883113906214) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 801730898994544676) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134560903) (lf 3342675) (lf 882806687403638840) (lf 10134560903)) (node (lf 1400995) (lf 927820693310537744) (lf 1400995) (lf 1400995)) (node (lf 13356277897) (lf 8265069186607118663734) (lf 13356277897) (lf 13356277897)) (node (lf 16040911055) (lf 107758515617860) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 116561319952400) (lf 9731956871) (lf 9731956871)) (node (lf 3020201997) (lf 1008889885857677336) (lf 3020201997) (lf 3020201997)) (node (lf 120410953375891) (lf 8855419057754612645974) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259515480) (lf 8707601867903835865096) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 3691192343) (lf 117658683621420) (lf 3691192343) (lf 3691192343)) (node (lf 12013838485) (lf 100059182366760) (lf 12013838485) (lf 12013838485)) (node (lf 1126021967331868826) (lf 1004406080929234964) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105591) (lf 7305757406889440149516) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280084) (lf 123159530725472) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 102258876825644) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443547845) (lf 1062954526560845862) (lf 16443547845) (lf 16443547845)) (node (lf 3522847) (lf 846766895268331556) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740061028098951421956) (lf 3440993) (lf 972880879511273532) (lf 9740061028098951421956)) (node (lf 88859811120685952419553314) (lf 8043744265628499492880) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15772377291) (lf 9298167921729048674362) (lf 15772377291) (lf 15772377291)) (node (lf 16577896691) (lf 1099000917913403462) (lf 16577896691) (lf 16577896691))) (node (node (lf 88520417976457) (lf 963859940656201752) (lf 88520417976457) (lf 88520417976457)) (node (lf 855780147877691534) (lf 9298167903037351002136) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098997070630109380) (lf 860278797419986952) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16711884985) (lf 828737103596027912) (lf 16711884985) (lf 16711884985))) (node (node (lf 48932092846089) (lf 116561320198190) (lf 48932092846089) (lf 48932092846089)) (node (lf 1098979476094877844) (lf 1008901980485435432) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1827031) (lf 1004396186398179364) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 6936714443421567451156) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 1080987068958376032) (lf 270363) (lf 270363)) (node (lf 11658900736126696767532) (lf 119860995244076) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2040039) (lf 1004403883919212594) (lf 2040039) (lf 2040039)) (node (lf 3162419) (lf 1062939679261327396) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90117) (lf 3326259) (lf 9002983975657512042532) (lf 90117)) (node (lf 221199) (lf 1135043458626453624) (lf 221199) (lf 221199)) (node (lf 138551150198940) (lf 1008923970718318636) (lf 138551150198940) (lf 138551150198940)) (node (lf 136355549855972) (lf 972882534818578482) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 9731907717) (lf 3162467) (lf 9003074060844199149628) (lf 9731907717)) (node (lf 819750800901554310) (lf 9150666003643397701648) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314768011) (lf 1080977167783411776) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577880243) (lf 1062960569982378058) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970662170760) (lf 1080971123154092056) (lf 87970662170760) (lf 87970662170760)) (node (lf 4362461229) (lf 116558701854748) (lf 4362461229) (lf 4362461229)) (node (lf 1098997070629994644) (lf 1004406080123928584) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8255135803) (lf 7231970428395444469768) (lf 8255135803) (lf 8255135803))) (node (node (lf 84122774184073) (lf 1080971124630487086) (lf 84122774184073) (lf 84122774184073)) (node (lf 30239992635415) (lf 1080963973643681832) (lf 30239992635415) (lf 30239992635415)) (node (lf 106390194929471084095537232) (lf 860290893927120932) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658034753) (lf 8707628896098669903892) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1089541) (lf 3547567) (lf 7231952432688632627242) (lf 1089541)) (node (lf 1564815) (lf 837748699420753936) (lf 1564815) (lf 1564815)) (node (lf 1614019) (lf 954865387261345838) (lf 1614019) (lf 1614019)) (node (lf 68727060930605) (lf 1062954527768805432) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 3375481) (lf 9003074076237361938520) (lf 13624270987)) (node (lf 32438747504683) (lf 1008889885857480728) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929432590) (lf 1135039055815114816) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662549) (lf 122610042765400) (lf 16443662549) (lf 16443662549))) (node (node (lf 7748434236364146507923) (lf 1135014318951071772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583834153) (lf 783712101364776988) (lf 7583834153) (lf 7583834153)) (node (lf 66526426882073) (lf 860277698176778252) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329366077) (lf 7969660049559096819724) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7969822190145161576596) (lf 1135014320964337722) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515577) (lf 131955623329832) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 122606553104420) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 6789167521225479897124) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 3359055) (lf 7969822200036403380274) (lf 13221601413)) (node (lf 15100813469) (lf 981863889644126224) (lf 15100813469) (lf 15100813469)) (node (lf 12027664488512300269574) (lf 8265123225404600696878) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584210991) (lf 1062954528037240892) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246853) (lf 3506559) (lf 10537246853) (lf 10537246853)) (node (lf 3020251173) (lf 8264925054926368129048) (lf 3020251173) (lf 3020251173)) (node (lf 50033618214931) (lf 981902380738756694) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130791) (lf 8707493781512778776584) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525703317) (lf 107214061027372) (lf 117108525703317) (lf 117108525703317)) (node (lf 133603213631667) (lf 1134992876326354972) (lf 133603213631667) (lf 133603213631667)) (node (lf 136904298930329) (lf 860277698713649172) (lf 136904298930329) (lf 136904298930329)) (node (lf 1153060609606910140) (lf 6936723446222775697420) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14698111123) (lf 116562058305614) (lf 14698111123) (lf 14698111123)) (node (lf 1531963) (lf 1008901980485435436) (lf 1531963) (lf 1531963)) (node (lf 7315693637) (lf 891817740720455718) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 7305739405685070168100) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 7969903268128231079992) (lf 11208417415)) (node (lf 88255274378863047984037892) (lf 1080943082922835984) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564237449) (lf 8265123229802647207990) (lf 14564237449) (lf 14564237449)) (node (lf 7584194641) (lf 1098986074036666436) (lf 7584194641) (lf 7584194641))) (node (node (lf 11745222791) (lf 1135014318145765392) (lf 11745222791) (lf 11745222791)) (node (lf 59927477723173) (lf 8265069170114444247064) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929188018558074372242) (lf 9150593986731289870426) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710125068344) (lf 747672310303211528) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 12282175639) (lf 131952334995500) (lf 12282175639) (lf 12282175639)) (node (lf 16443220153) (lf 117653515894824) (lf 16443220153) (lf 16443220153)) (node (lf 68725718605853) (lf 1004418175557320724) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 8707709956493916209164) (lf 2056431) (lf 2056431))) (node (node (lf 103914386186389) (lf 981902377450422358) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548349) (lf 113254932676652) (lf 1548349) (lf 1548349)) (node (lf 1958119) (lf 860290894329774122) (lf 1958119) (lf 1958119)) (node (lf 3309861) (lf 9002857874867945439268) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3522871) (lf 6936804525309719674918) (lf 155659)) (node (lf 1319067) (lf 684626312492679184) (lf 1319067) (lf 1319067)) (node (lf 516151) (lf 1008926169741606956) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 860290895269298232) (lf 7181262891) (lf 7181262891))) (node (node (lf 1138699) (lf 3195245) (lf 7969903274725300846660) (lf 1138699)) (node (lf 8486322024707295297670) (lf 702645109048705048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906463885) (lf 136353669906496) (lf 15906463885) (lf 15906463885)) (node (lf 9224480056519836713138) (lf 118760074313808) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 107212853051420) (lf 3422724115) (lf 3422724115)) (node (lf 3154452497) (lf 783712100156801052) (lf 3154452497) (lf 3154452497)) (node (lf 103367511432038939215052822) (lf 1004413776705437704) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980598971) (lf 8707709954294892953608) (lf 16980598971) (lf 16980598971))) (node (node (lf 119309428007063) (lf 927848737836482614) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107957927) (lf 113254932676648) (lf 101717107957927) (lf 101717107957927)) (node (lf 140752589668568) (lf 1004410480049553444) (lf 140752589668568) (lf 140752589668568)) (node (lf 17249050873) (lf 81370035126292) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 7305757423382114566186) (lf 4630585349)) (node (lf 2214830105) (lf 963849490866176016) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 963865983540789294) (lf 1613893) (lf 1613893)) (node (lf 13429788191944845590572) (lf 1099000916973879352) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 819738698689380376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1071978770998050958) (lf 1008922878588747854) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712114405) (lf 1098997064119607384) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182728842672787832836) (lf 13086588968) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 63225878470707) (lf 9150404801462079504412) (lf 63225878470707) (lf 63225878470707)) (node (lf 14564384981) (lf 860288693293219852) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658419772) (lf 6567779557548658819084) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269787) (lf 14228676672) (lf 1269787) (lf 1269787)) (node (lf 31339772715033) (lf 1080981565829988392) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925351) (lf 1098983323445657636) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 7453250307880231714852) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 8707836078174203740210) (lf 7231862348606289805445)) (node (lf 1008894837687255184) (lf 1134986279256424464) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15503843527) (lf 837769590544482358) (lf 15503843527) (lf 15503843527)) (node (lf 7449731119) (lf 1004411581708681284) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301739535) (lf 136352529055779) (lf 5301739535) (lf 5301739535)) (node (lf 33538124898341) (lf 954863186761662488) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410953392339) (lf 1080983771564343386) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880247) (lf 6272631650169745866760) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525670533) (lf 107214866432044) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685090995) (lf 1008922875233304604) (lf 12685090995) (lf 12685090995)) (node (lf 51133398278171) (lf 1004393986301149204) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056863) (lf 6936777489418304241676) (lf 1056863) (lf 1056863))) (node (node (lf 1286173) (lf 1008919577168183374) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 100059853537324) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6778560549) (lf 122606687223846) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 7969822192339821985828) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3490139) (lf 1098979471933440056) (lf 1122313)) (node (lf 1368103) (lf 7896134284241535614992) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1080966172667019322) (lf 1663051) (lf 1663051)) (node (lf 140753663541484) (lf 972886383981690950) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1140973581) (lf 107212584615960) (lf 1140973581) (lf 1140973581)) (node (lf 3154468903) (lf 1008922874964869144) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530389) (lf 107764958093380) (lf 119311307530389) (lf 119311307530389)) (node (lf 17249018101) (lf 7969759126551875895304) (lf 17249018101) (lf 17249018101))) (node (node (lf 12282159239) (lf 138549404860460) (lf 12282159239) (lf 12282159239)) (node (lf 12684927125) (lf 136347495268392) (lf 12684927125) (lf 12684927125)) (node (lf 1826911) (lf 1062930883168428052) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 972854491232206860) (lf 2023647) (lf 2023647))) (node (node (lf 103914386137229) (lf 1080981571400237142) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064438813) (lf 123151745286188) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040911047) (lf 945860936517435434) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 9002893903664964468772) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 8707691956389057855526) (lf 1204357)) (node (lf 1826977) (lf 702640709660016656) (lf 1826977) (lf 1826977)) (node (lf 1564847) (lf 1117015860944044076) (lf 1564847) (lf 1564847)) (node (lf 15906726059) (lf 1004411580903374904) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885804043) (lf 3457393) (lf 1098986069003206724) (lf 2885804043)) (node (lf 3825541159) (lf 8264843990133075312664) (lf 3825541159) (lf 3825541159)) (node (lf 129755929673868) (lf 1080981565829988416) (lf 129755929673868) (lf 129755929673868)) (node (lf 13724936103172250681444) (lf 972892981051457618) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403094675) (lf 107212853215260) (lf 10403094675) (lf 10403094675)) (node (lf 7583686673) (lf 116558701887516) (lf 7583686673) (lf 7583686673)) (node (lf 9076798002144061571270) (lf 1004421473286946824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250171) (lf 74772965359624) (lf 16846250171) (lf 16846250171))) (node (node (lf 119307280490633) (lf 1116999922186387510) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802102669479) (lf 123151745286184) (lf 135802102669479) (lf 135802102669479)) (node (lf 843877) (lf 1004413778584485924) (lf 843877) (lf 843877)) (node (lf 17249018081) (lf 6789149506826970382372) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 846770194608521258) (lf 2483200005)) (node (lf 2214797329) (lf 1134986279256391696) (lf 2214797329) (lf 2214797329)) (node (lf 1459221259480481796) (lf 1116988373153087534) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980484331) (lf 909832140706365500) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887652997285959254020) (lf 3391869) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 102816082649227) (lf 963853888912719896) (lf 102816082649227) (lf 102816082649227)) (node (lf 53331750412305) (lf 8265105228598277226574) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443547861) (lf 1099008064269221996) (lf 16443547861) (lf 16443547861))) (node (node (lf 1243008891927830532) (lf 13086752808) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 11289920815357025861650) (lf 8855274910680699322396) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16711885015) (lf 1004410478438940684) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245805) (lf 7305649320498383061004) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107144219) (lf 123156241842240) (lf 6107144219) (lf 6107144219)) (node (lf 66524816023593) (lf 1117015860944044072) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990891) (lf 860285396503117862) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 9002776810074652622884) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3227987) (lf 7748479288848530505784) (lf 2617368583)) (node (lf 417827) (lf 9150404794865009737744) (lf 417827) (lf 417827)) (node (lf 127008023109831) (lf 1080963973643763766) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194287) (lf 972885284470063172) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723143) (lf 107212047745040) (lf 5301723143) (lf 5301723143)) (node (lf 59927477723179) (lf 837753097870065688) (lf 59927477723179) (lf 59927477723179)) (node (lf 120410819158163) (lf 1135030265627770976) (lf 120410819158163) (lf 120410819158163)) (node (lf 9150697582724241866934) (lf 738665111048454152) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 113262784528428) (lf 1237015) (lf 1237015)) (node (lf 12685041829) (lf 8043744272225569259548) (lf 12685041829) (lf 12685041829)) (node (lf 120410684874907) (lf 860288693830090772) (lf 120410684874907) (lf 120410684874907)) (node (lf 974943) (lf 7969822179145682452492) (lf 974943) (lf 974943))) (node (node (lf 51131384569877) (lf 117661972848726) (lf 51131384569877) (lf 51131384569877)) (node (lf 102816351084699) (lf 1080963973643681836) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876133) (lf 1004421475300212774) (lf 1876133) (lf 1876133)) (node (lf 3522845) (lf 7231970443788607258660) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740061023700435124228) (lf 3318163) (lf 8707746011679214305340) (lf 9740061023700435124228)) (node (lf 56628003266567) (lf 1008922874427998224) (lf 56628003266567) (lf 56628003266567)) (node (lf 12175328519691862294538) (lf 1117009268303659066) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986896947) (lf 1062958370959122502) (lf 7986896947) (lf 7986896947))) (node (node (lf 5435957257) (lf 107212584779800) (lf 5435957257) (lf 5435957257)) (node (lf 96218744414351) (lf 8265123213309972791320) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704738771141) (lf 860277697908342792) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641107641) (lf 6936804508817045258248) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 31337759285257) (lf 107214061174830) (lf 31337759285257) (lf 31337759285257)) (node (lf 846777896962130068) (lf 927837185984806952) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 778319) (lf 860278799299035172) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 9003074034455920082956) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 846764701413228684) (lf 1008926176385433690) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723839311917) (lf 1008919572671741996) (lf 68723839311917) (lf 68723839311917)) (node (lf 15503777959) (lf 1062954526829281322) (lf 15503777959) (lf 15503777959)) (node (lf 3260715) (lf 8707773020082839044132) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 972868784883367974) (lf 1597575)) (node (lf 1826971) (lf 9297861653864642740240) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 1135043453861691436) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 1004418177973239864) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403029131) (lf 3277173) (lf 1098989367538090058) (lf 10403029131)) (node (lf 2751766537) (lf 783709901133512728) (lf 2751766537) (lf 2751766537)) (node (lf 44535523139655) (lf 1080987063388209216) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905641320661) (lf 1062972121699680338) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161207443) (lf 963877533110681628) (lf 14161207443) (lf 14161207443)) (node (lf 4362444817) (lf 1080949679992438812) (lf 4362444817) (lf 4362444817)) (node (lf 9076798001593970114710) (lf 1062972116733624328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084845) (lf 8707836055084459556872) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 119309428072601) (lf 116561320296506) (lf 119309428072601) (lf 119309428072601)) (node (lf 9076653869361651925158) (lf 1008919572671741992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876647) (lf 1004418176631062564) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 7969741127546529169444) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 8707836073776157229098) (lf 10000343173)) (node (lf 6509830161) (lf 79169132527632) (lf 6509830161) (lf 6509830161)) (node (lf 14295801989) (lf 1080980470479323182) (lf 14295801989) (lf 14295801989)) (node (lf 16980484325) (lf 1004418178241675324) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537246859) (lf 3359103) (lf 10537246859) (lf 10537246859)) (node (lf 1053944579064422562) (lf 1134990677302935576) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1513262256791076880) (lf 8265123242996786741326) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8121147447) (lf 6051162634893771505672) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670547) (lf 131952334995496) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 981870486714056732) (lf 12550824083) (lf 12550824083)) (node (lf 16711885013) (lf 122604942491660) (lf 16711885013) (lf 16711885013)) (node (lf 139104664527037) (lf 7969732107153134878732) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537361547) (lf 136352529055808) (lf 10537361547) (lf 10537361547)) (node (lf 12416639129) (lf 819750793317302316) (lf 12416639129) (lf 12416639129)) (node (lf 1990819) (lf 860290894061338662) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 7969795170742057713700) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 7969876246530466807864) (lf 11208302727)) (node (lf 1466531) (lf 116557896744976) (lf 1466531) (lf 1466531)) (node (lf 1777863) (lf 1080980471016194102) (lf 1777863) (lf 1777863)) (node (lf 16040911023) (lf 122608700588100) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 1008913528579162128) (lf 11745239183) (lf 11745239183)) (node (lf 7315234853) (lf 1080947480969347096) (lf 7315234853) (lf 7315234853)) (node (lf 133605092909203) (lf 9150566962934502342742) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259515448) (lf 9002749773083725561864) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838675991) (lf 117660831105068) (lf 5838675991) (lf 5838675991)) (node (lf 16443138213) (lf 102258474057768) (lf 16443138213) (lf 16443138213)) (node (lf 1126021967331803290) (lf 882810540257738772) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105583) (lf 7453331359479384997900) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280076) (lf 123159530987616) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150620029098) (lf 116560715268140) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369543845) (lf 1062972118746890278) (lf 15369543845) (lf 15369543845)) (node (lf 3178789) (lf 7748479277853414228004) (lf 3178789) (lf 3178789)))) (node (node (node (lf 84122371432583) (lf 3473761) (lf 1062952873400860732) (lf 84122371432583)) (node (lf 88859811084653856798556166) (lf 8265105194513416765456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504331) (lf 116562057609280) (lf 14698504331) (lf 14698504331)) (node (lf 16846332147) (lf 122609103142986) (lf 16846332147) (lf 16846332147))) (node (node (lf 720655664502898824) (lf 963877532842246168) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1071961176664260774) (lf 9150666008041444212760) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 972894631594852500) (lf 1004393985495842824) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445854497302812229816) (lf 7748461248061741924360) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84626873552489231146975240) (lf 963877534318641198) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1098981675118133396) (lf 1080959575597105192) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1827023) (lf 860285396368900132) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 738671708118220820) (lf 8658067553) (lf 8658067553))) (node (node (lf 270359) (lf 1117015865977405536) (lf 270359) (lf 270359)) (node (lf 11658900734477227884572) (lf 123159530176556) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16712081637) (lf 882810542271004722) (lf 16712081637) (lf 16712081637)) (node (lf 3195187) (lf 1098968476817162276) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 1062939679261425700) (lf 155653)) (node (lf 188431) (lf 684626310882066448) (lf 188431) (lf 188431)) (node (lf 1564735) (lf 1080981565829988396) (lf 1564735) (lf 1564735)) (node (lf 1925227) (lf 1004421476105519154) (lf 1925227) (lf 1925227))) (node (node (lf 10268778629) (lf 3228003) (lf 891820483728162884) (lf 10268778629)) (node (lf 1035927981531652258) (lf 702645107706527768) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058124478159274122) (lf 119860995244096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 1098989367538212938) (lf 16846315731) (lf 16846315731))) (node (node (lf 87970662154376) (lf 1116999920173121560) (lf 87970662154376) (lf 87970662154376)) (node (lf 3154485265) (lf 1080949679992406044) (lf 3154485265) (lf 3154485265)) (node (lf 1761367) (lf 882810539452432392) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 7305757404690416893960) (lf 16980599027) (lf 16980599027))) (node (node (lf 119307280507029) (lf 1116999921649516590) (lf 119307280507029) (lf 119307280507029)) (node (lf 93694038668630720082395158) (lf 1116992771199516712) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 106390194929471084095537184) (lf 1004406082002976804) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8657969249) (lf 8707691946493453205524) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 872488965) (lf 3178821) (lf 7969822195638356869162) (lf 872488965)) (node (lf 1826959) (lf 79169132494864) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 8264979110216524578862) (lf 1630403) (lf 1630403)) (node (lf 110016824881924623630630956) (lf 1062950674377728056) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476885643) (lf 3424633) (lf 11476885643) (lf 11476885643)) (node (lf 32438613270539) (lf 1080947480969150488) (lf 32438613270539) (lf 32438613270539)) (node (lf 113813078204559) (lf 1135043453861691456) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028069) (lf 1062968272133914712) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220629) (lf 2953117731) (lf 1220629) (lf 1220629)) (node (lf 7583637521) (lf 954858788983521308) (lf 7583637521) (lf 7583637521)) (node (lf 66526963769369) (lf 1004392886252634124) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329235005) (lf 8707529812508821061644) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7969822186296669536392) (lf 113262784528448) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953558569) (lf 138552693194792) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990885) (lf 1062954526426628132) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 6936741473815424745508) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 8707709977384637136946) (lf 11074183301)) (node (lf 10805780625) (lf 1008885487811002384) (lf 10805780625) (lf 10805780625)) (node (lf 12027736546106338197510) (lf 8855446057362144362542) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960527) (lf 1062972120223285308) (lf 7449960527) (lf 7449960527))) (node (node (lf 702640716170477700) (lf 3539327) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4094009387) (lf 9150368770466037219352) (lf 4094009387) (lf 4094009387)) (node (lf 12470512453668972421186) (lf 1008923978503028822) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130775) (lf 6051198663690790535176) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268876933) (lf 100066497314860) (lf 10268876933) (lf 10268876933)) (node (lf 133602945163411) (lf 7896134290838605381660) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711884953) (lf 738671709124853780) (lf 16711884953) (lf 16711884953)) (node (lf 1139548161054703804) (lf 6936741460621285212172) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12550627467) (lf 116562058567758) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487979) (lf 1080959575597105196) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693605) (lf 1004411579695415334) (lf 7315693605) (lf 7315693605)) (node (lf 3293461) (lf 7453313358275015016484) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 945857082321141816) (lf 13355901063)) (node (lf 10773348921001831055364) (lf 1116971880478670864) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1613961) (lf 9150593966940080570422) (lf 1613961) (lf 1613961)) (node (lf 13577380161132323242064) (lf 1098986069003329604) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13892706439) (lf 878287699444989976) (lf 13892706439) (lf 13892706439)) (node (lf 59926403915789) (lf 9150512885654113337368) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929206032956583854226) (lf 9150666047623862812768) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130805) (lf 7969741112153366380552) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429659287) (lf 131954482479148) (lf 14429659287) (lf 14429659287)) (node (lf 12416491669) (lf 119852807585832) (lf 12416491669) (lf 12416491669)) (node (lf 68725987057693) (lf 972882532805312532) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056415) (lf 9002857861673805905932) (lf 2056415) (lf 2056415))) (node (node (lf 103914386186381) (lf 981902379597906006) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026797) (lf 14227603500) (lf 35738222026797) (lf 35738222026797)) (node (lf 2023655) (lf 1004406082405629994) (lf 2023655) (lf 2023655)) (node (lf 3326245) (lf 882795692287361060) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 7231952430489609371686) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 8264825971336519286800) (lf 1319063) (lf 1319063)) (node (lf 516143) (lf 1080983764853276716) (lf 516143) (lf 516143)) (node (lf 16040960235) (lf 1004406083345154104) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 3244397) (lf 972885277557784644) (lf 1006739467)) (node (lf 2751782949) (lf 7600761203478323494936) (lf 2751782949) (lf 2751782949)) (node (lf 15906414733) (lf 138552693194816) (lf 15906414733) (lf 15906414733)) (node (lf 2007157) (lf 122610042732624) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 878297595318222876) (lf 5570207763) (lf 5570207763)) (node (lf 7583686697) (lf 819740897712635932) (lf 7583686697) (lf 7583686697)) (node (lf 119311441748167) (lf 122604673957896) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315739) (lf 882780299124572168) (lf 16846315739) (lf 16846315739))) (node (node (lf 88520954912905) (lf 116561320263734) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107957911) (lf 14227603496) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709958062240) (lf 891817740586237988) (lf 123709958062240) (lf 123709958062240)) (node (lf 17249050865) (lf 1062930883168305172) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 7453331375972059414570) (lf 1409392645)) (node (lf 2214830097) (lf 1008885487810969616) (lf 2214830097) (lf 2214830097)) (node (lf 178127595151426) (lf 981880382318706734) (lf 178127595151426) (lf 178127595151426)) (node (lf 13429788193594314358828) (lf 882810542942093372) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 15944059559947) (lf 3187075) (lf 15944059559947) (lf 15944059559947)) (node (lf 90068884532267570048622626) (lf 837753097467297816) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1071978770998018190) (lf 1080980472626806862) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712114389) (lf 1099000919121363032) (lf 16712114389) (lf 16712114389))) (node (node (lf 1243008891927830546) (lf 95668450738216) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 11289668611578869858322) (lf 837755296893321244) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 119311441764505) (lf 1004403881369075724) (lf 119311441764505) (lf 119311441764505)) (node (lf 114852675792889672658288700) (lf 6789140486433576091660) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946378259) (lf 117660831105088) (lf 1946378259) (lf 1946378259)) (node (lf 66524279136297) (lf 1117010363385823272) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990887) (lf 1098968476817285156) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 765702101975515172) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3293521) (lf 7231970454783723536440) (lf 1105927)) (node (lf 303139) (lf 783705504295010320) (lf 303139) (lf 303139)) (node (lf 13893165191) (lf 954865387798216758) (lf 13893165191) (lf 13893165191)) (node (lf 16175194347) (lf 1004413780731969604) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154239499) (lf 878285499884830736) (lf 3154239499) (lf 3154239499)) (node (lf 24741897609229) (lf 7896026202248525037592) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605092925651) (lf 1135026967092887642) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577781975) (lf 6789140484234552836104) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295474325) (lf 10939269164) (lf 14295474325) (lf 14295474325)) (node (lf 12416606373) (lf 1080980469271363612) (lf 12416606373) (lf 12416606373)) (node (lf 67626072694859) (lf 860280997248581652) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007735) (lf 8707664920497642422284) (lf 1007735) (lf 1007735))) (node (node (lf 33537319477269) (lf 1008919579315667022) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399648939) (lf 116560446799916) (lf 103916399648939) (lf 103916399648939)) (node (lf 1941733) (lf 945860936248999974) (lf 1941733) (lf 1941733)) (node (lf 3490073) (lf 828752497564123172) (lf 3490073) (lf 3490073)))) (node (node (node (lf 22541129293829) (lf 3539291) (lf 7969939296925250109496) (lf 22541129293829)) (node (lf 30239724216359) (lf 8043708236831480463376) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328519692063694914) (lf 1116994970222854202) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1990771) (lf 1004421477447696454) (lf 1990771) (lf 1990771))) (node (node (lf 1140957193) (lf 878301993096364056) (lf 1140957193) (lf 1140957193)) (node (lf 25841409253391) (lf 1117009266021957656) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470319301) (lf 118760074371160) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303956283609) (lf 8707628889501600137224) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14429642887) (lf 138551552344108) (lf 14429642887) (lf 14429642887)) (node (lf 16443220133) (lf 138546786959400) (lf 16443220133) (lf 16443220133)) (node (lf 794719) (lf 1062972117538930708) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 1062926485121794060) (lf 2023615) (lf 2023615))) (node (node (lf 6936696433977169445004) (lf 1117010368419266646) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570860077) (lf 131948912050220) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040911015) (lf 972882534281707562) (lf 16040911015) (lf 16040911015)) (node (lf 3326247) (lf 7969885242734605287460) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 846767994779959334) (lf 1597573)) (node (lf 1269911) (lf 6862891436130552741904) (lf 1269911) (lf 1269911)) (node (lf 4362575929) (lf 1135030259721961516) (lf 4362575929) (lf 4362575929)) (node (lf 16040943819) (lf 1004413779926663224) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885902347) (lf 3482023) (lf 9003074065242245660740) (lf 2885902347)) (node (lf 2751782921) (lf 9150287705672744402968) (lf 2751782921) (lf 2751782921)) (node (lf 129755929673868) (lf 1117010363385823296) (lf 129755929673868) (lf 129755929673868)) (node (lf 1675405039932162148) (lf 1004421478253002834) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 12013707411) (lf 927848736091652124) (lf 12013707411) (lf 12013707411)) (node (lf 4362444841) (lf 963856087935975452) (lf 4362444841) (lf 4362444841)) (node (lf 8191327264458147414166) (lf 74773166784520) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846119099) (lf 1062924286098538504) (lf 16846119099) (lf 16846119099))) (node (node (lf 119309428007061) (lf 1135014320695902262) (lf 119309428007061) (lf 119309428007061)) (node (lf 100617327796375) (lf 131948912050216) (lf 100617327796375) (lf 100617327796375)) (node (lf 876645) (lf 105014366961700) (lf 876645) (lf 876645)) (node (lf 17248952545) (lf 6936723459416915230756) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 8707709972986590625834) (lf 4630683653)) (node (lf 4362346521) (lf 783705503087034384) (lf 4362346521) (lf 4362346521)) (node (lf 1459221259480481796) (lf 1135002771931004974) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104396091621) (lf 1004413780195098684) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887652997286160605188) (lf 3416479) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 129205167055019) (lf 1008889885857513496) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843434513) (lf 8855401038958056620110) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298276040563618513108) (lf 1099008059235991647) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 86321931657363) (lf 113262784528424) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550856883) (lf 9150422815860589019164) (lf 12550856883) (lf 12550856883)) (node (lf 14564384921) (lf 945860934504169484) (lf 14564384921) (lf 14564384921)) (node (lf 139105067180221) (lf 7453223273088327909388) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6107127827) (lf 123158389325888) (lf 6107127827) (lf 6107127827)) (node (lf 66524816023577) (lf 1117024657037197352) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925315) (lf 1004400584578973734) (lf 1925315) (lf 1925315)) (node (lf 3195149) (lf 6789203550022498926628) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 846777891189915704) (lf 4765048839)) (node (lf 1351843) (lf 837748699823554576) (lf 1351843) (lf 1351843)) (node (lf 8486466157489704943750) (lf 1116992771199598646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 1004421477313478724) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 89619861864464) (lf 5301985295) (lf 5301985295)) (node (lf 59926403964941) (lf 9297996766251510611992) (lf 59926403964941) (lf 59926403964941)) (node (lf 133604958691475) (lf 1135043459767304312) (lf 133604958691475) (lf 133604958691475)) (node (lf 2039929) (lf 7969732104954111623176) (lf 2039929) (lf 2039929))) (node (node (lf 1677910035) (lf 14228414508) (lf 1677910035) (lf 1677910035)) (node (lf 12685041813) (lf 9298167905236374257692) (lf 12685041813) (lf 12685041813)) (node (lf 1126021967331868874) (lf 1004403881905946644) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 115457138689183988937637950) (lf 8707691942095406694412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85835946946058649289785356) (lf 119860995842138) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001260109995) (lf 1116992771199516716) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443613413) (lf 105014501277734) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 7305757420083579682852) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740061028098481635332) (lf 3375457) (lf 8707755018878469062716) (lf 9740061028098481635332)) (node (lf 56628540137479) (lf 1080980468466057232) (lf 56628540137479) (lf 56628540137479)) (node (lf 14698537163) (lf 8043744288718243676218) (lf 14698537163) (lf 14698537163)) (node (lf 8255332403) (lf 1062972120894373958) (lf 8255332403) (lf 8255332403))) (node (node (lf 82209907356971112272592904) (lf 927848735823216664) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 131403384971431) (lf 9298140881439586730008) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311307415701) (lf 738665112055087112) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249018073) (lf 7231952413996934955016) (lf 17249018073) (lf 17249018073))) (node (node (lf 48929945329673) (lf 927848737299611694) (lf 48929945329673) (lf 48929945329673)) (node (lf 1098981675520901284) (lf 116559909863464) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1843423) (lf 1004393987374891044) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 6272631656766815633428) (lf 2105473) (lf 2105473))) (node (node (lf 846763051944411276) (lf 1117012567442522202) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723839311901) (lf 1080977167783411756) (lf 68723839311901) (lf 68723839311901)) (node (lf 16712081639) (lf 1098983323848310826) (lf 16712081639) (lf 16712081639)) (node (lf 3309867) (lf 972867685371740196) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 1062940778772955174) (lf 1204363)) (node (lf 1237135) (lf 79167790317584) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 819750793988456494) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 972882535221231672) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 3309941) (lf 1062968266563715152) (lf 11476770955)) (node (lf 31338833158153) (lf 819738698689347608) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028331806791) (lf 1117015860944044096) (lf 61028331806791) (lf 61028331806791)) (node (lf 16712114419) (lf 1098993770618060882) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013756563) (lf 981891931620196380) (lf 12013756563) (lf 12013756563)) (node (lf 7583834157) (lf 1116978477548273692) (lf 7583834157) (lf 7583834157)) (node (lf 1777753) (lf 1098953083654496264) (lf 1777753) (lf 1777753)) (node (lf 68727731888189) (lf 6051198665889813790732) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 119309428007049) (lf 1008913531397734458) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076653869361651925142) (lf 1080977167783411752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 972882533879054372) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 8707610890496253411364) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3162443) (lf 9003074050948594499626) (lf 11074084997)) (node (lf 6510092321) (lf 927820693310373904) (lf 6510092321) (lf 6510092321)) (node (lf 1630279) (lf 8043744282121173909550) (lf 1630279) (lf 1630279)) (node (lf 1135039063399416036) (lf 972882535489667132) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86321394720901) (lf 3383707) (lf 86321394720901) (lf 86321394720901)) (node (lf 1053937981793255562) (lf 6715398552731947221016) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1513271052884099088) (lf 8855419053356566134862) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7986798647) (lf 6789032397843495747592) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408787) (lf 131954482479144) (lf 14295408787) (lf 14295408787)) (node (lf 16308986035) (lf 1008892084880932892) (lf 16308986035) (lf 16308986035)) (node (lf 14564368537) (lf 1062954524816015372) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609606975724) (lf 738667310877016076) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550643867) (lf 138549404860480) (lf 12550643867) (lf 12550643867)) (node (lf 16711622839) (lf 837765192095219756) (lf 16711622839) (lf 16711622839)) (node (lf 8929278100447367282850) (lf 1004406082137194534) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 8707664933691781955620) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 882806688208945208) (lf 13355786375)) (node (lf 1351717) (lf 963849490866372624) (lf 1351717) (lf 1351717)) (node (lf 14564253833) (lf 1117009268035223606) (lf 14564253833) (lf 14564253833)) (node (lf 16040714415) (lf 1062957277017636932) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 1080953530431176720) (lf 13892722831) (lf 13892722831)) (node (lf 4094009357) (lf 1116976278525181976) (lf 4094009357) (lf 4094009357)) (node (lf 133605361344659) (lf 9298140915524447191126) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955258445950812216) (lf 6789149491433807593480) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838921751) (lf 119859854393388) (lf 5838921751) (lf 5838921751)) (node (lf 16443138197) (lf 4295327784) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956382669815962) (lf 1004410478975811604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 846753701128798220) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663780156267462668) (lf 131955624009840) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150620029082) (lf 1080966172666970156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7449927719) (lf 1098983323579875366) (lf 7449927719) (lf 7449927719)) (node (lf 3195173) (lf 7969840206738331500580) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9731907719) (lf 3490145) (lf 8707809062073997606972) (lf 9731907719)) (node (lf 88859811120682653817520134) (lf 9150548910053085855760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772246155) (lf 963883575726948416) (lf 15772246155) (lf 15772246155)) (node (lf 16443662547) (lf 972888583004946506) (lf 16443662547) (lf 16443662547))) (node (node (lf 720655664502898824) (lf 981891931351760920) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1071961176664260750) (lf 85764860084252) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098997070630109332) (lf 1004400582565707784) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056315) (lf 7969822176946659196936) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210772) (lf 981891932828155950) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1098981675520786580) (lf 1116988373152940072) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1843297) (lf 1004400584444756004) (lf 1843297) (lf 1843297)) (node (lf 8658067521) (lf 7969732111551181389844) (lf 8658067521) (lf 8658067521))) (node (node (lf 516129) (lf 1135030264486920288) (lf 516129) (lf 516129)) (node (lf 12685107357) (lf 131955623329836) (lf 12685107357) (lf 12685107357)) (node (lf 1974501) (lf 1004410480989077554) (lf 1974501) (lf 1974501)) (node (lf 3227955) (lf 8707809048879858073636) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 9003074047650059616292) (lf 286725)) (node (lf 778263) (lf 684626311150501904) (lf 778263) (lf 778263)) (node (lf 532543) (lf 1117010363385823276) (lf 532543) (lf 532543)) (node (lf 7315742795) (lf 122607492628530) (lf 7315742795) (lf 7315742795))) (node (node (lf 10268844169) (lf 3309923) (lf 7969885260326791331908) (lf 10268844169)) (node (lf 1035923583015338118) (lf 6715317487938654404632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15906463941) (lf 123159530176576) (lf 15906463941) (lf 15906463941)) (node (lf 16846315699) (lf 1099000918181838922) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 1135014318682636312) (lf 1204243) (lf 1204243)) (node (lf 7583686701) (lf 1116978477548240924) (lf 7583686701) (lf 7583686701)) (node (lf 48934106587207) (lf 1004410478170505224) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599019) (lf 7453331357280361742344) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715094462601) (lf 1135014320159031342) (lf 101715094462601) (lf 101715094462601)) (node (lf 93696104730989123407855638) (lf 102258876825640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106390194929471084095471648) (lf 882810541331480612) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657969217) (lf 8707709960891962720276) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 8707691958588081111082) (lf 1409359877)) (node (lf 8191210140627507527822) (lf 927820693310341136) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 927837185984954414) (lf 1663171) (lf 1663171)) (node (lf 13429734148749317144620) (lf 1062972119954849848) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624369291) (lf 3449251) (lf 13624369291) (lf 13624369291)) (node (lf 58827831877675) (lf 1116976278524985368) (lf 58827831877675) (lf 58827831877675)) (node (lf 1071978770998051014) (lf 963886882314960974) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980582645) (lf 1062972122102333528) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944596496403) (lf 10939105320) (lf 15944596496403) (lf 15944596496403)) (node (lf 7583834129) (lf 819740898383806492) (lf 7583834129) (lf 7583834129)) (node (lf 1549291054346977304) (lf 860278797688422412) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 68726792364093) (lf 6125057699778824273932) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7969822190145161576584) (lf 14228414528) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35737953558553) (lf 981902372551442472) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876163) (lf 1062939679261450276) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 7231889378995314442276) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 97862709542962) (lf 13221666949)) (node (lf 15100813465) (lf 1080943082922672144) (lf 15100813465) (lf 15100813465)) (node (lf 12027736550504384708614) (lf 9150593962542034059310) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927759) (lf 1098983325056270396) (lf 7449927759) (lf 7449927759))) (node (node (lf 1171471) (lf 14228676643) (lf 1171471) (lf 1171471)) (node (lf 3020251149) (lf 819738699360550936) (lf 3020251149) (lf 3020251149)) (node (lf 12470512451469747699730) (lf 1117010369560117334) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130743) (lf 8707529810309797806088) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295441557) (lf 107214597963820) (lf 14295441557) (lf 14295441557)) (node (lf 133603213598867) (lf 8043708243428550230044) (lf 133603213598867) (lf 133603213598867)) (node (lf 9150593986187843240088) (lf 1004392886789505044) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 1153060609204256956) (lf 7969759128750899150860) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 14698111115) (lf 963883580894396494) (lf 14698111115) (lf 14698111115)) (node (lf 67623924949035) (lf 1116988373152940076) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564549) (lf 909832139229970470) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 828752496758816804) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 972878680488017976) (lf 13356032135)) (node (lf 10773348923200854310916) (lf 1134986279256588304) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1777801) (lf 116560715317306) (lf 1777801) (lf 1777801)) (node (lf 16175194349) (lf 1099000917779185732) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892968591) (lf 107212584583192) (lf 13892968591) (lf 13892968591)) (node (lf 59927477723149) (lf 963886878691082264) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929206034056095482002) (lf 105014501302310) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130777) (lf 8707610875103090622472) (lf 16712130777) (lf 16712130777))) (node (node (lf 12282159251) (lf 136350381572140) (lf 12282159251) (lf 12282159251)) (node (lf 16443187365) (lf 123151745122344) (lf 16443187365) (lf 16443187365)) (node (lf 1567320846489067610) (lf 1004421474092253204) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2056383) (lf 882782498147827724) (lf 2056383) (lf 2056383))) (node (node (lf 88521223348365) (lf 1008923975214694486) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026781) (lf 117653516058668) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892551) (lf 882810541734133802) (lf 1892551) (lf 1892551)) (node (lf 3162407) (lf 882795693092667428) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 828753596270444582) (lf 1106053)) (node (lf 1319055) (lf 8855121781696298680336) (lf 1319055) (lf 1319055)) (node (lf 1564859) (lf 1135026961187029036) (lf 1564859) (lf 1564859)) (node (lf 16846266603) (lf 882810542673657912) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885787659) (lf 3342701) (lf 107758314192964) (lf 2885787659)) (node (lf 31338833174565) (lf 954848893110288408) (lf 31338833174565) (lf 31338833174565)) (node (lf 15839346884) (lf 981902372551442496) (lf 15839346884) (lf 15839346884)) (node (lf 68727597867123) (lf 14966030416) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570453523) (lf 878301993364799516) (lf 5570453523) (lf 5570453523)) (node (lf 4362461201) (lf 837755296490553372) (lf 4362461201) (lf 4362461201)) (node (lf 135804116164807) (lf 1004418174752014344) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 882780299929878536) (lf 16846315707) (lf 16846315707))) (node (node (lf 119307817394325) (lf 1008913531129298998) (lf 119307817394325) (lf 119307817394325)) (node (lf 135802102669491) (lf 117653516058664) (lf 135802102669491) (lf 135802102669491)) (node (lf 140752589668512) (lf 1004411579561197604) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249050849) (lf 8707836061681529323540) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 846770193803214890) (lf 2483134469)) (node (lf 4362346525) (lf 1080943082922639376) (lf 4362346525) (lf 4362346525)) (node (lf 178125514752004) (lf 1008901980485582894) (lf 178125514752004) (lf 178125514752004)) (node (lf 139104396091627) (lf 1004410481660166204) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 83567179038744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 1135023668155351118) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664461525) (lf 129757338239068) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1243006692703223812) (lf 107214061027368) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11289920815357227327522) (lf 954865386053386268) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 15101272279) (lf 860290892316508172) (lf 15101272279) (lf 15101272279)) (node (lf 114852675792889672121417788) (lf 6936714439023520940044) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946378251) (lf 119857706909760) (lf 1946378251) (lf 1946378251)) (node (lf 66524279136281) (lf 1080983764853276712) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 1099000915631702052) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 7969759141945038684196) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3342673) (lf 7453331383668640809016) (lf 2617319431)) (node (lf 319523) (lf 8855220860888101011472) (lf 319523) (lf 319523)) (node (lf 15503909063) (lf 9150422830154240180278) (lf 15503909063) (lf 15503909063)) (node (lf 16175194343) (lf 122608700489796) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723147) (lf 107212047712272) (lf 5301723147) (lf 5301723147)) (node (lf 59926403964965) (lf 8264961083723387158552) (lf 59926403964965) (lf 59926403964965)) (node (lf 118211795902611) (lf 1080987070099226720) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577781943) (lf 6936714436824497684488) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 4496818220) (lf 14295408773) (lf 14295408773)) (node (lf 12416606357) (lf 1117009266290393116) (lf 12416606357) (lf 12416606357)) (node (lf 104576584825608357357961242) (lf 1004396185324437524) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007711) (lf 6936804511016068513804) (lf 1007711) (lf 1007711))) (node (node (lf 33537050976269) (lf 1117005970372755534) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399583387) (lf 963870381587218476) (lf 103916399583387) (lf 103916399583387)) (node (lf 2007269) (lf 1004418176765280294) (lf 2007269) (lf 2007269)) (node (lf 3391773) (lf 8707691955289546227748) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666230281) (lf 3244381) (lf 972878680756518968) (lf 22541666230281)) (node (lf 30239321546759) (lf 8265069165716397735952) (lf 30239321546759) (lf 30239321546759)) (node (lf 12175256455500754599946) (lf 1135009369000771642) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679251) (lf 108858027245638) (lf 7852679251) (lf 7852679251))) (node (node (lf 44531361882121) (lf 878304192119652376) (lf 44531361882121) (lf 44531361882121)) (node (lf 61026049810471) (lf 8043744270026546003992) (lf 61026049810471) (lf 61026049810471)) (node (lf 117112149942421) (lf 129755190755423) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712114393) (lf 6789203534629336137736) (lf 16712114393) (lf 16712114393))) (node (node (lf 14429905047) (lf 878301994572759086) (lf 14429905047) (lf 14429905047)) (node (lf 16443220117) (lf 837765192095219752) (lf 16443220117) (lf 16443220117)) (node (lf 778331) (lf 1098959680724262932) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 972854491500707852) (lf 1958111) (lf 1958111))) (node (node (lf 720662262378037388) (lf 1135024766928781398) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 68723570860061) (lf 136347495432236) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781959) (lf 1004421475568648234) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 8707755005684329529380) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 7969840207837843128358) (lf 1138823)) (node (lf 1269903) (lf 702640711002193936) (lf 1269903) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 1117024657037197356) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943787) (lf 122607895183416) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 3178869) (lf 972886377069412422) (lf 5033517067)) (node (lf 31338833174537) (lf 9297861658262689251352) (lf 31338833174537) (lf 31338833174537)) (node (lf 15839297676) (lf 1008926169741606976) (lf 15839297676) (lf 15839297676)) (node (lf 1675407238955417700) (lf 122609640112210) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 14161191059) (lf 116559172567068) (lf 14161191059) (lf 14161191059)) (node (lf 3020234769) (lf 981870486713892892) (lf 3020234769) (lf 3020234769)) (node (lf 9076798002144061571222) (lf 122604674056200) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298289549712696230074) (lf 1098953083654373384) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 101715631349897) (lf 102265520652346) (lf 101715631349897) (lf 101715631349897)) (node (lf 135801968418983) (lf 136347495432232) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 122606553006116) (lf 942181) (lf 942181)) (node (lf 1157563659344281824) (lf 7231871364596804927524) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 8707746001783609655338) (lf 4630814725)) (node (lf 6509830169) (lf 819734300642869264) (lf 6509830169) (lf 6509830169)) (node (lf 1745093) (lf 8265069182209072152622) (lf 1745093) (lf 1745093)) (node (lf 16175177957) (lf 122608163618876) (lf 16175177957) (lf 16175177957))) (node (node (lf 86321394720907) (lf 3506557) (lf 86321394720907) (lf 86321394720907)) (node (lf 129204361715851) (lf 1080947480969183256) (lf 129204361715851) (lf 129204361715851)) (node (lf 62128917192721) (lf 9150548944137946316878) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023543) (lf 1099008066416705644) (lf 2023543) (lf 2023543))) (node (node (lf 10268876947) (lf 14228676648) (lf 10268876947) (lf 10268876947)) (node (lf 12282388627) (lf 9297996768450533867548) (lf 12282388627) (lf 12282388627)) (node (lf 15101272277) (lf 972882532268441612) (lf 15101272277) (lf 15101272277)) (node (lf 141304224719085) (lf 738667310071709708) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6107389979) (lf 131952334995520) (lf 6107389979) (lf 6107389979)) (node (lf 66524279021593) (lf 1135039055815114792) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925283) (lf 860288695038050342) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 6936777502612443775012) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3293523) (lf 8707709980683172020280) (lf 9597689991)) (node (lf 1368227) (lf 9297996761853464100880) (lf 1368227) (lf 1368227)) (node (lf 1630405) (lf 1135007169977516086) (lf 1630405) (lf 1630405)) (node (lf 16040943791) (lf 107764958068804) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 107212047908880) (lf 9731956875) (lf 9731956875)) (node (lf 4094009381) (lf 963853888912883736) (lf 4094009381) (lf 4094009381)) (node (lf 133605361377491) (lf 8265123247394833252438) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305946681) (lf 738665111853760520) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1677910023) (lf 14228676652) (lf 1677910023) (lf 1677910023)) (node (lf 16443220147) (lf 95660598984744) (lf 16443220147) (lf 16443220147)) (node (lf 999919527894007962) (lf 860290892853379092) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105595) (lf 7231970430594467725324) (lf 2105595) (lf 2105595))) (node (node (lf 85837127537679366701088780) (lf 119860996104282) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001260044443) (lf 1135007169977434156) (lf 138001260044443) (lf 138001260044443)) (node (lf 15906676901) (lf 122606687322150) (lf 15906676901) (lf 15906676901)) (node (lf 3490079) (lf 7453331372673524531236) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061028098951421958) (lf 3408225) (lf 8707773033276978577468) (lf 9740061028098951421958)) (node (lf 88858040197222780681601030) (lf 1135023663994601488) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772278987) (lf 9298140900131284402234) (lf 15772278987) (lf 15772278987)) (node (lf 7718199347) (lf 1098987168514957382) (lf 7718199347) (lf 7718199347))) (node (node (lf 79724190736521) (lf 116561320017944) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403384938639) (lf 8855446045267516456984) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704738771093) (lf 1004392885984198664) (lf 134704738771093) (lf 134704738771093)) (node (lf 17249018041) (lf 7453313342881852227592) (lf 17249018041) (lf 17249018041))) (node (node (lf 48932092846101) (lf 116559910035502) (lf 48932092846101) (lf 48932092846101)) (node (lf 1098981675520901268) (lf 963865983540641832) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1827035) (lf 860280998322323492) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 6789140490831622602772) (lf 8658067577) (lf 8658067577))) (node (node (lf 846764701413179532) (lf 1135026965952036954) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 68723570745373) (lf 117661971955756) (lf 68723570745373) (lf 68723570745373)) (node (lf 1974503) (lf 1099000916034355242) (lf 1974503) (lf 1974503)) (node (lf 3359023) (lf 90166128148516) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 1098969576328790054) (lf 1597579)) (node (lf 1564823) (lf 783705503087001616) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 954863188238057518) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 1004421476508172344) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3342709) (lf 134148203970640) (lf 13624254603)) (node (lf 3825541129) (lf 83567179005976) (lf 3825541129) (lf 3825541129)) (node (lf 61028197556295) (lf 1135030259721961536) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664576213) (lf 118760074346584) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161240211) (lf 1008913529384468508) (lf 14161240211) (lf 14161240211)) (node (lf 7583670289) (lf 1134992876326191132) (lf 7583670289) (lf 7583670289)) (node (lf 66526963769431) (lf 1099000913752653832) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926889558125) (lf 6789068428839538032652) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6789122479188201341064) (lf 1080971125435793466) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653869361651826838) (lf 119860995244072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106994141370981130044981282) (lf 1004421475165995044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 9002758795676143108132) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3195211) (lf 6936804531906789441586) (lf 10000375941)) (node (lf 10805813401) (lf 116557896581136) (lf 10805813401) (lf 10805813401)) (node (lf 47834057990151) (lf 8265105211006091182126) (lf 47834057990151) (lf 47834057990151)) (node (lf 1957999) (lf 1004421476776607804) (lf 1957999) (lf 1957999))) (node (node (lf 9731940485) (lf 3408255) (lf 9731940485) (lf 9731940485)) (node (lf 1053944578863022218) (lf 783709902341521432) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513271053890756624) (lf 8855446074954330406990) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7986667575) (lf 6936606350433440595976) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657349) (lf 136352529055784) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308920467) (lf 1080949679992602652) (lf 16308920467) (lf 16308920467)) (node (lf 16711950553) (lf 1098983321835044876) (lf 16711950553) (lf 16711950553)) (node (lf 9445872513900345131196) (lf 8707601870102859120652) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698127515) (lf 138546787147840) (lf 14698127515) (lf 14698127515)) (node (lf 16711622809) (lf 95661806960684) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 882810541465698342) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 6936804524210208047140) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 8707746009480191049784) (lf 11208351879)) (node (lf 10773096719422698307588) (lf 981863889644290064) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1630345) (lf 1135023666544738358) (lf 1630345) (lf 1630345)) (node (lf 8855513644349823500462) (lf 1062957271447494724) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 1080971122617221136) (lf 11745222795) (lf 11745222795)) (node (lf 7315365933) (lf 1134990677303099416) (lf 7315365933) (lf 7315365933)) (node (lf 8929206034056162730178) (lf 8855446079352376918102) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872496543863466033208) (lf 6936723444023752441864) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10268893331) (lf 123156241842220) (lf 10268893331) (lf 10268893331)) (node (lf 12685090981) (lf 113254932512808) (lf 12685090981) (lf 12685090981)) (node (lf 68725987057755) (lf 1004411578487455764) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105535) (lf 7748479264659274694668) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736230924) (lf 136353670520952) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150619963546) (lf 1116994970222805036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7986798631) (lf 1099000915765919782) (lf 7986798631) (lf 7986798631)) (node (lf 3227941) (lf 846766896073637924) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10268778631) (lf 3514795) (lf 8707836083671761879100) (lf 10268778631)) (node (lf 100617059360903) (lf 8265123208911926280208) (lf 100617059360903) (lf 100617059360903)) (node (lf 129207314800843) (lf 981897974504865856) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662515) (lf 1004421477716131914) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724123619464) (lf 1008895936929988632) (lf 79724123619464) (lf 79724123619464)) (node (lf 1071961176664227982) (lf 783712100156768284) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9002984002601856041108) (lf 860288693024784392) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389615707) (lf 828737104401334280) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054252200188107210760) (lf 1008901984982138926) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1499191) (lf 1135002771930857512) (lf 1499191) (lf 1499191)) (node (lf 53332555800657) (lf 860288694903832612) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658034801) (lf 8707601874500905631764) (lf 8658034801) (lf 8658034801))) (node (node (lf 778273) (lf 1117024662070427760) (lf 778273) (lf 778273)) (node (lf 16980091067) (lf 136353669906476) (lf 16980091067) (lf 16980091067)) (node (lf 2040037) (lf 1004411580500721714) (lf 2040037) (lf 2040037)) (node (lf 3277107) (lf 972867685640241188) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p29983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20f2316c2570c5946f608591bb866244fc09851b9820646de02f8286a36b05f48d9c8790f97229c3e551b18bd20a228d7c131235b452c219485f90fe217a403c8a7100d46ae06d91a9848a040a8d3c695234b10cc8d1c82d113946860858b84a33f1f1444e519d80be465c143519b8c5e18d42de42f78ee60bdc113519980ce17cc22a470584b61c2c3828348a32f038c06f80208867106c2195195802a169c134401b8b5e006c14351938ada1e242c25191862e0c6453144e38852138a8c7c41301b6434a12ac255007a45a42d08268a31b09542f49133001e0a228c5c22f07ce46260d881d8a30f071c06b82268fa7208c3e95185a30a287418e8a2ea30b0c6c1938b68a307021c8c0c245033d16262b68588a2ff193c32685bca2fb10440b18398958f21e4452c8a711492a76563917d153e0ea454e517d876a0ebc5c04ac7876e0eb41d98ac691cf45f447383b5126545f61db83b311e545ee2f48602a2eb016c2edc03b011101262ed804897bf04144124b85883600d4097914b0865138e34484e296832e148ba4b3597be2d0459a83e5163945e62bc86cd089e1462271c12109c531b649f89bb0762241262ac4270c3a16f25efcc6d17de0f9c5ef43dd881e0f725c2cc5507620e9c5c24c55972e0eac62a5177842608840cf517595a22a9c1d28adca2e7005400d8088a2e3459c8b4516f803202228b6c5790aea151a8b5c34900420acc0e283dea2d3016c14444df8aee15e426f51678be217b43b9433184a60cc28b2c23f033d31b61f583f118d931ce5a78c7307ce322a8b1c70b07b944563c69114a2c309140d34935926a23d41d889a4a2bf095c2f4828487bf103c1ef515d881e1c2c1ef515b8c3a02a415f42ff88260bfa7a4cf491e8a0b247b14f4985be0b147a450af85ba42ba7a9c65b0cae16f2791c251011e0ac22c8c7950b213c7e791817902ea3c7a791cf5302e63c8a8acc7ef0f65455e07880f31d7945560b28516886300c42185153841608540d0482d90e620b28a8c20b042a069a3e2c8730f89453e1db8694a29b106c0e884352226452e41787c7902e1f1a024c04904d142e62f990b8a29317342f49122a28f1df420b5145883610c62e18430a21317040149108a20b023c88248558b8221528a1c5c50c12094404790ef055e1fbc3ed51418cc63f9289fc1050f7d44f6891878b0ee54256212857b0af21152849c2492241424637486f70ee51fe604b82ae820b22b43fc40ff820a083c07f4feb9fd617242e290949fd73fa42e08fea9f2f0a6c14a8f96835306a484885c7214106a62e085c3212506960d2820d035144ee09084e6870f102c1c35139805610c489bc071226b1ebc4134f67805600947b351338ba609a2898c02b086144be212806101ce11521a2c02102ce0d141ce512d8ba601060208268a25700840dc82268fef22f43fb51298ada161c0eb912790ee1f3e45a87cea24b05940d350d18a4a4342891c7070e0a16f2890c0db020509a612a8268850f095c14350b984ae42e288fc5cf0de2180a2a8c1b30aa112ae2bd80e70955447638684d10ab1446e40f887d90fe21f288cc03f0222008288bc40f0e264456326877283ef15dc20787150ee507d60fa820b03ed440e2cf91030c55444e0858130a223178402a8446a21f01cc3eec7dd0f5f22bc3d750f18ca619aa3d3c5bf0ba617447e5905b049a00dc3d382670ba63f2c2e690f0a213093417182668f4f1f8c3d3882d0ba2416c2e9841b1f9600dc884510d8e161dca885c88d0fbd44262df8430a20f1c843155105804a03bc0585103911222b444151018e421a5a877c24d005e43ba87fc23f034543f606281e103ce089a87dc05900ae003c87b83cf044d43e6414888d9142223287bc1e901f2031287ac2c3204943ce3918696a1e30b6c83847a38f46226c34b50ef85ca099a41ec6d102de0e720c6c83d115a1f6a0c1c18d0306089a21ac5c7006a10d2876c6690cce1dca875c5c904cd43a6368816f0a2d439e11882090b0a1f5445e8874a1cb04c4871c7e10f8722443e150e1907a22b43d950df8dca1bac3b950dd82b61ae40bf90db8dc243663e6887f1151435e328866aa1ab083c10682ff0ed20e7a869c65305fd434620581590d760e24867c6e1100a22f445150cda19a0b6c16c8ec2a19b3aec1708ed8a193027406246f58aea1642373c6e70dea1dca316c5e90722018c14446298c5a165431441138c0e18aa003c007000a4322088c1130222089a865c2c921891d1e3fc88ad112d12ae32e84aa85fb104c17e47458e8a1d5c3a350c98ce20cc23f6c57b09551eae3d587ec907321cc41c4831915a20f23cdc79b1061431e2468ff88fdf22b43f750c5800e000c30482ae90ab1c8c315485382ca089a419c7a310a91ffe3d187fe8f3b1e7441948419082228442947e98fd222bc3fd50c3915e1fa217cc41305f11f9e45687e6a1831ff43f8c8a10fe11ef643d88950f7942fe0b4816d0041059e0b58167004142f60b0815f004142ee2e6866aa173019c14450b7901e22f445850b585b60b641618f48a16740041708f3aa163401c1708f40a15f0b84163903484c7093413150ad84ae16b41a1828aa1571d7c3ab81bd07b942a63af875d00be018c113442f883610ba853d0a7215200940148f1ca153429c762802f1d71429e013802d00663aea852c23d082d) (ReplayFast.packedGroup 6 0x8540b0815f23de052c89852678d7e0e1a932c4ab22b64722931c5370b19497e23a925ea4c3070c113525f8eae1d6c92ec55b24b7085c3f65259a406076a92bc7d11021495601f90c8a4a700fc062525182ca44a2927c1b30a9d493610b855a8feb1f143fa524b899643a28e4c0e72391492605887bb105d474e8e98432a46b103c91a5247807649168c38020a487461c0445241842e040a91fc85d10f11e8622684ac82af483c219415582ae055419887ff0f4148a60d89228a47b06e40dd8020a4770704113522987de48a20c0c5892366060291cc6390e8548de3648772a46b1c3c1ee86838d061dca919c81f246321f42c4522f83620f9c0ed464987de1922916c5650ef6161a915c1b124531c041e552278c260aea429c57910a547a63ca91e8a44b1cbc911c89b103504fe40b854e826b04fc09a8020a4431e3c8f451e7818e080c8f3521f8b1246cc0bf521d8eae1d6c2ad855922b6134c8cb82fc8297030c0a581eea4371e3c8e8521985f20bfc32b82bea42f01ac08152158b96484e01b9211885a0994907c7e5105d483610e819ea39f105c8e7817ea417059c1cf46bd8e2a1572324c701036210242b2877b046215b443a8877101e1f3c44d83cb079207640ed872f0e5a441404786090ce2042c31388890fde04143ec82af06621af43248882a413091407d520782c60e721a3c70f068d481606c8102868f07041a383e0a4071f4c45c520181ba040a8ffc43708d147f61a08398a3f7083c10e81a0a3f3058c1cf51f7810e46a28fac05b050d46c68d88586a3e717a414340fd842e03f28f8d0ef221618aa8f7c23f028607ba8f6c475095547ae0608100a3d3090c2c751e787960a8417e51e581b60bf28f1c63b23c31abc39e51dfa24e076a8eec1b303b5476e06d91caa3b3446c2c351d78362076a8e6c789239947568d1842ca3a71e6441251d18492163a8e7c7cd103d47361d8886aa397194c17e51c98cba0bf28e3c5e922d14716419882aa3871bfc2a751c1843a069a8d8c72f234f226c43b519d818207ba8c8c88310e91ea63d48874a30f015c02c8226a2e31e943eb516b8b9a180a8a6c209110d452632884aca28f005c04451438b8e469a89cc5cd22f544c605d8020a253112428c45518dfe154288ac77b222715942c251078ca60bea398c89b0e61441639685c10e5d440612d916a85ef104c17b50fd807e43f21a2c4110689439e2b690e6a1f7005c87d50f784ae46c2875c25722e143761189128a1ab106c89c50d18a464372852c257233931b62e091009683170488348e7875e4342462c3152321230e2bb91868e0f1c1c88a48c191ce31b245fca9d168122f612b9148916b101c8a348b385ca450a457c41b226122b601a914c8ff3182c3fc48a785aa44122a8c56f0aa1228610890d4912b00cc875487f807243da439c03522250cb6129832c84bf093412f42ad84a20ab2158c25105610abe12882ae8b0f15b42c34441883a1102223c41d088d0e26205838884fb093c13e4279849e09e213dc24f04f509de127827688e3107c238438588160e12178c40d05e10996126826484c3093413042ab84a20aaa133c24d04cd0cce1298332865f094c197486b880e429220bc407082d208e01a842e885b106c21644c78842131a221c41d0885111620e8444898b108426244a18ae612823eac8230fa9208641188209027208c409480b9046202a104c87f04111f4643f87d0902f21fc43547cd90fe1f32006c81700191f9640b87e48f77205c3dd47b1902e1ec2401c81710051e9643987a4909b21cc42647b990e61ee242bc87310ad224e44a8892908b2254422485d914e217244dc8b51165219e45a8866910722f444147a9917a1ea2432c8bd10c9216e45e885a908722f4421480f917a203a402c8bd10092246448889a90e3224443848639122218a40ac891102921be450886e9097228442547b791421eda424c8af10912036457880c8fb322b43ec4799915a1e62428c8ad10a11d564628754917722fc3aa488791861d52442c8c10ea9220e45d87548b3f22142cf47d99106167a3ebc8870b3d08263eb82088fab1f6410447a98faa0822006c7a900191e963d2800c8f431e84006479f8f3e00323ccc79900190f2620483c8879710241e5454f8ade153a284c5710a11142e2b8850a894715cc251446f883e11ba239c41f08e511b620f846c8993108426445858ada16122c1c56d0b05464e11e91928b2315d42c8516984ae45a28aac57922a9315612c8c54a2c7103c8b1513b8d1244ea21ac41b086943be2e290eea2231074888511d8aee4472869c41321a50bee20982fa895f15ec25742b984b20ae215ec25905790aee12c82ba8aab15dc2aa4485884e1212254c57b0951129e2bd84a6895b15ec256439b88220e6a1cfc411073d0e8620883a087c3103c1f043db881e0f6a1ecc40f07b10a2612b8288850b095c142428b84ae0a2a15fc259057d139e21484e689c310a4270428384ae0a0a28dc5790a3514662bc85188a2f15e428b439988220e621cec41107390d2612d8348858309641604455884a1152272c42909c9144e2bc85128a2b15e428a455d8aee15722acc5770ab1155e2bb85568ab715dc2ad458d8aea16322c5c5750b15163e2ba858ea33310948cc51bf8bae010226fc42909bd456e12c915aa1d315e4874483d8822)) (q (ReplayFast.packedGroup 6 0x2d401982670fc64b846ee8db30f8a4b941738d7300660934673840f080a1044209812f026208ac0688c8d18ce30a462889a90d4e06c40ac8c8b019a4a6a068c7c505ce35cc01992e5026204bc115824d19ce103c202841108261ab43588ca5137e31bc62b8c35253606c40ac80cd9012082406880cd0f4936ce9708ddd05ce35cc05a803304ce1f8c3e292e5025e04c497592ed1b6636ec0e98dd49b670d8c1ab8db71b6605dc33b8dd109d23732976c40f0822319c62883ef065636ec1ab8db2a5d74b846ee82e71ae602d401982670fc620b43e287db10a24b9409880b525ca0b9c6b980330ebe08446ea85650ac610cc2648dbf1b9a13b42c78c86a5c344241738d73016a00cc13387e111221f8c41687c5086a4b846df51098ce244246d952e1816a4b9420892e1086e3142972c10d021637348f88db2a5c31a541738d73006604bc97083af1b6d4b861738d730066104434a812f0daa05c41e051f1881e104409086890691442620784110cda19bc1a481211b9902d66a491091bb20b9c6b980b506de37742e492e525c2349c17291f0a5cb0dbc6ee87211ba94b866a49109016a0dbc3b3840f0ebe07ac39e8402a2130b9c6b99109244e4b561618db0a2134b9405a83551b660dbc6ee867105ce35cc2e482670fc2224434a92e5016a0dbc6ee83611b6e1b5c6e882e71ae6172413387e3105a442427a84331b7d44262088c51075a2e3205ac2e71ae636ec97480b51b660d746ee85c922124b9413387e111224b8496a52e585ce35cc01780371a4e12346df52e18e4a375296ac40f082204541a4866d05ce35cc1ae8ddd0b921a5a884c0b51b66103c2088115069219b41738d7306ba37742e4834f1b76376439191090f461f82884cdd905ce35cc6ee85c91b764ba4884826125ca33e28f8cf2305ce47c46b94f238c124b846d840b5a5aa37646dd92e90ece1d7c05a83691bba1cfc3918bf0816b0b9c6b992d51bb217146dd92e91b6e0a6413087db0fde4bac96a8dd91b764ba41738d73081e104c693802f1e462efc5ec8db1016a4b8418992eca5ab4b546dd52f385ce35cc133825f0b920a646ee83691b6d430600180050562430419952d5a5d2103c5ec922725a94ba61738d7305c60b2c97440b585ce35cc2e290ef25c21f8c3ef87b9111a02d41f7862aa5db0b9c6b990ef0fbe22342e28626a5d7103c5ec914f25a90b9e89682e6a29f103c20992dc85cf4bb469382e706d63524016836d1bba0d4c6d992eb1b6e087c1088049226636fc01e85c719f2067c8a78173153d4bb69768d2705ce0dac6a4802d06da37741a98db325d636dc97385c11bb2489c1638db0a5db349c173836b1a9200b41a98db306da37749758db725da4b9c8a78b5ca5db0db46ee85c725d90b9e6938dbb05ce4bac6db821104324bc46a481ed039e105458852f1808a44ca173c2e705a24ba2977cbef074e2f52975c35f06ce0d341b28dbb1bba36cc6a4912d1a4e4bac976c0491b7d4bae0e786710216106c43987bf0f860414415833308620f14974cdd91b62489e2078413244d4b9e338810b233e0cc440081050f8a225c09783b50d29467e1d483a7233d453e338810b25ce0cc440081050f8a225c8a7812ea5cf0eac1d6919f825e467c34a52e59b7636dc6ee87670ebe10443b68dd90e7e1c8c62b83ab075a2b7c65292e383261bea059c08f01654b8620784130c0a181c16080a91b8d3c8e1e286091e451ede3db87dea5bf20b421952dd813a0ae2871c033025e438c13252db8cee043c26352d991221f8296bcdd905ca349a96ac3c51b614b4e208841300b60a0a952c52325494b46204870111054b3e4028818a41f00dc216920f04c54b3612c825705f51a1e26d851a8d071a1c34152cb8e021cba964c03304bd4b1e3ca91d0a58b09242c852c3841e1fb2960c61f09254afe0b281a0a57b030412081f2a57700a414e85c900ea1f763ee8264a57344d421750db8d72056c3c0823721b605f295bc1c90e2a15628f7c77b23dd06ee06b80d9004102060dd81b900f7020403d8020879306c438083c8a56b1b3c1d052b38ef6157c2c352b184861bd2957c2490de942a63ad90a905fd4ab621b8500a5571afc0ae8388a5530fdc151922aa54f15940ed52a582b61ae428452a39fc20a6c78552a182ce008419b839ca53f13a428d5119813a096488c529d8d760ebc36d51df846206cc2b091df0b090f2e11883caa5370ebc0ac86bb07114a6617082db1e594a5e7aa82d91f9d4a562918cc4a49f1bfc9274c0fa166303c2b08b1ea167157c2b28b169ee342cc16d82d91ee14a4e0b7851aa43f08dc90f52918abe2a5a947c23702fd047e35c86dc8237047c08d8226a51b132c289528b881e06f411347a181ca19443d05289837a0f7a943c1bf250b11e42ad52838eae1c3c38990bb0b79052e11f814b250314f40a181a0a4ff197407384aca4cf0574933527d813a49ee30982bca4af0af4050809d02010f2e0d887030ac20f2c92b81daa4f3038c13f82fea4ef00e406252758996145a3d4c56d0a42056c3d4858882bf19740af5273843a0e82938c61b057d49be37f872ea4db0be4159816686830d048cb4845908a21ea09dc1b9027607ba935c16f0a3149a60b28518a3df16148d3872c9017202c3aa51b18ef646c2898d19705fd058621484270aad057e07382fe8297) (ReplayFast.packedGroup 6 0x64c6d586fb1b3a1b5c62e4b29881e10445944d35881e10442788b2998a22b2c626836f0282360c1f38b2897772eec6914c5b8f5620ba5ddcd7b006a042c001838105262eec0e58131229e1efc6bb87e7020a0bac2cec2790b3a0cc25ddcd951af6049400183810746103c3b8875f082234d46d2866b0cc62eec62d4d359af6049400183810746103c2088413218235dc1758c1f17770dcc1bc86b10805226619892df1001166672985991776361c69188991b560d741a883571a8635fc6c18dcd229e35dc69a8003081e104c1758415184230a459183ef0d6230d269acd43006a34ae0e591ae9133394c5dd8d23113234868a78d769133394c5dd8d870b32348c44c8db31a8600d420784110692041c8f88d990cde37ac34a8841086a369441790f30f8e360c097834b25ae35fa44cd1f11b3219bc2d982c11aee22646d28d211083122c6d08d91012e182c2a484c9108211ca690c5b3058235dc8f88d990cde00146e48d43069e0d546bf8d83086620ac448910b0d2922662d982c11aee18248f88d990cde34846a183551b061c8c16986971132223442a4d21a3e2366433792d5113a1a5c3908da0977734ac1ac859923e20d4c1a68d3f1776383c6a98e191be6382a5ddcd3f06a634ac1ad83590b3247c45dd8d311c5a453c6c68de697772eec6908d57229e36346a64bbb8ebe187c3b3873f1a6a2eec6f98d2e9777453c5dd8de30e46105416f8bf09777043433780350006104c16482eb1776467c5df4bbb8822104c5dd4df3a1e637ae96a889c9a6b34d471c914f1b1a37aa69fc34d06a60d6c69f8e471c52453c6c68df49a5734ac69e834d1c460d4c721914f1b1a37ca695d1bf1d660d346954eb386a634bc9138d291b1b000c2098d8c8b33394c00184130b32171c2e08d871cba0d4c1a692271c5a383c6c68de68b33394c20784112576170c759867f06920d6c1ae81070b32350a759c003082636ac7598353069a489c7238e291bea363616292308b3300d42e185990006093c1ab835b1b06348c6d290c11aee4b943df848b1b22025c3cc804f00aa33cc22f8d8ca5cb04c40e98da0a577361c1ad8e629ca7000c95d85cb0b9217146988e631cba0d441ab835d2182383c7168d5b1bce0a3c0198dcd05964b243f187c5025e05dc0b98e5308ce341295dd2e525754bae219882f0fca4baa976c6090c4d4bae01b92e9a5c20992972d21325c30a340014dcd820e373296bc68d23e210441d783b50a02314296ac82d08694aee95d8d30a1e719bc87952bb80060a34209914f1bce0b0c1758b56a4630bac20a8bbea217000c209841505d613cc0a38c288583103c20982c0a2130bac6f350c1881e104c30982c09e47442c3134e9d812211c26eec3c521813766182831b18611ed63da87af00e5000e00184110826457a6eac7e504c9374601b802b19e53736086840f082247c41a4867f1d393726085810d1af647c46cc4dc7805610cc89a80729b871ec403a4dbf875e0ed45e540b5881e104420982bb016a0ae2187cb57061e2d726ddc10d1b6f074c0984db3881e104408a83489b630e9462e4d7391221a526a4c05100e9349e028817300e90b0604e82c099f3023c0584ce78c3a02a41604b4190be221a540c60b08e12026918880894fb20cc41b4a7b8b9209923dcc5230a4a29ea22cca7d1422148454042e78ae60354104428b94120ea450541138822104c068c5f300ce0a2a066c173257502d62d580170515000e05a8dbf05ce35cc066802f1a4e12346ec85c51e46339c0018831111236cc3154003816a36fc1738d73019a00bc693848d1bb23c8c2448dc7005233e40018dc908e2126c22c8dc2819b372405a8dbf0226376424684871a4e371c04880cd01a21f8c3dc80f10161034669380cd01a24bcc6a440cd85ce35cc06682cd1b61044e05a8dbf05ce35cc5a08d270912371c67381131b6703341678db082271714133910b0225339e6ea80d11a921c846734b419e460b9c6b985c51baa03446a482e521de1f7c446862b1682339e3938ce6816b0b9c6b980370b9603446a480b5086620bc41587e51122099413392e91b760d841b78db71bba0ecc884869499cf36ec1b78ddc994b1f6c3f187df10621ee44468471016212d431349a98b96074601b8c5681a337541738d73006602d412680d11bba17240e88ce7112907460688ddd22120b9c6b985c925ca00cc3f187e10f8a22444d440d1a5ca0b9c6b9803303a233e406887e30f8a04c409781d302e63292068ccf905ce35cc068829b259132966dd83631b6d07461738d73006602d40e88dbf0b9632943f1826719cf0c541324ca585ce35cc2e5803325bd074621b81250ee2088c3af82110432118c22c8dd10dea370c6e484ad0afe32ac24d8dc70912349c0f781d1169526a609886970e3226a262bc15704cd30760e58719080526fe40487cd02f91e96448869289e710442098c1d075e2afa068c2e701a235ca05ac2e71ae602d4068d2d5019b0b9c6b9914f244e4b5a05ac0b525ca0b9c6b98033024a03342cb85cb0b9217146df8ddd1bb21e9409887bf10a2034459c86b109e50346108821901a113ce6ea875f04222ce45a184f309da1bd46e68b3d0abe13223d2c7a5019926a60e5840f03a6100c6dd47a5816a37541738d730b8a37642e58dbf03a2123469340d1891a07ba066c2e71ae6))) (q (q (ReplayFast.packedGroup 6 0xdc46d14d538c2618f26a6c54904ed350e1b88d9a965b10bc596882e983f20cc60f4d3f9a7e15d42bc8cc70a42334269fc5750af234f629292949a6b141c2bf8cc49a6301542f084449a5f149465b4b478aee15ec24d8549168d21b611b88698f02161433acac70dc1153e33887c70b8e106c439810b0d2e1a5411581b30cea0ccc19885630a9e0fbc0ac886910da201c40987d52536014c9154d2b8ce21a5a694c15b046e14843bd91b50b09348e412842c9a430da40d34ceb8f4620aa652c4b1199531de055849098bf13bc5974c4f8b66139a626c5750aee2d44666856119a5312e2bb857b184702a430e8484983f20ac21740d3802e0312067c0cf01a61e6260ec8a50dc12be6911872a951f15d42bb8a8e95eb15e42bb8b2095d31d0c1b1873c908321045748af30aca2bd2574c5610ac62be2547cae915d615845474bdb8b8e2e125ddc82316df0fe44174b4996421402095d14b02552cde08b84e6965f15e42bb8b2e89bf19f426f4b2f822e1382596c7c702612c86214913a95a7157c5a44a918e2a07241ef497787ea0fbc56940078b8e225c44e8105105a001c21946758cea1c04199485787fe458a420ca9125222a4a40ac78d22191ee60858671025e44fc19940fd841603f222cc7b908b11ff602a827a8fe302443038ca48fd3215c40046738e121552312c72516a116761ff82be854f0a9c1994595812202c20c5c19b0316089a238c0910c0e11c2264c38b05110fe63e3812e8707029c05483de855b1b4494942a5821e0ccc153826684e34714219400984e2002213cc41704df024c36e409585b6099a004c095001216640018dfb1a62356c13783811c1e09e4085800306c6398c338828d07f109e66fd80031ab609bc1c08e0f021600cc716827925d216542cb85c51cba43046f382cb078a4b24199826d0ffa1fc415642799bf6356c08580330fc61f14097817108220f04356837a84df000c14680330216000c1528278812b0254138826f1ab50cae2e4867104ca0cc4153c1050fb509e615387db04ca165c2c983310fd209e2153c7e7020a1672137c26f00110a968a7910884df34c426485991bf6000c69883830702383c8a78de70216103c2098c2306c60cac73185c9082625dc2078c230066000c5e083f9054e0a9413744c9a29e0fee4208de687f300cc2e483f904c90e0e8a783831bcd09c6594800884df093c137827122e10fe620787e30fc21f144488131183a1a5a1c1c40f0822104c6268c1f05462f3213bc10f04ed0bbe2e5803704cd0bb616789a884ef19dc2644095801202547168d2f006e172c97487e3105a09dc8a28e4285830b9c4434277806e172c97487db2182378c3f78003049e0b0c17587f9091638ca04ac009012a34c401b85cb18ae0b2c1718d29244e34f204ac0090b322ca46ad80331bf60dcc1bd809504ee39742e282e325d21f6c3f782ed1bce0b042d185b30de21ad2176c003078a1824158c2eb055909de8608de7078a000c2078413051a0bac5b740959ab6000c20782110432104c38c80951cba43046f38e5703e20f140e98b20812b00cc67585c505c64ba43ed87e10fbe1fbc0828815111a02546f38277058107360ba8074812b042c0018405078a182415682b106660fe41fd832d0c4a0bbc17680950ce619d43c381cd07064532594c0370b964baa593c5cb0c5700dc21944f38c1218aa049c821115500262cc8d871a4600242798092901b31dc63c8561166d024e6bd880d1a8634846bf83691b5619c42e38d8316520014593809296530f143388333020a225c34b8b278e4a3682406cd831af604941bd880d039600d408581310f7e1f0c082882b229e35dc1e283330b2e10ca590c2eb16412b2e14a8cf290830bac001480d9b06103c8a78d77078a203442086b1165e0fc46334841881e210459b83f31659210620783f107ee31ba406c40f17b62c3c5ec86b107ea2f82279c5991b0e00246bf8d7b081e0d841b18d431b56042c01a8671101a22743e28131039613cc201480d8b8e00d420786970e3234ac20144f39b5619c42e380350e32024e8d2869680a7093c049805300190ee62d185b30d6909de302862a801335ec00183811a4600242cb85c30b8e36946d590c11aee09dc1dc84f31a8634d46cc810f108113ce0858035025e44fc19843b9a18235dc0018381081e10440b883b509e6312c1518bca84ef43046bb840f04ee0f146c1873b08060dbc0e58d43021600d48dd4277881e104462786ad189900266bd80030702348c20784111776350c004817104ee314462683b518ba0ee41b786a71b060fa462f43b99af6000c1c0803f074636ac1ba86710d2a07ac44b8151020a041c19842779af62eec6a1800900060e0413b8dab101a36641dc8d94901b19c400183810822043c1988801020a215c44b84c90d2e1a541da814d164e158c6d0427780060e042788d99021e34fa004cd4300060e0413b80050012043c6cc8d951a6a000c1dc8acb19e60a5c219913500e90ee66d583a30ebe0844208876d09d636842c78d9d0df61b5c2bf8c6484ef350c001838104ee0ee46d58d3f16510ee600183810ce2226213bc003070210440008dd1159634fc6d58671000e1fec08290c3101a225c34a82930dae09dc1dc8d9d0606064c5554d3f89e2366433b833117be10b2565c3a30ebe10443b68acb1652) (ReplayFast.packedGroup 6 0x17fc2e885bf09924c3406d8fb923ee4c928a0c08702053ee60b883c106fe4ca433191411ef600d48a08ffb113322647dc53299fd2401c7bf8fbd006a2266338810b113107ee45188ab100a20841c481fb082d4c9e1e780a5243144368868c18a61308d4984532595320c8c5575321876a0edc5ae531b97960c8c5ac5311813a0be28dad1b50b114c36986831106462d5a986cb5d061a2efa984c52524654bee1d98beca5f3087407d511ba326446c43552338f1248cc43552eb97de0c8c5b552e380a2371a900c7032321197e900865ea30f0074062518586be09421c6c38d06260c4451d438d977e0c9c51a425184a20e348c382df0ba63efc8c282df05923e942d1930b013a0af417a8f950526173c7f187630eb61cfc9758bb6a30b0b7c8c251878eb609441c687630ba6461c5f692e3082a173c39f92f91fa14b8e2e78b691f7e1d6c5f68769053e0ec41d98ecf156e305c971837ca30f1d6c3b191850b9e1cfc8c393088ceb19d42c451878b9e198c988438d8b9e0e327cfcb67153214845b1438d8ec61d6c39f85d3071a4c3276dc6bb0dc1307643c8be18d76307258fcb1f07ce2f821c6c2df2636306497d872317da2da42d385a50ee21d8c3b783f506420c2458d8a47178a4a240de824101b64bdc11383dd1f3e0e3408c834f052a07b476d80bd230e440298dc2df0cc64c24988c7231ff54c362e987630eb61cfc7f1931126194c660798fd8a6234c449758bb7062a328a98bc31b062e2e52988c31d0c460c645cc530da5d63064984cb6d06462fc2975c7211fbd49162598bf4a30b198c7ec44c9899228ec1918a1c89930c941938b5c869306f41ee4251a642173c12885d31f9e10543ad87630e7e13241628fb125ee3e741498349172913267e79007082a1d6c3b1873f17e21c9480243d381b60be2128c7630eb61cfc99085a70b46094416285d326163ec404e913b25ee3e741a4931107a60cec98683150ee21dbc5ca88c5052a3b6401c80f924890d26985831925d64c22128c7630eb61cfc99085a70ee21dbc2e9825118322da497d8bed06420c241fa8a47178a2c6c06d9289048206f497b82b3044e0f747ce8119069e0a540f68ed9017a4912128d3210ec609441919317263a4bfc8c283dd069e4bac98c42518ba23fa4990825106923e721c1c87b112619921a4c75b16ba0c341928295177e28ec76c865d17c6119c7fc92af09622faa128d2f71f62168c2df876316ba0c342648bbf0056197421988250fde09447f9834915220e0c242434986924c6c5ec532387864b5619992d510014c862e98fe0a63f2ed418e8b96a63b2d745b683e916b54bd606d824102054bce97992f4a6370f147de53199e7e3f847bf81cf15fa4c5612081eca60b1d8c5b6931516b64c1498bcb6d262a2d6c0de92fea62b0fa45ae480b8e02202a989d15b09254c463b183dd037a4c3e986831519460fdc59f530d976e0fcc5ca425185d20bd41288fb0a6174c2c16f82dd1e7d4c2e79782e11fc14bde2d185a125ed4c2618e930797320fdc5805305869a0f72264c5a30b423b6402d91f509920bd497a8fbd1f624bec1e2832317b14c0e12080faa603042c72e52ff96da2bf41fa8b5ca5fb0c845f652fb98322f741f48beca5f31c8c60c52f785ea0a1c00b82bca5eb1d8c1ed83dd05ea029415e52f3871643aa1a4c5a50b420e2c264801906914bae0609185172a289418f8b5c854b19dc1524181846e0602941c76325051ea611b87a8868b16e41a2526b8d9249aa974c5cb241d4a9e11892a6a1d74b4c87548fb846223ea879c56121e54b960198264902b103c40a5295806210ca173c40d05cd4a0611f9280a153038c85448e78f02239a916c2d525291a1e364868687930fbc1e447f9846248b2218c41b0861094612887f8912b093444a486b8f1221aa96fc03d22654b6606e9148a5af082c10b8100a05f0b5c161902ea5774aec1818309124d4aee498830112994a560478609055d4a4e2e38432a1f7027402b805b21f64a4690c82b8a4d716ec2dc90bf0042114428c52618da249aa918c5e30bca1dca1c3c6bb070d211604e809905f9128e2c38845094548be265922b837e1562911c2430b1946ee3b487630d1645fa030c061044d46be8d780f301e23b028d7cf1101da3daa8d2c23502f923ee2b0858491f323e447d85bc9cc7147c731519f98fe12c464c48c381ee061c46151718caa16f289fc47524be163c105820f0ab61d8c3f6513b813a0afa886c75b0ec61cf2461c245118601ec885c57724c144261248100a1e706cc86050e584620762860c23103b53ace117922e9d0f032c06787b30161398e3c0811e9bef3a1c6258df69cbb19c41984e578a0e32d2729c50725b53926086810b1c01391e33e84e69c870bf41434e39806643941324e33821a19dc5c283ab066138a642d88a29c471f643028da49c331e048ef4e0b9b46074c6c24df5886e32aa379c5750af21bcc0ce85469a4f009c6934d7b8af215ec6bd4df383d6494a6f5c0f31b8d378e96c82649ba31ebc3e04dcd806604ba6e4c5790af634248cc8cfa9b6715e42bd8e13233236e26d5c09d057913c62788b2e9b4b15dc2bd8da1813e12126ccceb71d621c9c7244d9581e233e26c8c49b1a61360e30982be9af735d48cc8d8e8987130c21f8798966f15e42bb8b369aef375c8cc8e709aaf)) (q (ReplayFast.packedGroup 6 0x1d8c3ad82f7182206bc8f18bfc835f2fb4184829b051a0a6405585bf183207e41f1886b103e1f440608b1b0806159495383c303ba06bc019826708721f6c3f187ef105a0aac219902325ee403217bc32317d60c8c986865d17c612c414682990b4e02e405f8f2726ce403a100c0c109910636264865f035a063410087630eb61cf43578bfc84030c8c3b1875b23c62f920c6c007035a0a6c1468299015613242d387710ec606345f68c1118320c2411e8789178a07e41f18417103e1f441008b1b08064a9c879834b035630341f08439017202fc97b8a4f10fe230c2ff8341078108062d082f683f30c245e28789047a306405585a70ec6030458d83f50aca105c40e881f100e1f4475992a717ba08040d583dd07be02fc19492f7070a3b7c5e980f90681063614d828d015616fc31f8323261a2fac5f8865d0f0a2f8c25880c116221fe4118887510ee21ec42187cf1126199431081f907c63ed495390f30066080c0d782670942063423941f98c7e4c3432e8be309621e143fc887b1126199406d85a30ec607e41f7872317b210fc08184a30b9e407a251c7630ede1d6c979443f841603e41ee83511e2d07e63fc88770f9e02ac95390f303622fa45ec8a9125ee40520d6c4c9000e2da432f81ac83bf0f341bc41ada3c24c3432e8b5f16ce12c45ae823d0f0e24a4055824d0b4e16fc3b1863f16da030457e92ff0aca1fe47da887510ee00cc42187cf04c643cc95387db16ca080c0d581ad035e128c250879908d6013421f855d16c6136405c933a83bb07740fc81dea3c31d8c3ad91e085ef036c12080b703ca0ff417b92189fa31bfc442465f84921d6c32f84670de90bde3b1876f0eb61da499982f69f6b15943fc912703bd3c9e14c829b1df1293e146829b1dce3b8416d89a8871b293c1c68b69148e0c2c5e244c9945e13245b492fd148d0be68cc912f05f133866728afb1143148467047a7863a0c7c52d425185923e8a003d35f000e1e9c128875b16f619742e98f3f25ee4d8c7938293145e2dec06d918502023f4412288a1264d2e0e5ca8b83154a2ec43c181590a4a473a128d35f000e1e9c12885a70b461dc43b78039145e2dec07b80f90b9e17442e98fb525aa0f4c531913b013a089c1a090bd0bfe22fa96ac5d316f6197451785a30eb64c5c7e8808726ba43ee2ff931e9fa328bc18e8319171612c45c98467255d3ed601c85a70b461dc43b78fcf1fa23f041648fa32276027487d83c3079a008488c8fb5020e3ddc33892d4a6cf1d8c3b7875b0ed243ac02d92a0a6cb1e0c8e75363a5323f3a9afc0070f4e28bc32f85d10ba617fc98f8a2f16f6036c32e80e90b46040c122935f117e4d74450831d06324c5c9b0cb8b09622e4a9afc5bf1f9e3f0476682c91f464bdc7c9829526954d769ae8315076e2b6a9aecaa5076a2e52994c06305114c9e5528b95074e2e0a764c29f05263b2298fd31f062a0c646504f3fa64e3cfa003c0070ba2173c128835f0f4e16fc3b48a2f16f6036c9af80870bfe0f04080836106960dfc106932926ba0e829afc7a7000e2dec51785d10b9e09441af85a70b4616fc07c8039010e17fc1e0836106960dfc994935d14c60f4c1a0913aa6bb0b2497b93591eea3e847d9843502162f7c72e51cf846a473a9acd3591fd14cd604d9334a6b73fa41708f309e4f3e741708f26a69f2a945da85231755293e527831f060e0c6450f51859ff20b8479b40078f4e09448c28007269d4d661648fa6a6af133c01040078ba2173c2ff800716f72dec18e830706322dc2003c5bf0ec61da406d810304160834122824107820dfc1b0834b26520e8416492f71f4e3ecc7d083e10ce2001c20193558e321a5a618c1c907c12dee6188b9506062dea9a9c067050d4d4689a8078a667018c999534f945e1e9a936ced5052a3e6a517d26d145d4d3680082c91f5d4d2e0278dc69e7f3ec41638f3ea693401c1648fb2a623037c98853419db24ce61648ecaa64f0b841648f28a62f3fe498b82e105ea36ac79b52cf8f0608d496753179ff20b247d652fb846a024e20b80930dc149b618c831f063a28926ecc4c12559298e10b932705f10d061a0821d24d90d063b8876f0ed2089c1a083a0949f37645318303149d30c618a8301186128be98b88c5145d443626584f89f73149470c47a784a23ee499c8b69221a1d6c5f68321148e17fc60b92fb010e2adc23387a7255e4d1a886cbed16d20f8c1908309148e2f1406d85ff182e4bec2e7910ca6734ce47dc9340a68f149460853458eee4d0e35d815922994d065b4806b07462fb41908a470bfe305c3c1845f08ce021c55b83c1046a43449308c04a67f18b4113405980b601641d0533d8f0208dc292858881a7003c06953399f724ce45f6533b817e008299ccfb916d20c245e28321148e036c1d1825107c60d8c2ff8c17221b44348d48ab6a21b1e0c11a8417103e21f432f8103182209042928585163615948864ab3956a147c5594c038a4a148c6015337a17211a2603cab918261484603533583ca031241cc7eb10724442999c39105114cc606d91f6a3c347845b0532f847a48ca996c80725554b3e94d92cf082d45061d48aaa9f7313242e98fb90bfe4cb49928245261a036c8a0532da5d64c847e786631f8d4cae1d383ab16b9197e12485a30b42424c32f4fb984a2174c1b183610696) (ReplayFast.packedGroup 6 0x217440385088e3b0ce490346e38ca61324371865b1d661d6c957853f0c051b8e32984c9219e036c32e8eb30ed2473c3718965156e2fd45b48c1117da3d4c2b9878717a61c7460b853b224e301429086530ed2132406d8eb3219e25947a98b6917da19745fa85730e3a305c29d869b224e301435f815907621d8c21b87e30e924a3a3f1c06b0fc6010407f471d8f120ec420387630eb618fc29286bb17c2207443c8885239a464c1f1871d18321a7c3a047878ca63acc26490cf12ca3d4c81c8c0523b21e1a1a1c34307b91f8e035829b08d2466493647878ca62adc2908bed0f122da41d88eb30992433c4b28f530ec61da460b86b90d460ce434584c1254a216c45186e08dc7473c32984c9219e036c32e8eb30ed24c943f1931b265605643c3832312a22fac5f18f530f0a12c460e8bef0a761b8c290912717cd1b8e60e8bef0d3614ec11b81590dc646d45f381252076133422b84fe983b08dc2928c1d061d1e1e06d865d0eb61da45ae8b6716be42843c384b1209214ec34d86fb21f63e7c893d03b099a117c8938516a1f712c45ae82350f0e1d8c3ad863f246646d444983e3024a187c39f9305237141265ae823516d614941878879100e229487d47e3a64a473c32984c9219e197475991d7064625445f58be31ea608dc3c284b120722f9c29087e310f2229482491d917dd41269909048a3af4c948e7865d1d662d745b38b5f21421e1c258903916c6475c5b591d98a76467a8ebcb5d046a4c841878879114a149482451cf8ca6473c5fe46e382b208dc37151cf96c20c8c5f2519f8eb61da48cf51b986f60cf498e519f8d3a0ef437d5127841a040a87dca9916ba2afc1f19321046a0f045ac81590d7646d41c386dd024a0ca43468376a1e714dc95750cf84b2095c1e950398a5640e2862d0bf0a311d263e4880510b61426284926709820ca434546e3a18a162236fc6e30e921b7a862d21f10f20a5499650b58ca6196c7598602a143249c4958f52a0931ae4370503b8a5613342895039899a43a22a0c2470a813ed6619830106062e325e0c309178130d67da8b6697d315942af8b1117d203040df81ee9793021c07f45418a8216425ccc0a105792dfe5e48b7f06060c045cc4b7f986a0c545bf4bc997922db41848bf0a047157410a851aa027404c9a6501f85b63fd280ec6ff03661cb490181d88cbf1ddc1f982350cbe4052619cc29062a2dd25bccb79060230ca5bccc2f062a2de280ac3f3076a22d255fc3b526112a6e54d831506022afa54dca9b06062a7a619c30317252df65be8315060230ca5becb7d06062e5a809c2c305b640ea806cb6b17de0c245e34fb597860c245f54f8d8ef6487a7b5c3f516313cfe11590d09e4f0c245e14f1795320c245544a4da3ea46e251ac2c31dd9287e85a8f3e861f14943c0858886170c2c1878a1f062a0c045264a1f94760c2451a430f8616287450f830314490c2e187831706420c2c5df430f861e0c6c1828b709dcf0cd441e4edf82de0e82759c5fd000d300e9889218947b12dc2588a3c97af449c2c24bc58a422eb25dbc31515b52e5612091ea97130cd41bd4b8384161562548c2d705ba3cea527cc191636230e2b283f52235224e2588723846e1c8a447c2d91ed521ee19a885690cf05641c3484384620fac8eb48098f12476443547bd8f021ef2285c6b90a151ff640c886a8f7b08dc3de47e38f0a16223eecb0d07ea2f5a3ded29b0a4a20220fcc1f916f64c345f683091789001e2e680068f6f02fc0b347318d760ebc37047238f0a0e0c2c440078b52001a357c52517fd199608e82268cbf1cc440d46218a4a1e0426cc17f21b21b72251c16f073d128630486271112223c3f787e5218a098a07ac7bd01e910fe2f087fc8797433c95543419806301a155c22f054f0fd445a420190ce206a0fccb7b261a2da2003c0070872125a0d7c4b116cd06b60178cf90f6e098a003c4c90cbe001a0c6c1b324b249ba003c18d16f6001c16182db05ae132410081af035a07e414c828d062a0a6c64d8b3f055602e407c803901b6197405585a70ee21dbc1e58a6324320d048098227030e0a9a1e5c5a70ee21d8c3b7875b25ee43ac02d93672072059c1de83bb0042328456d910b0a4a38648cf42ab9dda4bdc77341f9800e13240c68b7b040206bc0d682c305ae2c140fc8b9517621e2406d85a70ee21dbc05c80bf0556298c90c8341044e054c85f90bd17562a949938521242e473a155c0bf017202ac2d387710ec61dbc3ad810321d6016c0b38021044e442c0e08baf07962e220fcc24501f208345bd81af01b60b0c16d82d701d216fc3b480b903f20f4c90c83cd07424c9c1558385170643ea1c2c029009e0bde3ee807285574c9c80982a78bfe0f020fcc5bf25ee3bb40148439242240da0d6c65d05860b6c16b831d063206b45c98b010f0a07e411880db0156169c3b8876f017202fc153826b14c648641a082271702054c85e90bf153e2e3c29086bf23be16245c8887910ba142426092b6854f40e497b901c83f3168c2df8769041a091407c8a9f1e2a40e401492f722760f3480e83c3074241245c0838120d20d841b18f8d2142099409381dd8ce20a9a0d7cb7b0cba0b0c16d82d7206a4bdc80c828d035e2ec458287630eb61d0c8408565176d06be83d81ad863a4d820c6c4c90cbe063400381ad0992)))) (q (q (q (ReplayFast.packedGroup 6 0xe1e8178fd9058a3eb2178c11f254e0e1c180830305e20f6c580864f829a030412092d703dd1336105924087b7047c85a8fb485e34a9c9638eb3023e42d41c3830307b60bc45bc8eb3023e42d41c3830307b62dfc29287810456047c18183011d661d8c85b85650b0a21dc44d8e19099a1a7c327917e8d3f096412d89af1862265a327cb8725322e42266c429084e15544d843db8c9a193c1f183eb07ee27044de8c6f07b616f2178d2a7023e0e1c85a8b7904561934328811f06063acc3b1863f0ed21e042928c7b134e26ac64680d522fe42dc2b28c670b0a21e443a8877099a1f2c3fb889b1c320cf464281c907c20a846d5929705e203fc106826b00d60e84947815918a113363b1876907460ebc62883390f0e08541069256870f0e1c85a81f8870f42d408f8b7d099a4a9c85a811f0d3e1b7c18a838715fd1b7e1c38b228d3f1334953921b216a047c5bc822b0c72047c3b1875b0f02149434f83b507e2105c40e88a50e7a1a3436f469f9d6625c44b9917f0d3e30a2266d0b5023e13345be4843841a4c12266c4cd254e42d43ad884323d243cc5924843a16a25f44218b7e92fb42d45bc811e9087133495390b5023e3acc3b18525108625fc18a83b507e6446c2af897d125a45fc3b1911b0abe25f42dd92f315fd25fe4b8897325e62c8a421d0b51866047a266d2a7216a210c96384cc90bb119c08144cd8456047c6178c490f06405440e881f1032217440b8c391d66203c4bf898122fe194461b85730c7e308461292d107921ae419484cd187d30864bf898122fe1a8c19e9299187a158c6214843a16a2dfc29287810456072c08f8eb307ee15942c2887711021f3c44d88211c324054616897112e645fc96a9299080642bc610903310860b5496552d584561e0429285650b0a22044109015185142de2b292a9216e204417087d1108542de1fb92a9216e4b2a953d0b5061548062b6920111f54a660e4911ca52f1dc43b782bd013a035c11380fb02a601ac0bf4e198aca1e0470c82e124dd493e21492b713ed46ee8dd8f7492fb10a4213855512f946ee1648f7e987b45fc8dd84cd09821344952924f18792f5e2b28bd7254d42be30b82baa01b0b6c16c8f249fa30b247d24f49a15e3d2278bd299252d3b6e3b1875b0e8130d616d82c31f050d261fe8348959b147c5664349867a0d22187c3af061d2fa647983af13112f6658b89b9062a24f258bc319063a24ca563c8cf063e24f2284cff5051a406a08fc5090c02047a371cee305363e6208fd2ff023e1b8c1858a4f848a14f404391a9043a051c0d04963826e067a4a5c53522a91c761dd871c929308ec2598588928f0a6c772411f823e4bfc3ad90f3158d202e106858e87b719343b1833d07b5047e371811f1e2e2aba08fc6e3023e40321c3c0c10c72125c23280fe823f047c7598509070e1ff63588eda8fc70104134803d01fd0e1e1c3864f0c9a1f8a284c6e303f10e1e3508eda823f1b8c61a8ac725aa3acc3b182370a4a4bfc08f83b51b7e2fb45f8930d048205349088bd8823f4bfc5638963070e090498f86e3048205342848eb325aa047c3c0856d0c7e202c97989470ffa252a405c7810ada25144a487fd8d760fa43fe4509837a4bba08fc5250f0208dc5f68bf1023e2fa4984438792c64bfc29292d50dc63acc5278b7f0a4a1e042b6863f262e101c4618b0d121624240ac86bb22fe1424194833d070e202c58745099212242c8bf86a30c7e13348dd8b1509a214247e88b16a62f14943c082371622047c2b2930892c74bfc56392d50dc64c5c4b18b7f0dc64c843b19211029a09042928781046e15b4759863f17b24bcc214842512960ab41f4895b10d61ae49688818a6434aec4a052f3848204ea5ecc7810ada18fc4a6895117d22f648bf8585067221d426692f292c709044b1896502754c7e4b5896d02750e6e1ce839b02d60a1a98bd2ff0a4a4b543718a4f16fe14943718eb3261a230c585830915f94c362928781046e1d8c3b4894d12a22c448bf856506721a8c2c284cd0d1621e45f384c110ba4a92527ca4f17d91ff696887fca5e74bcc5f352ff8dc62d845e08be487b74bfc1ed81c50579495e92b83e08d3f1a7c76dc7630eb63b6a984c8790b0904ee06080ff02024b5c09d81ef007606ea982c21d02013b6e31c873c958f1b8c185430f846e0c3c5638eda823f201c4a68951179645fc0ac811f070e2f9c19484cc9db714943c08edaa5ff19343b183dd07be096c19e82bd003e45fa357c6af17f54bf635686faa5ef087408152f38d724b42977c76307fa4a248f581eca5ab1b8c33081f8a4cf14fc9575259a3661612919c4370a05487e26884750aa9485e306863ca42306f41fe833507b9480e12b825b073547ae30b8daaa3c72b1c36f51e18ec61d6c200873ea3b34b4438083ef11621cb22f1c5e30c05475e224903aa39f229439851718cb245c28e6c33d07b946e658d83f5183143ee0b790fb055944ae85e912aa36b43648d2411f914a1424346811ea24f14dc2c550fb8d120e82850c06b21a113363b18769099a1a8c3455049807e054260ec429084a144a602cdbf25dd2fd612d84290d1216f2357c6af1561258647488eb0b7925564b389690b7922164af89610b791f8e4aa89570b791e1e19c839c8e930ea476d46e38ca6132499886e28a131afc0ae87630ed2) (ReplayFast.packedGroup 6 0x131a0a4c1390292465a70ec79121e131261fa8c488d87387c70e82268d831b0c36085bca3c31ae429186e0a3af1b148d5c4492252468e10e84aca1c3165487084708a17056c291850a87131e141c4518b8f161cf2437c44924fd162605581ec871308ec25b858880f309b41c440778d8a1462000c079000201da2b4c86f0ad146161fe9288a2b3184424245ef8bde1dca8a0d2cd0042465c02d82fea2272e5c51883271769391e2818e4709f5443e21384230b6a169c31e848e8f4f443c3d3832706362ff2887ca5b14ea0c7451f47a797ca1e9c64445a18b4216ac31e50fb845a0fdc057818ca1f3183c31e50e58bee17f489143bf877e47e2595c7630eae19aa2a1c125231504ce12385430f261bd2096c133000a04b2560cb2b1581436e1228141010207b2602c61f18092b5e3c08ad68f0f1b2c3c34867875e219a862c6d121f540ee364903aa16b1e4c933471d8d961c721a4c70f0691128e36884a2a15f17cc9a9468782d21a1a81ec711250d3a1e0b0921c811b023474344c3883a130a819c51f21b505560ac8154980f051c2814ab390860e7a1a0cc0706822aca79fc77f1e7d31e63c08584911743e421646939092222a003c0070d260bc42338c789c3300f42eb4aed95da3342349c6931c3140be5588bfb0a422fda811c5bd12c2221429089588dbf1b7c8744ba9830e089a551cbb31752148c5514fad8a4633027c1c31d06322e3270cc75b0ec63e0c70c87409f073e0c00383ff08ca3eb27f5cc87167215846424fad83f2036c1e98c031f13456c248486f90de20a20d7c1af16d13e0e00387630ede1d6c87583bd05e1175e2eb826898770c241918c3a9edb2d9c54c852516d518a6424888b0c512f162908c9295432f14553851f15412f162928bc497572a942908baa87071e141c185869ddb2d745b583a916b13b8e5ae8a99076a2daa0d7c1af16bd229e453915924592c3e5ae932f16cd2a0604b8a8095d30f14587489396662fb2003c0ff000e1a4e30082f0800f386400340cda17a4602003cae91126001c38c87630eb61da48f0873f07fe0bc40fc811f00821b5463c86570cb6036c8678c0317b211842a2853b227616f4592866d0f0e0a24007804d00320544066935926821a4c9a440cd85860b6c7c19027207a03347764e198d4e0bc2574c89315d1338667083c084bf0a6c12f4ba3861a0c8c4b848938c3e1d6c31f82f103f2047c35392670cba036c76d91a9091a0ffc6018e1918f2147429d8ee317460c7454f8c8711262e2a771c319062a322270cc3bd0df24cda69ec3b3075a2f2a672c37d19c30e2c1bd46938b8e1a4c8d188ae99bf13ac527438585220e12663c51b0a8d327e337869696e70c0c5b94c6f852231ba64ec3a10781325677e8fcb0522404263dcc95193a31ec7694c9d852e0a747cc4c95a01e3f1c1488ef899230f041a58ede98f70a3c7714c6f809e31ba30bc2f50c2d31e63ad8769188531be2e282f698d33df40b98fca85ef00a417b4c67a17a069a618c8af00564d42344c25b1861139634484e4980b170c7f54b31a30a0b6c7b682d923092b9e5988ae697bb30145574ae98ec61d6c5744ac5980a450455c4a95958a2a52573cafb15cd2cce5ee8b1b07ca2cca5e7c6b9179d2b161da8a8691ff08f411a88fe91db23b45624c49836615848724be98d6213e2476c8ed076a2fa2623c11502a12bb6663852115d9310e35386fa97bb0fc41f38bdc95d7293c34547fd9a7a1ff457547b781721eda0d6c2cd03592ab61f883e715592d56212842308d12cc657d8235045e2a4a595cb2b07d20fd45984b2b98f20f9c5aa46658ec6070433283e0952b2cac1d38a9490d720844354ac5958a2412620ca1514cd30fe7a880ed1df11ea60d987a8987b015413e4c398eee14948894a558ae21ae48a64a15942a285c1f78a5495af1e0c56b4a1587d20fd450a4c378a5e162a59dc55f167530ce11e85889863199401040f581ea161a33ac7810d72147c33a4c2f83d2092a616c53524a1139609084e494a705048b247f7866a1fdc1ee4a118d760ea4049428b94220a2c1da83af14a128465328a11074e294a59ec3f501252bde3b491d722e111660b8845895bb3c4456e906695e31d8c3b49022950f2a2c1d48a8691db2fa41d488ec95af1ddc64f4ac593760e9c4c946a18d420ce41ba46658ee21dbc08c866495871e0c20b4ac1967a31a41f78c9e949f045c0a849bd99c226bc4de8af6935f14942918cde9143293c45089af158626f628f8af09143293c4de88a11589293e52789af1586147c56b8311158126be2928523135d293e4de8ac50a42293a615c0dd0951024e3c18092984b03640344c218f064bea12fc029221e097a57dc23d046208dc5454add82e63e2256cc20d25f105ae06c816b00d12b1657d8add06222b12561caf715b20c445614b91983a4312592c20d25ed2b9e56c822b1679293e6208311192926be4d78c3e946b170c6e349bd99ca32741888c46935f337c1888c90934f026c04c822685e30bc49534997946a3b62178c2f1010e265c8d581f88c2f185c15e499785e2293c08f86531f6925fe1808c2a92fb14d49344963a17a258c01042f1823e42d41788a9a8ffb147c57342f1a16a0bc40fc47f7842a0e72178c2f1023e42d45be43db88524d5a178c2f10ffa0f6a36fc16f17ea0e8234fc01d02a1)) (q (ReplayFast.packedGroup 6 0x1d643ab8c1d089a13442c6820b041a156c2ac917909ae270c67744d1996249d2262c75b0eb246aa240c45301c215cc2b8844d18fa162c2c68795049232d41938a6a889b038489f844081c3038465e84530ae215b42268481089213e46624481889a32f422985710ada2e9c66280e108a613e2226c0e1197a1104229805d0ad615c42b68429089a11a436489e7198a134c2689171094e12b42408553041e088c9238502889b10a465e844100ba15c42b684490896279c662871109a245c42de847f24b9038665e844108a601742b8856d084634542628449089a279c66284d309a210ec0109171090203843f644c5884615c42b686c913ce331426984d1087645c43f884ad09021312364c4d7099627643644d158ae215b42298cbd08ae2e9c21b8cc4997b32f42b9856d1be933d60e1802099df11e42de4cbd8ada15cc2208453195615b42b98571221a32ca53cc5730ada32aa241c4cb20764a3428a87610d9a085485f85bd09061572364d171094e12b423f821d250e16f2252c217094a1572220c4530ae615bc2b8856d0d9229e466b8cbb08822e9e28a8513043a1da42564a798ae215bc53c8ba71979330e9128416997b114c3648517196308342c64ba788a61d642c54af7a33619aa364c57115ee15bc3648a7988a62e9c3ca8cd9191e1634124832714f12e9e2b8856f191e4abc53c8321174d2bde22986c90ae615bc57b8449196232a265bc78f0b1532c62b984530d922bdc224856f24c609245368c7f224e1e54631c32719792bde57b9263041a14643ac912695ef15cc2b78af7041a083c28c8769095a32a257bc6f50eb21d6c28c91a315ed2cf62b9856f0ae2083410791791962112c32c84ac95ef15cc2b78ca88d9315b42b789f10ae632ec2b88cd70852114c02e844119922bdc256821d250e44a43b486c9094e2bc623b85bc949f129c254876910e3087428d47f1894e12a43b1924c8d7b15542ab876324b518a63f890ee8a1b072435e44538a1a18a402e88710ae615bc2b6852b1956276466489db0892114c57884d722e121c6286862900ba15cc2b785710ada27a466b8cb313ce3314438876322e2134422d855d042e12a2438c5710ada14342b98cb30c52116c253450d8a5e028c29b852f227e15cc2b88ca688a7129c3f6850d08a6085c2ae87118e1a1c442de4863876a2cf2427c6510fd9211e2e48725193d18a631484750ae2211c2b9856d196614dc65348478c5211d42b9856d0a5e20fe2958caa8c5318a4051479d81ba12b234fc3af107a318a314c56f0ada14ac2978cc88b7f004434f45678bca1b242de45278f1a19aa051c56f0ae215b40518cc2898b039401044b98ae615c42b68cb7196611be3c9858a888315cc2b785710ada335c2248cba8873212441f405d8872017422085cd1cbe174c6c48e590e4215cc2b6866305b618a425c4193909212ea051c53719ad0176220805d0b9a174c0518192888720bc3f282ee865f19c419741938b7e22bc68c8cf5006e4512051c82b10e2028c68c85671a29028e2df80f30f39017622080a30b7e15cc2b88193009a0174216882510561e6c43884430ace39ba0c9c0a3109e16fc237803b011205c40c9842d105621c443185710ada149c2b38ea088df028c2e985730ada11bc6a28435104e212433184b888df028c331924085df0b3c17740a3909e16fc4238037098a4a9c5939241104a20bc41887e50f36173474c8d1d0146293c6b540a399de16a42d385730ade15ac01d81170042022c2378e83014e028c0c180889a3b15cc2b8804d00ba110c7394a4f863e2252427c0e90b7e1e72262c433238a15bc2b8866f0989211e2e685d31b4d1e762b9856d0976487c21645678ade15b439085668d271a4c97640998132027c3f6446d80e61ec4427444188da34742b9856d088220d442580f3097511062368d1d088239942b9857125a911b622084651cc911062368d6f0ae615c42b684411d56208c412882b104e1e6c43188490a4e12ec0b881751a3a4b0c074808900721e72220c46d1ade00d42b985710ada211c5939145086636b475a859308b6119c73b8d1d237e11046a0883501de4a62423c5730ae220943cd845b08ce4bba236c46d1d6a483c7328a4f1d0a4bec42385730ada12ec246879d81e23502236d20f1cca293c74285730ade15c4303846d107e1e7423292f2a5ab115c96a52fb8ae615bc418846d08de181c0488eb5091a350297cc1170041293e97c85730ada4bec23a8cab241e399402384610b161d14911858d0eae293c5c152fba5f2483c73280470ade15c497d92ff0b161d14911858d0eb2293c106851719854bfe90784611cc94bee97c856f0ada332297cd20f086e399297bc7950b154bce22b92ef9a3a4b5673b805108854a9e2b9856d254d4b0e2b98571009a01742218e76a54f2c9c90f84baa41f4bc46d685cb0ae615b45939241104e212425d831f064a483a920c5730ada490294cc84b09750cc633b8330a52f00940394809847a2022944d2c30b191d16123858c8bf710043a245f58bf617d42de52878d9a1462938c3d124e1494632990d324a20bea933d33f21a51a1600b80df0512434a340c6850d021dca92bc6c90ee61a1428d525181be0afa920cb270972487e4258828a43b19ec33c8772845b08b41fb80af03b5387e386921e8fd319c40878e5d0fd2) (ReplayFast.packedGroup 6 0x2c42338d1681633a3c0ff8d3b01e206b472d803102f6368c0e38441105e1ec43dd929701620a7c16e8e2106be3902220c1ad1cb607fc69d843b806210ba197d2b900e507fe0bd912d1b4503be0bd8da301de4b7c68b40ef835a396c74781c701de35a407981fe81df06b472d80ef0b8e3ac40bd8d5683ff00ac4118175226d03be0d68e5b038e07fc7578e8f02f6368c1978d3b01de43540ba92f11ad10cbe0bd91bf1b4507fe0bd8da303fe44b469d41ff835a187c0558496835b3a3c3b782250eba084c0d68489090e34ec75781010cd603c4331843714e906b674081ad1d5e115c7388e8f09361dbc3ae857b0cd6198c22041ad891a115c7388e8f09360894109857b1a7604042328d1701de07fa0bdc17b1cb6115c73881ad02f6396c2448e811d1e126c197857b0876110621b8cac88773a3c21d86631d5d10ee0bd8e5b091a06b2197c17b1cb606b4246876f0eba19aa0bdc5cb006e05ec62b41ad9a7600bc0bd8e8f035a396c2e58433105e1eec07880b1816233e40488df118963a020d6c1ad08ca345a103d249115d07fe21b8a68835b34ec017817b053603b40d68e81012202c40e387b4835b312c6f881ad0b96171472d84871d5d071e2bc857b009e01446bb417b838e081c0ff817b1a2e0cbc72d85cb0ede08942bc857b24fa0bfc14d91991ce201446e380f31d1d05ee0bd845f1ce105ee1978e5b02f608843b582d91a763a3c16d8eaf09163a0424d8b27104a1e6c4188d311bae471c5408df10c2644ec16b8e41079a0d8c1ce432f840e12340e3417b82f607fe1618df082f705ec0e3c2d91a7505ee0bd82db091a3aba0bdc09d03fe396c0bd8e07079a360c103417b865e3ac40bd81c7040e4c8c6c1432f83fe3ac43b78225042635a4103861305b234ec04e81eb24fa44ec92982ff07860f342468e071cb6040c8e38b2706fe2094082832e848f17246f18c9e840f0b6c75741ff85ae39020bdc10d021605ea0e3c6710cde05ee7038af51d2d03862b2823123dd028e354869b0b79017602e80e1014615cc2b8817b0a5e329a0bdc05d0a6e038202ec05d0ae6028c2b780e118fe16342c582490f2a318c536405d80ba173c0709223014615cc2b8817b0b1a083412381c722f22d120e3d17901c232dc051805d0d1a1d3c2b981ff0e9615c463e8cb915c20fd42c584b90f2a0ed42208cb482f7038402e817b0cf619f45c1858c82f7038405185730ae205ec0e389c70996270a0e3c0e102f610a42c6820b0e224a142de417b8b1a082c2ac87570b1503862b8856d0ae6028c65980e102f6113c22d845708a229e42b68573139627342b88cb30ade32ec2658207038e053c27d4207939a272c3888558838f071c67a417b8ada028c2b98571196605ec81d8caa82f7028c070817b040e15cc2b6856f197615c465989cb139a32ac21d8482840f15c42b68573107e32ca0bdc56d014615cc2b88cb3107e15b4051857301c227344e58571196615bc65d805d08d211fc0bd816512fa021403b87590ed2120c3018af70d6905ee05185730ade15b465d846900d615c4659926118b2017434681ff040e1d2c571848108ee1b14660929d11521f34655817b0996049427d44778ae615b42b88cb30ade11dc65d448187562e6a23fc5730ada15c4659856f19761b3423bd28d195511d60b28453847e0682225c36d06b60f7213cc7910f1a1ad2051c27924be028a220c66315f22b0a13cc0a308ee09e4225845308ea131423a8745088111d629485390881114e051844b0f1e11dc36a845300ba038435a444b814611dc13c856f0ada15c466b83a30eb61d6422484c50a5630b42258af309ca1a7a13cc47701461d6c3ac805d0d1a1d4c2b781ff040e1d2c2b8856d04f2335c22484c5185a12b428e8af301ba13640798a7e84f311dc2b880a30f2a15bc23a8cd90cc61e3c36a845300ba1a3423f851d0a6e09e435a83510baa389223fc47500ba173c2b8856f13c62794051878f08ee1b54229875b00ba1ad49318b3d15e24a2223bc0a308ee15bc2b8856d19ae1e4c66d447788ea028c3ad805d0ade15b467186ed23ad11d6051852f0989114e051875b0eb20174346867f0cfa114c23b87930f1e11fc28e847504f31d643a9856f03fe1d2c2b88cdd191e336c25282790ae215bc64783a309a2110223fc0a308ee1e3c3c9845308fe1d1424044d18752481c63044a58ade15c41f183f507d22d4c8558c74890315c42b78cdb191e337402e868d0ea607fc3a584410db622ac41088b507ea0fa45a9834918e911fe051805d0cfa1d6c3ac847488ef114c02e867d01461d6c3ac856f0ae215b466b84758892112a229c05d0cfa028c3ad875708ea129c25287ec889721c425640a3889611242b7856d014611fc664844b2076028c225847f0ade15b466480e108a627c44f9805d22e212b410e84770b7a1b3494f928688a7028c2b6856f08fe27c44f9844b00ba114c2408a4f094e19f48b844818892112a229c05d0bb2114a23fc44b08ea11243f844538baa123a226c47524b9112e051856d0ae233144f389e90ade335c02e844b1c3e11d435e84ed091e17548b8925b0899112e2b7856d0ae2335c23a856f0ada15c466b844b0fe1113638885bd08fe156a051cc370b1644fc05144418ade15c464783b515dd03862e7805d88a603842c5848101c21104229805d0ae6))) (q (q (ReplayFast.packedGroup 6 0xeec85c40a78826037c0538226878f2a8455143bf971a0c445ba430d987630a41868c8880630b1c018435985fe434c7599216806300c46ca42d18c260b42196c425089e40e42de42ef94c2147c52e42d3936e0c9446a4169884a113c0b482d285cb19c419942d38a2e136c2de42d19b060aec05082fe859b21148a042b18532485213ac0db05fd037606e884e84e718e433542678bd2087a130c24924c50976309913a843f058c994412da35a04b20dac3e305ae4c2a0bdc6d11dbd055e38983e0827f11048cc40b38512457c02f82fc80a71b1c1df402f859e171414682eb0cc61282006c003043e088c1088219001a380c8f88e931d3e00bc71e80531aca0d641a7835d1b3a1b0c754828f108e172444f87e5027e0982029c02f1c7a3a7c0068e0323e21d9c3af8211043204940e981f100a636741ad8ea90e8213f43124053801a380c8f88e931d3e00bc71e81d3021a000c10f82230422086401981310f861f143f0889d108e3aa41a886c3051e04fc964402f8432003470191f10ece156474f82110ebe1bd47498003043e088c208876d06a60d5c1aa834b1b3a3aa46b284fd0d861bec2e48033021a0a3c12390e31c72158c2b2805319c500360178d9d001a01240bd402f881e104c0598ded244e339c8a78ea51cfa34dc0178e8a816702cc71e813f0006103c20983c505d62ef209fc2e305963a949138dec8167000c10f8223042208640598d9d027e0d843618381051e06d4752815705ca0b3c69b914f1bd906d60598d9d0006084410c821f044604fc1b086c3051e0e040ab9227058637b20abc41116b104fe006817b04ce3a9409f841f036904fe0ab8d37016636741338ea5244e37b4166808f001a05ec6b28033000609741b18ea9112a17243ed813f0c1606d2133c1571a6e02cc6ce8d650066000c207841321de0b942e287db04ce37b467382bb057239f4302808b083e097409f83631d51099e0598d9d02ae34dc00182eb116506d62438e7c82af00340bd8d65016636740da825d06c63aa444a87e11122055c3388c6d1d3d09766ce8003043e088c108821908221b0c1c0828f16b106d68a78ded01660b0c6ce40b3801a05ec10f82230ebe084410c84110eda0db41b5835f0d86068c37d8483016634dc8a78ded0592055e2468ea481670b1c6f6922705c23a92006c21f04461d7c108821908221db40068ea50166489c6f68157036a09741b6835f0d86068c37d82c70905097612e8e03036a35940ab80ab001a3a949138ded081e084410c8e3d03da0b440e78ae884bb06d46b281570156003475280b3244e37b4215821f081e088c3af8211043210443b6835b23e20d341a984ff0d86068c37d8e3d03da31cc16881cf1b7e2a1a0dac00d1d4a02cc9138ded06d638f410f8223042208641b28d8d0d85055e0068ea5016646fc69b40b396523672029c3b509490036215800d1d52014c701835b02ae1662029c00d1d52014c6f680b30fe61ffc0da8d9d06da38f41e28003043e088c108821906e20d9c6b286c302160e0419641b581661fbc3ed805305de37b2059c0531bda003475480b31b3a06d41b68e3c836b182400182d3078a0ac2059c0531bda0b3c2e1803704ce1f7c44680b3015610ac12e8009001a3aa4279836f1c7a1c9c74f40b39a6e02cc0abcd9d0062170c0ab90ee816734dc01880531bda003475480b306da38f40e783711ac902ce16a800301661ecc3f782eb2459014e209840f19ce453c30f842b092900362e1841b081e104c0298ded19ce39f4303914f1a6e00c42188091104a20bc41588310f8e22442398471001a359442886070006093c6768405027e380c8f88e930cde04342638c9f0a9a130c3ec8695025e1ae4285871f0bba2d0209fc105049e19c408587d90f3209d472e400d8fca000c1278ced080a43bc6ce83591c0619c43ec85e10bbe1774735845f1a22013c006810f036a1a5434b87770e361c8409f888680a714e430485c319da000c2028d65078e10c417680531b3a09cc70143c79aca18242e1842b19da000c20285991c0610d4029c10b0ce200d420d824f104a20bc41581050fb21f1c02988911cba0ccc2ee8873025e1a5434b81b1078e08ac9a2453985da36742e180030ad610cc17590cb0fde222429c456b9052223429cc609059221541b58e3c84e718242e1842b0836000c127835923e216646b28e930062023c218810d0cde20943cc87ef0fb209cc916452f8af248da294c0db172913b601d92f88817102c0ac87d489b32b2c00144d78422087c0d044d38d960ce41d044d18e1e4732265c5a122d5131606d83d305fa089c32d9328805f17140174331821e0cc2195c10f065512e62489159092d12961d78c5089072b145ee402f805e0b9431444818b56168c301447f8b5e169c30144778b6216a43014441a1d242e21fdd261215e128a0ffc4130f2a194c3b941c78d8e0e720d6c78302b646d48f0417b82f61dc43af84130cd607e20bdc40f04220864209817b07c6489c6f383fb058a36345df8bbd1c1e0f141f38dfb16160d3c2c4859882f705ec6828e2d244e0fec6f38003043e08442088413035a0b1c16185991b0e37ec1b5835f1ab6067c707817307022af20d6c413244e0fec001817b1a0a0a545ab417ba44e0fec6f3800308264b7c6c3828d05862d5a077c23504722832058c0ef1d46) (ReplayFast.packedGroup 6 0x269444a87528e8b1474212842908de14541068c1d0eb21bd44d28423120227c427c87450d6227f23a2c4290846147423789a5084a14541068c1d0eb21bd4480869f13f627c427c84fb06ba049434684270ec2155410a87190eee22cc3da891f06de08ac1ee884e88df11bc28e874508de222447c89da911314742118429111123e647c846f0a3a108c214851f126622244ef493391f215f4237851d126626f247cc46f0a3a108c21489d31113051c27d446f8a3a299423788891166274a444c51d14ca11bc18f85b50b5e169c2dc88f90846109c214891b137213e427d888913da1ac41b8836906de0d741da89ef07ea4134827903f20aa3efc1389052937329944e9846f8a3a26e4444846f13cd26e6535851d08ff26e423f4a658a3a299453a888914d129d628e8a650b72169c2da85af11f2149444489ec94db240c2dc85a70b6a16bc18e896094d7240429189fa94d3147c2908904937315044dc47538ea623da532c57d13ce274a523c407081a04cc4c04a138c82190c507c9cd0cba2602506c327063d26e62118425258a26e24f8c75313b5278e1938313138d26f64f189bc93cf276c29088f693c7147c4ed4933884610a435689329397150423f49c7826625ea4e1c3f5063d270632e8978937b1474211842513be276c3a988f7063e11a4300808713ba0c9c46c49bb884610944dcd17308d126d61f8888493631bfc3be872c93570a7490a49a5884a10a43ff499982ee2e124b9c2c305b23d1a138c0370b9609c249fc951084624fc4cc89a51f96416c2e5803712e52696211842906d213ec37889de9333108c21484f911a60c7c18a893692e7108c213842920b641b4831906f04e309c46a6493f92a224fc4b9899585320a4c7cd4973927e25cc469493f91a624fc3008bd892e7006c4a9c3150265254696f8b54928f04cc4bc4943805a4b9a499c14709fd234e8ca88d29227475434a48d39226109421389a91fe23fb47fa849b12a619742c381fd1286234c18989649227047c211842721161094843908d094e126c4a9426380521714791826291e749b41468946916f19744c2478b8f16310a458c5e11879215621f8c5b164d20a615689ec8f27265415689ee8ef319cc00f8423018212e22c3c425084e30aa1c1c63913590c7e099897312660c044a841fd884a109c3c94133870626ac4e0813310520c7c4dc865d134a169c2da8425084e2544201863d0c46063683a9077093641ea099c829070626ac4e0831f13721de432e89a50c8215cc48985a70b6a108c21384290a1a26c40d986ff0ac6254431e862324de22dc45887d1092602ac860818d136a07f4115888311e6161c09989ba905326ac1c189c11052244a18fc38313562704489831f10530fdc4a847f38c3e1fca18fc9ab063e0e0c48992c7136a08c48ed82a11382036c21384290c0226ec8fb88f3187221d44078829245226c42868998905308c461c8877113615943bd8423084e3ee405588288f6b211c42a892287071ed44d58913137a26d42b08231135a19744d2861f0c7226e432084b1070526f690d831e935b108c213848e935714a418f498d87260a22298c425085215b42b88573139a23d44e485310ffd2626212842902b2056c48ec98f11af0ab44f4477f8efe27ec3c289fe8eff1dfc3c089f89167108c2148895829a13ea42ac85513f9222621184290d5a13e2438c90f055a246a42ac56113ed213e4f9899d07de4072423c8470ac615944f94847923e157c48e483f923215944ed4829a58249ba3ffc1650a291fe6299869f8d8a30722c3c42508521aec35c8989055a26b218fc31f11ae19744d28423084e1fbc4da84b3091e08ec21184290c3e18e44a889c10ef61a7c43b889b0b0e244c3c889b10abe1bfc394868d13561f6e0a685008b0f15942c3469f8ff24acc3ed458784761dec2c388770f9e109c21483f7045a43ec34f81ab13621bf42ae47f38156124a3f7d1e9003e108c00a8427018a124218fc9b911ae0c7c4a847df87de4b2a3dac9b10ce7109c21486728cbb19743da47db93621e4448947b5884a109c07384ae8f2719442534791837e05823afc75f12311e3e21284270c7e190425789c48ebf1c9c4d5874f0ebd1dc68f4910e8ea71494290875313be1b144e9476d884a10a40ac815b0e3d1d7e06088d88ea714742908c1d13a51d3e18d89568e970cd40e347278846109c248471f931a0ab44e9471b8d720ed49528e290db91bb677184fc8dbf2a447ee41df83be0df2314c62914591b6e11f928a8d932c441908a128d7b21ec93246a98baa1772352d21f09791a7e2b2823123610c4649d892d062224c234dc60d0c1e1dca312c62503f119ee2928159075e4a3a314c31b1725189626482f104e9113e22786d10dbd125624a83250646282a305c2f32476360a2efd265233117767a985bd0c260bf22ccc31706362e5a2c6ca6514620c54524458b866a100a13cc67d04f112862508aa48b1348f41208227020202dc0b3456b937a0c641e3454d8c1a184c8f24539862a0c745d844fd95322d9c5ae8afd16d62db429288c289e7291c9228c1089872b6c5e28c9a894b0adc32b91e48243048487444a1941e0c8456d4495940a2a7c1938aa489071a6435285bc88e73f1c16d906888e3211493b4441a68e2ada218d11308620c941918a6488632a0c1908ca0880b)) (q (ReplayFast.packedGroup 6 0x2be0e8867311fa239423788770f9e08c42b081b30d62108c21488cd015e0a9c0eb40af8b72169c2da85af015e2582237c78111f5102e3588423085214dc27c42a185421f3445481d10d720c7c3c183b50dc10a860e8808d0d62056c21184290d3e0c7c15391a4846746cc63c4209811a080e21184290d621f6a0e7c1fd13fd023604680d5828e108c214853d09f5033e1d988c2811b023406780d5123e073c3c889f2839f023406a890113f6033c48f869f0ade06ac0a689fd0eee262452381d10846109c21488b30a021a3424882030182236c0e782330a5627a436e88a910be08242a592a4840716e42d385b5084616bc213848f0c3e221432f831e8357109421486b90d76247206ac0d50a6e26ea094c8e1139e032445b41278ae215bc4f240cf811a033c4fe80d50fde443a06ad2c7221d033e04680eb120227ec20588db019e26042c389cd01aa192c0d540cf8816236c3bb822b131223240e88419084a109c214865d026627341fa83b503aa15cc9b2881d103e206440d806b0f961f4440b880f113646940938129054227e450981ab0406033c3d9846f13e614342aa899d02c21d8496882150a361ae44f4446f8ac6154493781db0c461652150c13307ea072c213842923b60a8407f92290156267428687b523ba27ca205c1d1039e06ac3a88a1313f207f44e6864b130204cc1fa826f876a30820eac3b5055506ae3bb822b1312291c2128427085207544f981610aaa06ac10a87610dfa146c52a89e883ab1ddc1158989148e1094214856f0dfe06cc1049343110e263c35c88d6839f032c0648a0e81d714dc23f40e18f2a19aa046c1cf03aa09bc070808d01d60c7a0ecc3ef231103ae0e885650ef608c42c288770f9e108c213842911860ed44fa850d1342150c280408d83a215943bd82310b0a21dc44d887510ca106437f81b30aa207640938129063e101c1fa88c317ae1cbc1da82e11196102c04680eb21c1105e212842913160ab44e4440b83a208c42c288810ada109421490e70816056c414899283b31dec2b281d10462161443b87cf082d073e0e881d504de15943bd82310b0a21dc3e780e103b223f437f81b3039e105e624831e839f073c1fb88ea839f07443bd8231039e2f5a0ecc423084e10a428688ef0a020fbc0d8812503b1073e05581d10aca1dec118858510ee226c2118427039e4b04397426f81c2108c214826f0fb62392137c0e1084610a413787db124109be11b81d50ef603842be856d03a2108c2128427085209bc3e487cb10b621e499e85850a02053437a88470a1a05842aa87f1122208543b0891525a2146c24e850b123509be0708423084a10a413782ad0d3e1f6c11b81d1084610a448d815b02fa0a9e092850084df23b411b8423085214040e88125029a05f40ac890e83ab241c50180e1084610a42808125029a248c13788770f9e1c9c49182a7046e02ac0ea81d6854f06ac0d9816113ed075605589230afa15843da924f02c2268c0d5896d07d60752137c781046e15b40e88423084a109c21488fb267a27dc92781610aaa268c3f881ab042a1d8437e840913a2123c248851b129212c412e89ef11c628040ad86b923b60b044c340e183a2108c213868d01c2241c501878104de0a9c24880c1221e238c0fe894913a109be0708a03120e1a341378922854f21e4452869f054d09be137831e854f1e040e8842508520a9a137c781046e07442128429076a09bc153c6dd1cc61aec3c9426f83a222a4455887d104223ec20b924f07ce268a070c68d08de09bc1538133095e242c0e8842708520fd4461856501c20ed437e86ff0aaa23f2257c427085224841fa856501c21bf437f855513e90a9e237826f0ef61a342be81d1084e10a425785550f6a0c7c57d919310f221dc44088a511362084153892113ea0fd44d842a783a20a9c47286f5076a1b72153c3f5054e26c41da88fc8e531094214896f055a25ea36cc9a91dad12be2be84af02c21ed4475868d0dfa03843bd81d1046e161443c88a51386074449086d90deb109421486b90d7621c2257c7630dfa1d843bd856d084a109c21481ab042a085c28d84af0dea15944728921121a246c48a8237081a056c35c82c08deb10943b08429042a146c37e868d03a2038418f919307ea21e44728921123622941da8e6284df1a3437a877b0afa15b40e88425084e10a42b2884711ca248428681610aaa08dc48881ab042a085c3b086fd0ec61024257851b122a246c0ad86b9058224340999015076a09ba160c64b05811bd618f81d1084e10a411e83f3232647bc43b88810dfa1bfc44d88210aaa1d1447e446f8d1a1dec0e88423084e1e44237855f0dea27d447e8237063e0fcc80a83b5103a206c452889b091e1b7430f874d0e5511be0e8872908de464c18f446f8f221dec43b8881113620842378237063e1d161f99015136227d2237c79111fa1bfc237872c8e531e443bd81d10b72169c2da85af12c2257411b86ff0b0a21dc44d87290c3e26b237ac7910abe257234fc3b5063d11be1f9831e81c3074407091ef046e23920e8c423084a109c214851d08de0ab460e85150d3e26943ac8761041a1bd42aa87450ea613e427d884f0d620dbc1b883690f6a2224476905520ba3f342e5831f07e60742444c7450a3a11bc4d2869f120e1494501484f88521474211874508de) (q (ReplayFast.packedGroup 6 0x17d200fcba116062e344618ba4803712542504015863e005400d83231255006e58b8015803e006c00a81d100ba02bc03c808f1322237c04680c9216a27ac48189f902ba08dc0bf87c9100a4aac136898302660c544b24079815e03a403c917303a200542a2831711a501e604780c7002a07445aa85450a7e0234057805d003627ac4fc89030d7e0574190928f02661f244c1880500f1031e00a801f0c02264202ec06b011e01745aa40af815e005200fc015077a023c00f805d802a14ec4ee401f8036074400f85b511a625447e5805d02660af487a405d80ba023c481842508520ab44f5815b03a22d54035801b002a234c363823502fe1f2c063881d133e0f943c588b51401031e0e8801b002a1b5449f83352085017600a8601002a07442a28bd911a5006e06380150c0200540e8805d0a8a234c563801500ba151406581d112a2006c4ca40cb83a200542a2895311a5017602e88cd141a240a063c31f002a032430080c681930054043854516a9031e536805d80ba2d5400a853b063e0ec449b408f8c02005202ec05d02e2005418f83b1216a161c49a8939011e02be300893c811f074432084b108ce1c8c4698951203d02363fc801480bb0174467892b011a0c6c099408d860a24ba02ec015076204cc300838c805b1b1c1cf401580ba0054046802d063e161c3bc891f045e02bc0d581d10b72169c2da85af12720ecc4da8092811b02bc3c0805d005a161c3bc8673011a074418f80cb011e21e445280c90dc1023e00a80af011a07444eb891908de276a02ec08d11b21d3c18f4015802a00b601680af011a109c21480cb13362784286877713ae15bc37f80d500ba271404780c713b5017604689e10852109c016899b0a1a275c2b780c7084e017421181272112049c02e81d1015e02344f08429084e00b44cd850d13ae276c2af812910ea1bfc2b787770196035444186470c8a231c20c8153011a01742dc85a70d6a109c84d4127811a276c0e880af00ba27842148427005a266c28689d70abe04a42b7877710ea1bfc06580d51106191c32285b90b4e1ad4212849f024e4264057808d118e10640a9c6910d1e1f6469141278846109484240d5880e10344a3405d805a02bc04681d10846109c214805d0196266c4f0850d0eee275c37f812713b6054c4e280d51232124405591df07ee255a0a9c65d011e10344bc40d58852109c28689d70abe074421184b311b20304249861f01aa255a093c08d13c20174063c771123202342148427005a266c28689d70366158c37f80af0eee032c0e889cb11ee1db411580c7138a049c4bc88630265049e20682c0818f08ac3b68425084e19742548979018e103409341298f02160a084c6bb07521b72075c0070cd500b6016808d0ebd03261d98936811f074432e858703fa25e446c89dd0712190c8c8402d819200b404689e0805b072c0468427085200b441f856313ae05842aa820b0eae163a016c02d045e0c7a016c0eb025214c404689c501960fbc05787770e0206c4204815312f204cc0db863f0c821914323808f102600b48f387d4811f02344ee8133118e0fbc05787770e02074420c88811172161439691050fbe276c347859f258e223446c831b0c4d00b61f781b10fa6204c0ed81d92452023c0168109058e0abc3fa812e836f0fbc3bb8701036210243aa91d90fa62084409869103b6076415589430791054e1f787010362102421184270c961d5445d87d31136076c3f987de8253023432e858703fa25e446c831313b9049e0e88425084e10a487389db227e293c25381270c7e4532075c0cb015e1ddc38083c30812023400f85b5057e255c07589790cba04cc4e281d5063615cc40c88d91106036c3c791db13b903ae3b6822b03624aa440887d105ce08b44e2858711b1032633980c8819702bc0468425085204a2064c0c9002b108c2138015092103261c1808d13ba032418f831d12b9032604689db0efe023406480cb0b0e03ac32089c481d71dfc057808d084a10a407581298d721aec38f40eb88120744900875e8197023446c40c9836e1c0c2b78409015e02340e8838910ea032435c80ca8193032405740cb9106190432189c1138903262b789e303a20e2444088750476109421480eb039e220c35b851b02a61f5406480cb0251073e32086430253105c32e872881d707441c488750d76220c320864301d60c9c09940eb884a109c2148a4f12e9035618f877b07e6464c8d3926e815f02344ef4015803e0054910921b01890236057808d0266261410488e1060a25a2046c0af0b72169c2da85af03ae02bc04680d5081627ea06ac209015e03ac09489cf11c2035425b81ce81d702bc10488e1019603ac4fd84b301ab101c05780d5120a023433989f503a210942148789265e23b4156820313da1ea4490420981aa02bc0e882a713f608241508985026611fc460932e88ff02bc1508985026616e42d385b50b5e075e0eb8954854f486c04642a1815e16e42d385b50b5e2554181831e841302bc0468425084e30ac4e784b1070627fa0ebc0af011a0fc41018920815f02bc2958429011a108c5f440af815e075c4f5895b063a0c1c4e341d787060232057c0d5011a19cc10482a111fa239435881b301d624043c08561015e075c2118427085214040928c7721b9075e2128427185623d41c184b11205) (ReplayFast.packedGroup 6 0x35540bc8cf08bbb05d40bb8d008b6b07ac547459f83d615d42bb859e8ad311942b4846103e608841098d208ad311840f984df03de1d943ae85750af215dc2bd86a706de01943a184870ad216d4654459f96062e842b08b9e8ae707cc35381ee8ad3115c2308e7f1d1a126c73641f38eba1d940f781f30e7907be0f581ef189907ce0f585750aee07bc626863903e62d342b48b1283e707ac0f78c4d0c7215d42bb81f30ac22fe46658569863a3faa0f9c1eb03de313431c8575199e2fec2ba831d190d07be0f585750aee07bc5698b4a83df15d42bb85650ac633220f5c213043607ac0f780c10ad215dc0f98573190a0c6c53841f383e6084c200821b03d607bc060859f0ad115ce109821b03d607bc06085690aea157c2b945bd8442084c377916d08ce067a2b9ca730636321a2a7c07f004113862bc8577020e138472441eb8ad207cc3ae85750af21dac0f5836b08020d840a0836f0a9e1bec03285728a9f15d42bc85770af611842a386010bfe153c25c45739a720b646cf45698aee2fe42b48c01080207ca2b4c5750abe2fea1dcce010a0e37fa0f9c5770ad20ee40f98c010abe2fe20f9c21b0ad207cc1dc8e37257a15cc2af859f94ee0c6c64645738aee33341f98c84877307cc2b983b91c6d15ce2ba8bfa877315a41dc85bd0eca15d41f983ed0ae615242f58c71189646122b9c5750aee325a1dcc1f30426086c0f88b2f1d1107ce2b48213043607c459792bd0aea167c0f98e3b17f6177466941f384364af42b4859f0aea15ec655856904364af42cf85bd042607cc05d85750aee332453985490ae617ac24583b90e421c9472245eb8aea2fec71a85dd87e6321a1dcc5770af6122c2428601077236622dec57519a5167e2bd859f0abe32bc2598a768b3f15dc2bd8a71096632a22b4c213043607c43b2875d0e8207cc3a1848d06e2072c95e8b2f0e32122c31c85690aea167c2ee85790bd616f42da45eb8aee15ec6528ca88bbb15dc71b8e7b1d12365c2a482d717f1167e10d821303e61d943ae8743091607c459785750aee167c73d8e890a9233222cfc1cb04364af43b2875d0e8618e42cf8213043607c43b2875d0e8215d42bc85bd8dde05042a34075853a01d22b4c51d0ad215fc2cfc75d0aea15ec667859f096a32aa2b4ce7b1c9e3a246cb85cb006e15242b484328b73364c2a48d9a8b6b39fc2a48e948b630894109885c8b5f367c72a8e051d2a09c473f45a98a062cdc27c45a79bde0b0c6cf459f94e64ac450c45958ed21d6c32c86550ade1bea2c4c97715120fa4545458787d2446a2c2c6310c6e0c7a2c1c011002e02940448197175115ce25984b5199d15c601c92428adf1aac34e831e8adb15b4300856f15ca147c570456f8a4234ba2b6ccb315c618047d641e983d243222b3c5c70e4233ac8a2455184b6095c4a2917d11d106ce2b181b280d3088411280688a9f124424b847d0c79152e1a281a08a8b1c3426e922a8a7f06fc29f40658ffa2bb2030c06500c1150e2ff85f9063d138e0e48715256e138c1ee42bd8152187415e453f848246721d4c35d07390aae1f0822705e646da10ac23f042a07b405b80bd068908060609314836706cc8e18201055507ee3c181fd07521aec0fd4531907222c2286c5e904ae173c37590df243a186c18f41cd804e0732285c5eb0bdd005600a85dc89db00542c444d9802a1aa2241c015090512be00a91308953005427640a3802a028a250c0150e21127e00a8566893b00548a04495802a48f223fc0150d81052600a814888df00549054429802a4392213c01518cd109600a90da819b00540664423802a1a2220cc0150f6d105e00a89628277005409d407b802a01ea040c015010106ee00a81ba881b0054950414b802a052a09ac0150269102e00a9118881300547a94407802a4a0a1f7c01521490f9600a919a87b300548bf43c9802a44021c4c01511790e1600a913c870700548914167802a059a1a2c01521790c9e00a90be80430054010431f802a16f2182c30521610c4e00a8413108a44ac93b42cd802a020c166810086230b6416d8f68860b0b6416d8f7285cf0b9c40042f98b864352173c84d09790b4e42484bc8583156425c42098b760822157c3bd0e950a9e3c48c32854b4b8426c40ef847a03ba0ffc57503fd0a8604e927084870054174812b232d08b62b7854e84570eac5f040f5847603d20aac25302a908363bd90b684131b2c1a24203874e4b3a0fec7830e91076e8e482f880a7005412d825702f625644af85bb0b5216dc2d890230a3e014a0ecc58f041a0e820ebc78121a107563c6827280a7014c4aa41d191fe26cc11b88f0839f030448441b7839e06dc4db812b05d22e8a0e7c12b05d20c420dbc309025506c633b8ddd054906ae95d812a82b7056c3bd83b70d721884947872524b1058614b8f9a825704ac0b0825704b2433c88388dd11aa0c7446841618356058449841ab82c204ac193893b04ae096488341618256095c12c91070256433c0b088dd064226da0b0c12b219e0c8c169415d93b2245c2b089d482a70534919413388ae123a095c97112820c5449641299fa23f82093cf2f058e3e9206ac2c305b23d12065c437092d032612181ee818f28c4515851f145902be2e58384811f0f741ec861b1b5502368f08e290a1501e601a812b0865017600a870f0e26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74c33b8055168e0a440988e4d0f7e312c3f381050f3237a421f82a9066513d65938037242a20bc3e384f50ae639246db45739b7a0a4468144f59a960a4467844df82ba10dc6a38d8b1b36382c086846b806a2cb2171c15d086e01a40f785790aee11ac723810705c6351c6c58035104620bc3e383631c1604c2171c46b0af2057421b85771c8e007408384fb15ea01a43b2821b0d620d8c1ee84df1aba3704717803303a604c43e187e105960a3496442cb85c60b2c7308d831bd1137e5938037135220bc3e384df0262356417182cb1ada360c6a744df8b96484c4d48213043607c426f828d1b79137e2ba857707d60fdc406446b86d201a2215c5072221107e309873b0c790b3e0ae84370aee15ec2f39095002e12e2034c15d044a084c26f82cf00d2040408180b908ce01f427c85a90b7612a2034c0690ede089417bc2ff071904ce67b8d071a3e1724909406980d206ac167815d0eca1dac2fb8585026613ac16ac34f0d1504ce30082cf09be04cc21e815d04421dac27c846915ea064464e42cf89be0574281876b0442140457a83a103e504ce26f81ef0266363c6e28e790b92392c315882f0fca00dc1468a7a826705742bb857b0bce425422d80170a0604cc25c424f81e60bda099c5e7212a005c007809588be0574112821302060534062406982ba0b3c0348e7908ae0252034c2cf02ba01a421b815d012a392a034c2cf02ba10ac03487211cea02562d8813280d3093c2e4815d0c5620ac448842b059e025416a841f0a0213e422d8068883f2bd46ff8d5102662cdc2cf849685ab172469542cf849e02540ae843d09be0b5416785c908d601a46ae85010c562bd420f86711aa101a60ae846700d2125c247803f013e36942db84e1827a0082235c41d02ba16a4336846b0bc2376c6e080370acd11ae2e4824d083e18ac7308697112e1f6430386091c9a312c6f4441f8b9233aa167c1ef049e137c20e824d02ba377c75b8e670bc230143158825059e16a4336841e859f399c75b84671a3e123c148846b25d20b3c6fb42d5812a093c26f84e10b9613d46ef8d7100aa0b542338d1f1d220a446f544f5849e025426f84e10b96057401b8433104a107412687211bb635b42f082d509d63a6c33784971c46123a270ce670e42398216ac1ef049e137c20e824d02ba16a433682d5180a1c846ef8e670bc218ac412841f8fb2181c3048df685ab3adc39283611c89093e04a875d0eca1cf40f7815d0af215dc6d78d751b52351c2e08573049e1c8427082d51b26169c20f87d7105a04cc6c7842d1b16317c27a8d9b0b72367c2838cdc85ab36bc6d487210ae617040ae8c4b1af20b546c784570b63116c24b85a90b3f16cc6d242d589c2093c20e85e10592440a04ac1ef024a02546d78d751b521704127872109c215a42cf8d93189635e42d88d8f083a17843eb9103105a0b5421a8d250912362a2d8c15d08b648ca2cfcdaf0ad2093c6d4846b0b4e167a2b4c66f0ce215a46cd45a78bc204cc6c7459f883e13846d785c10fb2225c63644e18c0e18246c98c4b1af1025604a85c50b923ada04ac0951d6e0b6c0ae89a909c10256092815d1bb200cc2cf8dcf1bb62bd46da867118da227c3f280948b3f00cc092815d086e4ab4919859f15ea119c1488d1b1a0e33f433885668b3f05742808af5242609947338e611bfa1f8439086710f4515ce336866f166e366a2b4caf51af9138621b8e6689bf10dc0ae41f38a7614f41e041ef82ba0d941b381ef0df248ca0f7c76b04420d341d0836502ba0d9c1e0843702ba14f428141eb8d86344c0b98d6682bb167c0f981ef02ba09ac27086390ad207cc0f786a70aee15d40f581f31fd60574135876b04420e7c26f85731a020a442da83711b0115ce1d98db089c3137c0ae826b03e607bc3b282210eba1dac3a184e1073e1a9c1b785b522ee22fc68044e186c607ca26fc4e102ba09ac0f984df0ad31bc431244df82ba15a470c84de8ad315a40f981ef092e123c6d286a70901137e135876b04420e7c0f981ef03d615d42bb8feb09be0ecc1d286a718b9137e1468d8082bb07cc0f7815d0d4e137a270c1ef0eba18e43b7866a89bf13840f985cf03de1d94110875d0ed6137c8e3917b073a18e41ab874289bf07cc26f8dcf08be37142ba857908ce372c69a8dd289c307cc2e781ef0eca1d7437983670de20d8c1b487430c7245ec6ba8d4b1ba600cc270415d83e607bc3b2875d02ba372467d843d0bd215cc88f863906c61d0a2b9c1f30b9e15a40f787650eba15cc8bd86390e8611a41b785bc82bb07cc0f786a70b4e07cc2e785750aee07ac0ae822104261dac2da837106ba0e742ec85e922f60a240078017003216c421381508b6307bc31c856903d616c492984968bb336e414e8d748b6b07cc11282210aea15e4109821b22ee16f42da80651ace05cc36145a783e60d9c0f986f103de1d943ae83630e8618e41b4916b0bd2352c6ba80330b4e138669f84e08b4f009c2d384e183e6173c378835109c215a40f787650eba04bc1b187c30e8620ac31c842f22f637022d3c1f30de20d442b484df0aea15e40b885470b5e39546cf8c4b0b4e26a22b4c1f303de1d9411282210eba084c10d85d908c215a423281a10b6a167c2f58d131ace05cc36186f106ce367c1488dd306c648e48bd45eb8aea15e403286f10bba) (ReplayFast.packedGroup 6 0xc60348d551c1a39240e9846a803b001422d806902ba384c725803109ee13a46af8e69006a043400e8b6f000a116c4118d5e803b116c0b9801c8063001422d80311b1e392c0348e1302ba39e42e380370a02357c57a84351bfe2094415810b0ce204144488bdb26020ebc34a40378b8e001422d815d09d639a401b8433105622441b58c9f0e4a38c201bc45b00560072018c00508b6392c2e5921300d2001422d8e13053a00762338d08800b00140188037002e0b3c01f8094800b00dc0ae84370af215dc169800502ba10dc7258e6d006e007403482210ed60e746ff804d1b1e0dc473c86d70b8e19c4489404da42a0a3c14e8dc5238e342201bc005003a057421b85790aee391c08380190062392c6af80751cd900c62bc857b0595001600e815d086e01a4110857904261dac2bb800515ea0e7401881a31c8e006401b804d1aba37f40bb8133070243dc6e041b19b9a3744693404d806e15e40ae84370aee00c47238107000a2bd400e804d00ea3542026c0370af2057421b85770062391c00c810700d2084c11081a30ed6001457a839d003a013403a8d4721ee352c1c0813302f24b7c67841338aea15e45678263159a2b4203ac177006a2eea026c0370af2057421b85770062391c083822100d21dac0028af5073a00742e59215051e0a744cc8d4b238e33c201bc57902ba10dc2bb80311c8e041c034822124661dac0028af5073a007472a8d67006a11ac21781d3105e38fc3e3836d025e367c0f5824f238e2652018c005003a057421b84f1166e19b40188e551d5a171c216882b11221a5c3928e3f06d60ac46cf4031800a2cdc33684f1003a00dc02692df00620ac46d7404d887a013201bc0050ed601a43ae84f10df6088457a839d087a00740ae84371bfa399c36b804d003a057421b8575006d01368ff815c806f393c8e3857f1b820e0463240318dae171c4894005803a057421b813300d208843b585770af613ec27c800506e200c46cf8dd31caa095c2f48037009a0c7c242867f002e0e74144404d989637bc30882ed1d4d00de0ae84f909f60d742d7403182ba10dc27d84f900d208843b583a902ba10dc27d84f9003a00141b8803106ba471c01b8d9b1b1635f467b8e530056307a01bc0371ca226ac6874037806e37f46838e5302f2014414e80291b86216201bc037164e209441788510f62394c67e817900a201d2018c15d086e373c6ba8dc106ba2c9c6da882510a2394a002c15d086e13e427d843d06ba0014888804d08560ee47288381006222c43f5882d164e350a026c15d086e13ec27c835d1caa38141c081b1085a20943f388b1051e01320d8c15d086e395427c84fb0b960132002c15d09f213ec3cd8825000a3954593804d86e2367a002c79b104a20dc419835d087a01341dc8dfd1c0210b42178597000a131a026c837106620ec3d583811ca622c4018c28f1a85007603482250442084c10d86c3009a0b8c6fc81b11b7200741548e1a803b01a40d88db9009a00740ae84371c2213c459b8e2b0b66171c2168825105e1e6c3dd8e171b2238546258da51bc200c469641b180d20b8c110876b073a013421e81b102b90b8e00e815d086e15e42bb82d2809b00740ae843700d215e42bb804d1bf20b4e590835d09f10136034815d086e38446d98e13059e117c6808e170bce425402682e31c2a00ac217882510a200746a68e1b09e238ac2e382d285c701a42458e270b860b4e14a8dea803b057421b80690af215dc2bd8e470032007470982cb8bce115200ec06902ba10dc708821b044a088410986c31aaa208c41787c7104a1e6c27d8af50ed60e742bc85771c8e007408380350ede1d742ba857b0596471c70b84b91b7215fc6c882ff1c2a312c2458de11c4e19ac175866318890b2e034821b044a088410986c30bba04ba154c507085629f496d426380d205743ae876b25f9093e90a8e5483df0b6c14d826283d708941108213043607aa099c5cf02ba16942e885a880d307bc099857900d2095c0ae875d0aee10dc12785031c8e17a435986a3003245ec2c290f1050d093e0ae8437026601a41b4813d028e16a42d685790af646643b78225042611a48ba82cd23e907be09985790af601a48cc815d077a06c68e391fe826705740998367036213a40f7836309bd06c6127815d0a7601a409985cf22f613a42f4843704ae00cc351835106c6161418f8e49091e181423e8c4b036210bc23581d31c8a110c6f241b18eca086c1ee8e511bfa38bc7308de9059617141e281b0849f04cc1b381ef1a8e07bc2338cf102ba10dc16a8d5c849b313c242413383de0574233853b086e01a43b782250aee15ec2f48133092212e462580171c8504ce2f4826b049a123c8b591bf0cc20aa412781331aba0b54678424f9a3e0b5473341338af215ec8cc824f1a0e342468681331a1610d44d4849b104e0c5c169424f8b9215e42bd919905aa392c72780510536093a16ac29b24290aa66d78d7b19ee362c6cb8d931a8e10d424d80f30d4909363b7875d0aee15ec04f8485091619ac24041ef82ba14ec21b80690ede1d742bb857b09ee13ac0f7866b091e125c2408da083df095c3b2876b0bd245ac16a858480d30b8c233845b00d2057427484f7086e07bc109821b06a20d8c0f884df049a13d46ae8dc11ca238bc6fe8e4b1a0e393c0198e490842)) (q (ReplayFast.packedGroup 6 0xb5c16281b50616085420a8ecb099a0a7c0408567260e0fac8ae8b86848f2dec2fb91f5010e3e4454d8293075e117c03884671f523e447d785230a6106d610a8415035606d493d92270c26028415d830b16f6091c167870b0c6a11fc099424786162dec0da8613057649ec05280a1042a0bc420a81ab059e1e3412382250bca0f92167cb7f07ee2e5459183010acd06d616f821505ae06d42aa91eb06160b3c3008b7a8aab0a4c14f8f9d00e23b62167c215082a02045bd8527260d08562aa82d7058a0b7c16e8fa31f9e49f47964081810208540d58411048215a405e80b702ce0e642b8810300fa0b3a2b8c337037515a612081ab108603fc96b8101073201f404181ed01ae109608a8020842b09042f48a4c810309040d588bf028208548b281a30102118c21280ab01ee0024096456796020c0c57f420d96fa2a6c45f83b507362dc419a820d170d156e2e987e28aaf155414c8293053e3e540388ece8aab3efc16182db05b2408482b927d1e9d14360d580c50a170d1487f44f58d961612278c00702b913b61088223020113a6250855489cf1d643b4866a89bf1d9c2ad44c78b924b92193c3270a2902c605c80208147028c05843cb8d760f2a262c3150602309a018c64d006111ee7e5828d202111b688e848488973f1c146900e88870a4c14c8f98886b12842ad405d881e0174097442d88f6155a017d03120f23f7480b802f20fd10ae0e281c1004110860b9829f1861107e86b848b01b90f2e13683ad0795102e107920c87f304dc0a28242878b091406d812c87730eec52943a980c6017c0964331806a10cc4128105238e0dfc1c5833120890e26439914b25250e1632887ed09562e621c0c5e9238e19a4203831f0d9604ba1b9c0e722910dc629287810e62436433d436d8b9a0e2487c42ab85560db40bc81751eed0db676681771d890aae6348ed4800b00141554061800a01821aec00524850d6e002857086af0014286432b800a142a189c0050b050bb60028312814f001405342eb800a182a171c0050d350b4e00286da859f001427642b1800a1b9a0c5c00503150aa600284c48517001492b427d800a499a13bc005134d0996002868084c7001490e4183800a060a127c0052461091e0028814845b00143414227800a102a08dc0050235089600292348443001487e421b800a1c1a109c00522cd07ae00290ea83630014848415d800a0e1209dc00521bd04ce00290ec8263001488b4111800a0442097c0050ee504b60028226821b090409d40b188fe1bea04bc49b00a211b425e40958cc607ba03ac00504ae1ccc39b863322ce0c7a002c005016101c602d91f280d30fd4404404d846e1ae4434403788d2179c30140318c6219aa00ec5d5083d00160ae8437000a119c002815d006213dc00e8e6709d6394433780691c2215d42bb8d07006e05340388d8b0052172414e804d04ca1c6439287e1108238bc44883550d2a37f41d7832a80e34bc4018404d80520a74123403782ba051c018401d800a119c026800502ba00c427b801d25e236ba00ec04d006e0574002803109d600742e392f11b3615a467b802b115e450c412882f105604143d88891012a327c19887251afa0d546c2404d8b96484c14c8037800a057401884f700d238ac2e384eb1c36013468088af1056224464f87251c1a0dac16a8d80806300142338071044201a43b5815d0062140457a839d003a0894109819f006e01d46aa8d7119e2354433891430daa358408180f3051502561d783ad1a9101d657a84c100d215d42bb857b00ea33a47158df90b8e10d433888ad021611ac8d08825105e20ac2b38d2d020a2244713848b1c2e1a5c1168e150936159465d407595ea15d42bc857700ea041c08584e719fa382433681730b8e10d4096882b039622449aa884080eb025403a87bf104a04bc21a81731a3d025667e8e0902e62f6a03ac105012a19c403a9300812b347c0b98bba80eb171c21a8bdb10560ebc6b94071844201a43b5815d0062140457a839d003a10742bb857b1c2235747338dfd04a6042c338807100ea341c02881730f7204bc1e187bf0f8a1e6444e808b18da39848ac8e4d0122025c699825d1bd101d608580691c2200748e38dc10bc201541c08e5d0ff6430c149827c80e3357401b803325be362a018c031006e01362338004806f00dc01a802b19e100de6ae80271a0d00c6002815d09d2007403485750426086c2bd80311c223574728810d006e362c1b681f11c5e074c09887c10f5e14f42338e4f1a0e01440b98071152612cc546403780623574002815d09d2394408680691c2200742338d07053a05cc0d84031800a05742748069006200dc03a85cb0c56484c412810508ce013404a813305363402099c5cb053a38cc1ab8cfc812b386c14e8d0e80eb00140ae84e91b36351c08680691b020014233842f19ee20bc0b983f8806f084c10d81f100d20014377815d09d215d42bb86b106e600dc420846709be2c9c90a882f0f8e013403a8e1b1b76383203ac8bf02e60edc19a8b351a0501366aa829d19e100de002853d02b900c61b6842f02ba1d9410d86b108960d6c11080690ed60e74109821b03e220bc3e3882510a20014377815d09d215d401880371ac635646a88ac104ee157c2b0853d152a2d0a01bc00502ba13a4724812f026205cc0e984671a05) (ReplayFast.packedGroup 6 0x104c51781f788b619a4132813e8393173437b866922f5034622f91c700524c2c09386130b9a06ac2f4831f08ce00a47978fd901e2020493f81272616498404b820d144e0c5452c4097815245648ad81c9223a138a014c08103560b5c16182db05b203447b1903503ee036c014901905fe0a3475980970811064e21183dc812f036c04e9291012e41cc23284cd09a1025e80c80e905d2172c1ac934b1e1500a604081f701d20b6c16b82c301a240d416c8f63032641cc83d84651e164a8c8498029091212ac83b908108ae118483a907f0936025c2bf8227863a32020c9c22725463c2c83d85cb05ea036c07482d5093212b422d907f164e4204413857f03250b5607482d525c641d216ac09d08b641fc03380e9035602fc618802102ea3e1c08b813e844f172c17a80db013a104c01c805b01f21274113811b1f0e41f490a82990662415a0fbc2db05ae0b0c068903505b23d8c04082d502be41ec1c390730086119424490c91e1641dc07981f6870f406414682e90b960d64785804f1bd50d6622f885520e90b560d5809d05e60bd40de92a31e1641ec079921520e6010c8648489095641dc0fbd08120f6115c230907520fe488c24d8198837b00e402d9277011208fc1764063813a08840f38063044d034604081ab01a2184c16a865303ee09742e68669037a434c17cc217044a17dc18f41bd8cd2173404e825d0ca6184c20981ab0bd20e04203831f0266089436584cd037a0314007828885cf08fc42942d385e6027412e8413035600e402d802103820f7408c82eb01f20314169808883ef020416a865301a2184c16c82d703560b9c8c7925121a6057c7a182b3042e0a342e68669044a0c7c2f285e703ee45641ef8a2706362e2a173c08105aa034416b82d90cd2194c20985cd0c2606ac2f4831f04c63d942e482651ebe08b47a582e7242a3d5c2438f611eb611946a68ebf10b200a46ea42e785b20b5c33485cd0c2606ac2f4831f04ca3d7c1168f4b021e098c7b28f5d0cc20c5c14d8ebf238e0e0422f837f22b60f7c1738e5c848f06ac12342d5810228bc06d81ab048e03443098081082606ac17a85cd0bd218f40ae86028573027412e82f501b6104c0d5803901f20b340e082eb02ce046499491630b410a8e17886f11db5091e1ac82ff0c760bc420486991db5057623f815c842b0d1416941cd8e6e098a0ccc57f14dd03562bf8cbe81a30b0c16b80d50102104c068865323b6472c8838845042e083c02f848d2052063416a8ee8831b06ac93b835b01bb04d40f840d18b9a02040d58a2f0a9a47941e982f1015f485c2f684831db50206057808103320c2c5bd80ff099a085412382c505be3b647d88ff9057a027415c8ff301ba023c0c6849b1fde03447ce82950399091e1858b7b0c020bc410a866b0f2a2de40cc84cd01fe2df407480af01023b3c7f08fd905923e9415e809d05720374047818d041a115c22d80d11fa63f747ca8525009e0be210ac30b03322dec07f80af24fa085412382c51d963e4414a82a2848f0c2c5bd819901fe08540578ecf1f2a0a5412342158616066407f927d070e47cc857805f0429073676c8f9d009e03a40d58ff9164a133404784151fd2010c22b84611fde30948008d91004220ec08a87b1039a3dfa20ac3511b8e171c803432f80560cba13dc04f005601cc3d687b10fce20bc13d8593115d066605784150616021c16f845f08ce06645bd8a9b01ee18049628b7d16f2149480082151fe91056057830b0a6206621f2c2c505be3ec2151c63901822dfc1f99306848f02bc31c80c116fe159c9638fdf0aca2de210ad27d015e2dec8a4848b031a08341628fa909363eaa106cfd709363f52093c127058a0b74794419988be02bc5bd92d9031a066416282dd1e523cdc79982bd036b126c79a4199815e3f647978fd5058e126c7d282bd1fad063626282a2815f06640c682db05ae0c2c5bd80e90c020bc45be80af057a49f483b80dd1e1641ec951866b05461e5424d8b7920ea115c22d907320fe172c2928c30815f198407482db05860b5c81a83871dd200a414d81b52012013c03987ad0f3602bc81484572056122c6c8902c836b03a4857902b0916025c816418d85b60b0c16b807106160f9493e818d051a40620ccc19901fe0c2a0ccc2d705b2035416d8f6303323d0c146818d061503461c580d0833317a40d5927b0c26173400b80a505760c7c856870f07b906260c48199025902061068247057a06d40408fd70616155c10a8b7b01ba3f6407f8b25054649f48f5849b0cd63f54300875908b642bc5be9161073e2a72106c247057a06d40408fd70616155c5bd845f01ba3f547ec849b054502060da8557048e0c2c0c682db057a08545bd80dd01fe2c94151927d23d636ac83b866b20f616ac24d86010eb21e343ca907501022dfc5bc845b0ace4584106418d85b20b6c15e8b7b08be037415183df24fa06321efcf5b1eb2126c7ae42a396e62e2a123c247036a3e941858b7b058e3cbc2ab8215035618042fb8b7d0a622c94266841516e20a8c5c3840707bd14c65bd860116fa03e404384670b222a6c1678fdc882b0ed454d91f7230604dc01f81ba87cb2dec3008b7d01f2021c2338591153640c4167c52516f1091e16181b505b640d406a8557091a485481441b596f6180418582c505ae06d410a8b7d048e))) (q (q (ReplayFast.packedGroup 6 0x1614116826300e60dec01f925303ce07841d48139004101ce32991db099a089412e4001810200940008073091200a417480d51f2a3f5c7ec809708ae3f5206ac48d05d20b7c7ce8ff3218e025c22b8fee80e70004039807980aa00a404082e900f20b7c7678fd31f2a013c14a9319146901e67f48ed91f3a0a5413d80f31ff101ce0408001145e036c1234001810228bc02a80250052424c000848d091212ac22b846100e60b7c7ec8fdf1fba083433180d480e73fe47f990051fde400424d857f044e32fa000c081145e036c8fb805501d200a403c85e900e604d40788ecf1fb23f847e9802b228a0b2433185c3104e3e9421088491f7e12f488f81931fba00040ba8bb68327116c37c820d07822e248ad40f18102036c8fb805501d200a416f8ed91fd203c4800800102ea0c5418c8ada81e300a401282df01d2015476c80c108b63fbc078831506322cfc0e9900481e30144197407380f2020451780db23ee015484984cd004a02e406080bf01d200a40d580731d9e3f647f08fd3005645141648663104a209c7d28851109212f424c80f108d2019c8cc80210a0a045c08a8fdb25b63eda078c49908b6083466f819880e70b7c76c8fe90056049c039846900ce46640108505022e04547fe8fbd183e4b6a039c2df08b63fbc039831506320a7c9878b3f1f9e0fac1a7885718d501ce028802b1b8e01cc2c985c70f5a401c3cd86ef09ee111c282854680f328bc04080db0a9a01e407882fc831b32341fb8b3881e3104c0d585cd0bd203c46a9413580523dfc16f8f7880c702740319252824f3fe424c927f08b6401416b900081bb19f462a400182ea208c89a8000815f285c1fb8a6680f306ac75982f10c1a02ba02ac025005202040d5803900f20b7c02a8653108a127400c8127220e463c86990c9042e083c06e8088812318c404841278ca6211401c849d082606ac09380db23b603e404392c70236117c93f8199026a3fe43358fef1fe6119c3ac849b20022e442b641358ca6211401c849d082606ac1758167238d049e329812680ab009401c8081035601549888192812f126c04b405580f20b7c01280390052020420981ab00b604d406d80f908be49fc02a809d057200847fc8fef023606647f9849b031a0c7418c8b8a831b2e7418a8c82826b009404081ab00aa027417982f50379015603c82df058a00a402a8fb080f3009401c8029010206ac7ec818d1fc20b247d2809d036a194c335849d08ca117c23387590f2a041c00c8fd324fe2e442e181c9231e49dc04481cb02e204d403c41c988ce3f7422f809d0072194c24e841303560bcc8e381bd02ce03e4043910b0ada308c10641b5804a00a40c68fe105923e9404e8039010206ac0da8193945e036c07c807d18060bfc01081c10ec6064a03cc0791ef106d60128029031a3f841648fa5013a3f6433180390102104c0d5805b05e60bd4010845f08ce471c0de927f1faa3f74930816701f2442c08d8c231fb6083472b4199813a18748ad92b7090906360148fd9004a020420982e90356173422f8fd509163f5c10680971f2a015432981270a9a476c1c0825c824f211402d8413035606f410b820f0319025e6c8883b106a1eac425843f062e0c6425e40558b9a009401c8081035617a41b6805b238e0b4c26480db0a9a479400a863d01720a8c104402580524c2c2e680250102036c080824501fe44240938613082606ac232845f08ce49fc36f805505ba3cdc79980970ca6463c8e3838124c2456c0da856c812f173406d8613035618f40cc800705fd015693f85cd01b6184c20981ab1fb23f4c02a8653231e471c1c0926122b608342b640559faa173430981ab0c7a1c640cc8f9505fe189402a85e10cb6102436a8483012e19b47f188370b8e1e920ccc41305ea17a4078c15d22f503b698383f107e62c22012c029004a0b7479b930b0b9a049c3098081082606ac0768f3108ca115c2308ebb1e6649fc79d80f301e2194c33485f7063e098c132822d1e823ce47958507021e394c3f4885906fe200c34282e50786360a078cf3b1e6e1734243863d1e6a32dc24d81991e7903b6014802505ba4c2c2e681270c26020420981ab01da3aec0158a2f0ca619a42fb831f0cda098c132822d1e823ce479585c7021e4a4c412882b020a224417283ed0d2d03b6014930b0b9a049c3098081082606ac51786530cd217dc0488381063e45a4179805b057e08b436580110626481c04440d18826175426c81cd0c7900960148f2f1fb203c40128f952616020417480d11d9e013c14a827b252e3f4c3d68457090e1e6c7ea820d1a610346014930b024e184c040802501223e5479782e908be11947ea8fd3118a10fc3f5882d087502462e681ab0ca6434c33482f924a1009601480d11d9e0b540148fd91e5e0094076930b024e184c2e681ab0bd20c7c0408fd524fe014404880730f5a1ec43cd8831105e025c2cd8593252a3f4c2438fd7041a3a7204bcfd5088e11142828097041902460148fd500a21074797802501da4c2c09386130b9a06ac2f4831f01020bd42098319053e3efc31681c9045a09941458fb71fb6025c129810f1fae083404884bd10961e7a16ac0291fb23cbc0688ecf004a03b422b845b1fa63f7416a84991fbe0b5e2bf84bb243e10ba16ac0292616049c30985cd035617a418f808105ea) (ReplayFast.packedGroup 6 0x19a424680090bee1614131822d06f10e1e1788a9b16f602fc2ad81ab000219ac595878d0ace05cc03e83868acf2dec2ad82f100020304335878d080617f42fb81ab1b560b541e685b306f21ad421b8156819b02fc05c80cc837706ec8d44417828a105a2abc26304ca13fa094c2a1013a185c15840af85560b6c09480ae8aab162c1ce4539885247ac3324173888e09440b982b882af0de435186b1091e0c7c2018c5502ad14c61a583610245131e113840286b31da43ad86fa8243048441e4131881e04bc098835883bb02fc1b38386821709ec17290a32002412c263810b03b90b9616d8fbb20063ffc085867118da1d1c1724507a4f6029491380d702590f961f28f6e8a0b223c7fa44f78aca2cea271c2e30c7905fe64d8ae702fe1f2c43c9115167d0aee30d82ba84a3094481382c31f9d094616d825089b300e499a835a860f49842b543018c7618cc163412b82560c1c180893a870f02e40608021080607041c342bb87a20aea268c3e10805131629f87168977003c99a83a889330bc43cb812e890713341f04447932e0b6c99c44458f1a10ec39a81ea887f000450f8df3057110ee32982e90256104c317878d0c6a1cd417dc2c7025d084e3148315062e298202fc41305f60bf402f8212885f017c1444429800e100a1e7c33d07c1001614082e90256104c1e682b3079e059c0024029802e00a21aec413025e1b4417042558ca6104c00083c1117e3c5c12a803d14c60bfc8c7820f06b9108e20183cd07d910861cf834b074110761e79312882b00041f18415062a326459f8ca115b63ee464d441580020f8c20a83f084930ef41c88797049204b220acaa5175e2c147dc8bb487ef0ba40958413025e0bfc16385f105110fce2b28d2887e314e45c943ed8776481a109c21305110fae2c2878705110f9616c8ffe87bf48fc952413d895204f466342c99f8e3f0c24d8fc481ab0b6c16480d51f4d0f761958584872f048c010438786760f821b6c34b07c10d9e30783598e1e0c7a014c00f00510d1e29786cd063d0cc61b78aea865f286452d8a73118629da195c4d509b6151a188ca710abe29da17cc2650a010bbe5a78cd111863352175c34707c21c4c18f42e188260cac897412982523b1c0bb8f1a85bf3c7c75c81771d810b7615b831e85af3c7c75e42d5879e079420142d384ca048a163c6cf0d960c7a162cfbd05c23caa15ccc3523750a8e30c812e84f73e3c16d8f7c84d341c416d8fca848f0c449ad422785d204ac1e682b50ade0de210ad00d1e3a0b847bf420d9ea20b647e341e785d204ac17982b30429078616882fa839b25cc79d82c71f5d072620982fd031602961e780a51b0506d6132831e831f1cd439c812e831b195c2048349057d0616003921682bb0844111810281fb0b8c31e8091800e04d203ccb3f07d631aa02ac185031e04b2000c00100aa174c3f1830a80ab0004899804525be01540ae80fd145e1804869821d0122063403c840b117e0e7c0c9c75921e1063602a800102ba03f4517809121a6085c8838049069a2cac1ee931281fb06ac06d82ff1d6610241348011007a486407e84d082bb44b4000404fa0163bcc82b9051209a013c0798a34815f3e14780817520e1020617f84af043a02848fe82be80ab000413580030102174c8c685e904d20124020800f00220a1c51780af00aa05740c98f4882bb174c0d5815d031a1b2c00a4055839600042f485d304d2003c1438045004600448c6837f0082012496f826b00060d9c1a68139031a01540e482e11f0e41cc8418389208906360d5815d0266472c2038d82815f00042e98041031a3d242f48269001e0a1c024918d010228bc0578193965643c43ac87f7262502be0008081145e06342e98269008a008c8c6837f008201241b3834d032602bc0e482e11f0e41cc84181b5208907267908f571eca3d2c0dad30117be4a4a0c9c1ab0f1a10a439f418d800217a42e98269008a4634040826b000606ac51786670cd203c40c6837704c616120c6c1ab0002174c0408a2f0bd219a4134800f050e0044020804904d6000c09c813305c6101c2509265090a124202ac2df05ba3b0c7b48f731e4a01547a6415d8356085c107814903d904e62f8898c80f301e416f82dd1ea904d60ae863c825305e40b98f8e824f3bac0b98f8081e309ac001822d072e031e171831e8103156c00040799e9e0b8482b405580560e22021c289092a059c096402980321272012c217041e07c2000c025010206ac0008653108a01548c7807900861234062866b1c3a47a422b84610eb22e44039802880f3015403c8055010202440004055810200940008055091a03c417980430ca621140d5866b1c3a115c23087590f2a10dc5c8802900e647dc03240298052400416f8fdc80e701cc18d831717262e5c28f8b8e80e71634063831505dd01560008073010203c42f485fd004a194c422866100aa00a459581271d9e3f847e98fd901e600ac8a28827109212f425f84990252083422d8fdd0afe3f7a093c0730bd200a416f8ff900aa3b640798fe9005600040408653165617f40788025108a049c24781298c3a12140cc8553025102be0768315062e02ba094c61d22b606645fa83dc81e300a41f2812881ab3dd47d983891f41025e0c683f307e22d42039c02500020204329884500aa104c0d585e90cd2)) (q (ReplayFast.packedGroup 6 0x3ec09c80bd0203104c15082f3025e07fc3c68c2f05aa09f207dc0050992000418580af06960f04869821d03260e82057c2f1225a001400080cd082621146f980e1015e035a070c87f09b1035e06b831b062e2a7a06bc00514160c5450240cd800a0c2a05ec447202605d421f40b79d9a0b6c780409184c60be203dc66b0f1a100c16a83cd02ad010e250855d0a1e04ba004c36d080500160008009025600142e6804316f6104c2a6847f0c7a1ce439a824f01f9010e2e6917b0c4900160048005008601ec96f845f216a119c04388431ee201dc0b44043801200142408091048a021c07d80db0085024600482f1000a01ec96f845f08ce3dc404880db05fe44242f4830722d102460048b7a80f7001407f4009800a0004004841301b6433c8c7865300f617342a680ff02020e042228241080501ee0048e1d000a2f24004918f0bd2194c96391db219e036c00280010bfa03fc4218b2b0cd61f8c080825508be119c04187590f1a09047b892610806019419a82b505660e7418f849d06c6135434540098c0200145e48005001203fc2e687e308ce4b1403d81cd15360b3c5be407b800a03fc035884309da173400082590576141c309813304520b1c24f8a9b16fa2de445f81d701990026300800517920022021c245000a000407d8b99143e0d7c1b5840a80130bc400280ff108619ac96f80710eb2035c1cf88bf1e2d0016002800926622dea004c0052662045c002824500120004021841301b6476c13e82d50f1a43c2021c60105e2149c06080010806103c00483610356001412280bf017201ec1a281c1025a03dc2a5853d1f69001602185cd000a03842a680010c7a1ce42098735049e45ac86780908087000400480e10086042c00280b7000e02f20b4c169062a0c64261416983aa0fc205ec41323ca0a840d840b785e212048f288450b39010e86780db0826090405b81e5017a010c17f83d31d660632085c00501c2002400084030696071c37b83bd021647941e9876303d6120a085c0010012038400281c7077a1be4374840307860d841a58363017202fc8678413074644b415082b503623acc20482f5216a05a408583150632314c6518c9b19262b6c0ac852102fe01ac479410b87e207540854169a4d605a434341d583aa0c745d541d5953e14845c741c781b6104c1788625078247941c982a105aa0924097400581c2433c20980090002476c32982a1036200142e6854d02660b1c1e0400581c2104c00486530002476c15081b1231e18b42f4809d258e433c89680bf018243c41e0878d06c60d2c1b0927908060b5401083c3056a001429880f90bfa0c7c26a832b09b60194085827b05ca3c6c14d900083331c4c3878542831301f490240e181c22dea094c36702620e3c1f040e181c2045e93e8009000206ac1a5818881c32cac08b80090002180417880d70cd60d2c2f491f5149a1e34266824109a1035e54d800105e20384335834b16f21dd43ac823701ad045e15e8fb5086e123a06bca9b16fa0f041d1800119220e8406690a11649028e8d480d901ae105c205400980124cc406080a30b9a002408b91e523b6061208bc009014615342e68001013a360c08b83ff0c79045e00080a3013a360c1e682a1001215342e680db082606ac89683e3231e4b1c32986690c0217dc099826b07020fdc00a86b7093e0b1c24687a100ce19e413288bf091618e423492b70a3a0de40928117062a04a414d8ef51dde3bec77b82711dfd04a67e48fc51f9a0b242a48c7e822f2b9c08b8093154e2c1c5dc8bad07e62eca08bcb93153e2e044738b96814700240d580a3007203e422f807d08ca119c93f811723ca0f4c75982f10cb610248cf8288822f036c20981ab013a008408d81988147133400481ab0002028c8f287631d6610241e78428814702e405f8b250012104c0d5912d0002028c2f48617022e04a41ab81dd08d210dc0ea9049188e00640e3828883bb42e403386c708190756150918b098d045e05c80a30c2e17a400082a1017e002484981d5082606ac30184810b4a174415f81dd044e094493c8021022e09a422d927f0333066424742698bd2180c2e885cf015611a409f91ed082a13e47c14251851242e4369801908d214ac0a8422787fe12620eec0010172075424082bf079a028c2f486030b9e44b41bc40a380020a8405f81d50012036c0d582ff180618943b4875b1d66196c32b8409079a0774198853b01450776000800901b6300c17f865b03aa1894896822683ab0024000918f0bee0754007803903760a220eac001001243c43c6840323b60a842fb918f225a075407c800522d107562fe85f70356476c00090f10f1a100c15a831f079a1d6430092c7231e06ec59290b9117e07541bc868b066213bc275846883ab19f4351851b0a8e019413440438bd20ea402141bba1e22c943ac878d0aa90336066831512fd03365bb8303171d00260d580bf01720024066813700f701ec0dd40cd80122dec0d5800106aa033493e8189818218e420185cd0bee07741b3807d090503365bd860115360024000835516f6156c1788b7d0cd603843ac8b790a4a17dc1cd88bf04a209a415e8461091d00265bd80b9018202fc2ad81ab015600041c38245068a03340d180f700f614e42328009031207040ea8402870f2dec3008b7b0ab606ac05582f1070e) (q (ReplayFast.packedGroup 6 0x17dc309831f04ca08b405b812301920d7c1d186010a82010c0d08061047e115c3ff8073077602bc1ff8437021503262098085032e090c13e40618bee104c33386690b9a11a40258243095e01840338139020103160138669019a104c33381ab0b9a17dc309831f04c608b403283791c3244cc205871d001e43dc8694065819a104c02180270b9a00140d58001018a119430085f708c2115c06b804901c2045c1e0861308760b1c9308133086e128497b8065042646bc18883e4818b033402180270cce19a42e681ab000218042fb80d7018a472c8838217043a038c87b80f10876041c08b84670096090c1758123080603241ee4117819a472c107860102ae010c00281cd0b2214941094107835603348e580e3220e009c2fb821d00020d7c1f540c58c0217dc06684130086009c33386690b9a06ac00080a50c260c7c116826304ca0314083846700960de405b83c10a6249e401080a90921041e06280270cd203342098667000a06ac2e685f70c260c7c131822d0c02041c01480890022360c09882c707820de2083c0c50356009c2e685f70c260c7c06b8601019a104c02186670cd211a407080b70782134c1c981f7020304c493240e185560b6406ac2df05ad03160138669019a104c33381ab0b9a17dc309831f04ca000405280432266003c008927107ee039c16040438002001401385cd0cd2199c06680c501c221146f9804301aa472c883810101c605ca06ac001000a009c2e686690cce033406280e1008614f423388451be614743098d8301aa0e8c31c83fd02150356150810101aa0fdc00781e8818b21148f4858f018a083c318800f23960a841fb40e18086000400280cd0826116c2fb8601004e199c4228df3091a19a42e681ab020e472c10e811705c60c7c04880e0822f00140d580cd0002009c2e686690cce010c2098845091a37cc30085f7020e441c8e580e309ea43da083c61305420c7c29780fb8122151a070c28b0a8d01862fb86670b9a00540fb90d28087009c3338669000a06ac000830b082621146f9804301f602dc2fb8061007201fc99a80210b0a08b416940618bee199c4228df301f602dc24684130b9a06ac0d08469041e00548e590d30b6607dc24583848087009c002866706162114246841300024bdc33485cd035630bc07081070c0217dc23483c100c218e48e491cb220e076c245821706ba07dc02181290c1e1c5a083c001000a009c333830b108a104c07080d725ee30bc6f9848d042644b433485cd03560aac16186010bee11a40ab852500c2049c81240618826029430982a100c20c7c1fb852f225d009e0028027145d0356080819f04ce0bfa05bc21d0c5a0bfa013c601000a0c2c329841301aa009c0008117016e06740ca812b143e085423082470096041c179841d0315041e002830b035612bc08380d5004e05c4000836317b60c12095c117004e02dc0cd80050616104c0008175000a0c2c32980b70cd61e3422d8373004e14f42fe85f708c2150408b851d0746441c002830b035602f4085c005003e0c5418b8a5a816f045c002830b0826035401381ab0002042c50f8f710a8201cc05b82f302d205dc095847503c60b9a0bbc00521e20c2a095c7590f1a25f421190b8816f059432990d3041e037c05b8361034102de22f8085016e2e42085c117000a0c2c2098027000217dc2fe812b021605d625d8173877643da085c653041e08fc8e590c9001e19ac87b8139021504ae32988451be606ac869910702be083c10e81a108ca02f493b4117800a0c2c06a80270002045c78b812b08ce14f48668b31053e03cc514412b81aa000400280270616045c78b81571ee204ac36b83050a8201cc0b4836f034905a622f9261238d055e00285990b1904ae0008005004e035418581171ee206ac869820f043a037c07181a70346117c25487ff0a8201ca08bc653035621146f980fb0202472c86985e9037a087c0cf916503d2003c87b866b0eb2042e3c684228203119c20540fb8a1a00e40d240d5804e00140008a2f25be0d7c1b5835308160c2c32990d3231a481c05bc7590cd502be15f92510bd21a12013c005099218040138001016e035423390cd01f60d8c1e0830506c20d2c1bf8215214e1184598824701e64a4c05788250536041498082c481f7009c05b80d508ce433478b829f166203cc05740d5816e033400284c90ca6035c01380011ee2035478b83c106c208540ba90cd08be19ac930879500e5035605b80cd000a132432980d7004e22fc0bc817724f243342ed8214816f009c0248496815f00140658a28804f009c002807b8c021322013c005015e119c178912d00020c2c26488451be601ec1b183c1069611842fb8b2b0cd61d643c680b70202472c22382b9042e009c00481cb01aa03ec0e580c308d6041c1f740fba06e0b0c7f440b7a4e6434a03dc001000a0bc418588451be6104c06b84c9015e119c89681ab02e611842fb85fd0cd61e543c68c2f05aa42a403d82f321ee04b41ca816f02ce151c06181ab02ad01ee00284c905e202bc33587590616116c1b985fd0bee11840008467225a21146f980d702e606ac869821d073e22fc05b847301e601ec05ec8450186123c257861d090a151462a407b8cd61e343ca851d035601ec19740af815e0bc4896800500020c2c26480d70782104c422927901c2) (ReplayFast.packedGroup 6 0x5cc2fb85fd0182133400c91db04fe00840268071091d01368ed8b25099a00041f181bb08060ad4298831f09ba13540e4813317f5006605780930c0200bc2ad80ff017202fc02980010256056c2fb85fd0182133407490af23e64b6400c90af08d22cac3358661019a0544047848f25ba01320a8c52b055a054413c8ce4809b151c094860508f205ac560804d21662c7c5f8404d82e6078c026416ba546064c0f78b7f1fa63f647d28fdf2166170c34984be825311b418f40cd88060cd41f082bd091d02be0498601005e156c07f80b9017e014c000812b02b605cc2fb85fd01821334208866101d219a42c2848b083e1b2c131826503ee10d409882ad04ba100c67291db024a05ac0668ac1015e0632066c0cd053604a20b5c173009a02bc0e3415b8bee03fc05f80b9164a134c479845b02d6161401084e7066e0e82095c94d12d6259c4af80cf039d014e000851d00a604ac357926108a20f6c8744071a2b60d0c62a402f805e024c0ad807101b6476c12b84650822117c96c849701f21064166812d0386308c247415b805e01c48ed85e904ae119404985cd0cd215341638131022f09747c440af966a06f40d681c0805f4b7c232806b012601f4041846708be49840e884e7005e03e407b80b90356045a017c60100024b141a0899508f6139c8c7809310864b5c2498421074202bc8ad834f005e08040ad41d18cd2024c041807d0bfa074407c80f7006202e40d582c7022d0746334846725be000430092c50126117c9308341132a17dc2fe806b1086134c018858512aa25840e8895915ae43420adc34115ce2b0459a81e3155e2fc40ad8be683932f9488d8bfa838f446c793419f932a11ea049d2c70c02024c0008aaf17962fbc5f588e7052a0dc208fc001023d024e30080930f1a0bc413941498c720012049d2c703ba071c0ea8ae7000218041e081d703ce463c135918d238e07a40f5852b0126067c0e481c111ce1ae40d68b0d03a621b2049d11b0292024c2b28c1a83d72ffc0f5819f11ce1f720f5cbff03f62f320f4cefd05363f2a0f3c1dd038e18040ea800103c70c245bf8bc7019e2c2a0eec1c70c02000428e83410d5e078c18481dd178d078e86780db231e42e481d85fd0bee00540e6d32909ce14620e3c60103aa00040e381cc83bb149455441d787620e9455541d58c9e00042948bc0839b000455a8c1317a2080c135826d231e2f0a0e4cb1d07ea306a0e3cf6b1829070658a83f5181106f65568a84833f2aec1fa8a84832f2dac122851d0a3e2d8c5b08147257d064e76789a91e05024e117809314222f3a0c6c4f717e104e65ff813917f5062e000851d0a4a4b145b34177800605dc14b828f19e5060e69e8bef074a2f520bfc5c31116189a0bcd05f13523f3a0bbc00319fe0a446bf4175907a3b9c1568355080614fc272417382e62fbc1d88ab882e70ecc1db8aae81c71254071416996ba2a641d38b5882cf3f2c4d4905a82af0a741478ee482932c745088b0c8273147c5fb4133a1663002095c0010a3a4b141a0404d86822fac5f38bef009a2aba066cfa51fb23f540668fd682533c147848f07019a3ba2093c21909bd023e19a808e822f10440b38021025a04741d0410b866a0fb2039c40307c2096c0394107898a100a080c2ef1915017623f805c80e7002403940eb873e0d341d040e38856100a066c49b097a10e454040c9848a03161e28a4c815f0cd41d040818bca1b4a039c245082e4602032c589152d0156131822d06f5012e317863507060bea002c78d01d500060028001145d010e2308490804f16fc6f94001804e199c33485cd03560004066804b0bee0d8402191cb220e085c10e80e321ee10ec078839d0ec20f840a484028087009c066841300020294025808100aa010c1fc818280ab0334025841307f20152021c0050c0202042a080270cce19a40668413035617342fb8613063e000411680d70d0a49c42978073015e084c032804b06d6010c2348505235e011c1f280c90b02079c06240d7858e481a062c0270cd203342098667000a06ac2e685f70c260c7c132860102ae00041f180af018a4adc5088a5f0ac2285a064c1e121a60acc10784268103012c06680270cce001404080290bb502060138613000202942fb80430cce19a42e681ab0102147423080c901ae0b1c0988f8881af09ac06b860102ae0004025836b024a03342098043117e43dc10691570752031411480e182b226fc94d40c98096147406b80270cd203342098667000a06ac2e685f7063e18040ab800106d6049402183e303c20d9c098852f0d6e0b1c13788bf041a455c52e9033042614dc52d408181ae000400281ab004e033403286690826199c2e685f70c260c7c13280a50c02055c025836b00860f8c234804725ee084c2928237235e0f94040826b11ce031493c843b041210b421b8310818b0014510831514a1020630981ab03c202044798131117e289435b809280cb17342fb8613063e104c333866900ca019c17981f707ee0f4493240658826078486983670a5e0b82025c0cd00ca012c8e5910701c643dc1dd8061843a083c20584670345012e2fb8065019a104c02180270cce19a42e681ab00020294309831f045a0994062835f016e048c064806108c20724025824280c303340328001004e029406286690826199c00281ab0b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c02b803900d6020e07c80828037006c0fc406b800e015c0b880f702d211dc22f8467007201ac05a807d01720304010811b064e00045588bff17fa2c4c5b08bf7076e3cfa07bc21701ee0d6a0b8c41303f105a600380b501ee01f402b847708ce119401c80b90042044408d84fa82a300140fc811f04e904f63568152823336fc1d58bd481b3046406c4079966601e4449411582e21322017d0591f8e00bc974410d8c2a0a8a083c11f01d747940fc40d19f8e26a482c40a9996e132a047c41105f5016e02d8168810705440e4811f093a0e3201dc6c70f0e00ec0c540758d8e00b40c584a5215d016e0eb8bcb07562aba02cc37d0b160de2029c61b24e2014c15f403b88fa150a003c465092e001c02b85cd0bf2047c05a84ed03f206ac2a68134803b42344d48ff48037102417f40079c32001c04780570036007431281f925a6016c8b485ad00ea0dd41be81150e0a00ec1e4401d80ae16848b486248037001c0d5808f016a015c00d86a10c7618cc180831f15660a040fc401b80ae132a003c0b500ae001c90d84ca800f023c05a801b00ae18940fc811f03564b4c8f2801d22d217c400385a0803b015c00e854d00b60a044218787063e18ec3cb808300b2100c77381df056613842a34059821a016422e8174811f117c1e08411016a006c02b862503f2047c0d5805b07260e44231854d01b60a048f280d1221202a4672803b011d02a608f8361031e354c24c85a5020d023e24880a9027a008202cc10d23a2151a01ec17b0a8d006e02b805908ca070c45f801b1c3217342f1916b0bd209d442191790002023c4508261061a0efc9a7401b80ae45ac2f485cd0bc6072400d803d0381006e0e188bf00ae45ac2f4846500b2006c82d8fcb033e485200dc05722d617a42e685e300360e3417f820f24c61e9a00dc05722d617a42e685e3071a006c21882ff01d608748bc41c380ae45ac2f485e50b9a178c02c839f043a210c17b41c1818a0e32075c9af0386116202cc057078245ac2f285e900b2210c95a842101d60d441a781c080b3015c1e085cd22d617a42f284650bc601641c680b7256a0d4428187a68393004c8b741c7a15e17cc0ed41c3864a0f1a0e0cce50c49001e003818e820f0f4408340b580ae1322044c441182d01668ba815100760224091834f00b1018e05a806280eb18ec03a4015835600520dec00104bd06160028184806b00d41c441098f0604220c9c7830325031696684ae8147028c06241bb846244520d6c163077106860d58584805700ac103419788260aa20c9c5230e35063622792608317480c2064177895642ba02bc17708ca17dc300846700ae199c2e6866903561614018800503560f0420882c706720164044803b0aae06260008be516c20c8451f4177800a17dc02b86670cd238640d585850616104c0148263045a022401d837882b720f41408bf482a300448a340bd828e04e202bc15b02a2117c02b807f010a11942fe85f706e602f20a4ca3f06422f9205ec653000a06ac238823f05da211427380bd0292441a05ec2f3017905260a491c680e301c4249417382921c7416e4057800a054401c808900ae016c0b8d0d3061505ae0b98ee282b70014185415188ca125a0a4c3bb081902860508312811f11ec047413f85363c42099cf1305363fda096cef905363f1a095c45b027d048e901846e823b099428b40d9823a04b2062c003052a33fa051c29300050186117877d1985014e1ea837a80330994274400980a64552002c009000201844938005048a021c0514005801200043008ee3001200040628b59124e001400c40c58002002454c860116d603140308b5d046a00640ac81fd142222a445183e30f9a20140be8867024a0ca41bb86b116c1023e82d92e91f9500660048001011e00040048a990c022dac5ae83b5124e006427e40c9868e04ba030c1490c0200240008b6d001200045ae80610746021c2a08b2516ce065c4618b6125022bf2025c4110f1a012c335406182920182002c411000e1e342fb804b00090186004800100c2023e3ca90f316c101860008009011e0ef45b38b6d15322d740308b6a818b00240c5408f8c020f02030c0010012249c1d1852511862bf400cc10d16c1002600c808f001217a410f80c4808b087c0644009811e002400c804502ee18040b88001019a060c1bf8551048a2f248fb8061164a062413b803f084a0e62066c0931d9a0a547c94009811e006400485e90c5a03161358003048a133406240738f1a1d0a004c01907760064004912d17910026039918f001102be21b81388013023c1528b25003209145e48277165613340c485fd0a8218040008005017e0304004866b0eea06ac01081370342147429e853517f6078c0574009a3d600240d5802107b204dc19f837b0cfa048a057cbcb177e2fbc1e58be680e717dc00c808f235203648c780ff24fa0a94592824504ee133433486670b9a18e405f8631018202bc03984030356101a057c1ab063e008409b8054808b44b48998ad90089024e146829b05323b72022c0452301023e043801880a71d841a3402f8886112a00cc149023e4b1c2fb85fd005e03fc05f80b9018213342ad860101260004029812b003211842448437086a2fec099804d9e320a6c7ff4019815e2cac0498601005e156c07f80b9017e014c000812b02b6) (ReplayFast.packedGroup 6 0x100c207833d04c6009c08c8001147d009e8df802706f1007600e800b8c02002c000816a809f28b45128a330b0e288a005c00500ca013c33386690bee0684005806707c618dc3188059000a06ac1689227080e0994131808f0192151c038811900b603341b5850080e302746f992ac80cf001403282d1044a085c0e290d324f50196883830a80b728940778a2514622844510404f892e0164002912d019a139c027802b0f1a0f8c0008b67143a2dac5ae84fd0476284406180bb02462d62027d12d019a0014000804f16ba00ac3c6805b16da0fa45ad90ab0676030c18582430229018e0a6809080bf12cc5af405b81da13f202cc51d0011012e8bc831f093e0472023c299053e3b4a01fc653018900de2c4806515be0f9c56a4009807e00dc00480a925ee0022022c1831dd900fe0048601216a132201bc009003a1324011d09303f100763ca802a80373154112915a802b1944002809924a5002600580152352132430080090016454400d801d22c209140b1819703f10076264801b8012002c00a800523960c2a004c00b0012132412c8015034a48248b0803f013a0d12007c87b16b50026004800b034a0054002801d001e000400d401d84b200fc04e914f068a088200dcb6716d62d8c50e851f235d0026002800b034a4494108823f24aa006c2fe85f704b2184c3348667063e0994004401b82ca139c28c8457092d005610791c0801f002c0d292f10046002c0519151003617a4022807b0036003c2f4800b22a2028c02284c8801f005400d85e90146019c007801d08d20004057400f802a002c00d8067002e003c12b81a50002139c5c880bc802b006c00585e922a2028c02284c9003647cc87b800b0bd2087c0d3820f04ae06942fe865305fa005401b804709ce05ca00ac6530bd2095c334801501e21b2c903403780164544051801b0bd2011410f81a7041e06948f9865305fa018c2fe90f7047e095c595807109ce012c211401b801606949788092801b24945b3892915fa2db45ad86490375002e005801b001a00dc02c817100fa0d6407580370991016601b84c9006e002c8b585e70b9a178c89c801b00021e740b5846920ce012405a81ae806f180400580050036003400085f7006e01248df8469235e10f450e8a07148a29241db87811dfa023414a8a41003a404201bc01b0002008c0b581351df9006e01b80010016001400d85cd030a057403e80ea806f132400580010c0217dc333866906821abc7b680a3003a024c02492f10043155c0d0401d8b9a030402f80f6803703f4357400b80360004005801d0092115c0118927099203a40108161035e3c447fa909700a206f2010cb690ba201242f18177021a008200ec01d005b44b424b401d88d2002c00d800102ce008c4938b67153200dc00e80ff164a016c0168787055e019c857854324ca01d40d7803f15b900760118b69143a12dc00e40378002006c01b400b8036000400286010016012422b805900462d9c50e84b3235e2d7c328811a804707a401180d880b305ac8334023853e07a2005c5fd0bee18040028469006e44b489992f1004646bc50e8a0714922b7406a83b709263bf4005829505d242bc808403782d6059a015c11f0cd5002e77e907120b6229c2e1843300564094412800b22b6315408283c3067a19b4199904280433c447fa909d18de406a00dc037003617fc30087e30991006e01b801b000240bc7cf8093004247fa01dc4ad01ca47ca010c6ad0bf2019c22a90af2172472493286c7056605d40ef401b806e17fc2fc86010002008403b8083043a024c4938b612076006a010c0370d8a1e2c2ff85f90c02115c22884490112095c08980c101f203dc41e812102b6195c01084e5094204ec23c903d0926412402c40218d8a1ab42fc80f9024205bc089825708a2115c3c5813d00b2053c01d80b9004102260008093035e063c0684037812a00dc04a847700023db43578341012605dc07b84cf08d20d04228808901fe02fc058408981120c94088409580023db41a085f7012a012422b809324c2073204ac09508d1024e06680931d9102560008005022217f47b686af06820254896816b0233455c61f41118222291204ac44908a200140d586610002046487b832d02d618140bc817f025a3f0404a8ef48233128c08c80cc831f128c02d4175829e062a08ccc7b023205d455c407d82e20d6412c807c816b02d464a407d8c2601f20bbc5d122f502ce2f480b282eb0edc1d68acf141212cc564405f8ca606ac33481b50ca619a4307861305c61b4402f41718b9e1b9437586a709c5016602c90f68107020c07c40378092174c01b416d8bbe42ba05cc4f90922144405c824b04ed05a60bb919882c316543ce4157829e138209ac005143a03cc833411b8912129a088ca490a4a281a086cb67035e12dc3ce8a1c81fb45ac21b85e708d102d60ab80b481f342e4994807681ef43a485c85130a2a17c499440d985323b52060c3fb050642bc142816d250d02d60b08ed4810714cc930407d8b9a17e409a406b97ca0fd4589405789662f8a003c05702e206dc00380570072020c05a806b00fa1bac37285f90bfe015c2b780fd021a1194247407d816a01f400380f700d617e42ff912d007202e406080210222036408d837b06f21ba437b84f10806038c0cc82eb025e1a2c20491ea80d7)) (q (ReplayFast.packedGroup 6 0x45fe832316c102660008be480af015c51d40038006032204bc00304c9025600182628127000c1164091800604ba044c3210646292c0028c188073000c01c408390ce0424194868d0105021e1da8ac280d31594034406598aa019415e408386f601041bb403b8ca249fc01d4051883601448e9407d8ce246f2020c5d30082012403e849680ff1be400c407d8092156c008405d80ba293203bc151022901d61d780e080e3050c285406788c20062032c15f0be649fa026c065003100e615881b1001100c610e839d085d009e11f81ab03e207d48a9809b037200e42a740198cd2199c2e68005035618042fb80010c7200c401380110092119422b9261086e121c24681a125ee00640264027806217dc33486670b9a06ac0134031800a00c40048007238e0454057830a806318e400085f7000a180400186690cce17340d58011009200c42328457086e18c4243848d034200641328067009b04e48d78099009a2872018c5410781009e00480070062009a033c0670a25016e87b805b0165000e209800304d60544185406d8f1a1322035c0010291019600284610021018e99e852523c5004e002801280c309ac0af405d81b6015202cc52500de0edc7c6404380862c440028b1b06462bf202ac01d000e040a027c525046e08cc0be404b803a001c07f404380021b2457e403f97c612c45f6403da3722fb201bc01d000a2adc6088c17157e2fb201ac0950dc50076043801c80430014083401d848a001489081f8802b303c03540138026301c0098153002600541b08502802b0044009860107821044003846900424bdc125801502de007424b4015892e034c00a82ca8043008400880130c020f0420880070bfa17dc33084ff19ca0dec1c7833517ea181410d92f7000200dc376402180260d94281401383e60dfc0258013017606ac008853d000e14ac24785fb029a072c29b851d0cc20e8c2738b2b0bfa17dc896921100aa0d2c0f280430252181423c8001004200f401f832100ae00d201fcb6516ce157c5b64035800201d40368034804300040108089007e03cc0274055829a14041bd8071207a2fd2025c0110195004e2958011035601543ac87570eb617dc2fe81f300b244b400980d3091e027c0ab8501009601c4021824c809711342a98479025100de01b804a80b3004424b4055802200aa01bc9a902fe3f8401b8ed880973e5c768828d1dc1010e22d87a12292039c10e91f3084100fe044829b200a05fc7f34035835201d414d8f7b1ff622647f240219f16411c8478035213d004603d8010803718e426440118992047c00885f70cd2068413184130615004631c8011003601748e3834b0356001c042807f01c6061c00f85f70cd2199c0d08065244e028413283968037004400d801f8322001a00dc01100ba0f0404291c71c3200fc318837b067649441854017833a001a008c011035617dc3348667002e14d400d80930615005e33385f700220eec00f84692172005a00fc0110b9a17dc3348667077606ac0cd819500c2007c010804307fa0162021c1ab0086088c08a404380aa1b4c0634021832a0d7c021401f802217dc33486670a3a00842a083a30202007c000804a80c31734135809d231a0a240598003063e0ea4052805480430eec0f9814709ae008202bc05717d5012e5f28b1317f6033c6004043a37e01dc08a403d948629142af8a4a8023199c33485f7035600441a5803d003605ec1e0403d8cce19a42fb85cd035600f41e08631058e04c40b68016807b00441a583610cce19a42fb85cd035611a402183c1082218c40d082c7012200f2021c3610cce19a42e681ab04d60274001831f07820e4c098840323d203ea008c6670cd217dc2e681ab0022006c021845b0c6206341e04043835617dc33486670022006c0d090c50781006e2e6826b26660274001831f0096116c145401781060c2a008c0110bee06841e0809709a5004633386690bee17340d5826b0006027418f8265002204ac85c90af02d2071c047926507ae006a008c5cd0bee06ac3348667013a0c7c135800308d200448f480630a8d00462e685f7035619a4333809d063e09ac00193330746005c1b983c1011e09fc00883650086211492940438356173425086fd08d2187c021800100c1010e0d5853700fa092c0538042802306ac25080550bae46fc00884b8802f17dc0d5915f050e023c00b87a101a6128425c409d84d6000c30982e3072602ca04bc21d0229009e04b8026808f011c0964097812e035a01bc03700de027201ec3c103b200f2057c20f043a0fe40d140a983563a1a04bc25b01e101ae60a8c0b0ac62c62030cc0116262fe45f2806b0ac60182035c09700d5028e2798a3d148a12d45f9409d9882285452b83e7143500662d68127003102661888a72812b0a541468ed281270bfc1fc91fa81131b647874083a25e0bfa03ec15700a901de10b820f03d901d676989a91e1901c65a4837a80cf1d64033403d807a0f02033c7610ed2032202ec3bb000d016e00b8d82804f0b1c8fc400b801600140138137028a00fe01f830a804f002c20580050229004e0099186803b09dc929400b8016007401385cd0cce1e5400281ab0c62017402cc1e10615009e013800b003a173445f8795035618c4163880b073d009e2fb800b003a199c3ca800523d218e40d0912700ce) (ReplayFast.packedGroup 5 0x28ec5f58aaf00b201bc03182051da63c5477881810ce21c8407a803300fa02b40aa401f802a00341d184c90002020c0158795003e00b45f78a3b17d608ec33a802917cd00b60008321009e292411e8675148200a6296806a803f000400a800d074614d40174015823e0c2c00680b707461324000801900562cac0368795003e00545ae8b6d16ce01a402180250282114a012c3a316da2d74034804316d62a6404083c0802b007c0068041006a132400c84e7023e0c2c05b802d0a3242e4014802b0f2a000402386af2496115c2f4806d0bfa004c1b183690266005401280612395011e00f800d008200d4264801909ce047c18580b7005a101428c402d801a010400f8029006a132400c802b0f2a00041a084050002132400c802b0f2a0034020801f005247fc09c4029827e3fd200fc00d000e0eec000800d0746132400c802b0f2a139c08f830b016e117c28c802f003e1194014804121ee01dc01685090272004c1b18024805f2d7450e8b6b16ce2d8c11c8674805b0c2c08f802921ee01dc06f84c90032119493b8496801b1324185811f0002020c70e802d001a00a42328047008a43dc0174047801a001c04284c90bee17f4041830b09ce047c014846703561c74057818b063e0adc8e5400d805a1324041802b0f2a01b459584e70616387433080010012011c28e8b5d16d62d9c1538879114a07f45ac800d02d601ca006c10b035a0032016c083009200b2041c04d0991020655f9211263901ce03992110dd901363008005061606ac02640519186013a026c669003218dc318811f0002119c026846108b602042fb81a1012a025c0498083011e0b1c06b8407006205ac8e58ef920b2418483590652082097415f8f670b8e043c129808b00a1020e022918d01a102060048461001500ee00c804d007501ce98e8b0e80c3140c27d80dd091d013e522832116cd000e50387810a4a473c51d809d1496013c521870906fe149436a82370356207443c8087054e047c1f1806100e61e34317863501221d0400186790101013e51d804f013a292c29282370ac2010c0418879054e01843c686390055020e1d781590f96201c452817d024a1004041404f875e0564292911b2326013c1f18879024a027a04ec3af0a4a230c51f8043029a0274521855f2236464c1f18879013f201c4528082813b0ebc29288c3008628fc0df809f0ab248bc04e84c114820f7c8c9409f8a4a08dc38a8a3907d2284204ec5251186010c0df8559245e13045208193254a1c94435886080c315f41c680a300c2239a04dc00116ce30441918bea812b173c04a831e8077116c230803b08ce002a04cc099000a))) (q (q (ReplayFast.packedGroup 4 0x447c02081f900420bcc08f83c121260e4c0068797012200440298ce1108a0acc98184028023047c001801d000e00241e0800503f249e40d5804b108a055c04c400d8006001400e800700120f04240802100170074003804b099a21ec89d400389920c2c0d5811f0002003403d800b0056139c595806d0f2a005402b804f002228745258a490766062421b8019002e010c06580c3108a004c0018a3724f2125490880a91472290c2af8586802714f40388143004e0d8c0094019800228741d9851d0a3e14945208a0724d2252c288927508be1304521814b0366010a00ac4c90bfa0c2c93f91c90956117c22b845b00ca00240c486a300250046000832100bd002e26480150022002a00ac0670991002e334801b0992047c00c851d217601ec006830b035600043188461007617dc23381a10016024c00a8057003e005c0218025058e04c401881172395009608f834900b5007e0b5871d0089005e000804f11862db400080510111005629b8188801b1324185800d002a01fc70e401589920c2c00a804d21e1005600f800d099200043ab806d0f2a00540128b66802b007c26487950cd201b43ba800d07820dfc00a80170a3a01041d18001006a0e2c01483210112013c5038a4900d24cbc031804300d60f8c346814d19c100a65f78bf1129e) (ReplayFast.packedGroup 3 0x3ee42d1861d086a3032007c003000a0034000801503f205440088281001e00dc02e8017800200141058241007a21ec03c400f802a0044001800d000200740b580090a3a005c587800116ba000c002800d003a001c0fc92f5099a010c37683e7001d005e0098003000a0054006809b046e000400e816b00120c8c33a8be70a56026200ac003003a00140008aaf15320c8c55b401180060014006809b02a209ac000801100261ef498d401380024baa008c00117a60c3c60b400d80060074003800500450026001801d000e00840d5811f001200e430d800d033244ea006c04b000500260018005003a001c00481510bd2)) (q (ReplayFast.packedGroup 2 0xc8c5ac81af0d7a1bb2005c00100060074003800503f24bd4021800d0136005411b80090a3a05441358bed16d2305c3c1800b17a608ac101807510f2074c8c9400b80060014000800d013600740b580090a3a001c0fc92f500862fb44618c19182e005402580ab099a054401082f300aa06ac14080170016) (q (ReplayFast.packedGroup 1 0x5ac006809b001e002c3c28013000e00fc93f886f087a02345f3400780060014006809b001600540a8826b0026239c000801d000e07e400792f5099a) (ReplayFast.packedGroup 0 0xc00080090a760262000c015000600140fc801d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29983 : (runProg 6 (evenMask 217) (s29983,get4 s29983 0) p29983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h42 h84 h86 h88 h90 h96 h100 h102 h104 h110 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,Z7285,(R u1 Z3 1)⟩,⟨(R u15 Z731 15),Z4728,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u90 Z1545 90),(R (R Z5402 u42 42) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u116 (R u100 Z2690 100) 116),Z6428,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩⟩,⟨⟨Z178,Z3764,(R Z7728 u110 110),Z178⟩,⟨Z961,Z4899,Z961,Z961⟩,⟨Z1912,(R Z5728 u96 96),Z1912,Z1912⟩,⟨(R u113 Z2952 113),(R Z6616 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4108,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1183 24),(R (R Z5062 u84 84) u96 96),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R Z2187 u110 110),Z5984,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u63 Z3128 63),Z6827,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z591,Z4356,Z591,Z591⟩,⟨Z1343,(R (R Z5236 u84 84) u96 96),Z1343,Z1343⟩,⟨Z2469,Z6188,Z2469,Z2469⟩,⟨(R u63 Z3270 63),Z7077,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,Z7423,(R u65 Z34 65)⟩,⟨(R u79 Z753 79),(R Z4771 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5443 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2755,(R Z6480 u110 110),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R Z7832 u104 104),(R u65 Z232 65)⟩,⟨Z1023,(R Z4931 u84 84),Z1023,Z1023⟩,⟨Z2001,(R Z5750 u96 96),Z2001,Z2001⟩,⟨(R u90 Z2998 90),(R Z6675 u110 110),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4184,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u24 Z1199 24),Z5090,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2249,Z6030,Z2249,Z2249⟩,⟨Z3194,Z6890,Z3194,Z3194⟩⟩,⟨⟨Z613,Z4508,Z613,Z613⟩,⟨Z1393,(R (R Z5294 u42 42) u84 84),Z1393,Z1393⟩,⟨(R u113 Z2525 113),(R Z6218 u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3323,Z7189,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R Z7571 u104 104),(R u65 Z67 65)⟩,⟨(R u79 Z786 79),(R Z4793 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1786 u36 36),Z5497,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2814 63),(R Z6520 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3883,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1075,Z4960,Z1075,Z1075⟩,⟨Z2083,Z5833,Z2083,Z2083⟩,⟨(R u127 Z3045 127),Z6726,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4254 u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1273,(R Z5146 u96 96),Z1273,Z1273⟩,⟨(R u100 Z2286 100),Z6099,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R Z3226 u110 110),Z6916,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4552 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5320 u42 42) u86 86),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u49 Z2546 49),Z6256,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3413,Z7228,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,(R Z7653 u104 104),(R u65 Z127 65)⟩,⟨(R Z886 u26 26),(R Z4855 u96 96),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5638,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2859,Z6564,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),Z4044,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1092 24),Z5030,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2131,Z5860,Z2131,Z2131⟩,⟨(R Z3096 u52 52),Z6769,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4300 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1326 90),(R (R (R Z5201 u42 42) u84 84) u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2352,(R Z6144 u104 104),Z2352,Z2352⟩,⟨(R u127 Z3253 127),(R Z6988 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z702,(R Z4672 u42 42),Z702,Z702⟩,⟨Z1499,(R Z5362 u86 86),Z1499,Z1499⟩,⟨(R u49 Z2610 49),Z6304,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3493,Z7246,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3578,Z7296,(R u1 Z9 1)⟩,⟨(R u15 Z741 15),Z4738,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5407 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2707 49),Z6448,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3810,(R Z7741 u104 104),(R Z188 u84 84)⟩,⟨(R Z967 u84 84),Z4909,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1957 102),(R (R Z5735 u42 42) u96 96),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2958 113),(R Z6632 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4126 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1187 24),(R Z5072 u84 84),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2212,Z5996,Z2212,Z2212⟩,⟨(R u127 Z3153 127),(R Z6832 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z600,(R Z4428 u96 96),Z600,Z600⟩,⟨Z1366,(R Z5255 u84 84),Z1366,Z1366⟩,⟨Z2479,Z6195,Z2479,Z2479⟩,⟨(R u63 Z3274 63),(R Z7153 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,Z7434,(R u1 Z38 1)⟩,⟨Z758,(R (R Z4777 u42 42) u84 84),Z758,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5457 u42 42) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2777 u38 38),Z6490,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3863,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1037,(R Z4937 u86 86),Z1037,Z1037⟩,⟨(R Z2025 u104 104),(R Z5818 u42 42),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3005,Z6686,Z3005,Z3005⟩⟩,⟨⟨Z470,(R (R Z4191 u84 84) u86 86),Z470,Z470⟩,⟨Z1235,(R Z5120 u42 42),Z1235,Z1235⟩,⟨Z2269,Z6042,Z2269,Z2269⟩,⟨Z3198,Z6902,Z3198,Z3198⟩⟩,⟨⟨Z617,(R (R Z4527 u42 42) u96 96),Z617,Z617⟩,⟨Z1401,(R Z5299 u84 84),Z1401,Z1401⟩,⟨(R u113 Z2529 113),Z6228,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3327,Z7193,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R Z7616 u104 104),(R u65 Z71 65)⟩,⟨(R u79 Z793 79),(R Z4797 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1796 100),Z5505,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2824 63),Z6532,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3958,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1080 24),Z4983,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2108 u42 42),(R Z5843 u42 42),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3056 127),Z6748,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4266 u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1287,(R Z5173 u42 42),Z1287,Z1287⟩,⟨Z2300,Z6106,Z2300,Z2300⟩,⟨(R u63 Z3233 63),Z6944,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4628,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1470,(R Z5326 u86 86),Z1470,Z1470⟩,⟨(R u49 Z2550 49),(R Z6266 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3432,Z7232,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,Z3737,(R Z7671 u104 104),Z139⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4876 u42 42),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5659 u96 96),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u116 Z2896 116),Z6580,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z353,(R Z4058 u86 86),Z353,Z353⟩,⟨Z1129,(R Z5037 u42 42),Z1129,Z1129⟩,⟨Z2165,Z5906,Z2165,Z2165⟩,⟨(R u116 Z3106 116),Z6782,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4308 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1330 90),(R (R Z5205 u84 84) u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6156 u110 110),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3257 127),Z6999,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z711,Z4680,Z711,Z711⟩,⟨Z1504,(R (R Z5368 u86 86) u96 96),Z1504,Z1504⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6312,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3500,Z7255,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,Z7338,(R u65 Z20 65)⟩,⟨(R u79 Z745 79),Z4749,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5412 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2732 113),Z6456,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3823,(R Z7752 u104 104),(R u1 Z201 1)⟩,⟨Z973,Z4916,Z973,Z973⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z5739 u96 96),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨Z2976,(R Z6652 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z434 65),Z4144,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1191 24),(R (R Z5077 u86 86) u96 96),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2230,Z6010,Z2230,Z2230⟩,⟨(R u127 Z3164 127),(R Z6864 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z605,Z4460,Z605,Z605⟩,⟨Z1375,(R (R Z5263 u84 84) u96 96),Z1375,Z1375⟩,⟨(R Z2505 u104 104),Z6202,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3295 127),Z7173,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z7439,(R u1 Z42 1)⟩,⟨(R u15 Z762 15),(R Z4782 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5461 u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u102 Z2782 102),Z6500,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3873,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1048,(R (R Z4945 u42 42) u86 86),Z1048,Z1048⟩,⟨Z2038,Z5823,Z2038,Z2038⟩,⟨(R u90 Z3010 90),(R Z6700 u110 110),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4210 u84 84) u96 96),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1259 u26 26),Z5134,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2275,Z6062,Z2275,Z2275⟩,⟨Z3203,Z6907,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z621 15),(R Z4536 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1411,(R Z5307 u84 84),Z1411,Z1411⟩,⟨(R u113 Z2533 113),Z6234,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,Z7200,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,(R Z7636 u104 104),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4827 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1800 100),(R (R Z5601 u42 42) u96 96),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2840 127),Z6548,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z3986 u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1084,Z4989,Z1084,Z1084⟩,⟨Z2115,(R Z5848 u42 42),Z2115,Z2115⟩,⟨(R u127 Z3063 127),Z6754,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z507,(R (R Z4272 u86 86) u96 96),Z507,Z507⟩,⟨(R u90 Z1318 90),(R Z5177 u42 42),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2319,Z6120,Z2319,Z2319⟩,⟨(R u63 Z3241 63),(R Z6975 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z689,Z4648,Z689,Z689⟩,⟨Z1482,(R Z5348 u86 86),Z1482,Z1482⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6274,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3456,Z7237,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3746,Z7680,(R Z163 u36 36)⟩,⟨Z926,(R Z4884 u42 42),Z926,Z926⟩,⟨(R Z1894 u38 38),(R Z5689 u42 42),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2921 49),(R Z6588 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4078 u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1155,Z5044,Z1155,Z1155⟩,⟨Z2172,Z5960,Z2172,Z2172⟩,⟨(R u116 Z3112 116),(R Z6811 u104 104),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z565,(R Z4326 u96 96),Z565,Z565⟩,⟨(R u90 Z1334 90),(R (R Z5211 u84 84) u96 96),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6168,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),Z7029,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z720 u110 110),Z4694,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1514,(R (R Z5372 u86 86) u96 96),Z1514,Z1514⟩,⟨(R u113 Z2635 113),(R Z6336 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,Z7267,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,Z7351,(R u65 Z25 65)⟩,⟨(R u79 Z749 79),(R Z4761 u42 42),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1659,(R Z5416 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2743 113),Z6470,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3845,(R Z7781 u104 104),(R u65 Z221 65)⟩,⟨(R u24 Z981 24),(R (R Z4921 u84 84) u86 86),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1977,(R Z5744 u96 96),Z1977,Z1977⟩,⟨Z2992,Z6667,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),(R Z4164 u42 42),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1195 24),(R Z5084 u86 86),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2240,Z6023,Z2240,Z2240⟩,⟨Z3177,(R Z6874 u110 110),Z3177,Z3177⟩⟩,⟨⟨Z609,(R Z4472 u96 96),Z609,Z609⟩,⟨Z1388,(R (R Z5267 u84 84) u96 96),Z1388,Z1388⟩,⟨(R u49 Z2512 49),Z6210,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3317,(R Z7181 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R Z7472 u104 104),(R u65 Z62 65)⟩,⟨(R u15 Z766 15),(R Z4787 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5490 u42 42),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u102 Z2793 102),Z6510,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3879,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1070 u86 86),(R Z4950 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5827,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z3024 63),Z6713,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4240 u84 84),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1265 90),(R (R Z5141 u42 42) u96 96),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2281,Z6084,Z2281,Z2281⟩,⟨Z3218,Z6911,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z645 79),(R Z4544 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1415 u26 26),(R Z5312 u84 84),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2537 113),Z6248,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3378,(R Z7220 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3706,(R Z7645 u104 104),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4851 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1848 100),Z5628,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2849 127),(R Z6555 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4024 u42 42),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1088 24),(R Z5008 u96 96),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2122,Z5854,Z2122,Z2122⟩,⟨(R Z3092 u52 52),Z6762,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4290 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1322 90),(R (R Z5195 u84 84) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2344 u110 110),Z6128,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3249 127),Z6983,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z694,(R Z4658 u42 42),Z694,Z694⟩,⟨Z1494,(R (R Z5352 u86 86) u96 96),Z1494,Z1494⟩,⟨(R u113 Z2575 113),Z6286,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3467,(R Z7241 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3760,(R Z7713 u104 104),(R Z167 u36 36)⟩,⟨Z939,Z4889,Z939,Z939⟩,⟨(R u102 Z1905 102),Z5704,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2940 113),Z6600,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z390,Z4098,Z390,Z390⟩,⟨(R Z1176 u88 88),Z5053,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2183 u110 110),Z5966,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u116 Z3117 116),(R Z6822 u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z585,(R Z4344 u42 42),Z585,Z585⟩,⟨(R u90 Z1338 90),(R Z5218 u84 84),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6176,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),Z7042,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4712,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1522 u26 26),(R (R Z5398 u42 42) u86 86),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6404,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3553,(R Z7276 u104 104),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3561,Z7286,(R u1 Z4 1)⟩,⟨(R u15 Z732 15),Z4732,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5404 u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u116 (R Z2695 u84 84) 116),Z6430,(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩⟩,⟨⟨(R u100 Z180 100),Z3765,Z7732,(R u100 Z180 100)⟩,⟨(R Z964 u84 84),Z4901,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1917,(R Z5729 u96 96),Z1917,Z1917⟩,⟨(R u113 Z2953 113),Z6623,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4112,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 Z1184 24),(R (R Z5066 u42 42) u84 84),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R Z2188 u110 110),Z5988,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u63 Z3140 63),Z6829,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z593,Z4360,Z593,Z593⟩,⟨Z1355,(R Z5244 u84 84),Z1355,Z1355⟩,⟨Z2475,Z6190,Z2475,Z2475⟩,⟨(R u63 Z3271 63),Z7080,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z7424,Z35⟩,⟨(R u79 Z754 79),(R Z4772 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5447 u42 42),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2768,Z6486,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),Z3858,Z7848,(R u65 Z233 65)⟩,⟨Z1025,(R Z4933 u84 84),Z1025,Z1025⟩,⟨Z2002,(R Z5751 u96 96),Z2002,Z2002⟩,⟨(R u90 Z3001 90),(R Z6676 u110 110),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z455,Z4188,Z455,Z455⟩,⟨(R u24 Z1200 24),(R Z5091 u96 96),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2252,Z6034,Z2252,Z2252⟩,⟨Z3195,Z6896,Z3195,Z3195⟩⟩,⟨⟨Z614,Z4512,Z614,Z614⟩,⟨Z1394,(R (R Z5295 u42 42) u84 84),Z1394,Z1394⟩,⟨(R u113 Z2526 113),(R Z6220 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,Z7190,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,Z7573,(R u65 Z68 65)⟩,⟨(R u79 Z788 79),(R Z4794 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1787 u36 36),Z5499,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2815 63),Z6526,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3885,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1077 24),Z4962,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2096,(R Z5838 u42 42),Z2096,Z2096⟩,⟨(R u127 Z3049 127),Z6729,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z498,(R Z4256 u86 86),Z498,Z498⟩,⟨Z1274,(R Z5147 u96 96),Z1274,Z1274⟩,⟨Z2287,Z6102,Z2287,Z2287⟩,⟨(R Z3227 u110 110),Z6921,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4622 u42 42),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1447,(R Z5323 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2547 49),Z6258,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3417,Z7229,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,Z7662,(R u65 Z128 65)⟩,⟨Z887,(R Z4856 u96 96),Z887,Z887⟩,⟨(R u100 Z1859 100),Z5643,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u24 Z2875 24),Z6566,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z343 79),Z4048,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1094,Z5032,Z1094,Z1094⟩,⟨Z2133,Z5864,Z2133,Z2133⟩,⟨(R Z3097 u52 52),(R Z6772 u104 104),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4302 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1327 90),(R (R Z5202 u84 84) u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2358,Z6148,Z2358,Z2358⟩,⟨(R u127 Z3254 127),Z6990,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z703,Z4674,Z703,Z703⟩,⟨Z1500,(R (R Z5365 u86 86) u96 96),Z1500,Z1500⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6306,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3495,Z7247,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,Z7332,(R u1 Z12 1)⟩,⟨(R u79 Z742 79),(R Z4740 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5408 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),Z6450,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z194,Z3811,Z7743,Z194⟩,⟨Z969,(R Z4910 u96 96),Z969,Z969⟩,⟨(R u102 Z1960 102),(R (R Z5736 u42 42) u96 96),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2961,(R Z6634 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),(R Z4128 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u24 Z1188 24),(R Z5073 u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2214,Z6000,Z2214,Z2214⟩,⟨(R u127 Z3154 127),Z6837,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z601,Z4440,Z601,Z601⟩,⟨Z1369,(R (R Z5260 u84 84) u96 96),Z1369,Z1369⟩,⟨(R (R Z2501 u104 104) u110 110),Z6196,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u127 Z3291 127),(R (R Z7154 u104 104) u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,Z7435,(R u1 Z39 1)⟩,⟨(R u15 Z759 15),(R Z4778 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1712,(R Z5458 u96 96),Z1712,Z1712⟩,⟨(R Z2778 u38 38),Z6492,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨Z1044,(R Z4939 u86 86),Z1044,Z1044⟩,⟨(R Z2027 u104 104),(R Z5819 u42 42),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u90 Z3006 90),Z6687,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4192 u84 84) u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1248,Z5125,Z1248,Z1248⟩,⟨(R u100 Z2270 100),Z6054,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3199,Z6904,Z3199,Z3199⟩⟩,⟨⟨Z618,(R (R Z4528 u42 42) u96 96),Z618,Z618⟩,⟨Z1402,(R Z5300 u84 84),Z1402,Z1402⟩,⟨(R u113 Z2530 113),Z6230,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3328,Z7194,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z87,Z3691,Z7625,Z87⟩,⟨(R Z810 u96 96),(R Z4798 u86 86),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u100 Z1797 100),(R Z5587 u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2826 63),Z6536,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3966,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1081,(R Z4984 u42 42),Z1081,Z1081⟩,⟨Z2110,(R Z5844 u42 42),Z2110,Z2110⟩,⟨(R u127 Z3057 127),Z6749,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z503,(R Z4268 u86 86),Z503,Z503⟩,⟨(R u90 Z1315 90),(R Z5174 u42 42),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2302,Z6108,Z2302,Z2302⟩,⟨(R u63 Z3235 63),Z6960,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z671,Z4634,Z671,Z671⟩,⟨Z1471,(R (R Z5341 u86 86) u96 96),Z1471,Z1471⟩,⟨(R u49 Z2551 49),(R Z6268 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3434,Z7233,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3739,(R Z7672 u104 104),Z141⟩,⟨Z917,Z4877,Z917,Z917⟩,⟨Z1871,(R Z5660 u96 96),Z1871,Z1871⟩,⟨(R (R Z2909 u88 88) u104 104),Z6582,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4060 u86 86),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1130 24),(R Z5038 u42 42),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2166,Z5915,Z2166,Z2166⟩,⟨(R u116 Z3108 116),Z6788,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4310 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1331 90),(R (R Z5206 u84 84) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2401,Z6163,Z2401,Z2401⟩,⟨(R u127 Z3258 127),(R Z7017 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z714,Z4684,Z714,Z714⟩,⟨Z1508,(R (R Z5369 u86 86) u96 96),Z1508,Z1508⟩,⟨(R u113 Z2632 113),Z6326,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3505,Z7256,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,Z7341,(R u65 Z21 65)⟩,⟨(R u79 Z746 79),(R Z4752 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5413 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2733 113),Z6460,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3829,(R Z7753 u104 104),(R u1 Z206 1)⟩,⟨(R u24 Z975 24),Z4917,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5740 u96 96),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2987 u26 26),Z6654,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4148 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u24 Z1192 24),(R (R Z5081 u42 42) u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2236,Z6012,Z2236,Z2236⟩,⟨(R u127 Z3165 127),(R (R Z6865 u104 104) u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z606,Z4464,Z606,Z606⟩,⟨Z1376,(R (R Z5264 u84 84) u96 96),Z1376,Z1376⟩,⟨(R u49 Z2509 49),Z6204,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3296 127),Z7176,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R Z7440 u110 110),(R u1 Z43 1)⟩,⟨(R u15 Z763 15),(R Z4783 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5462 u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u102 Z2787 102),Z6502,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3874,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1063,(R Z4946 u86 86),Z1063,Z1063⟩,⟨Z2039,Z5824,Z2039,Z2039⟩,⟨(R u90 Z3011 90),Z6710,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4212 u84 84) u96 96),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R Z1260 u26 26),Z5135,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u100 Z2276 100),Z6064,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3208,Z6908,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z622 15),(R Z4538 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1412,(R Z5308 u84 84),Z1412,Z1412⟩,⟨(R u113 Z2534 113),Z6242,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3372,Z7201,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3701,Z7637,(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4836,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1808,(R Z5605 u96 96),Z1808,Z1808⟩,⟨(R u127 Z2841 127),Z6550,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3988 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1085,(R Z4991 u96 96),Z1085,Z1085⟩,⟨Z2116,(R Z5849 u42 42),Z2116,Z2116⟩,⟨Z3068,(R Z6757 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z512,(R Z4284 u86 86),Z512,Z512⟩,⟨(R u90 Z1319 90),Z5178,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2339,Z6122,Z2339,Z2339⟩,⟨(R u63 Z3242 63),Z6977,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z690,(R Z4652 u42 42),Z690,Z690⟩,⟨Z1490,(R Z5349 u86 86),Z1490,Z1490⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6276,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3458,Z7238,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3756,Z7695,(R Z164 u36 36)⟩,⟨Z936,(R Z4885 u42 42),Z936,Z936⟩,⟨(R Z1896 u38 38),(R Z5691 u42 42),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2927 49),Z6595,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4080 u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1167,Z5047,Z1167,Z1167⟩,⟨Z2176,Z5962,Z2176,Z2176⟩,⟨Z3113,Z6818,Z3113,Z3113⟩⟩,⟨⟨Z579,(R Z4328 u96 96),Z579,Z579⟩,⟨(R u90 Z1335 90),(R Z5214 u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6170,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),Z7036,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z721 u110 110),Z4696,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1515,(R Z5393 u86 86),Z1515,Z1515⟩,⟨(R u113 Z2636 113),Z6342,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3522,Z7270,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R Z7378 u104 104),(R u65 Z27 65)⟩,⟨(R u79 Z750 79),Z4767,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5417 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2744 113),Z6472,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3847,(R Z7802 u104 104),(R u65 Z225 65)⟩,⟨(R u24 Z982 24),(R Z4922 u84 84),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1978,(R Z5747 u96 96),Z1978,Z1978⟩,⟨Z2994,Z6668,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z447 65),Z4168,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1196 24),(R Z5085 u86 86),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2241,Z6024,Z2241,Z2241⟩,⟨Z3182,Z6876,Z3182,Z3182⟩⟩,⟨⟨Z610,(R Z4488 u42 42),Z610,Z610⟩,⟨Z1389,(R Z5288 u84 84),Z1389,Z1389⟩,⟨(R u49 Z2514 49),Z6212,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,Z7183,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,Z7481,(R u65 Z63 65)⟩,⟨(R u15 Z767 15),(R (R Z4788 u86 86) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1753 100),(R Z5491 u42 42),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u102 Z2796 102),Z6512,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3880,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1071 u86 86),(R Z4951 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5828,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3025 63),Z6714,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z492,(R Z4242 u84 84),Z492,Z492⟩,⟨(R u90 Z1267 90),(R Z5143 u96 96),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u100 Z2282 100),(R Z6088 u110 110),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3221,Z6912,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z646 79),(R Z4548 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1423 90),(R Z5314 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2538 113),Z6250,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3380,Z7222,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,Z7647,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4852 u42 42) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5635 u42 42),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u127 Z2850 127),(R Z6556 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4036,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1089 24),(R Z5009 u96 96),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2125,Z5855,Z2125,Z2125⟩,⟨(R Z3093 u52 52),Z6763,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4292 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1323 90),(R (R Z5196 u84 84) u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2345 u110 110),Z6130,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3250 127),Z6984,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z695,(R Z4660 u42 42),Z695,Z695⟩,⟨Z1495,(R (R Z5356 u42 42) u86 86),Z1495,Z1495⟩,⟨(R u113 Z2577 113),Z6288,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3488,Z7242,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z172,Z3761,(R Z7716 u104 104),Z172⟩,⟨Z940,Z4890,Z940,Z940⟩,⟨(R u102 Z1906 102),(R (R Z5725 u42 42) u96 96),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2943 113),(R Z6604 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4100,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1177 u88 88),Z5054,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2184 u110 110),Z5968,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3120,Z6823,Z3120,Z3120⟩⟩,⟨⟨Z586,Z4348,Z586,Z586⟩,⟨(R u90 Z1339 90),(R Z5219 u84 84),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6182,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7046 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4716,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1525 u26 26),(R (R Z5399 u42 42) u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u116 Z2684 116),Z6410,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3555,(R Z7277 u104 104),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R Z7288 u110 110),(R u1 Z5 1)⟩,⟨(R u15 Z735 15),(R Z4734 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1553,(R Z5405 u86 86),Z1553,Z1553⟩,⟨Z2700,Z6432,Z2700,Z2700⟩⟩,⟨⟨(R u100 Z182 100),Z3769,(R Z7734 u104 104),(R u100 Z182 100)⟩,⟨(R Z965 u84 84),(R Z4905 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1923,(R (R Z5733 u42 42) u96 96),Z1923,Z1923⟩,⟨(R u113 Z2955 113),Z6627,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4116,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 Z1185 24),(R Z5070 u84 84),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2189,Z5990,Z2189,Z2189⟩,⟨(R u127 Z3151 127),Z6830,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z595,Z4364,Z595,Z595⟩,⟨Z1362,(R Z5245 u84 84),Z1362,Z1362⟩,⟨Z2477,Z6192,Z2477,Z2477⟩,⟨(R u63 Z3272 63),Z7116,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,Z7429,(R u1 Z36 1)⟩,⟨(R u79 Z755 79),(R (R Z4773 u84 84) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5450,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2775,Z6487,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z237 65),Z3860,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1031,(R Z4934 u84 84),Z1031,Z1031⟩,⟨Z2016,(R Z5752 u96 96),Z2016,Z2016⟩,⟨Z3002,Z6682,Z3002,Z3002⟩⟩,⟨⟨Z459,(R (R Z4189 u84 84) u86 86),Z459,Z459⟩,⟨(R u24 Z1201 24),(R Z5095 u42 42),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2261,Z6036,Z2261,Z2261⟩,⟨Z3196,Z6899,Z3196,Z3196⟩⟩,⟨⟨Z615,(R Z4524 u96 96),Z615,Z615⟩,⟨Z1399,(R (R Z5297 u42 42) u84 84),Z1399,Z1399⟩,⟨(R u113 Z2527 113),Z6226,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,Z7191,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,Z7586,(R u65 Z69 65)⟩,⟨(R u79 Z789 79),(R Z4795 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1788 u36 36),Z5503,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2820 63),Z6528,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3886,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u24 Z1078 24),Z4964,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2104 u42 42),(R Z5839 u42 42),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3050 127),Z6731,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4262 u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1277,Z5166,Z1277,Z1277⟩,⟨(R u100 Z2288 100),Z6103,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R Z3228 u110 110),Z6935,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4624 u42 42),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1452,(R Z5324 u86 86),Z1452,Z1452⟩,⟨(R u49 Z2548 49),Z6260,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3418,Z7230,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R Z7667 u104 104),(R u65 Z129 65)⟩,⟨(R Z888 u26 26),(R Z4857 u96 96),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5648,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R Z2880 u52 52),Z6567,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u79 Z344 79),Z4052,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1095,Z5034,Z1095,Z1095⟩,⟨Z2134,Z5869,Z2134,Z2134⟩,⟨(R u116 Z3099 116),Z6774,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4304 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1328 90),(R (R Z5203 u84 84) u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2364,Z6150,Z2364,Z2364⟩,⟨(R u127 Z3255 127),Z6991,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z705,Z4676,Z705,Z705⟩,⟨Z1502,(R (R (R Z5366 u42 42) u86 86) u96 96),Z1502,Z1502⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6308,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3496,(R Z7250 u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,Z7333,(R u1 Z18 1)⟩,⟨(R u79 Z743 79),Z4747,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5409 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2727 113),Z6452,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3813,(R Z7749 u104 104),(R u1 Z195 1)⟩,⟨(R u24 Z971 24),Z4913,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1969 102),(R (R Z5737 u42 42) u96 96),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2965,(R Z6636 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),Z4132,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 Z1189 24),(R Z5075 u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2217,(R Z6004 u104 104),Z2217,Z2217⟩,⟨(R u127 Z3162 127),(R Z6841 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z602,(R Z4444 u42 42),Z602,Z602⟩,⟨Z1370,(R (R (R Z5261 u42 42) u84 84) u96 96),Z1370,Z1370⟩,⟨(R (R Z2502 u104 104) u110 110),Z6198,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u127 Z3292 127),(R Z7156 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,Z7436,(R u1 Z40 1)⟩,⟨(R u15 Z760 15),(R Z4780 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5459 u96 96),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2779 u38 38),Z6494,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z249,Z3866,Z249,Z249⟩,⟨Z1045,(R Z4940 u86 86),Z1045,Z1045⟩,⟨(R Z2028 u104 104),(R Z5820 u42 42),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u90 Z3007 90),Z6688,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4194 u84 84),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R Z1256 u26 26),(R Z5127 u96 96),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2272,Z6056,Z2272,Z2272⟩,⟨Z3200,Z6905,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z619 15),(R Z4532 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1403,(R Z5301 u84 84),Z1403,Z1403⟩,⟨(R u113 Z2531 113),Z6231,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3351,(R Z7195 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3694,Z7633,Z88⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4802 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1798 100),(R Z5591 u42 42),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2834 127),Z6540,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3976,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1082,Z4985,Z1082,Z1082⟩,⟨Z2112,(R Z5846 u42 42),Z2112,Z2112⟩,⟨(R u127 Z3061 127),Z6752,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4270 u86 86) u96 96),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1316 90),(R Z5175 u42 42),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2312,Z6110,Z2312,Z2312⟩,⟨(R u63 Z3237 63),Z6969,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z683,Z4636,Z683,Z683⟩,⟨Z1478,(R (R Z5345 u42 42) u86 86),Z1478,Z1478⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6270,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3437,(R Z7234 u110 110),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z153,Z3741,Z7673,Z153⟩,⟨Z922,Z4878,Z922,Z922⟩,⟨(R Z1892 u38 38),(R Z5661 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2912,Z6584,Z2912,Z2912⟩⟩,⟨⟨(R u24 Z365 24),Z4072,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1141,(R Z5040 u42 42),Z1141,Z1141⟩,⟨Z2170,Z5935,Z2170,Z2170⟩,⟨Z3109,Z6791,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z556 79),(R Z4312 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1332 90),(R (R Z5207 u84 84) u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6164,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7020 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z718,Z4688,Z718,Z718⟩,⟨Z1509,(R (R Z5370 u86 86) u96 96),Z1509,Z1509⟩,⟨(R u113 Z2633 113),Z6330,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3506,Z7260,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R Z7346 u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z747 79),Z4756,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u24 Z1617 24),(R Z5414 u86 86),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2738 113),Z6464,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3830,Z7768,(R u1 Z211 1)⟩,⟨(R u24 Z976 24),Z4919,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5741 u96 96),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6656,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z440 65),Z4160,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1193 24),(R Z5082 u86 86),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2237,(R Z6015 u110 110),Z2237,Z2237⟩,⟨(R u127 Z3166 127),(R Z6867 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z607,Z4468,Z607,Z607⟩,⟨Z1381,(R (R Z5265 u84 84) u96 96),Z1381,Z1381⟩,⟨(R u49 Z2510 49),(R Z6206 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3298 127),Z7177,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,Z7442,(R u1 Z44 1)⟩,⟨(R u15 Z764 15),(R Z4784 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5463 u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2790,Z6504,Z2790,Z2790⟩⟩,⟨⟨(R Z273 u38 38),Z3875,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1064,(R Z4948 u86 86),Z1064,Z1064⟩,⟨Z2040,Z5825,Z2040,Z2040⟩,⟨Z3012,Z6711,Z3012,Z3012⟩⟩,⟨⟨Z486,(R Z4224 u84 84),Z486,Z486⟩,⟨(R u90 Z1262 90),Z5136,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u100 Z2277 100),Z6078,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3212,Z6909,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z631 15),(R Z4540 u96 96),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1413,(R Z5310 u84 84),Z1413,Z1413⟩,⟨(R u113 Z2535 113),Z6244,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3373,Z7215,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,(R Z7639 u110 110),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4838 u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1817,(R Z5606 u96 96),Z1817,Z1817⟩,⟨(R u127 Z2846 127),Z6552,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4006 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1086,Z5001,Z1086,Z1086⟩,⟨Z2119,(R Z5852 u42 42),Z2119,Z2119⟩,⟨Z3071,Z6759,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4286 u42 42) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1320 90),Z5189,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2342 u110 110),Z6124,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3247 63),Z6980,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z692,(R Z4654 u42 42),Z692,Z692⟩,⟨Z1491,(R Z5350 u86 86),Z1491,Z1491⟩,⟨(R u113 Z2572 113),(R Z6278 u110 110),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3460,Z7239,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3758,Z7703,(R Z165 u36 36)⟩,⟨Z937,(R Z4886 u42 42),Z937,Z937⟩,⟨(R u102 Z1899 102),Z5693,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2930 49),Z6596,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z375,Z4092,Z375,Z375⟩,⟨Z1168,Z5050,Z1168,Z1168⟩,⟨Z2177,Z5963,Z2177,Z2177⟩,⟨(R u116 Z3114 116),Z6819,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z580,Z4340,Z580,Z580⟩,⟨(R u90 Z1336 90),(R (R Z5215 u42 42) u84 84),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6172,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3264,Z7038,Z3264,Z3264⟩⟩,⟨⟨(R Z722 u110 110),Z4704,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1516,(R Z5394 u86 86),Z1516,Z1516⟩,⟨(R u116 Z2678 116),Z6346,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3524,(R Z7273 u104 104),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,(R Z7381 u104 104),(R u65 Z28 65)⟩,⟨(R u79 Z751 79),(R (R Z4768 u84 84) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5432 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),Z6474,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3848,(R Z7825 u104 104),(R u65 Z226 65)⟩,⟨Z984,(R Z4924 u84 84),Z984,Z984⟩,⟨Z1983,(R Z5748 u96 96),Z1983,Z1983⟩,⟨(R u90 Z2995 90),Z6670,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4172,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u24 Z1197 24),(R Z5086 u86 86),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2242,Z6027,Z2242,Z2242⟩,⟨Z3187,Z6884,Z3187,Z3187⟩⟩,⟨⟨Z611,Z4500,Z611,Z611⟩,⟨Z1390,(R Z5289 u84 84),Z1390,Z1390⟩,⟨(R u49 Z2515 49),Z6214,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3320,Z7186,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,Z7488,(R u65 Z64 65)⟩,⟨(R u15 Z768 15),(R Z4791 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1765,Z5494,Z1765,Z1765⟩,⟨(R Z2801 u86 86),Z6514,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z284,Z3881,Z284,Z284⟩,⟨(R Z1072 u86 86),Z4953,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5829,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z3036 63),Z6719,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4244 u84 84),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1268 90),(R Z5144 u96 96),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u100 Z2283 100),Z6094,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R Z3224 u110 110),(R Z6913 u110 110),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4550 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1424 90),(R Z5315 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2540 113),Z6252,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,Z7225,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R Z7648 u110 110),(R u65 Z118 65)⟩,⟨Z864,(R Z4853 u96 96),Z864,Z864⟩,⟨(R u100 Z1853 100),(R Z5636 u42 42),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u127 Z2852 127),Z6562,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4038,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1090 24),(R Z5010 u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2128,Z5856,Z2128,Z2128⟩,⟨Z3094,Z6767,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z531 15),(R Z4296 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1324 90),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2347,Z6132,Z2347,Z2347⟩,⟨(R u127 Z3251 127),(R Z6985 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z696,(R Z4664 u42 42),Z696,Z696⟩,⟨Z1496,(R Z5360 u86 86),Z1496,Z1496⟩,⟨(R u49 Z2607 49),Z6290,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3489,Z7243,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3762,Z7721,(R u100 Z174 100)⟩,⟨Z941,Z4892,Z941,Z941⟩,⟨(R u102 Z1907 102),(R Z5726 u96 96),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2946 113),Z6610,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z401 u104 104),Z4104,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1179 u88 88),(R (R Z5057 u84 84) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2185 u110 110),Z5980,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3124,Z6824,Z3124,Z3124⟩⟩,⟨⟨Z588,Z4352,Z588,Z588⟩,⟨(R u90 Z1340 90),(R Z5220 u84 84),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2454,Z6184,Z2454,Z2454⟩,⟨(R u63 Z3268 63),Z7048,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z729 15),Z4720,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u90 Z1532 90),(R (R Z5400 u42 42) u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u116 (R u100 Z2685 100) 116),Z6412,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3557,Z7281,Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,Z7292,(R u1 Z6 1)⟩,⟨(R u15 Z737 15),(R Z4735 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5406 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2706 49),(R Z6436 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3773,Z7736,(R u100 Z185 100)⟩,⟨(R Z966 u84 84),Z4908,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1956 102),(R (R Z5734 u42 42) u96 96),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2956 113),Z6628,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,⟨(R u24 Z1186 24),(R Z5071 u84 84),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2191,Z5992,Z2191,Z2191⟩,⟨(R u127 Z3152 127),Z6831,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z599,Z4368,Z599,Z599⟩,⟨Z1364,(R (R Z5247 u84 84) u96 96),Z1364,Z1364⟩,⟨Z2478,Z6194,Z2478,Z2478⟩,⟨(R u63 Z3273 63),Z7126,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,Z7432,(R u1 Z37 1)⟩,⟨(R u79 Z757 79),(R Z4776 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5456 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2776 u38 38),Z6488,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3861,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1032,(R Z4935 u84 84),Z1032,Z1032⟩,⟨(R Z2024 u104 104),(R Z5817 u42 42),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u90 Z3004 90),Z6684,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z460,(R (R Z4190 u84 84) u86 86),Z460,Z460⟩,⟨(R u24 Z1202 24),(R Z5116 u96 96),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6038,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3197,Z6901,Z3197,Z3197⟩⟩,⟨⟨Z616,(R (R Z4526 u42 42) u96 96),Z616,Z616⟩,⟨Z1400,(R Z5298 u84 84),Z1400,Z1400⟩,⟨(R u113 Z2528 113),Z6227,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3326,Z7192,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R (R Z7614 u104 104) u110 110),(R u65 Z70 65)⟩,⟨(R u79 Z791 79),(R Z4796 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1789 u36 36),Z5504,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2823 63),Z6530,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z300,(R Z3946 u42 42),Z300,Z300⟩,⟨(R u24 Z1079 24),(R Z4980 u96 96),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2107 u42 42),(R Z5841 u42 42),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3051 127),Z6746,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4264 u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1280,Z5167,Z1280,Z1280⟩,⟨Z2291,Z6104,Z2291,Z2291⟩,⟨(R Z3229 u110 110),Z6941,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z659 79),Z4626,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1465,(R Z5325 u86 86),Z1465,Z1465⟩,⟨(R u49 Z2549 49),Z6262,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,(R Z7231 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R Z7668 u104 104),(R u65 Z130 65)⟩,⟨(R Z889 u26 26),(R Z4858 u96 96),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5656 u42 42) u96 96),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2886 116),Z6568,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4056 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1096,(R Z5036 u42 42),Z1096,Z1096⟩,⟨Z2135,Z5891,Z2135,Z2135⟩,⟨(R u116 Z3105 116),Z6777,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4306 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1329 90),(R (R Z5204 u84 84) u86 86),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6152,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3256 127),(R Z6994 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z708,Z4678,Z708,Z708⟩,⟨Z1503,(R (R Z5367 u86 86) u96 96),Z1503,Z1503⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6310,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3498,(R Z7253 u110 110),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R Z7336 u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z744 79),Z4748,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5411 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2731 113),Z6454,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3817,(R (R Z7750 u104 104) u110 110),(R u1 Z200 1)⟩,⟨Z972,(R Z4914 u42 42),Z972,Z972⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z5738 u96 96),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨Z2966,(R (R Z6640 u104 104) u110 110),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z426 1),Z4140,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u24 Z1190 24),(R Z5076 u86 86),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2229,Z6008,Z2229,Z2229⟩,⟨(R u127 Z3163 127),(R Z6844 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z604,Z4456,Z604,Z604⟩,⟨Z1371,(R (R Z5262 u84 84) u96 96),Z1371,Z1371⟩,⟨(R (R Z2504 u104 104) u110 110),Z6200,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u127 Z3293 127),Z7165,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R Z7437 u104 104),(R u1 Z41 1)⟩,⟨(R u15 Z761 15),(R Z4781 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5460 u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2781,Z6496,Z2781,Z2781⟩⟩,⟨⟨Z261,Z3868,Z261,Z261⟩,⟨Z1046,(R (R Z4941 u86 86) u96 96),Z1046,Z1046⟩,⟨Z2029,(R Z5822 u42 42),Z2029,Z2029⟩,⟨Z3008,(R Z6696 u110 110),Z3008,Z3008⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4196 u84 84),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R Z1257 u26 26),(R Z5131 u42 42),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u100 Z2273 100),Z6058,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3201,Z6906,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z620 15),(R Z4534 u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1404,(R Z5304 u84 84),Z1404,Z1404⟩,⟨(R u113 Z2532 113),Z6232,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,Z7197,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3696,Z7635,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4810,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1799 100),Z5596,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2837 127),(R Z6544 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3984 u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1083,Z4987,Z1083,Z1083⟩,⟨Z2113,(R Z5847 u42 42),Z2113,Z2113⟩,⟨(R u127 Z3062 127),Z6753,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4271 u86 86) u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1317 90),(R Z5176 u42 42),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2318,Z6112,Z2318,Z2318⟩,⟨(R u63 Z3239 63),Z6971,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z688,Z4644,Z688,Z688⟩,⟨Z1481,(R Z5346 u86 86),Z1481,Z1481⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6272,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3452,Z7236,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z158,Z3745,(R Z7678 u110 110),Z158⟩,⟨Z925,Z4879,Z925,Z925⟩,⟨(R Z1893 u38 38),(R Z5662 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2920 49),(R Z6587 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z366,Z4076,Z366,Z366⟩,⟨Z1142,Z5042,Z1142,Z1142⟩,⟨Z2171,Z5947,Z2171,Z2171⟩,⟨(R u116 Z3111 116),Z6806,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u79 Z557 79),Z4320,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1333 90),(R Z5210 u84 84),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6167,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7027 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z719 u110 110),Z4692,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1510,(R (R Z5371 u86 86) u96 96),Z1510,Z1510⟩,⟨(R u113 Z2634 113),Z6332,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,Z7263,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,Z7348,(R u65 Z24 65)⟩,⟨(R u79 Z748 79),(R Z4757 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1629,(R Z5415 u86 86),Z1629,Z1629⟩,⟨(R u113 Z2739 113),(R Z6468 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3842,(R Z7777 u104 104),(R u1 Z213 1)⟩,⟨Z978,Z4920,Z978,Z978⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z5743 u96 96),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6660 u110 110),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4162 u42 42),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1194 24),(R Z5083 u86 86),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2238,(R Z6016 u110 110),Z2238,Z2238⟩,⟨Z3175,(R Z6868 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z608,(R Z4470 u96 96),Z608,Z608⟩,⟨Z1382,(R (R Z5266 u84 84) u96 96),Z1382,Z1382⟩,⟨(R u49 Z2511 49),(R Z6208 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3316 u96 96),Z7178,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,Z7451,(R u1 Z45 1)⟩,⟨(R u15 Z765 15),(R Z4786 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 (R u100 Z1749 100) 102),Z5484,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u102 Z2791 102),(R Z6508 u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z275,Z3878,Z275,Z275⟩,⟨Z1065,(R Z4949 u86 86),Z1065,Z1065⟩,⟨Z2050,Z5826,Z2050,Z2050⟩,⟨Z3018,Z6712,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4228 u42 42) u84 84),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1264 90),Z5137,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u100 Z2279 100),Z6082,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3214,(R Z6910 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z634 15),(R Z4542 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1414,(R Z5311 u84 84),Z1414,Z1414⟩,⟨(R u113 Z2536 113),Z6246,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,Z7216,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3704,Z7641,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4848,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5607 u96 96),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u127 Z2847 127),(R Z6554 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4008 u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1087 24),(R Z5006 u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2121,Z5853,Z2121,Z2121⟩,⟨Z3087,(R Z6760 u110 110),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4288 u42 42) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1321 90),(R (R Z5193 u84 84) u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2343 u110 110),Z6126,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3248 127),Z6982,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z693,(R Z4656 u42 42),Z693,Z693⟩,⟨Z1493,(R Z5351 u86 86),Z1493,Z1493⟩,⟨(R u113 Z2574 113),(R Z6280 u110 110),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3465,Z7240,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3759,Z7710,(R Z166 u36 36)⟩,⟨Z938,(R Z4888 u42 42),Z938,Z938⟩,⟨(R u102 Z1900 102),Z5701,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2932 49),Z6599,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z380,(R Z4096 u42 42),Z380,Z380⟩,⟨Z1174,Z5051,Z1174,Z1174⟩,⟨Z2178,Z5964,Z2178,Z2178⟩,⟨(R u116 Z3115 116),Z6821,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z581,(R Z4343 u42 42),Z581,Z581⟩,⟨(R u90 Z1337 90),(R Z5216 u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6174,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),Z7041,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z723 u110 110),Z4708,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1520,(R (R Z5397 u42 42) u86 86),Z1520,Z1520⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6348,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3536,(R (R Z7274 u104 104) u110 110),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,(R Z7382 u104 104),(R u65 Z30 65)⟩,⟨(R u79 Z752 79),(R Z4769 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5436 u42 42),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2753,Z6476,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z227 65),Z3849,(R (R Z7829 u104 104) u110 110),(R u65 Z227 65)⟩,⟨(R u24 Z987 24),(R (R Z4926 u84 84) u96 96),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1989,(R Z5749 u96 96),Z1989,Z1989⟩,⟨Z2997,(R Z6674 u110 110),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z450 65),Z4176,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u24 Z1198 24),(R Z5087 u86 86),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2248,Z6028,Z2248,Z2248⟩,⟨Z3188,Z6889,Z3188,Z3188⟩⟩,⟨⟨Z612,Z4504,Z612,Z612⟩,⟨Z1392,(R (R Z5293 u42 42) u84 84),Z1392,Z1392⟩,⟨(R u49 Z2524 49),Z6216,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,Z7187,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,Z7567,(R u65 Z66 65)⟩,⟨(R u79 Z785 79),(R (R Z4792 u42 42) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1783,Z5495,Z1783,Z1783⟩,⟨Z2806,Z6516,Z2806,Z2806⟩⟩,⟨⟨(R u102 Z286 102),Z3882,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1074 u86 86),(R Z4955 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5832,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z3037 63),Z6720,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z496,(R Z4248 u84 84),Z496,Z496⟩,⟨(R u90 Z1271 90),(R Z5145 u96 96),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u100 Z2285 100),Z6098,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3225,Z6915,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z648 79),(R Z4551 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1436 90),(R (R Z5316 u86 86) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2541,Z6254,Z2541,Z2541⟩,⟨Z3412,Z7227,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,Z7650,(R u65 Z126 65)⟩,⟨(R Z885 u26 26),(R Z4854 u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5637 u42 42),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2855,Z6563,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),Z4040,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1091 24),(R Z5011 u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2130,Z5857,Z2130,Z2130⟩,⟨(R Z3095 u52 52),Z6768,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4298 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1325 90),(R (R Z5200 u84 84) u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2351,Z6136,Z2351,Z2351⟩,⟨(R u127 Z3252 127),Z6986,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z697,(R Z4668 u42 42),Z697,Z697⟩,⟨Z1497,(R Z5361 u86 86),Z1497,Z1497⟩,⟨(R u49 Z2609 49),Z6292,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3491,(R Z7244 u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3763,Z7725,(R u100 Z176 100)⟩,⟨Z960,Z4894,Z960,Z960⟩,⟨Z1911,(R Z5727 u96 96),Z1911,Z1911⟩,⟨(R u113 Z2947 113),Z6612,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4106,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1180 u88 88),(R Z5058 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2186,Z5982,Z2186,Z2186⟩,⟨(R u63 Z3127 63),(R Z6825 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z590,Z4354,Z590,Z590⟩,⟨Z1341,(R Z5221 u84 84),Z1341,Z1341⟩,⟨Z2465,Z6186,Z2465,Z2465⟩,⟨(R u63 Z3269 63),Z7051,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4724,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u90 Z1533 90),(R (R Z5401 u42 42) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6416,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3559,(R Z7283 u110 110),Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29983 ok29983)
