import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s19312 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85769423388688) (lf 57349) (lf 57349)) (node (lf 129754989936780) (lf 1062954525352886292) (lf 129754989936780) (lf 129754989936780)) (node (lf 53332287348761) (lf 1098969576328855590) (lf 53332287348761) (lf 53332287348761)) (lf 3219847)) (node (node (lf 9597722763) (lf 819738702581776408) (lf 9597722763) (lf 9597722763)) (node (lf 66524279119897) (lf 1062960575552520266) (lf 66524279119897) (lf 66524279119897)) (node (lf 827461) (lf 7305793462074738245692) (lf 827461) (lf 827461)) (lf 3277139)) (node (node (lf 7896026202252887867526) (lf 123151745286196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 98530627489893313900199942) (lf 9002839845076273135624) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1990771) (lf 109962102112272)) (node (node (lf 1319067) (lf 9150566958536455831630) (lf 1319067) (lf 1319067)) (node (lf 7315431437) (lf 127552744914956) (lf 7315431437) (lf 7315431437)) (lf 8389615723) (lf 927843788759089210))) (node (node (node (lf 1597587) (lf 1008908577555300368) (lf 1597587) (lf 1597587)) (node (lf 133603213598867) (lf 846774592856358962) (lf 133603213598867) (lf 133603213598867)) (node (lf 1126021967331868874) (lf 8707691962986127622194) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3391773)) (node (node (lf 3154255887) (lf 8043708241229526974488) (lf 3154255887) (lf 3154255887)) (node (lf 102816351084699) (lf 134153237332056) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911047) (lf 129754989428796) (lf 16040911047) (lf 16040911047)) (lf 3514795)) (node (node (lf 6789122479188201341064) (lf 138546787516468) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4899528773) (lf 909801897425715208) (lf 4899528773) (lf 4899528773)) (lf 66528306044981) (lf 878304192119652376)) (node (node (lf 4362346525) (lf 630578720997998600) (lf 4362346525) (lf 4362346525)) (node (lf 5302198289) (lf 7305712375291212873748) (lf 5302198289) (lf 5302198289)) (lf 114852675792889672658419772) (lf 963880284506996808))) (node (node (node (lf 13221601413) (lf 113257214492688) (lf 13221601413) (lf 13221601413)) (node (lf 7852236853) (lf 1044940129259290680) (lf 7852236853) (lf 7852236853)) (node (lf 17181712606) (lf 9003056040948131495986) (lf 17181712606) (lf 17181712606)) (lf 3359023)) (node (node (lf 14161436819) (lf 1008892084880834588) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311901) (lf 7231754255613330292744) (lf 68723839311901) (lf 68723839311901)) (node (lf 16712016101) (lf 9003056050843736145988) (lf 16712016101) (lf 16712016101)) (lf 3375481)) (node (node (lf 12550643867) (lf 9150485882748046737466) (lf 12550643867) (lf 12550643867)) (node (lf 7047159881) (lf 8559955859918876213260) (lf 7047159881) (lf 7047159881)) (lf 7986667575) (lf 900827138327379996)) (node (node (lf 19596607540) (lf 1044909887320743944) (lf 19596607540) (lf 19596607540)) (node (lf 12470404365078690807826) (lf 9932832788) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 1007727) (lf 1117010366271782998))) (node (node (node (lf 1122313) (lf 7379400274593406222360) (lf 1122313) (lf 1122313)) (node (lf 100617327796375) (lf 13154115652) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892547) (lf 891813887195267128) (lf 1892547) (lf 1892547)) (lf 3440961)) (node (node (lf 10537312389) (lf 7896134290838605381660) (lf 10537312389) (lf 10537312389)) (node (lf 96718788228421268288241696) (lf 9002677715489687502856) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9224444023324234301610) (lf 134155988795496) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408255)) (node (node (lf 88521223348365) (lf 8265105225299742343240) (lf 88521223348365) (lf 88521223348365)) (node (lf 129206509461643) (lf 8707691942095406694412) (lf 129206509461643) (lf 129206509461643)) (lf 113643749955258445950943288) (lf 138551552344116)) (node (node (lf 1908873) (lf 14966423564) (lf 1908873) (lf 1908873)) (node (lf 16376283284) (lf 6936804525309719674918) (lf 16376283284) (lf 16376283284)) (lf 9445859000902036996286) (lf 136350381572208)))) (node (node (node (node (lf 9518817189505810874372) (lf 4295393296) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 11142328850567594819598) (lf 12819152934) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526963769417) (lf 6936804527508742930474) (lf 66526963769417) (lf 66526963769417)) (lf 3350935)) (node (node (lf 11476787339) (lf 927825091357048856) (lf 11476787339) (lf 11476787339)) (node (lf 136901614297241) (lf 115455096979538) (lf 136901614297241) (lf 136901614297241)) (node (lf 16443613413) (lf 9002893916859104002108) (lf 16443613413) (lf 16443613413)) (lf 3211609)) (node (node (lf 48932092846101) (lf 927851479636181044) (lf 48932092846101) (lf 48932092846101)) (node (lf 127007486189767) (lf 103363220307976) (lf 127007486189767) (lf 127007486189767)) (lf 8255332403) (lf 119859854393360)) (node (node (lf 1826977) (lf 1117005965339525198) (lf 1826977) (lf 1826977)) (node (lf 113813078204559) (lf 6272640663966070390804) (lf 113813078204559) (lf 113813078204559)) (lf 16980599027) (lf 1008913531397734458))) (node (node (node (lf 1409359877) (lf 7516717072) (lf 1409359877) (lf 1409359877)) (node (lf 1089973376418857106) (lf 12819251250) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956382669815962) (lf 103366038880306) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490079)) (node (node (lf 113259295359110) (lf 8265105198911463276568) (lf 113259295359110) (lf 113259295359110)) (node (lf 9224227824150620029082) (lf 15839256684) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15503777959) (lf 891820484265033796) (lf 15503777959) (lf 15503777959)) (lf 3342691)) (node (node (lf 828750302635278472) (lf 100063074844726) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 5973286983) (lf 1098953083654438920) (lf 5973286983) (lf 5973286983)) (lf 139104933028083) (lf 963859940656201752)) (node (node (lf 6509830169) (lf 860288693024784392) (lf 6509830169) (lf 6509830169)) (node (lf 794697) (lf 9002812830075578630164) (lf 794697) (lf 794697)) (lf 139105067245757) (lf 109958679560259))) (node (node (node (lf 4764803079) (lf 117655261069328) (lf 4764803079) (lf 4764803079)) (node (lf 31339772796967) (lf 105015977639996) (lf 31339772796967) (lf 31339772796967)) (node (lf 843877) (lf 846777890921480248) (lf 843877) (lf 843877)) (lf 3424565)) (node (node (lf 29139004497941) (lf 9150404801462079504412) (lf 29139004497941) (lf 29139004497941)) (node (lf 139100906021021) (lf 9002641686692668473352) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925227) (lf 1044943972181147718) (lf 1925227) (lf 1925227)) (lf 3539321)) (node (node (lf 12550627467) (lf 109958679560256) (lf 12550627467) (lf 12550627467)) (node (lf 128106595147973) (lf 9002758782482003574796) (lf 128106595147973) (lf 128106595147973)) (lf 16712130743) (lf 1134996726765027356)) (node (node (lf 1368103) (lf 860268902083624972) (lf 1368103) (lf 1368103)) (node (lf 16309215443) (lf 127553281785876) (lf 16309215443) (lf 16309215443)) (lf 909407) (lf 1008926174237950042))) (node (node (node (lf 9740205143286557491204) (lf 9150287705672744402968) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9076653869361651925142) (lf 1062957277017636932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925283) (lf 111063023042616) (lf 1925283) (lf 1925283)) (lf 3178821)) (node (node (lf 5838675991) (lf 837769590141796404) (lf 5838675991) (lf 5838675991)) (node (lf 581699) (lf 9002776794681489833992) (lf 581699) (lf 581699)) (lf 8389533805) (lf 10939293712)) (node (node (lf 720662262378037388) (lf 981894677446475848) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1053955576127045770) (lf 103363488743436) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 136905775554745) (lf 927841589735833654)) (node (node (lf 58827831894059) (lf 860280997248581652) (lf 58827831894059) (lf 58827831894059)) (node (lf 48934106587207) (lf 7231970444888118886438) (lf 48934106587207) (lf 48934106587207)) (lf 8658067521) (lf 83566373568528)))) (node (node (node (node (lf 1335429) (lf 119852807651344) (lf 1335429) (lf 1335429)) (node (lf 63225610018867) (lf 1098969576328912934) (lf 63225610018867) (lf 63225610018867)) (node (lf 12691900407449987498056) (lf 1098971775352111146) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3293449)) (node (node (lf 13624500363) (lf 1134990677303099416) (lf 13624500363) (lf 13624500363)) (node (lf 33539064487979) (lf 1044950569250971730) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274567) (lf 8560199080687033729084) (lf 7047274567) (lf 7047274567)) (lf 3391835)) (node (node (lf 84628054252200188107210772) (lf 1135017065582231604) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 127007083520135) (lf 882780299661443080) (lf 127007083520135) (lf 127007083520135)) (lf 16443662515) (lf 138549404860432)) (node (node (lf 1826971) (lf 9150593984532266614870) (lf 1826971) (lf 1826971)) (node (lf 1071978770998050958) (lf 91269397528596) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16846315739) (lf 1135009371618508858))) (node (node (node (lf 4630618117) (lf 981894675969933328) (lf 4630618117) (lf 4630618117)) (node (lf 4094074931) (lf 860290895269298232) (lf 4094074931) (lf 4094074931)) (node (lf 778327) (lf 882803389405626418) (lf 778327) (lf 778327)) (lf 3309861)) (node (node (lf 3422724115) (lf 1008889886931681304) (lf 3422724115) (lf 3422724115)) (node (lf 35738222026805) (lf 16375513183) (lf 35738222026805) (lf 35738222026805)) (node (lf 66528037642341) (lf 111063828348996) (lf 66528037642341) (lf 66528037642341)) (lf 3309929)) (node (node (lf 1946378251) (lf 8265069186607118663734) (lf 1946378251) (lf 1946378251)) (node (lf 48933166964745) (lf 9003056017858387312648) (lf 48933166964745) (lf 48933166964745)) (lf 16712114405) (lf 1008913529116033048)) (node (node (lf 10805813401) (lf 891817738707189768) (lf 10805813401) (lf 10805813401)) (node (lf 794641) (lf 8707691946493453205524) (lf 794641) (lf 794641)) (lf 1153060609606975724) (lf 1008919577168183374))) (node (node (node (lf 11208302727) (lf 119854284357648) (lf 11208302727) (lf 11208302727)) (node (lf 65424633258023) (lf 891820491177246788) (lf 65424633258023) (lf 65424633258023)) (node (lf 13060808272824844976194) (lf 9002857885863061717048) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3506487)) (node (node (lf 10182836931262867980292) (lf 900805692213428252) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 532543) (lf 6789068426640514777096) (lf 532543) (lf 532543)) (node (lf 16846266603) (lf 129755928952906) (lf 16846266603) (lf 16846266603)) (lf 3391869)) (node (node (lf 1286173) (lf 981897974504865856) (lf 1286173) (lf 1286173)) (node (lf 127556839325892) (lf 801717705391882252) (lf 127556839325892) (lf 127556839325892)) (lf 16577781943) (lf 100066497314868)) (node (node (lf 15503646887) (lf 860290892316508172) (lf 15503646887) (lf 15503646887)) (node (lf 16309182611) (lf 9003056024455457079316) (lf 16309182611) (lf 16309182611)) (lf 2105583) (lf 1117012567442522202))) (node (node (node (lf 10268778629) (lf 963853888912785432) (lf 10268778629) (lf 10268778629)) (node (lf 35737953558581) (lf 108858027212870) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876069) (lf 1044936275599753272) (lf 1876069) (lf 1876069)) (lf 3342661)) (node (node (lf 10268893319) (lf 100063074762804) (lf 10268893319) (lf 10268893319)) (node (lf 1663171) (lf 8560090965708674318344) (lf 1663171) (lf 1663171)) (lf 7584210991) (lf 89620398407696)) (node (node (lf 846764701413179532) (lf 1117002666804641864) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 893003) (lf 107761535320076) (lf 893003) (lf 893003)) (lf 141303956185273) (lf 1008913531129298998)) (node (node (lf 129205167022219) (lf 882810540257738772) (lf 129205167022219) (lf 129205167022219)) (node (lf 135804116066455) (lf 882796792335859750) (lf 135804116066455) (lf 135804116066455)) (lf 8657969217) (lf 927825091356721168)))) (node (node (node (node (lf 1335431) (lf 138546787024912) (lf 1335431) (lf 1335431)) (node (lf 11289920815357093109778) (lf 1044940128319766570) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12765696389844703002650) (lf 7305739413381651562546) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3424537)) (node (node (lf 1946296333) (lf 900803495874592792) (lf 1946296333) (lf 1946296333)) (node (lf 94905178124558541550600218) (lf 1826904) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040927463) (lf 1044938474623008828) (lf 16040927463) (lf 16040927463)) (lf 3375457)) (node (node (lf 101715094462601) (lf 117655261069364) (lf 101715094462601) (lf 101715094462601)) (node (lf 8486430125394151096454) (lf 9002893888271801679880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9224480056519836713138) (lf 819744752580083736)) (node (node (lf 1564815) (lf 1135030259722092640) (lf 1564815) (lf 1564815)) (node (lf 794703) (lf 8560054943508725055508) (lf 794703) (lf 794703)) (lf 16846119099) (lf 10939662400))) (node (node (node (lf 9463472261) (lf 1135017065582231568) (lf 9463472261) (lf 9463472261)) (node (lf 4094107701) (lf 945860937456959544) (lf 4094107701) (lf 4094107701)) (node (lf 1827031) (lf 1062947375842787378) (lf 1827031) (lf 1827031)) (lf 3309863)) (node (node (lf 12013707411) (lf 819740897712701468) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860085) (lf 5460866824533992112136) (lf 68723570860085) (lf 68723570860085)) (node (lf 13282196226605860044872) (lf 1098986069003272260) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3457393)) (node (node (lf 3959644171) (lf 900822184887844922) (lf 3959644171) (lf 3959644171)) (node (lf 4899512329) (lf 6789068428839538032652) (lf 4899512329) (lf 4899512329)) (lf 8121147479) (lf 89620667072540)) (node (node (lf 1368227) (lf 12818907144) (lf 1368227) (lf 1368227)) (node (lf 7583899665) (lf 8560136008302017871892) (lf 7583899665) (lf 7583899665)) (lf 1153060609204256956) (lf 981902379597906006))) (node (node (node (lf 11208417415) (lf 136347495825424) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407757334) (lf 945863686705791044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876163) (lf 107764488110136) (lf 1876163) (lf 1876163)) (lf 3506491)) (node (node (lf 10537312403) (lf 7600959364060951412764) (lf 10537312403) (lf 10537312403)) (node (lf 1564859) (lf 666607517547266056) (lf 1564859) (lf 1564859)) (node (lf 16040943787) (lf 1062977062656868440) (lf 16040943787) (lf 16040943787)) (lf 3506557)) (node (node (lf 10478020865789331144716) (lf 123152819290176) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 127556839309448) (lf 7453313345080875483148) (lf 127556839309448) (lf 127556839309448)) (lf 66528306077785) (lf 117660831105076)) (node (node (lf 1908903) (lf 105012756414476) (lf 1908903) (lf 1908903)) (node (lf 16443400341) (lf 7231925408891845099558) (lf 16443400341) (lf 16443400341)) (lf 2056383) (lf 1117015863829921888))) (node (node (node (lf 900803497552822404) (lf 819738699360550936) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 66524816023607) (lf 1044943972181205062) (lf 66524816023607) (lf 66524816023607)) (node (lf 860261) (lf 134152767569976) (lf 860261) (lf 860261)) (lf 3293511)) (node (node (lf 14429642899) (lf 1008908577555300404) (lf 14429642899) (lf 14429642899)) (node (lf 15369576645) (lf 7231952413996934955016) (lf 15369576645) (lf 15369576645)) (lf 16040911055) (lf 100066497314832)) (node (node (lf 221199) (lf 9150548944137946316878) (lf 221199) (lf 221199)) (node (lf 7315480589) (lf 9395961868) (lf 7315480589) (lf 7315480589)) (lf 1153058410315186360) (lf 1135007172595253302)) (node (node (lf 1941675) (lf 9932890132) (lf 1941675) (lf 1941675)) (node (lf 1108007568553853078) (lf 8707755006783841157158) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17249018081) (lf 1116976278524854288))))) (node (node (node (node (node (lf 90117) (lf 1134992876326060048) (lf 90117) (lf 90117)) (node (lf 25841409253391) (lf 1062930883168428052) (lf 25841409253391) (lf 25841409253391)) (node (lf 66526426882121) (lf 9003074048749571244070) (lf 66526426882121) (lf 66526426882121)) (lf 3285391)) (node (node (lf 10403029131) (lf 9150404799263056248856) (lf 10403029131) (lf 10403029131)) (node (lf 66524816023577) (lf 1062960569982378058) (lf 66524816023577) (lf 66524816023577)) (node (lf 15906709733) (lf 882808886963765308) (lf 15906709733) (lf 15906709733)) (lf 3424599)) (node (node (lf 1253401) (lf 7516717108) (lf 1253401) (lf 1253401)) (node (lf 98531217785703672605851654) (lf 7231970428395444469768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7852679251) (lf 113260637044752)) (node (node (lf 1319063) (lf 9298140911126400680014) (lf 1319063) (lf 1319063)) (node (lf 1695823) (lf 129751768203276) (lf 1695823) (lf 1695823)) (lf 8389615707) (lf 963872585778118714))) (node (node (node (lf 7158066364012550996100) (lf 102262098051088) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837769598262853778) (lf 882810542271004722) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 999919527894007962) (lf 9002839868166017318962) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440925)) (node (node (lf 5301985295) (lf 8265069170114444247064) (lf 5301985295) (lf 5301985295)) (node (lf 138001260109995) (lf 15570821224) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040911015) (lf 134153036005436) (lf 16040911015) (lf 16040911015)) (lf 3162467)) (node (node (lf 720660063086346376) (lf 900819985864589366) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 48933166964805) (lf 9002920909869565952008) (lf 48933166964805) (lf 48933166964805)) (lf 68727329300533) (lf 89620398735384)) (node (node (lf 6509830173) (lf 860268901815189512) (lf 6509830173) (lf 6509830173)) (node (lf 7584096335) (lf 801722103438393364) (lf 7584096335) (lf 7584096335)) (lf 14020102025499227619388) (lf 1008916278633300040))) (node (node (node (lf 13221666949) (lf 1117005965339246608) (lf 13221666949) (lf 13221666949)) (node (lf 7852171285) (lf 1044936275599810616) (lf 7852171285) (lf 7852171285)) (node (lf 15101313184) (lf 7231970454783723536440) (lf 15101313184) (lf 15101313184)) (lf 3457327)) (node (node (lf 7748434236364146507923) (lf 85769423585308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570810909) (lf 7305541231908302716936) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638241481) (lf 9003074065242245660740) (lf 15638241481) (lf 15638241481)) (lf 3424633)) (node (node (lf 14698127515) (lf 9298059835337991585850) (lf 14698127515) (lf 14698127515)) (node (lf 5973286921) (lf 6567788564747913576460) (lf 5973286921) (lf 5973286921)) (lf 16712130803) (lf 963877533110681628)) (node (node (lf 19596607492) (lf 1062954524547579912) (lf 19596607492) (lf 19596607492)) (node (lf 12470512451469747699730) (lf 1044916484390453268) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 1007711) (lf 1117010368419266646))) (node (node (node (lf 40133852274697) (lf 7895909108658213191704) (lf 40133852274697) (lf 40133852274697)) (node (lf 135801968418983) (lf 14966882372) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892515) (lf 108863999754296) (lf 1892515) (lf 1892515)) (lf 3506497)) (node (node (lf 702645114753925252) (lf 8043708243428550230044) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11806492703664705601568) (lf 6567788562548890320904) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1941613) (lf 134156257230956) (lf 1941613) (lf 1941613)) (lf 3441023)) (node (node (lf 103914654638229) (lf 963880278936961096) (lf 103914654638229) (lf 103914654638229)) (node (lf 129207314768011) (lf 9002839847275296391180) (lf 129207314768011) (lf 129207314768011)) (lf 113643749955258445950812216) (lf 837769597188259894)) (node (node (lf 15637880969) (lf 1044940126306500620) (lf 15637880969) (lf 15637880969)) (node (lf 134154513055892) (lf 8560118003799113007142) (lf 134154513055892) (lf 134154513055892)) (lf 8658067577) (lf 138549404860528)))) (node (node (node (node (lf 1106053) (lf 109955995041808) (lf 1106053) (lf 1106053)) (node (lf 1466419) (lf 14966636582) (lf 1466419) (lf 1466419)) (node (lf 53332287234073) (lf 8560118005998136262698) (lf 53332287234073) (lf 53332287234073)) (lf 3178761)) (node (node (lf 13624270987) (lf 1008889885857677336) (lf 13624270987) (lf 13624270987)) (node (lf 16711622809) (lf 14093639762) (lf 16711622809) (lf 16711622809)) (node (lf 15906676933) (lf 891816086218522684) (lf 15906676933) (lf 15906676933)) (lf 3277145)) (node (node (lf 48930482233353) (lf 963880277192015924) (lf 48930482233353) (lf 48930482233353)) (node (lf 113812943986823) (lf 8560136001704948105224) (lf 113812943986823) (lf 113812943986823)) (lf 16577896691) (lf 123156241842192)) (node (node (lf 1269911) (lf 981902374027870294) (lf 1269911) (lf 1269911)) (node (lf 131405532717199) (lf 6567788569145960087572) (lf 131405532717199) (lf 131405532717199)) (lf 16980599019) (lf 102265521045562))) (node (node (node (lf 73733) (lf 136347495432208) (lf 73733) (lf 73733)) (node (lf 8929061901273685835922) (lf 1044940128856637490) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1826911) (lf 8560136024794692288562) (lf 1826911) (lf 1826911)) (lf 3178789)) (node (node (lf 1140957193) (lf 963853890657894424) (lf 1140957193) (lf 1140957193)) (node (lf 9224227824150619963546) (lf 15838576735) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076870068535266164902) (lf 8560181070686570725444) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178857)) (node (node (lf 828750302635262088) (lf 1116992771199598646) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 7047028807) (lf 129751499767816) (lf 7047028807) (lf 7047028807)) (lf 16712114419) (lf 963877532842246168)) (node (node (lf 4362346513) (lf 860290892048072712) (lf 4362346513) (lf 4362346513)) (node (lf 925769) (lf 6936804515414115024916) (lf 925769) (lf 925769)) (lf 141304224719085) (lf 1117002671837872200))) (node (node (node (lf 4765048839) (lf 1117010363385823248) (lf 4765048839) (lf 4765048839)) (node (lf 31339772698647) (lf 12617244732) (lf 31339772698647) (lf 31339772698647)) (node (lf 827459) (lf 103366441533496) (lf 827459) (lf 827459)) (lf 3359031)) (node (node (lf 29139004465157) (lf 837755296893321244) (lf 29139004465157) (lf 29139004465157)) (node (lf 16980091037) (lf 6124985639985762959368) (lf 16980091037) (lf 16980091037)) (node (lf 7315742763) (lf 1062958370959065158) (lf 7315742763) (lf 7315742763)) (lf 3187075)) (node (node (lf 14698111115) (lf 1117002666804314176) (lf 14698111115) (lf 14698111115)) (node (lf 110514274869385) (lf 6789203536828359393292) (lf 110514274869385) (lf 110514274869385)) (lf 16577880279) (lf 123158389325870)) (node (node (lf 30239724199943) (lf 666609717040283660) (lf 30239724199943) (lf 30239724199943)) (node (lf 14430134419) (lf 129752305074196) (lf 14430134419) (lf 14430134419)) (lf 115457138689183988937637950) (lf 1008926176385433690))) (node (node (node (lf 10268778631) (lf 819738698689445912) (lf 10268778631) (lf 10268778631)) (node (lf 9076653869361651826838) (lf 1062957271447494724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990851) (lf 8560199078488010473528) (lf 1990851) (lf 1990851)) (lf 3195205)) (node (node (lf 5838659591) (lf 100059853537332) (lf 5838659591) (lf 5838659591)) (node (lf 680003) (lf 6789203534629336137736) (lf 680003) (lf 680003)) (lf 16980484331) (lf 100066497421366)) (node (node (lf 846764701413228692) (lf 1008916275210747976) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1053962173196812426) (lf 8560136003903971360780) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 141303956283625) (lf 963870386754863158)) (node (node (lf 1342130966965346314) (lf 860285395295158292) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 65426915254355) (lf 846767995316830246) (lf 65426915254355) (lf 65426915254355)) (lf 8658034801) (lf 819738698689216528)))) (node (node (node (node (lf 1597573) (lf 123151745187856) (lf 1597573) (lf 1597573)) (node (lf 63225475784723) (lf 882810541734133802) (lf 63225475784723) (lf 63225475784723)) (node (lf 12691792317210438467608) (lf 9003056036550084984874) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3490065)) (node (node (lf 7453250302387237781643) (lf 7896107267041817853976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32439015923739) (lf 1098993770618060882) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274535) (lf 9002920938456868274236) (lf 7047274535) (lf 7047274535)) (lf 3490139)) (node (node (lf 84628054252200188107210760) (lf 1008919572671742004) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 127008023109831) (lf 107761266884616) (lf 127008023109831) (lf 127008023109831)) (lf 16577880243) (lf 138551552344080)) (node (node (lf 1237135) (lf 1117010363386036310) (lf 1237135) (lf 1237135)) (node (lf 1071978770998018190) (lf 8707610881700160389140) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16846315707) (lf 1135014320964337722))) (node (node (node (lf 172037) (lf 1008916274136809488) (lf 172037) (lf 172037)) (node (lf 3557187605) (lf 846777891391242296) (lf 3557187605) (lf 3557187605)) (node (lf 778319) (lf 8560172053591711318066) (lf 778319) (lf 778319)) (lf 3326245)) (node (node (lf 5570207763) (lf 9150593950447406153752) (lf 5570207763) (lf 5570207763)) (node (lf 35738222026781) (lf 1062977068226936936) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642313) (lf 13154058308) (lf 66528037642313) (lf 66528037642313)) (lf 3342697)) (node (node (lf 3959660571) (lf 9150512902146787754038) (lf 3959660571) (lf 3959660571)) (node (lf 57729259986953) (lf 9003074032256896827400) (lf 57729259986953) (lf 57729259986953)) (lf 16980549861) (lf 89620399128600)) (node (node (lf 15100813469) (lf 891787499385962504) (lf 15100813469) (lf 15100813469)) (node (lf 925713) (lf 9002839851673342902292) (lf 925713) (lf 925713)) (lf 1153060609606975676) (lf 1008919579315667022))) (node (node (node (lf 13355786375) (lf 123152819290128) (lf 13355786375) (lf 13355786375)) (node (lf 65424633159703) (lf 891820484734795844) (lf 65424633159703) (lf 65424633159703)) (node (lf 1892581) (lf 7305793459875714990136) (lf 1892581) (lf 1892581)) (lf 3359035)) (node (node (lf 10182836931263069331460) (lf 1008892084880932892) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 516155) (lf 6936642379230459625480) (lf 516155) (lf 516155)) (node (lf 15906726091) (lf 15570108504) (lf 15906726091) (lf 15906726091)) (lf 3416479)) (node (node (lf 33537050976269) (lf 1008919572671742016) (lf 33537050976269) (lf 33537050976269)) (node (lf 110514207752328) (lf 97865930522636) (lf 110514207752328) (lf 110514207752328)) (lf 16577650871) (lf 102265520603188)) (node (node (lf 1035927981061849222) (lf 882810539720867852) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8929206034056095482002) (lf 9002776811174164250662) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2105535) (lf 1135026963804553306))) (node (node (node (lf 110511187370117) (lf 1008889885857579032) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339772813337) (lf 13288333382) (lf 31339772813337) (lf 31339772813337)) (node (lf 7315726437) (lf 1098979471933505592) (lf 7315726437) (lf 7315726437)) (lf 3162439)) (node (node (lf 12282175639) (lf 1116992771199516724) (lf 12282175639) (lf 12282175639)) (node (lf 1728707) (lf 8707664918298619166728) (lf 1728707) (lf 1728707)) (lf 7449960527) (lf 89620666875920)) (node (node (lf 270363) (lf 1135017065582559304) (lf 270363) (lf 270363)) (node (lf 614413) (lf 891789697939456012) (lf 614413) (lf 614413)) (lf 1153058410315284712) (lf 100066497790006)) (node (node (lf 1053944578863022218) (lf 909832138022010900) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1108007568553951430) (lf 107763280150566) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8657838145) (lf 963853888912556048)))) (node (node (node (node (lf 1204363) (lf 100059853537296) (lf 1204363) (lf 1204363)) (node (lf 102816619585683) (lf 1098983323848310826) (lf 102816619585683) (lf 102816619585683)) (node (lf 12765696389844702937114) (lf 828760193877082162) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3490073)) (node (node (lf 10537246859) (lf 9150485864056349065240) (lf 10537246859) (lf 10537246859)) (node (lf 103916399648939) (lf 127556167467096) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577798375) (lf 1062952873400926268) (lf 16577798375) (lf 16577798375)) (lf 3408225)) (node (node (lf 88520954912905) (lf 119854284357684) (lf 88520954912905) (lf 88520954912905)) (node (lf 8486466154191170060422) (lf 891787498916200456) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2007157) (lf 819738699561877528)) (node (node (lf 8191210140627507527822) (lf 105015709261880) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 925775) (lf 6789203541226405904404) (lf 925775) (lf 925775)) (lf 2072701) (lf 13087146048))) (node (node (node (lf 10000343173) (lf 963883575726948368) (lf 10000343173) (lf 10000343173)) (node (lf 3825639445) (lf 105015709204536) (lf 3825639445) (lf 3825639445)) (node (lf 1827023) (lf 1098976173398622258) (lf 1827023) (lf 1827023)) (lf 3326247)) (node (node (lf 14161191059) (lf 837755296490618908) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860061) (lf 6567671468958578475016) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196226605860028488) (lf 127556503011396) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3482023)) (node (node (lf 6107389979) (lf 1008908577555349562) (lf 6107389979) (lf 6107389979)) (node (lf 57730333745221) (lf 7231790286609372577804) (lf 57730333745221) (lf 57730333745221)) (lf 8121147447) (lf 819744752848519196)) (node (node (lf 1400995) (lf 9127583752) (lf 1400995) (lf 1400995)) (node (lf 7584096273) (lf 9002857866071852417044) (lf 7584096273) (lf 7584096273)) (lf 1056891) (lf 1008923975214694486))) (node (node (node (lf 13355901063) (lf 138546787516432) (lf 13355901063) (lf 13355901063)) (node (lf 101717107957927) (lf 107764958036036) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876131) (lf 8560172056890246201400) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 86321931657349) (lf 8265042150715703230492) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564855) (lf 81372987424776) (lf 1564855) (lf 1564855)) (node (lf 16846250187) (lf 1099005860212703320) (lf 16846250187) (lf 16846250187)) (lf 3539325)) (node (node (lf 10478020867438799912972) (lf 1117015860944044096) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 7181393995) (lf 828739303156154380) (lf 7181393995) (lf 7181393995)) (lf 66528306077753) (lf 123158389325876)) (node (node (lf 12416508041) (lf 76972190007308) (lf 12416508041) (lf 12416508041)) (node (lf 16443285653) (lf 801731999043043366) (lf 16443285653) (lf 16443285653)) (lf 2023663) (lf 1117015865977405536))) (node (node (node (lf 2885787659) (lf 7379517368183718068248) (lf 2885787659) (lf 2885787659)) (node (lf 66524279136281) (lf 1098987173548294214) (lf 66524279136281) (lf 66524279136281)) (node (lf 893029) (lf 8707908139066776682552) (lf 893029) (lf 893029)) (lf 3342663)) (node (node (lf 12282159239) (lf 102262098051124) (lf 12282159239) (lf 12282159239)) (node (lf 13490495621) (lf 7305739390291907379208) (lf 13490495621) (lf 13490495621)) (lf 131407344877774) (lf 102265520603152)) (node (node (lf 778267) (lf 9298122896727891165262) (lf 778267) (lf 778267)) (node (lf 892997) (lf 1044912086343942156) (lf 892997) (lf 892997)) (lf 1153058410180968632) (lf 1135014320695902262)) (node (node (lf 1548429) (lf 14966489108) (lf 1548429) (lf 1548429)) (node (lf 9076798001593970114710) (lf 909818390100131878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304157634784) (lf 1134990677302771728))))) (node (node (node (node (node (lf 155655) (lf 3490037776) (lf 155655) (lf 155655)) (node (lf 61026049810471) (lf 1098983322371915796) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106505241) (lf 6789203553321033809962) (lf 48934106505241) (lf 48934106505241)) (lf 3293443)) (node (node (lf 11476770955) (lf 9150422813661565763608) (lf 11476770955) (lf 11476770955)) (node (lf 12416639129) (lf 1098989372571549770) (lf 12416639129) (lf 12416639129)) (node (lf 16443580645) (lf 107764756545596) (lf 16443580645) (lf 16443580645)) (lf 3490135)) (node (node (lf 31337759285257) (lf 136347495432244) (lf 31337759285257) (lf 31337759285257)) (node (lf 98531217821732469624815622) (lf 7305757404690416893960) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7852679219) (lf 117658683621392)) (node (node (lf 1319055) (lf 1008919573745631310) (lf 1319055) (lf 1319055)) (node (lf 5302214727) (lf 134149814779916) (lf 5302214727) (lf 5302214727)) (lf 8389615675) (lf 963877535123947578))) (node (node (node (lf 1089541) (lf 109955995140112) (lf 1089541) (lf 1089541)) (node (lf 1089973376620322978) (lf 891817741525762098) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1126021967331868826) (lf 7231970451485188653106) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3490077)) (node (node (lf 13892706443) (lf 927825093638864920) (lf 13892706443) (lf 13892706443)) (node (lf 7010609527555859234970) (lf 15570108511) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577781959) (lf 8707908141265799938108) (lf 16577781959) (lf 16577781959)) (lf 3195235)) (node (node (lf 828750302635278484) (lf 927841584031465526) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 57729259987013) (lf 1044909887320686600) (lf 57729259987013) (lf 57729259987013)) (lf 13724918087124272316468) (lf 900827138058944536)) (node (node (lf 2214797329) (lf 860280996443275272) (lf 2214797329) (lf 2214797329)) (node (lf 6510206993) (lf 8560090972305744085012) (lf 6510206993) (lf 6510206993)) (lf 14020102025498824900668) (lf 1008916280780783688))) (node (node (node (lf 1105927) (lf 981902372551442448) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337364) (lf 1062950674377728056) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 140752589668512) (lf 7453331383668640809016) (lf 140752589668512) (lf 140752589668512)) (lf 3162419)) (node (node (lf 1220629) (lf 1134992876326256668) (lf 1220629) (lf 1220629)) (node (lf 12685107357) (lf 630578720528236552) (lf 12685107357) (lf 12685107357)) (node (lf 16712016073) (lf 909835982286176326) (lf 16712016073) (lf 16712016073)) (lf 3449251)) (node (node (lf 12550627475) (lf 8265069188806141919290) (lf 12550627475) (lf 12550627475)) (node (lf 7047028745) (lf 7305658327697637818380) (lf 7047028745) (lf 7047028745)) (lf 16712130791) (lf 1008913529384468508)) (node (node (lf 160535408967684) (lf 1062924286098661384) (lf 160535408967684) (lf 160535408967684)) (node (lf 12470512453668770955282) (lf 1062930883168370708) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 974959) (lf 1135024764781297750))) (node (node (node (lf 9739988966106397196292) (lf 8264843990133075312664) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7010591510958326464662) (lf 1044942878508122180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990891) (lf 8560181064089500958776) (lf 1990891) (lf 1990891)) (lf 3522881)) (node (node (lf 1237015) (lf 109958679560238) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705568800) (lf 6936741458422261956616) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8389501035) (lf 9003074085033454960744) (lf 8389501035) (lf 8389501035)) (lf 3473791)) (node (node (lf 103914386137229) (lf 9150548940839411433544) (lf 103914386137229) (lf 103914386137229)) (node (lf 1053962173398212802) (lf 7231970430594467725324) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 113643749955258445145505848) (lf 100066497396790)) (node (node (lf 127555698213000) (lf 1062954524816015372) (lf 127555698213000) (lf 127555698213000)) (node (lf 134154513055892) (lf 8707691956389057855526) (lf 134154513055892) (lf 134154513055892)) (lf 8658067569) (lf 138551552344176)))) (node (node (node (node (lf 1138821) (lf 113254932578320) (lf 1138821) (lf 1138821)) (node (lf 32439284441139) (lf 1044926379995160614) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769369) (lf 846770194340085802) (lf 66526963769369) (lf 66526963769369)) (lf 3211529)) (node (node (lf 11476885643) (lf 83570400428056) (lf 11476885643) (lf 11476885643)) (node (lf 136351858475160) (lf 14966997074) (lf 136351858475160) (lf 136351858475160)) (node (lf 16443547845) (lf 108864268189756) (lf 16443547845) (lf 16443547845)) (lf 3293529)) (node (node (lf 48932092846089) (lf 1008916274136809524) (lf 48932092846089) (lf 48932092846089)) (node (lf 127008023060679) (lf 9002857859474782650376) (lf 127008023060679) (lf 127008023060679)) (lf 16846332147) (lf 10939662352)) (node (node (lf 1269903) (lf 9150566962934502342742) (lf 1269903) (lf 1269903)) (node (lf 1071978770998051014) (lf 7231871355800711905300) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16980599003) (lf 1116994973108994106))) (node (node (node (lf 4630585349) (lf 138546787123216) (lf 4630585349) (lf 4630585349)) (node (lf 3825639475) (lf 1062947375842844722) (lf 3825639475) (lf 3825639475)) (node (lf 794719) (lf 8707709977384637136946) (lf 794719) (lf 794719)) (lf 3195173)) (node (node (lf 10035172900632860393480) (lf 9150548914451132366872) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9224227823600260169882) (lf 15839518828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1908841) (lf 8707755023276515573828) (lf 1908841) (lf 1908841)) (lf 3211625)) (node (node (lf 1269787) (lf 8265042165009354391606) (lf 1269787) (lf 1269787)) (node (lf 4899528713) (lf 134149546344456) (lf 4899528713) (lf 4899528713)) (lf 16980549875) (lf 981891931351760920)) (node (node (lf 6509830161) (lf 882810539452432392) (lf 6509830161) (lf 6509830161)) (node (lf 598033) (lf 101165002326036) (lf 598033) (lf 598033)) (lf 141304224719037) (lf 963883580894396494))) (node (node (node (lf 9597689991) (lf 1135024762163740688) (lf 9597689991) (lf 9597689991)) (node (lf 65424767508519) (lf 1044940129527726140) (lf 65424767508519) (lf 65424767508519)) (node (lf 942183) (lf 8560136028093227171896) (lf 942183) (lf 942183)) (lf 3408183)) (node (node (lf 10182728842672787832836) (lf 8264979100320919928860) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138551150198940) (lf 6272559592575707807752) (lf 138551150198940) (lf 138551150198940)) (node (lf 7181262891) (lf 1062960569982320714) (lf 7181262891) (lf 7181262891)) (lf 3219847)) (node (node (lf 14698373275) (lf 1135017065582231616) (lf 14698373275) (lf 14698373275)) (node (lf 128106595147913) (lf 6936777489418304241676) (lf 128106595147913) (lf 128106595147913)) (lf 16577880247) (lf 10939662382)) (node (node (lf 1324114369164140550) (lf 860285394758287372) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 16309248211) (lf 134150351650836) (lf 16309248211) (lf 16309248211)) (lf 2105595) (lf 119857707090010))) (node (node (node (lf 110511187370119) (lf 83567179104280) (lf 110511187370119) (lf 110511187370119)) (node (lf 9076653868811560468630) (lf 1098986074036666436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990819) (lf 8707773031077955321912) (lf 1990819) (lf 1990819)) (lf 3260741)) (node (node (lf 5838921751) (lf 900819985864507444) (lf 5838921751) (lf 5838921751)) (node (lf 1614019) (lf 6936777487219280986120) (lf 1614019) (lf 1614019)) (lf 16980484325) (lf 10939293760)) (node (node (lf 846764701413228684) (lf 9150593976835685220424) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8634058124478159274122) (lf 9002857861673805905932) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 141303956283577) (lf 963877534855512118)) (node (node (lf 12550758539) (lf 860288693830090772) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038939215151126) (lf 103365233573926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8658034785) (lf 83567178874896)))) (node (node (node (node (lf 1138823) (lf 7516618768) (lf 1138823) (lf 1138823)) (node (lf 63225878470707) (lf 945860936517435434) (lf 63225878470707) (lf 63225878470707)) (node (lf 12691900407449987383320) (lf 6936804531906789441586) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3277077)) (node (node (lf 1155085) (lf 8043681219631762702360) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550665770) (lf 1564760) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7986798631) (lf 115461338054716) (lf 7986798631) (lf 7986798631)) (lf 3539291)) (node (node (lf 84122774184073) (lf 113257214492724) (lf 84122774184073) (lf 84122774184073)) (node (lf 118211393151111) (lf 8560172030501967134728) (lf 118211393151111) (lf 118211393151111)) (lf 16846315699) (lf 107212584632344)) (node (node (lf 1564823) (lf 1008926170815397978) (lf 1564823) (lf 1564823)) (node (lf 8781650092016033906830) (lf 765693306419363860) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16846250203) (lf 109962102112320))) (node (node (node (lf 4630683653) (lf 109958679560208) (lf 4630683653) (lf 4630683653)) (node (lf 7852171315) (lf 1004406083345154104) (lf 7852171315) (lf 7852171315)) (node (lf 1843423) (lf 11946098738) (lf 1843423) (lf 1843423)) (lf 3162407)) (node (node (lf 10134659219) (lf 1116976278525575192) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311931) (lf 1099005865245966440) (lf 68723839311931) (lf 68723839311931)) (node (lf 13282160193960349040712) (lf 1044942872669519940) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3285391)) (node (node (lf 6107144219) (lf 9150593966940080570422) (lf 6107144219) (lf 6107144219)) (node (lf 5973286981) (lf 6124985642184786214924) (lf 5973286981) (lf 5973286981)) (lf 1135043461982863588) (lf 1116982327987077144)) (node (node (lf 15100813465) (lf 105012487979016) (lf 15100813465) (lf 15100813465)) (node (lf 7584096329) (lf 846758099712180244) (lf 7584096329) (lf 7584096329)) (lf 1153060609606910140) (lf 113260637323342))) (node (node (node (lf 11208351879) (lf 1117015860944044048) (lf 11208351879) (lf 11208351879)) (node (lf 93694038668630720082395158) (lf 909834889686761540) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1925349) (lf 7453367412465659838520) (lf 1925349) (lf 1925349)) (lf 3391803)) (node (node (lf 86321931657363) (lf 1116978477548437532) (lf 86321931657363) (lf 86321931657363)) (node (lf 516151) (lf 7231790284410349322248) (lf 516151) (lf 516151)) (node (lf 15906726059) (lf 15838576728) (lf 15906726059) (lf 15906726059)) (lf 3441021)) (node (node (lf 10478020867438799962132) (lf 113257214492736) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1044945627757707400) (lf 8560090967907697573900) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2039929) (lf 10939269172)) (node (node (lf 1515687) (lf 909832137485139980) (lf 1515687) (lf 1515687)) (node (lf 16443400389) (lf 6789203551122010554406) (lf 16443400389) (lf 16443400389)) (lf 2056439) (lf 123156241973344))) (node (node (node (lf 13490004101) (lf 83570400329752) (lf 13490004101) (lf 13490004101)) (node (lf 66524279136309) (lf 14966898758) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852597349) (lf 127555697705016) (lf 7852597349) (lf 7852597349)) (lf 3211591)) (node (node (lf 14429659287) (lf 102258876825652) (lf 14429659287) (lf 14429659287)) (node (lf 1613893) (lf 9002812823478508863496) (lf 1613893) (lf 1613893)) (lf 7449731119) (lf 10939121680)) (node (node (lf 778273) (lf 8265105228598277226574) (lf 778273) (lf 778273)) (node (lf 7315480645) (lf 909804096448970764) (lf 7315480645) (lf 7315480645)) (lf 1153058410315284664) (lf 1116992774085738550)) (node (node (lf 1548459) (lf 945860935041040404) (lf 1548459) (lf 1548459)) (node (lf 999917328870719638) (lf 9002893904764476096550) (lf 999917328870719638) (lf 999917328870719638)) (lf 17249050873) (lf 1008889885857349648)))) (node (node (node (node (lf 1335435) (lf 1116992771199516688) (lf 1335435) (lf 1335435)) (node (lf 133603213631667) (lf 860288695843356722) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407855819) (lf 101167015591986) (lf 138003407855819) (lf 138003407855819)) (lf 3522841)) (node (node (lf 10537246853) (lf 9298059816646293913624) (lf 10537246853) (lf 10537246853)) (node (lf 103916399648923) (lf 127550328922200) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638257863) (lf 1098981670956761148) (lf 15638257863) (lf 15638257863)) (lf 3440993)) (node (node (lf 101715631349909) (lf 123152819290164) (lf 101715631349909) (lf 101715631349909)) (node (lf 8486466157489704943750) (lf 8560181037701221892104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 68727597867123) (lf 878301993096364056)) (node (node (lf 2214830105) (lf 127556167467103) (lf 2214830105) (lf 2214830105)) (node (lf 647185) (lf 6936777493816350752788) (lf 647185) (lf 647185)) (lf 70926889558125) (lf 136350381572160))) (node (node (node (lf 13221568645) (lf 981897974504865808) (lf 13221568645) (lf 13221568645)) (node (lf 7852204085) (lf 12819300408) (lf 7852204085) (lf 7852204085)) (node (lf 1843297) (lf 134152364916786) (lf 1843297) (lf 1843297)) (lf 3162411)) (node (node (lf 12013723795) (lf 85766202359836) (lf 12013723795) (lf 12013723795)) (node (lf 35738221977629) (lf 6789032397843495747592) (lf 35738221977629) (lf 35738221977629)) (node (lf 16712016103) (lf 129755526299716) (lf 16712016103) (lf 16712016103)) (lf 3539313)) (node (node (lf 10537361555) (lf 1135009369000771642) (lf 10537361555) (lf 10537361555)) (node (lf 48933166948361) (lf 666609716570521612) (lf 48933166948361) (lf 48933166948361)) (lf 7986896951) (lf 837759151358033948)) (node (node (lf 1466531) (lf 14966390792) (lf 1466531) (lf 1466531)) (node (lf 1728595) (lf 882786896731209748) (lf 1728595) (lf 1728595)) (lf 1056863) (lf 1008923977362178134))) (node (node (node (lf 13356032135) (lf 6715317487938654404632) (lf 13356032135) (lf 13356032135)) (node (lf 101717107957911) (lf 107758515585092) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925351) (lf 8707746009480191049784) (lf 1925351) (lf 1925351)) (lf 3375425)) (node (node (lf 10537345173) (lf 900805694897848348) (lf 10537345173) (lf 10537345173)) (node (lf 11806208975238779568160) (lf 8559955857719852957704) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16846250155) (lf 1099008059235991640) (lf 16846250155) (lf 16846250155)) (lf 3359103)) (node (node (lf 86322065875085) (lf 136347495825472) (lf 86322065875085) (lf 86322065875085)) (node (lf 129207314800843) (lf 101164465455116) (lf 129207314800843) (lf 129207314800843)) (lf 66528305946681) (lf 10939662388)) (node (node (lf 1515657) (lf 12818939916) (lf 1515657) (lf 1515657)) (node (lf 16376283332) (lf 8707664934791293583398) (lf 16376283332) (lf 16376283332)) (lf 2023615) (lf 1135030262339436640))) (node (node (node (lf 5033287691) (lf 7600878297068635340824) (lf 5033287691) (lf 5033287691)) (node (lf 35737953542169) (lf 13556768842) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852564549) (lf 9003056044246666379320) (lf 7852564549) (lf 7852564549)) (lf 3162451)) (node (node (lf 14429642887) (lf 1135009369000722484) (lf 14429642887) (lf 14429642887)) (node (lf 1026930679425286276) (lf 101164197019656) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7584194665) (lf 10939269136)) (node (node (lf 778263) (lf 8265123242996786741326) (lf 778263) (lf 778263)) (node (lf 565261) (lf 1062926485121859596) (lf 565261) (lf 565261)) (lf 2056315) (lf 102265520652346)) (node (node (lf 1941693) (lf 1044940126843371540) (lf 1941693) (lf 1941693)) (node (lf 53332287348809) (lf 9002920926362240368678) (lf 53332287348809) (lf 53332287348809)) (lf 3162371) (lf 85765396856848))))) (node (node (node (node (node (lf 548871) (lf 100059182432272) (lf 548871) (lf 548871)) (node (lf 11142328850567594852366) (lf 846767995786592294) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 66526426882073) (lf 6936777505910978658346) (lf 66526426882073) (lf 66526426882073)) (lf 3318163)) (node (node (lf 13624254603) (lf 900803493190172696) (lf 13624254603) (lf 13624254603)) (node (lf 16711622839) (lf 115461539430482) (lf 16711622839) (lf 16711622839)) (node (lf 15638241477) (lf 8560172059089269456956) (lf 15638241477) (lf 15638241477)) (lf 3178841)) (node (node (lf 48929945329673) (lf 138546787123252) (lf 48929945329673) (lf 48929945329673)) (node (lf 118211393167559) (lf 846751502642413576) (lf 118211393167559) (lf 118211393167559)) (lf 7986896947) (lf 119857706909712)) (node (node (lf 1564833) (lf 9150593980134220103758) (lf 1564833) (lf 1564833)) (node (lf 131405532717255) (lf 9003056020057410568204) (lf 131405532717255) (lf 131405532717255)) (lf 8255135803) (lf 981886984287633466))) (node (node (node (lf 872488965) (lf 123151745286160) (lf 872488965) (lf 872488965)) (node (lf 1089971177395601554) (lf 105015306551346) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1126021967331803290) (lf 846774592386596914) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3522845)) (node (node (lf 13892706439) (lf 9150512885654113337368) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150620029098) (lf 15571083368) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577781927) (lf 9003056046445689634876) (lf 16577781927) (lf 16577781927)) (lf 3309923)) (node (node (lf 828746454143238280) (lf 1008906378532094006) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 40136939708425) (lf 1062924286098604040) (lf 40136939708425) (lf 40136939708425)) (lf 13724936101522781798452) (lf 927848735823216664)) (node (node (lf 4362346521) (lf 860285394489851912) (lf 4362346521) (lf 4362346521)) (node (lf 7583948817) (lf 8707664924895688933396) (lf 7583948817) (lf 7583948817)) (lf 139105067245805) (lf 109962102440008))) (node (node (node (lf 2617319431) (lf 1008923970718318608) (lf 2617319431) (lf 2617319431)) (node (lf 1499191) (lf 1098983324787834936) (lf 1499191) (lf 1499191)) (node (lf 140752589668512) (lf 7748479288848530505784) (lf 140752589668512) (lf 140752589668512)) (lf 3391797)) (node (node (lf 29139004465171) (lf 819740898383806492) (lf 29139004465171) (lf 29139004465171)) (node (lf 16980091067) (lf 76974940848136) (lf 16980091067) (lf 16980091067)) (node (lf 1117020816129425608) (lf 13288276038) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506553)) (node (node (lf 14698111123) (lf 1008916274136809536) (lf 14698111123) (lf 14698111123)) (node (lf 57730333745161) (lf 747674509863337996) (lf 57730333745161) (lf 57730333745161)) (lf 16712130775) (lf 89620667564060)) (node (node (lf 160535408967684) (lf 1098983321566609416) (lf 160535408967684) (lf 160535408967684)) (node (lf 14698602707) (lf 1098959680724205588) (lf 14698602707) (lf 14698602707)) (lf 974943) (lf 1135024766928781398))) (node (node (node (lf 9740205138888510980100) (lf 702645112269930520) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076653869361651925158) (lf 1044942872669577284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925315) (lf 8707755016679445807160) (lf 1925315) (lf 1925315)) (lf 3547567)) (node (node (lf 3691192343) (lf 1117002666804314158) (lf 3691192343) (lf 3691192343)) (node (lf 565315) (lf 7305676339897124077576) (lf 565315) (lf 565315)) (lf 68727060930661) (lf 3539327)) (node (node (lf 6936696433977169445004) (lf 8265123239698251857992) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 981897982089117834) (lf 846753701665669132) (lf 981897982089117834) (lf 981897982089117834)) (lf 136905775554793) (lf 900819991971561526)) (node (node (lf 32438747488267) (lf 1098983321835044876) (lf 32438747488267) (lf 32438747488267)) (node (lf 16376168596) (lf 9002839861568947552294) (lf 16376168596) (lf 16376168596)) (lf 8658067553) (lf 702645106632753168)))) (node (node (node (node (lf 1204357) (lf 117653515960336) (lf 1204357) (lf 1204357)) (node (lf 30240126951443) (lf 1062940778773078054) (lf 30240126951443) (lf 30240126951443)) (node (lf 66526426767385) (lf 9002857878166480322602) (lf 66526426767385) (lf 66526426767385)) (lf 3260681)) (node (node (lf 13624369291) (lf 1116976278525181976) (lf 13624369291) (lf 13624369291)) (node (lf 1531963) (lf 1044950575089516626) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 8560181066288524214332) (lf 1892455) (lf 1892455)) (lf 3342681)) (node (node (lf 84626873552489231146975240) (lf 109958679560244) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 118210990497927) (lf 7305793433487435923464) (lf 118210990497927) (lf 118210990497927)) (lf 16443662547) (lf 136350381572112)) (node (node (lf 1564827) (lf 1008923971792142422) (lf 1564827) (lf 1564827)) (node (lf 999912930287337614) (lf 747678907909849108) (lf 999912930287337614) (lf 999912930287337614)) (lf 16980598971) (lf 1116999922454822970))) (node (node (node (lf 106501) (lf 927851479636181008) (lf 106501) (lf 106501)) (node (lf 31339638579221) (lf 1098983324385181746) (lf 31339638579221) (lf 31339638579221)) (node (lf 778331) (lf 9002857882564526833714) (lf 778331) (lf 778331)) (lf 3260709)) (node (node (lf 1204243) (lf 9150566928849641881624) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 16376127604) (lf 1548349) (lf 1548349)) (node (lf 66528037642343) (lf 909834882774548548) (lf 66528037642343) (lf 66528037642343)) (lf 3260777)) (node (node (lf 1946378259) (lf 9150485880549023481910) (lf 1946378259) (lf 1946378259)) (node (lf 57730333745223) (lf 8707908112678497615880) (lf 57730333745223) (lf 57730333745223)) (lf 16980582645) (lf 1008895936929988632)) (node (node (lf 6510092321) (lf 882780300131205128) (lf 6510092321) (lf 6510092321)) (node (lf 925793) (lf 8560117993903508357140) (lf 925793) (lf 925793)) (lf 139104664527037) (lf 963883583041880142))) (node (node (node (lf 10134560903) (lf 1008926169741606928) (lf 10134560903) (lf 10134560903)) (node (lf 30239992635415) (lf 1098981670956818492) (lf 30239992635415) (lf 30239992635415)) (node (lf 843843) (lf 8707709980683172020280) (lf 843843) (lf 843843)) (lf 3424567)) (node (node (lf 10182836929063844724740) (lf 9297996768450533867548) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564735) (lf 6567707497755597504520) (lf 1564735) (lf 1564735)) (node (lf 16040960235) (lf 127556905664586) (lf 16040960235) (lf 16040960235)) (lf 3375485)) (node (node (lf 8043618171440365453450) (lf 963883575726948416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128106595131529) (lf 7231925394598193938444) (lf 128106595131529) (lf 128106595131529)) (lf 16577781975) (lf 136352529055790)) (node (node (lf 12282290311) (lf 860288693293219852) (lf 12282290311) (lf 12282290311)) (node (lf 14698569875) (lf 8707908119275567382548) (lf 14698569875) (lf 14698569875)) (lf 2105591) (lf 119859854573658))) (node (node (node (lf 13490004103) (lf 900803493190074392) (lf 13490004103) (lf 13490004103)) (node (lf 1515577) (lf 108864469663814) (lf 1515577) (lf 1515577)) (node (lf 8929278100447367282850) (lf 12348751928) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293509)) (node (node (lf 10268893331) (lf 1008906378532012084) (lf 10268893331) (lf 10268893331)) (node (lf 1630403) (lf 801715506368626696) (lf 1630403) (lf 1630403)) (lf 138554371817700) (lf 10939662403)) (node (node (lf 846763051944411276) (lf 9298167929425630068808) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 614469) (lf 882782498684698636) (lf 614469) (lf 614469)) (lf 136905641238713) (lf 981884785264377910)) (node (node (lf 15772115115) (lf 860290892853379092) (lf 15772115115) (lf 15772115115)) (node (lf 103367511432038939215052822) (lf 9002857875967457067046) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8658034753) (lf 900803493189845008)))) (node (node (node (node (lf 1204359) (lf 136347495333904) (lf 1204359) (lf 1204359)) (node (lf 11289920813158069854226) (lf 12819185706) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1794139) (lf 7231952437086679138354) (lf 1794139) (lf 1794139)) (lf 3293461)) (node (node (lf 1946263563) (lf 8265042148516679974936) (lf 1946263563) (lf 1946263563)) (node (lf 94905178124558541550665754) (lf 778328) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6912794663) (lf 12617187388) (lf 6912794663) (lf 6912794663)) (lf 3318163)) (node (node (lf 101715094462613) (lf 1008923970718318644) (lf 101715094462613) (lf 101715094462613)) (node (lf 7896134315035445444742) (lf 8707745983091911983112) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16309182643) (lf 107212584681496)) (node (node (lf 1826967) (lf 1117015860944175200) (lf 1826967) (lf 1826967)) (node (lf 647241) (lf 93468420816916) (lf 647241) (lf 647241)) (lf 16846250171) (lf 123156241842240))) (node (node (node (lf 565253) (lf 1117002666804314128) (lf 565253) (lf 565253)) (node (lf 64324987412501) (lf 891813887665029176) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827035) (lf 1044932977064869938) (lf 1827035) (lf 1827035)) (lf 3211559)) (node (node (lf 10403094675) (lf 9298275989428408090648) (lf 10403094675) (lf 10403094675)) (node (lf 33539064504349) (lf 1099008064269221996) (lf 33539064504349) (lf 33539064504349)) (node (lf 13282196222757368004680) (lf 1062957271447437380) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3441009)) (node (node (lf 3959644179) (lf 1116992771199991862) (lf 3959644179) (lf 3959644179)) (node (lf 7047028805) (lf 6567707499954620760076) (lf 7047028805) (lf 7047028805)) (lf 2023543) (lf 1116999920173121560)) (node (node (lf 123156108116120) (lf 74773166751752) (lf 123156108116120) (lf 123156108116120)) (node (lf 6510157841) (lf 103364025614356) (lf 6510157841) (lf 6510157841)) (lf 1139548161054703804) (lf 1117005970372755534))) (node (node (node (lf 13355835527) (lf 1135030259721961488) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730989123407855638) (lf 909834883244310596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990885) (lf 882806687940509752) (lf 1990885) (lf 1990885)) (lf 3440955)) (node (node (lf 10268876947) (lf 1134992876326354972) (lf 10268876947) (lf 10268876947)) (node (lf 516143) (lf 7305577260705321746440) (lf 516143) (lf 516143)) (node (lf 16040943819) (lf 16375513176) (lf 16040943819) (lf 16040943819)) (lf 3473789)) (node (node (lf 10478020867438799962124) (lf 1117005965339246656) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 127556839325832) (lf 7231952416195958210572) (lf 127556839325832) (lf 127556839325832)) (lf 66528440295513) (lf 117658683621428)) (node (node (lf 1368201) (lf 945860934504169484) (lf 1368201) (lf 1368201)) (node (lf 14161584277) (lf 6936777503711955402790) (lf 14161584277) (lf 14161584277)) (lf 2056431) (lf 123158389456992))) (node (node (node (lf 13490135177) (lf 1116976278525083672) (lf 13490135177) (lf 13490135177)) (node (lf 35737953558553) (lf 1044943978019749958) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047258181) (lf 129754720993336) (lf 7047258181) (lf 7047258181)) (lf 3260743)) (node (node (lf 12282159251) (lf 900822184887795764) (lf 12282159251) (lf 12282159251)) (node (lf 11953940559313576148996) (lf 6936804508817045258248) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040943823) (lf 10939170832)) (node (node (lf 221207) (lf 963883577471844430) (lf 221207) (lf 221207)) (node (lf 5033730061) (lf 111060070252556) (lf 5033730061) (lf 5033730061)) (lf 1121531563521933496) (lf 1116999922186387510)) (node (node (lf 1400973) (lf 105013293285396) (lf 1400973) (lf 1400973)) (node (lf 1108007568553951382) (lf 7453376409769309945894) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17249050849) (lf 83570400100368)))) (node (node (node (node (lf 1335443) (lf 900822184887795728) (lf 1335443) (lf 1335443)) (node (lf 133602945163411) (lf 860290894866645042) (lf 133602945163411) (lf 133602945163411)) (node (lf 120410684874907) (lf 8560118010396182773810) (lf 120410684874907) (lf 120410684874907)) (lf 3375389)) (node (node (lf 85771370446980) (lf 7896134288639582126104) (lf 85771370446980) (lf 85771370446980)) (node (lf 138001394393267) (lf 129749620613208) (lf 138001394393267) (lf 138001394393267)) (node (lf 15638257831) (lf 127555966140476) (lf 15638257831) (lf 15638257831)) (lf 3490145)) (node (node (lf 101715631349897) (lf 136347495825460) (lf 101715631349897) (lf 101715631349897)) (node (lf 1646665) (lf 8707754990291166740488) (lf 1646665) (lf 1646665)) (lf 68727597867061) (lf 837753098071392280)) (node (node (lf 2214830097) (lf 860264503768612872) (lf 2214830097) (lf 2214830097)) (node (lf 7583948873) (lf 7231925398996240449556) (lf 7583948873) (lf 7583948873)) (lf 68727329366077) (lf 138549404860480))) (node (node (node (lf 10000375941) (lf 1008919572671741968) (lf 10000375941) (lf 10000375941)) (node (lf 4094074901) (lf 12348809272) (lf 4094074901) (lf 4094074901)) (node (lf 12987084341976450662432) (lf 8707908135768241799218) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3309867)) (node (node (lf 12013756563) (lf 900805692213329948) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311925) (lf 6936606350433440595976) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638257865) (lf 8707908145663846449220) (lf 15638257865) (lf 15638257865)) (lf 3277173)) (node (node (lf 10537361547) (lf 8265042167208377647162) (lf 10537361547) (lf 10537361547)) (node (lf 57729259970569) (lf 81373255860236) (lf 57729259970569) (lf 57729259970569)) (lf 7986798647) (lf 89620667170844)) (node (node (lf 19596214276) (lf 1044940126038065160) (lf 19596214276) (lf 19596214276)) (node (lf 12470512453668972421186) (lf 8560172037099036901396) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 1007735) (lf 117658683834454))) (node (node (node (lf 7305658333200028598407) (lf 702645109048705048) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135802102669491) (lf 13154902084) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990887) (lf 9002893914660080746552) (lf 1990887) (lf 1990887)) (lf 3408193)) (node (node (lf 10268876933) (lf 9298059818845317169180) (lf 10268876933) (lf 10268876933)) (node (lf 11806492703664705601592) (lf 8707529810309797806088) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15772246187) (lf 129757942218856) (lf 15772246187) (lf 15772246187)) (lf 3383707)) (node (node (lf 103914386186389) (lf 8265069196502723313736) (lf 103914386186389) (lf 103914386186389)) (node (lf 120410416439435) (lf 8560117989505461846028) (lf 120410416439435) (lf 120410416439435)) (lf 66527500640313) (lf 138549404860468)) (node (node (lf 1908921) (lf 9396019212) (lf 1908921) (lf 1908921)) (node (lf 14094467220) (lf 9002812839971183280166) (lf 14094467220) (lf 14094467220)) (lf 1958079) (lf 1135030264486920288))) (node (node (node (lf 2885902347) (lf 7896026202248525037592) (lf 2885902347) (lf 2885902347)) (node (lf 66524816023605) (lf 14966931530) (lf 66524816023605) (lf 66524816023605)) (node (lf 958565) (lf 9003074058645175894072) (lf 958565) (lf 958565)) (lf 3195219)) (node (node (lf 14429905047) (lf 109955995140148) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821735768226848834) (lf 8560117987306438590472) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 13577380161132323242088) (lf 13086752784)) (node (node (lf 86441664369572614215221262) (lf 981897975981359182) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 892941) (lf 1098955282677694476) (lf 892941) (lf 892941)) (lf 8389615731) (lf 900822190994817082)) (node (node (lf 1941645) (lf 1044916484390510612) (lf 1941645) (lf 1941645)) (node (lf 66526963769431) (lf 1062940778773020710) (lf 66526963769431) (lf 66526963769431)) (lf 3187075) (lf 85766202163216))))))
set_option maxRecDepth 524288 in
private def p19312 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1812369c1b11ac91b4618383f88d9b179c21f46cb8182145c11445a58d7e169202ac03f00a915ee23e857a843f0b6c10f46b186661ac2362c4071a051aee23f8d168d5b0de46a146a1805a21da304c2d70c11016616880588d2f10bc697469385d21ab2333c0331a1900d601a8d2085cb0b44172420785ae081a17fc2e905fd0c16174830484b30b5412c420985ae082212ac2d504a90a56169829485c30b4417042df85a20b7a16ec2d105b90f0e17583c286030ba4180430385d20c0a1dfc2eb077d0f0617583c0883710bc20d46658cce199230ec6670c3905fe350817e8c4b1a84312465b8d421a4a309c6a10c25186e350861a8c67196c31940098d2e0022346c6970d191ae635d86b88c871aec32146498d8a1922341c6c50d051afe36986d08d231b4c34846558da61952323c6d30c8d1a8e36f86a28ca71b7c329464b8dbe192a35ac6b50d7d1a2e35a868a8d131b3434446298d9618a22fec6cb0bf919f6365867c8b971b942e546dd8dce172a353c6e10b951a9637185ca8d471b742e544518d4a1142314c6a308a11816353845082ff18a40bf40098c0a00222fec5fd00110a5e169829685330b4c14c4419885e10621f6c43107d90fbe21883ee878b0bac1e2443f885a10fa6b1c4371ac535760d78d5c9ab70b646ad4d01886e3402253c435094d351621c8d449aa306ec6a84d4d85b23532699c2f11a6534d628b8d349a5b0bc46964d698366111a692c2d31a49347e1748d1e9a470bb46914d0585da3412695c4371a551a0616c8680872b10ec1ca42fd85da0bf2210c43708410db6178836c86cf0bc41b3436585e20d92441c1bd11050e3e21d838e871b10ec1c6439388760e4a133c2db04cd09ae16d826a84db0b6c13642ad85b20ab2153c2d9054d0a9616c82a483a706e40e94223837a088a113c1bd044d0f4e17983d286370bbc18d43fb88720fea1fcc43907f10fde21c83f684cb0b6c132426985b609a2115c1bd045508960de8224845306f411441f3837607ca18ec2ef06390c661778318862f0bbc18b436985e20da21b5c2f106d50fce21c83f287eb10e41fa4429886e10a2212c4370849108e21b8422884f10dc2134443886a110a220c435088135861778d609abf0a246af4d09887234220b8c1bd02e1345616d8d149acf121429a46198d8a18626b2c0dd02451a1635086848c9f1b143274d63829634026b0c05d09520c7217bc2e705ed357e16d854901e609a26aec42d0be610fa679c14919e5189e33386269ab7163c1534d5985b603cc13246c38d8a1b0a6abcb0915b6054c5634d558b9e17542d84d538872153c18683f89aa30bc426f846e888b10d40da85f708890aa616c82a8824306040c58120894f06d422244a3894e128c2f04d4f836204826a6c58f05511ac62488049096e01a4354c6b10c231a5c308460981420822283c4950a0e094422881cd0c121aa2155c2d90555352e16c858f055533262f1851f0b452d6e03d81ea96732ce465a833319512ce619f8327199125b62078960880b101c200840512d92416482810d020e2ce2482cb5b020a2cf2479cb7716e20dd45c14877867e11dc17b486d86fa0dcc658486b90f221ac43688eb050623ca436c27704f62412435c87910ee21ac13c886c9a9317542e685789a8f17942d14d4581ea0fda6a1c377197935060c0818b024534fe16c850d0a220a9a69ec50f07bd19be34b866e9a7706040c581288c2f1a5c30b4d3989e20b5c050820680b317a417040558136016402a80229a6f18f43154cc38b1617d42f046458d961912095c47f08f6330a093c127030604aa69ac0c107a5095e16a8256843f008c67e821f04d134ce04383669a631974320c6df0c81188636986208b17162c2c4846e9a5f04d420d4d2d810e0daa695c591079a1092694c2cb0b6d349e331869f8d421a7a692c58702760a5a691c04305f905c628b80c1044d05be0b7818102e1348611b80b101a1071623c81c49a3f125c02583049a3b019c68dc62d0c1b1b3430646698072027a2bdc66905ed15de2bd85cf0aed34660d881249a2f09042cf85268c0f19bc3038631038534562a980ff04d1344e0418015001a020403c8d11823604540cd4d0f81660342686c47f1a17090c0e34d098aa603fc1fb4d078c5e185635a86148acf159c2b585e09a0b010417e4d0381d214e408985650c361a843634d018b1a1092223c435088d33ee67d811d01c533ee2dc819b022e038a340c597054d16e605b80b5033501660ae81610136066c05a80588b6f16dc2e685b880b306e404f802302ba058402c463b837a33ea1c8c43b07211826304863a8cf318e4339c6970cf117fe2ff86728c7b1b2c31e46038c061a02356c4910605180630086ac8ceb180433a46378d9a18da31ac6cb0c6933fe24984b681fb03e407e802299fb03ec07b802281e303c40778022925716340a1842485c70b4417148838172089a43cc88312560a0413a88789257220c4958273111d220e13f827104fa220a67dc0b90a22089a67cc183031605b267bc185031a05b267ac24118f133c6192833f06762c6a677ccf119de08f41168c2e99e7174c2e681ed055533c611c8cf099df33bc678c2410462308a677cc15046a3142676c96b076220d21cbc3a9075a0e5c41f4ceb80aa016602c819a99d30a14079812699cf00ac019802f1571) (ReplayFast.packedGroup 6 0x124c16c82db044636f411280af003627c42808465006607cc0e28a130c5619f431483c50996133420b8a691c362952042c2d909aa02124d3c333134d288e24884fd065612d2354c0670d5212d250ec55f096d286624884b4941300cc01589a280a328240ec8050942f02cc4e3c2d905b6384411585111525181e11e81c68c0b19cc302405180a2181c4d8c479090229924d6c45d09dd181e50480510c0d269e0248068934b119429a49418206381a338c2d905b629b47048a228c0f181c5514085810a07ca303c6070ce2075c4d64671806e38840eb89b1064a19c2303ce210c0e294419f892f806e19c633881c291cf11740e9460789220ccc024802b0c0e070c31586310c5a17fc3088601060a01a425b840714b5181e01582e90c0e1a82358c6330385182e16c821589be02440f940519c460be402841e7805608d40e24051941238847118471090e123424582db08a6074c02882d908aa00540f98457002e08ac10a804503ce2a6c53782d903e6285c199802b15421244174860b144e08d40e2862b0bfe18a434984cd09960e0c1b48a808c1714145134215938e270c4d889bf134a269c26582e90922141411a86290c5607020f3c2d903e638840f389c7138626c44df89a5134e132c1748491065e15642828da7096d079e71085dd032a0fe45128e2d0662174c2ee857305b207cc0ca818705b625944738941125e0fa410a8a8f143228ac01583d703ce048c4fe81070c15085619882e905b207cc24884b70d561ac45178ab71436085426586288d630cc424884b70d6618cc16d802b0d620714081810d046a2872512ca77144a29ec0158505046a15642928dfd038928761468a1c9a0f00a40838d069c47388c5044e2f85b20b6c7044e2d83aa2902715c6030ced212e23c8d8703891c7e01581c48e37101c20688468c1f212c3fc840110a9028e21980a302fd182e05882d905b601a4305860f0bfa185438d871f041a033a3f5c7eb04f21fb2714c0691c4f183431681c29a0f02c41198d069c4b00243184e238332177c71083930ba6061c71182fb088e20be417839712be0e744194e2385fa076471081d706ad388616d8e1f895201740e94a419482387c550855b1535387e2af855d1569290651d8a410ab2291a70ec975075e25da70dc4d31a59386603c8015013d385e086806885ff124417f4e1580a60c6a709c5590a49384616c82db0182145c1154e0f89a613ba706c03d05f9382e4ae827b12513826288822491fb0acc47e48c589962d6a45ec33d05ed22ee45e88bb056a2312683c0cf1a0e0712703c55505193816199849100920c126fdc0331bf5380e24e831a9c03174c2ee857891db23b4437827711fd37fe2e985dd0ae937f635a862e9bf7033c6fcc6150c5e071a1f6c40707d924e615f805885a70b4c2c286a291ef24e447f82b511ed24e615c82bf127137de15a80ed0a820834138825700b2192c32e4d898a2a36226fac099033e055a6f9c48d1a0937c626a84ee9bdf062c2144ded87022ef268dc0691a36071a6f5c14d0b3210926f4c5f90ae934362fc8d68826334341724097812e04c40ab4de78266161414b4cb1858e352a4c8c5f9088d0fb6074853907d925b632a86a6915314ec13d8560880b10144598897080622a2202c40512da2642456ccb1081622b2668c0ff07f532c66588965081a224a658c3ff0802226a456c40907fa22b2479c5390ac51ab647986ad19620e04668486387fe218a6f2cccd16fa0ddc65b4de3878e0fca6f0c1a7057e17a413e82e09bbf0b640a0819a9bbb05041554ddb9bb6265c42c83a51311376e6ed83bb074e261a6edc8550746210a6dac0ed1b6937660b185b89baf36f46774d938592364a681c1af1a0520be1cc83b1075220ba6eacdd510aa0ebc42c4d4d828235326eac3b11ba70ecc4cb4dd184e220726e7c0d701be008a6e6c3c707ed37166e281470445372e24485349b93011c0e64dc582e237141124dc7819206740aa4dab9b5605526e2c5150849370e01d80789b8308346924dbf841a0a5a6dec0b9044536ee07f83f89b730f1c2ea84249b6f0bcc17884229b6b150412b46e38dc604a409380df01e11b8e035807101e21b8a6d9c01701c536c62e685d11b5f109c6d6c18d072136ae31286589b5306342134da78c02114231fc3c71a1104be0f58047001218fa063c0c7025d3696300866a9b4706cc2214da18b2e07bc1554d8b85b2362a6cfc03b0dc2008a6cec6190cc20b9248fc5f70881205e40b83b3123d36560f68d949b370b8c0ab8d998c4a198a338c67105ed365e2fb8d689b2b086c011413d827a04fc0114d938282352a6c8c5cf04d5363e2e785d50b6936362a585e09b17164c1548d898a2617826c3c4b71b0b18043164d8389ba07ca6c0c597055535fe2fb84469a870b046a142998266161414c4d7d8d7e197a06ac0db01aa008a6bdc0dd024d19c631986709af30b8443b81129aef33f41354d758b3210a2097c12f02a935ce01f809e9ae3164c0a282210559189e31386da9adf06140c981229adb03cc1354d6b861211ba6b2c0e90225350e2f482e29a5f12a418d4d21826a160c20d4695829a1664213461d8c3a1a5268bc5f105c5343630986629a0717cc17146bd8cca1af243bc61b0cc51b9e2c184188dcb064c09446e38046035c09246e1809a013c0cd46df8012)) (q (ReplayFast.packedGroup 6 0x28be0d081ab034e1f9a3ecc7c108021f62460c2b105662302122c20d048928ae27b846e9453175c1c84a278ba2175c2d84a258bea15ca511c1a302a928760d181568e371c6c1bf8aac9437144429a4a17818a0f7a339c6730c61285601583e4942700ac358c6b10d65282e0198d0a940b01dc0944a018056011c71448e9808e346a438c87111d221ca438c3ff081a21c24fbc48b1a0927d611382ac90ef044443b82e093e7006c07146b188f21ac24f6c0b901c527ae1c289d093d3369417b496587d225920d7c1af0be60b946938d5c93cf10e421d84930922282c6b08a7493b314444ebc0b90451274e21b843b1a652746025849706050c5e21c843b00a60d2c18b44df8122137c1b649cd8a2208a24e4c8a3137f0ebc45249b59afa16824d4c26b0449268e0eb826a8cd71a24335496d8b0e25b46e0499d8be20b7a475cd7d0b4523a6203891691730bcc69a471b886e10ec362c4d306c91aee02983168d2f16640a682aa8ce301746974645850a09aa311c33b08ee2872307c71b0c1d187623a8e128c1708d41218ace8a4f18ac0e1452588f6070a282c49d063113962ac841087cb11e40e143c589a60da21adc4df06d50a6e2398a23053336140e142918926372210cc491066612da10bc34509fa12d20f1c233047e2bd45868229051e0a6c57484cb0386071669b8b5a81a7023c04882aa81a3154c66840cf805e00ac56040b183da05241524085890200dc0e1407d8c6e18b201ac07d14be0a6401a89dd14520214118823313dd02165148481006e02144f781c7016218c430b866f01a2033c17b815102060c7c524833d082e26aa042ca29090200dc173805105b6071c31886170cde0bdc18f80850492034c05880d1019e0544081860b051a15bc0e28a9b0d42105c4da41c5863e0cec19e835a81a7014412480370902071c318866f05ee27b44fb833b067a27f40f189a2810b061c0c78084806b0f9410c8035145102160b580d2806b2abc02882d905b600d44f7808513d2071414889fd11d209241e240358a0a120401b805105b602c401a81c70c5618c431786450c2e1ad410b80cf0a4a09240818555051a28c201ac0b10a0a120401b8035038d08661f28481006e27344e489d113ce02c40e38505006b18ac318862f0c8a185c35a8219006a0aec293429994be01f414c8481006e07ec272460b82a228ec18f833d082e26a2272c9cd1392273c0588233038e18c430b80cf0212276214cca5f090200dc03e81fb139a272405882330532279c6fc860a853308cc1578481006e01440fe89e50532071a266c2eb0ac50a6628280b105ce18ac318862f0c8a185c33786b5006a033c17b852709ca18a424984cd05310f961f289eb048628ba305c2d905b60344067815102060b34297828c8b3b0dd44f2457b8342366a14cc505042e086429385250492094414c859d081e15943618656899b1414058862b0c6218bc32286170cde1ad410b8219006a033c17b85270a4a09241288293033a103c2f181570aca1b0c31141c5890207121f2c235046628121e1c10700d10216305808513e60dd450042eb8cca1b22115c5ef0ac61b2433282e4822717bc17240d385b20b6c47488eb056622e203ec20b00fa120423f867080fb044c0f98a5f00fa034c71789e681a707cc175407d9c220f0c0698a8f0456090c059899d006e071c03e86310c2e19bc06780d105ee040c0828151063e0d6e20b89be845738bc55a40d381a615541158e2f155d08ae01b82d905b6090c0e386310c5e185c35a85250a02289411540d3806e384416d81df06b6090c0e386310c2e0f940a88d0f01a628e4081886a87cb0b6416d89f104450d6e01b82d905b60d6c1f281c70c62185c33780d105ee054418f89f10456106e22f8457098d105e01c8e1887cb0b6416d823b044a144452343c393fa0f0c1e2c1df13d90f0e70889f5006e07ec4f78239038e18bc35a83c3140a140c35d841687870b6416d85110456006c007809f030e063c0b5435b815e285a175c51b1c220f9203ec24300fa071a167c483098d01f628180b305d60144167862b0c6218bc33e86170d6a0f0c1e28d0f019e149429384070a7203a42c18135033a178c2b286c50d8e011c32d817f0bfa01f420d41f385b20b6c6de411385b20b6c6de89d30226272416c82db03e6382450241f39c2227d401b82e700a2124c16c82db0a06088c112801b08ca07cc4f4835b0af618a4265841783fe28020e2c037038a18c433782f706b70cec4fb411393a600dc17380510926384426681c50c5618c431786170cde1ad420b86a105ee0cec543867d0166140c68780cf0c520f0c1e285250a4e0674074835b0b061a5c2ad861d0225105e01b81c50c6219bc30b82e71c220b6416d841713ae279c05985110d420bdc067822b133e0c7c08189c7801e005c03c4417806e07143188617082e07dc70882d905b6285450d80b30a220344509822a882f00dc0e286310c2e105c4e38a25815e0344509c15113e1105e318861700a2124c16c82db016603440a88417045627c6007801b013d105e2808511082d13364e9803700a2124c70882d905b6090c1118225015e006c28084650a2207cc4f38a1b1526070c20bc2e70c5619f431483c50996133420b8ab71c362a124e9c20b05b20b6c4e98dbd0ce2090c4f849d39c22296417589d300a2) (q (ReplayFast.packedGroup 6 0x8d45a94e5b8a9e0fe272ccd890449395e24582fc8a17143428585e09c3306ac2f78e1905c939562a2854308dd20ae275882a8acb14e420385649ca7151c2b94e51860e1b440c9839287df03a420383ee9c9f0c1c1ab4e4d983608d46394e4b8bf21102724c4a50bc12a1654284c6928723dc4a14bd197a22424405839f101924261dc83a712112f465e8890e9c8f06ac1714943929a0ac44a14e45893a131a6f0c2bf0bd223ac6f0436589b60d92721c3f90c1d1d26330865d0c9e194c3a482569c8314bc2db4e2583aa09b2708c095040128962978a24932306d44c84d4d808e38940df4d0b834a38421e4c54b07912ce613d8b3898ab152c68548bd805a22f2536c59114d92f6e2a98bda85930b246a641e3805e078a5b0c37f06e22d625abcb6106f60dfc5ab4b6198ba0df45b047d986e23152397c72f0fb21cd2397ce410e5e101c3dd4e41881a0ffc39440ff81fe342271fc307150d38f62eb85db07f638ee0c58424829f023c20f814e9c7323641cd88dc9ac70dfc1b88b74878b358c1e24e3788f2339271ac47908f6120465f4065808e01921d4c3a907561f52719ce3316160cdc5814e33868a0ce4643487d84f221f20e3c47b038d389e7138e31875e0eac4a3492584f62492464cb6106e631b242ec8c905062172716c5f105c938a6206840f128d389e4a483a912b11ae635c84fe9a2f041c5d546bd8be213fc35e8d1686ab0bbc17683549ac303041f148c9919209dc43445a5857e16946b04e238912286a324c649048938860c58193012603c2416ca770e9305dc14b46a7905a0b0c4044655841a1a9c32a8748839b012c0e64877880e21da70dc183088d235e15b82b911ad26161ce89849273147c2f181ab04fe24e470cc2eb11e538460d3819d0ffd374626784ee96372eac1198c14905713b42374829875e20a240ece11110d206e40d881d10560a043f6481d84fa09fc3fc481b902e202414187e8900f201c58d882a900f206c13f8279100d206e6e888168fd720743f5828304f6206a40ec82b0ff209dc40e480390060afc16087fc9007200c15e88189a4f176c6938a2a8c1f040c3074e138616017a708c28111fd31c60c1826a90bb217c13c885c8a4b00bc2924c6198c231c41928c569c170aac1144e0798f62d7c1c08c5a85c317bc170425581ce09524c9c9931c16381c4584e0b881a101c4c74e0787fe22aa6fec4a1063937e628882269103220413c888c995732ac7054ded929225c4141889895c32b845934d37886234da6f3ccb9046a30c26ddca8708092ba65748902915b006400a800b039e33f402f4405915a101210fc77d043d343e68d8d0e919f0ac415e82bf119d21de07488768f570a0c13f886e8f4b1eac3d28dbb07fe1e823d5c7ab0fb536ee20487a48f571f0c1fe87aa8f4b1ef420187a492ab25541d7839b12a5126624184989b57020c040819a9b4f02fc14e82229b4b08346da4d9b85e60bb41ee4d7d8a2e0f7207fc0ff0a2e09b26bcc55b19ad35960c182688d0b1a143314d6183420af417044fb88be119427d4d5d84fa205a6a1c53519dd13361418de10a3e13321e4c3c907ed34de29c82d29a03062c6804d35807e038a698c1b9037a099a697c749057604cc6d544998932131a68ec02b1a3a2852693c3071a1528ae27c8a2a94db0f345364877834e032415e88769a370bcc17783f28a2f06f4179851708dd343e07e83f8967b2f146f68b3c9a170f241f946278b0604d42d1862702a92b5e0748ad6852b161414a496d885e25b2678c0ff04d925b616a896c99a3014c1c74cad83021092655c28304ee24da620c18b04d92ce60738a7687df14e41f74ab596722ad261bc40b081a252a2d2c5a50cbd2f6e07f826a8a1314243144bd1902a0e861d0891496f70b242da4b5b971e08cc5ed4b1d978608cc61b4aaf817e2aba02cc1a105820162579ccd916f60e0465a46918d22197a571cadf04662bca570cae1195a0cc465b4ae1864e0cf4665499784662b8a305c60b15c208cc57a415b932e2b720acc15902e6056a578c0330385265e1198af09327265c45a840113250e9648a8815074a247258dc81b04ea2022574c88d0502257256bc1a71af12b0601e807892ab25641cc8954956f0534156484190820e644294ab5964a33c45884aaf853a08a2550c3c707b92a6e2038d649527003454945058b72038a1a6c34d00a61412549c01500f12966029831880ab06e402a40658056019210fc46b043d28e60d58a38842f11cc10b4a498932296221fc1a3087d24ae01781c28c47124c31140a385ae028a3bec0fb149119160798644819f00dc06747498576379a350c1a11a850b9e17386a08e7b10dc49542b38efa1cf43c882b30e911cf615a82c10e791df63be879f05761cfa547c141055922f623e88bc950f154c6dd4a858932126c2f04a7b890e341253bc53b04ad29be1e38a6d82861092534cafb04762b5a532ca6506720cb46544a6596360c845884a5b8316060c0b4436d89ae0db252cc4cf090611ba52ac057033529461d483ad0756214a524c1cf04d5291e11f8231174528e616e8d310c1128c651c8a4714620cac58a4a47948e28e619c8a38948f28c45874a3b947631041218ba4947708d41198bd094730d141968caa94630cdc1908b1c80cb389c032472b9b1208a2088c1a702211ca6394872b08dd) (ReplayFast.packedGroup 6 0xfe636d866505c50f062a386d0877f0b94175c2eb0ac10e2641983b312d50e1e0cc8193085617841c382ef06260e24183842d075201142c8438787f610741c6435f8d0e2982195c4f906260e4a180c67d066e0cac52942ff9cce398a0f3c2f10912134a022c0250912123417f8a8306de29aa012c0250882011401283f90b9e079a17fc37106f6295a0f3c68b1b99076e2e885cf1ca101162198431008a25dc1d9883a808b011401283f903ce247c6cd8441088636c40c0818506ba383c69583930862076c1d683b312c61efc6b541db8862213442484e91555011601285d108810096012804507b900960228387004a0fe40f3842b086210b417981db06a60f1c3dd83cf079a28ac1c6839306be107c0c281991b3e0f9a0edc2f3070e00941fc81e7086210b418383090f7616441e68a2b08de0d746d74045870e00941fc81e7086210b4176804503b60c1c18587bb079e0f3417d802314560d7c052839083b70bb4218842d078e1eec1e783cd05f628ac38f839306be140a022c387004a0c7c1fc82ff03ce2ac4219843103b60f041a48045136e2a2433b8a70808b2ac4022867f077e2a2a022c431085a0e1c01281e705fe0fe455881db07820d24422831f0cea1a2420884130aaa157402284f909360e4c4c781930766390a022c431085a1eec1a482ed0b22165417d8431085a1eec1a482ed063e10cc1ae835f08de15c4022830103be28da2b8c431085a1eec1768023028e34aa1e0c2ed063e10c42168a9d06ae270454883c1060e0c2c18489ff0f7616440218423084a0d7c23e41db863e10c4216834b069e2a7453c8a91077e19fc33a86891a3e1044506855d03b6290a2a5c5d107190e1e01283f903ce10cc218842d12ea1ec43d983870a960f1c17d8363061a1644210454b870e10cc21687b30f6210c44ba802507f2079c1e382fb06c60c3c1868591084a023c23ec14700450e1e1c383f887e313144c34387885a10cc2188aa112e90d8e1e38c551bc60fd42ea854f031603f42378363085100960f38433085a00944af838706430c8470683f106520d0c4d943f194e20cb44db4387885a10cc012895f070e0bfc0f3849d153a26ec1a18e0d13810e1e2168433004a257c0f3831914b2002c17e8314804b0fe401283c7070d0c861f88a5d064229c21f8c329066a294a1c3c431085a2584218842d0c0d0096218842d004a19aa18ac31514ba0ce44db431586860cd44d7402587f2211401285db0bae0e1c6f783f6804b211418982ef07f2079c012859100220bf41ee402587f2152c0c9839106be03e4422831505de0bfc0f38ab107e22a4454e83bf0c0619b40128e0d13820d0c46d402585fe2ac421689bb14ce1e8c23e82f7004a008a1f8c8450a960fc421581950bc2064c1c880f506260bbc68481e7085a213c5288897125a131c4b58cc30ae238c44b78e0f04ee271246dc42d01ea225c6918d051c1a29bc46d88330132276c4e581071341213e21683a88a97211418982ef07f2079c21683f70baa152c427839106ba11bc00882fd0f4626ec422831303ce0fdc2a384c6909f06341c48428908b0fd41f981930bb60e4a41ec431085e262c1d988448d17060c22143f988620fe42178ab1109e11042fc898d05fe2a5c552855d0d150fe64ca884f07f20c1c219842f107a247c4c1483d8866265442783f9060e10bc6d188e312a20b0441e817b0b7a02642bd43f9886610bc4ef84470b9e17441fc8193072620f41d9897e93bf060c1fc85cf088127162748a4493770bfc4dd4831938a20c44b449c5875a0eac42849bb953a0cd45334995885e26541d58831876620c24cac42f12d20eb4428484f885a10bc42783b3132925e61c6838f0bb6064c1fd48478faa0ecc385471f871a0e3c2eb8da88847108421185d71b591abe0a68d748b2b10a40c6838e8b2316442ca846e8d1f211c1d9898e8d17077c51f467d94f20c84533467780920efc71583008cd72584303c3ad108d167e4ca89670772213a272c5db070e0fea1d4c3a90f450bfe17f84fd152e0d04558855908ea139434586af0975140e053802288e310cc218842d12f2392c4ba42ff88e2140c2cf81e7156238341a58a73152e0bfc33b84e48b3f11c42818ab10b3e0f5c54b8a8b09ca19f41df459f88e22ac44dd859f09ca2a5a2cfc68f0c661c7c4fc44d389a611ba281ca6115560df40ff89de88e30cdc0f3831f068a0d0452e8e0d136d079e28181e70cd60d0454b425b8082027a0f3cab10a06399473481e7091613f41b88a7d008210b4043809f03f634a46d18a4b0b3e26620f3c48b08ae11c454f855909ca1a3c34586330d5e282c50181e71cd627120f3c02b03ce181c25b8a2d148a124c441825b141d39ae0eb84b70926283a734c9df09160dfc5554e658a0619ae2438aa489cb10c421684e48a0729845588e650a0611c401b8a97086210b42ac866b05ed1c7e121871e8cd719ac2084e6586f62aac2418aa48a07140c7328e67866e0cd454e4e658a06398e533834114b9398601c8e608a07398c53043bf8a0610bc21883be9cc7120c343c37b15550f06218842d020e104c1e0867d8cfa1a1a33bc68b0ced0bfe219843105fd0f06217843101660f02730c087013d17f631e807f03d604dc2fe4e5f87760e9c489435b85b615242f0409181220d6a72ec1b5088533ae67581d296a7)))) (q (q (ReplayFast.packedGroup 6 0x6fa293c47b05da00ac1938bf1039a18d4293437785da0bbc65482f1198a170c1ba837715c207fc5b945c783a607922e1c4b505da32ca2dec5d50b9a15d220cc2ed05e22c44590837506ee2c9c0ff8ac4839b125c0e643eb87d61062211c79b07661bfa20fc423083d167e20684010f6e15bc3d74355898a0d522cac46b08b20bb4179853507b915ee01082ed00260bcc07183de8ae32d4c5c241578132055a2b7c5471a3514c617782f301ea0fd221fc52f1b3508de0c5818302d5050e0a18db682ab04cc0d185ed07fe10fc34e86990d361b0c32986211a4a0554117823711e5142e0d88dde8a070b041f444ff87d2233c47e44e589ca103c204887289cb2434206886e894b12942a98e1489a70e041bb8a80899f12942a38e148983133c26885e0896b120449740ff8aa603fa254c23d0472327222ac455134911f60608d08886b03e421a44718bb617442bc4361814a0d8221dc91d0762205221cc2c312790d861b08390886f03d421ac54707ed10ae2a98cf08853011c70b44278952075468a81d2884708d412082431739107e20f8233047e30ba20fcbbb04622ea220ec1b501e60a14502415782660aec0ab43f19a7a14d21f4c8bb119e235c46543bf890613ba1d4c20d18290e6621c8d8c8717115c2774389995622d21c3c38711620e6c4514387873226fa1c2c187032a048a1b1c5e9026a15ea15cc5bf052d05d615c817486bf07fc0b6435d8a9215e21a6c1a71b390c5e25e84c108dd06261bd8188862b358c5be837319990c36234845b09dd0c1622e8455098d0bfe03b812683cf231431e862b0a49065e24984b483130df45c1400183122a9c23c81e7032e0c7c00084fd03fe2ab20cbc1e705fe298c4e98a7f13ee0dc4556418985fe298c21a843b031226f41a7882e8313079c0c48aad13a60dc453f418980c20bfc53181e713a629fc0cb8435031210ec4fb834914ea2a641c2830507d22a341eb89fb0246041c4e44305886a10e421d8e1c80030bfc53189e7096a1aac35985ff0c66070c50a8001006626f44fd831707ae29d4546830507d22a6217fc1e7086e10ec1b78d3314fd0b8618f8d2283cf278438d837314fd076e2458e0e836711e450a8d85043105d628f85850bc6083413a81750d9e168a0bec1b5024905d632586531059052e3248656828f16842e084fe80e7050c0d9816a808b14c4295846e804b01cc0128147008a043e221818107aa043a0a3c147008b10cc022842f00e62544012851b0b8605d42de8e5d1b46110445088e30bf217dc4c0897f062a260a0a3c0250a0601cc6d182ff008a10cc218814b0886051c0c181b502fa23846a988d882fb0f1c039891f008a009428d85c3086605d42de8431129e25ec44f82c108e20a0c1708976829701cc012814b0a1a143c6568442829701cc02284330862051c0a583c70f59052e0128073028e0bcc221818103ce0d7a0a3c4430302043e21285cd088101ce0228025086610c4216897503b601cc1c3830f061a051c1a68433085e10b44be87b30f62164421889750296228c08783c9031634aa0a5c3c70f661ec4212814b1b9e3502087c42d08661ec43d9846f086225d4217897d078e342449884ad0b22146c2de810f06ba261c45486c10c962ce40be814d128a0834489417d8f661ec40be435d878e10ac2a3856f1b9a266c0c5856709ae10a2190c3c71c7637320a3c1db008a10cc217842d12fa1ecc3d8843112ea01cc1c3830d0b220c3c1e3814705f61094180c14b08f9051e218842d086601144ba8387085e25f41e38073061e1ecc3d883590602052c0a3802300760f7a180c431085a10cc0228975070e10bc4be83c703b61ecc3d88073061a05f62c8842480e7076c219842d008a01cc190895e80e710b4022843303b61ecc3d8843112ea10bc4be807305f60d8a087c27712a501ce21680450866076c3d987b1086225d4217897d06a6043c0398362821f0114219842f085a25f41a8835300c210c44ba8a87126212b4012851b02ea05f42de88a306020d742a3898711521b1c30d810f078e285a1aec433085a10c44ba842f1bc625f2180c27b07e1079e2c881e7084d076e012848d0a050116022835d03b60c041c3c42d14a20e221aec30108390c5614182c105c30c544da82e086030c0402285f70b9a00946d8844306ba0604209842507aa0d7a180c30110790cae0ee8358862b009428d85c702ea16f427e83be8603011421781db10610bfe17f81e10629011620f8441085e10b41958387083e0094022850f108901162178441085a0cac3e587c9083e0c0451583930326011401288451cb60f540f3835e86030094217842d091a1214180835112cd0116220842d085e0cac3e487cb083e0094022838b12f20e342878a2a871710b41958441085e107c1c3c3070b3d0cae20f832b078e108a195c41f08820cac0c6838b1b720e1a195c35d083e1104012842d0656134c2eb850d07260c1c1d482f1004a11bc0f3848d06bd134e20f84d3060e0e4c1e38e3c89a710ac012841f09ca0cac1ae82f10a1611bc24684d28a17004422d82fd09a5139628784250316063c272850a89a7107c012842b078e10940c5818f09ca142c269850389120d7a269c41f07260c1c195835d05e2110421683a908dd107e220841d886210b43474413891213ba208c30710890fee0a685990551) (ReplayFast.packedGroup 6 0x9441ec86a3086e17f4071424d8c8206f40dd812d054a103416b86f70ea21d743a98d3909e2161414986a30c12093460a4249837a06e4159846b1442281c5198249045a1d42159c42f085a06f43af87790fba1f4c677827109ea05341598a328b4717cc0de81b90856103416b81bb0b461d7c3f187110ef213c42f881ab04e238b4331865d04a6093c35182b10afa0a9c3c845a38be606f40dc842b081a0b5c23585a303421a84331865d0cbe190435f824b19de161c28d85470c96093c37c876f01423734072817e849f103416b81bd037206ec1388c1517c23024127820302fd092e20682d7037a1bdc3a8875d014213c40bf8209049e092c60a45a38be611ac2f481bd037210ac20685a319de1bdc3a8875d0e72391c27884230cba094c169875288d70afc23545a38be606f40dc842b081a0b5c2d187390de61cec2f380a1035609c4331817f182a093c5f045a38a3617a421184f50bee197c35f85a28bfb15f42c185fc8b4717a42d1864b0afa17f62c28a6f0f0d17de6818e470e1517ce0de879f0dfa1e643aa8cef0b0e151c2f9873f09ea0eec3cb45f3837a06e421587650eaa007c0088151058617cc07a872301c609cc58d45f3858606f467783f707b217b658d8c29045e2eda129c65d0c82198c16b80a103561824129817e8bcf17a472386a10de510f63bc85e7087a1cea2f3c7630c9605343b7459f881a06f40dc81bb041a301c5eb8c2b052e2bb40f481cb142a00ac2fe862a8b2b00ac6a643a984e20ea22c3c46d037a116c6a1446b88d6108c15f82c10e7110ce0de81b9086515fe0de81b903760a9c15285d5188115ee07282648adf14bc2bb45318a6e0b4a20cc1b90831149e0de81bb151d13d6236845b0a4d11ae3aa875f056a1d4a233c39b07661c0a230cca3046a30a222cc1bd03760b1c6ad443f89d2168221ec6db0cca1a82219c2870c35108e0de81bb058a181a20cc28b098a0792206c74d07661bd2179c1bd046a2e6a15cc2b904ad05360a682f28817307c6118559183510060438d7287fb124c23c84b687d7176c2e8857286ef17a447582de8667299419a833286ab07d4156433386860ca458742bb8576241a179c1bd0376166415642f187660e6c3f842ef85de2c0c1998c8685df0c9c1928b0a85db0ccc62942d595f60c9457f42c9864e0cfc63242458bae16ca0d4c54904d505562c0857f08a1050e2ea85b281a30adc0aa40a3859600860ff816e80270ddc01082ed00260bcc0a1853107be038c0a1856f0b2a050c298856f05de0bcc068846b0042089c164886b048a0bbc179814307ea060c68d85cf088e14c42ed82f103260e542cf85d50842039429b856f01a20b5439b87770fa2205c3c781a90276083412b80a30ca10b5612282ef05e6050c1fa81831a36173c22385310bb60bc40c983950b3e10cc2ea842101ca14dc068840d0bda1c7439687170e420b542c3820d14ee193c27a86a4848b0bbc179814307ea060c68d85cf088e03942ea85310ade034401082ed00261cc43ed877104f60f741ef851b018a18ec1aa87df01c61d6c1648789041a29dc3268647048a0abc2da81ff19f10d5617982ed028615bc1ee846b08b2166c29a414382860d5423389910fae0d540a18467132210fc3ef875b0cea10043a2840b086211ac01082f105e619b42f283eb0d5e10843c482290afa357c3b885410ca90fae1aa814308ce264421f87df0bca19b420087450eb60b0c17982ed07ba146c33a840b08621f2c09a85831a8e1b64367865b07d61a8a1aac143087a118420583fd0802050c20c83550e8110662bd841908460af421f87608af715ec17982ed07ba146c1ef80c50bce10fc3f283bb0e25179e0d185e70c4d15ee6cd85f30a5e050c17682f307be15ec3e783bb0e1115ee062851b05e20bcc3578db708422764096857d1abe288c30f86250ca61b642d187610f2636fc3bd440b8802050c17682f105e61d0c1ee83df0a3603143ac840b0f7a068c233852f0f8e179c16186270f721abc3c289d91a5e357c106876c88cf050c20584618cd61e92205c2f305da0f7423584590c0510060a182ed05e603741ef41438802050c3de857b1b2e17da0a1c57b028619f46cb85948287108c0a182ed05e60f74686851b0a5e1cc43e5875b0c421f7a200c2ed05de102c20084610cee13141a8446185e60bb41ee851b08d6116423384610e5210343e1857b0a5e050c3248758881711ac22c846708c20ff4205872888031e8420087248cd70bb4177866a8cfb1cc420387da8cef0ffc20087368b3f1ecc2cf872686c70b041b1435580ee0d5233ac2d70e9519b6278874a89eb13d438a45f38be6108a324c649084519ae03b83528147028c3a7464b8b0617a42d1464988d6116423384610e521ee43e386218b0637820c8c1910bc1186e2a482668c0f050415245c399160c9464c43778b860bb41778cb3198e0c941bb8cd28a07090411f8bc689ff140c27f43759bca0dd4657837916dd180e22289910a6917de6cd846b08b2149e686853488330b0421142898512089a1bbc1e106ed0dd61ba838116e90dde1bb8527048e0bb417785c3156a07640ef846b004210641938c5717e209241138c308a4f0bb417785c3156a07641bb85f715c2149c20c45f786ee0bb417785c3156a07640ef841903fa00ac1938c8318ae2fc411c81cd00fa)) (q (ReplayFast.packedGroup 6 0xa2c37c86f102661bec0a682c50e0e1bcc09a8dc682671bc4073865d0ca6198432780e500fa0abc1068dc11b4a096c383870502661bcc102ce530b9a29ba0bac6fd0be209bc20684f101ca01f41578205050a1be429d84310e0a05d438882c70df625b4383824d0b9e12820bac07d02ea147c37d814d058a1c1c12786f28863103416b84311b4a1a8c37d814d08b21c1c2c18710840b155437e807d037a06e4378828d08561c1429c8407040a05ec27386f288b7101c56b40e588b614bc22d846700fa06f400e8469037603942fc84f5059a111c0a68181030a0dac51482ac88b711b422d8535123e039642383b101c914c62fc8391030a111a291c6f907721d9a233c52308ce0e743da4157833e055a291c4670e19139e1658710899b12dc4a08068897702641b1416780b62952090c1b10242059a0a5c14b1b8112e6053802289430f1c6808dcc80b304d4373869100b10c0e3028302892b111c0c18dcc88df0b2c0b744498976112425c43c380520f0a235c4a11c910f461e885110185004e009882a862f004c18b40458026011221fc0130b210c060098300827b004c09e443d8026395221bc0131aed10b60098e20884f004c6ca44238026349a20cc01311590f060098a2a8753004c52440d5802603521b0c0131b9d0b4e00986e280ab004c02a42b98026162a159c01319f903c600980f081fb004c07e40238026008a149c01308dd096e330865d0c9e194c15c425990e2205a129c46d08b611a4231872e81d706f40dc80eb0ec9094616280e28323063c0c8424f8582192a02ec05d084d09362c685b0840b17bc10241bf88da06fa125c08704b5092627b836083c711e40f1421f8bd21692102c28310ed06fe2a6821e82f717a426641738562235a09cc0a71c2501f609c870d00fa0ebc3854139876601f41d887d481db01dc20c407d923e01f2075cd590e4503961d7870c80fb01f43f183b30e2101f607580ed00fa06840d581a70de61bc4211828505161bec37c86f702ea1c3a03ec1bd037601f42be8585054e1e2c1d986fa80fb03b42f480eb04de0b9432e81df03ba103416b846d08b601f4142828b08d614d4072817b02721bdc0b9870e82f710340dc81bb09e21f843ae851f181e08145f741398cba17a420682d702721f843ae81738a76147c52786a2827319742f4840d05ae009435182530a76150412487c081cb197c35f85e90ee61dd43a8851f0b4213f4653407d81da17a4075826f05ca19740ef81dd081a01f409c817b02e613c420680a104de0b9433182d7037e00941dc83a7050e05fc38c87670ed2039407483c10ed505ce39981730ee506fe20680a10cba198c16b81bd037200941dc83a70d4605fc29b80e504da1dd43b387690a72393c3b5417b881a06f40dc870d0df213c4215857f08661c1437d8d370e1d04e607685e901d609bc172807d0cc604e40bd86f10dd2197432986630c4a03b407581df03ba11ac37b859f0df6108c6e386f282f70b9432e840d05ae009412986a28273103416b85c909e21c3439980a101ce05fa03ec65d0ca6198432780ed01d6077c0ee826f081a06f40dd8177025a0a9403e85c509e21e2c38686ef0e660ad409b813902e61dcc12c859f040a16545724173837a06e421584330f7e1f843ae8407127101f60de81bb025a0a940bd81790cbe1afc32e864101da17a407581df03ba103416b8209040e1a8c24a824b02e6150429c846b049a0a4c5768dc900fa06fa126c76308661e320dfc5e9005606fc0e182bf08f6148c2d041738cba19040bc840d040e06f40dd812d054a1c143c181730f7d092e32e864102f21034103807f041206f40dd812d054a194c0dc842b04961ba437d86f9056a04dc149859f0b2a2bb2125c1bd037210ac32e864102f2103410482d70bd205ec3518495037604b4152865304921dcc3c586ef0e6614ec12882b515da30ac2cf802b00c6212a124c65d0c8205e42068207037a06ec09682a507720e9c0b9877f1c9e1e020b9c2b505262bb461580ab09fa2d340ff8c2c81d703ac076c6fd07661e62075c0ed056610340de81b9037617a423580eb0dee1d5c3ae81ab1c8e10c427886630cba19040b9812d049a0a9413385310ea505ce20686f701420b5c0de81b9049615ec0bf40eb81da11ac2f482b3037a06e467785870a36186c124817301d609c41d482df146a198c32e824f085a06840d581a70316063437986fb0a161bc2075c5e9081a0b5c37c86eb0ee61dac05081ab1c8e13c4331865d0cbe05fc32086bf01d634e430482d3087a108c3b142d38ca613c42c2829705a607a42d084e70a0d05ce0dc81bd0b0e186c1248cef0a3603b423585e9037605cc09682e3054a197432f86bf085a1d8c3b98585087d10b60de81bb054a33bc2f4840d05ae06e413883a9182a2f846048b1b040a09441ec86a30afa160c212878681db0acc20682d7037a06e40dd879f0ebe1f8c38887c50b0e02840d584310c361de413880ed1c5a1984331864f02fe369409682a50f210ace0de81b9037610ac2f982490b4604b415282b30ebe1de43c882b107510ace0de81bb037210ac2f982490b4604b41528173081a17a423582e30cba1904126858705661be43b187731a720a4c09d8c150ede09f41e384370e310ace0de8cef0bd2103416b801f037206ec0088271182a2f846048b1b040a) (q (ReplayFast.packedGroup 6 0x155e27085048a83166455b453f8a8a074a29ec001063514ee28281ca897712ec5d84527964e32dc19f8cd88a47030c011452189a2164c14943998732153c149445988b2256a285c597052513062608adf02122c9a284c905157204245624507920a2af2282c5510a9a0a4a09bc60f026d13d629d887e89cb0ebc27244e7808a0faa272c3b1108112ee1198c20842715a42b681ca8203084c0b1815f020112ce25d810d0965136e26d84e5194e157464c44e58ab6157c64e44a38946321c1978c8089470c8c19d8c8e85df0bbc2518c8089b7314462685591891133625582b8898304340828bc489772b4c0848b06896704145da44b195ee345c62444af850625520b5c18d030a05aa080c1010335128e647833f160912866288243175511de2458e0c844308841494119823e04640cd446b808e124c35444698172008a219c04d19a103de4e6822501ee10ca233c0f11a31118e09e816a83e3086c0f8802288b309d4493445184f2205a227c4e5102d112e1808424887f10fc2104389995622041c4427792ae09dc4994433835209ac24d84c6886337ac10a42a181fa0fd20bbc177102d022e047808b04990a7614e82a1040110be1218c9c843f087c11344038d961a5445c417782ee10242018916881b072c2d882d90599102e119823b18350ffe0a48327828a008a08dc5750a86089a08acb07064e322a06ac03f022a046c12d80d5013e057410743c3811e0daa1b4c9df08850d9e16d80f303350d6e0558b0c81ab001c12d803f01aa027a1aac47519fd0cce0ae819a85e70a2c093416786d20d9c26d8424800300040b342dd800211aa16bc0011cb10a6600084c0852f0004285429580021caa137c0011509096e0008daa84af0004675425580020d6a126c0011a21087e0008d88842700046ec42118002362a107c0010dc1083600084a280ab000402a42098002159a102c0011a25080e0008cfa83d300042dc41cb800217820cdc001033505fe000815d0a0905ee23b82f682ef24341ff890a82eb18b43008a18829b00ac474414b853212da09dc33d096904de3fa87f307fe1fe2075c00b1b65039e01d807713d9039624e831c819300ec071407f86aa0b3203dc4790275019630883c280c714bc6aa401f84fe147c274821e803302940538360800f001c37b800707661d72008cb63046a2d2a003c01901ce01fc3a3807b0ee603ac032800701ca01f40de879903fa07ec008801f041a0324611401f8f16053422c87cd09761f8a008c1bd003e00440ee81df05161ccc071860b1476018c509844880ff01ec07387730dde03ac032801901ca01f4157840d0f3207ec16282cb03560b743c587e31bee198432e820d0b0a1efc32786530e920a546e082970b8a14fc3e68a39039601fa085c243173503b61bf8b3680ff01fc0ef820481d7001c3f080e78766006203fc07f02ee10340de820d026e07a412b8c23169614f423f802f0dbd01ee003801908660ecc3f04065800e06f40dc826f00ca186c6ac873504fa1e72032c06504e609f43b24065800e006403d80e701da03ac03282710a4503ae3cc82710ee5039e39182710e3101ee3ba82710f3901961dc87948013151c2ba4007800e09bc13f8275050203aa003c40d00320284072846700fa01940ee81df03fa07ec073810b000e052c0ba85eb081a13c40de81b9037612c425984af00f6155c6088b7f19ba30ec60080470011001e20684f100fa0abc3768a390296001c0bac0ab170d001e227844b000e12cc099414b966613f4598407b80f604ee023813280f7103416b81bd037206ec5e98bdf1806082450884cb142a190c31585090b950026013807b09960024148820f04221b7a004c6390c6e0024109845082672854015862b0c6218b431a86110c020a4412384cc821701f415786ef0f3217bc72386610d86042c099856102760d043d3413b9c9e1efc20383ff0e6639743ea4133837a06e429d85390ee610ac3df410b837a06e40dd8c111652337461d8c010ac611ec26580470a0d039e03e806503f607f40ef81bd046a039c1bf8b550ab22d42073cc3f0ab230e2032c06500fa06f40fe81fb019308d4610837f16950196072807d03fa07ec63f837f16c500660de81b90266006438780650df210ac1338d590e0a14dc37884070502039c064406580ca1c1c38680190e1e17ac20684f100fa0abc13a853b12da1bec03e82af08b21bf4388851f0b060dda032c0190e1e04cc0a680650df5039e03e82cb0dfa05ec388406581ca06f40dc80650de2042c14086f908561c142038e4c80cb03940de81b90206356437c8275041a308c5ea840b0a4207840328aea803304cc07284330df2039c0a686fb021603b438085bd0aee078469d81270032118c21283c707ae0c6c199410b841a06f437882731839039e0998707029610bc21986f901ca01f4157840d05ae06f40dd85bd0aee149c0f086fb041a370409d86570cb2193c6bd86f104e6039c12a8aeb180a306c101810b02fd052e38384330df204cc072817503c2093406485bd0295032637980e5003e004437880e301920bcc5d9414b80fa0abc0de81b90376040c69d8127055a031437d820d02962bac5ea847f00c9093621986f904e21bf20bac13301ca15da099c70d00fa0abc13781df0dfa26740fe86610cc6197432f864f0c4a1afc0ba870f0866) (ReplayFast.packedGroup 6 0xcda07fc1dd01fe077c1ac8287017607e40fe81ff05760b0c33b86070da205ba15dc1dd01fe077c1ac81fd03fe1bac1bb82870dca02ec03e8453071617f41be83e311061b620b9c2bb07d213fc0b942bb89fe0aec1f441338d9e12d46438be91606124c09940ff817603fc0fe81ff06ca05bc06e84390812113c52886cd057e19e21b2c0bb01fe07f452882c30cf10cae336883f07362102189c857076626620a7c0a5097102ee0ef81fd00fa13ac276859f123e03fc05d81fd00fa13ac29684ed03f229440a7828d0a760f04417414f850a051471386e10dce0ac433c41459ab632c40a28df88177247c05d40ff83be0caa05dc1df03aa07f40ff814307ba0f9c05d80ff0b661b6c266858d0b120f4c1898365078503fe0ff81dd0dbe10e41f383dd03fa09140a181d509d613b403e81f90ba603fc14681711ab620bc06f80dd01760064101814f072103fe322840501fe18fc36283c281ff10146dd831301fd1bb652886e0848b1744122408d811a1b2a375c4b516c9050e2e78142878b0f1436246e9841a004a373c81f076224fa372c90f10160eec48646e386860cd41a08b148dc3243c1d9880a8dbf077c1ac4377896a297a15ac2b506ed1b6e03e84ed057216ca36ccc25046a3222368cdbd1106175e28a8ddc899b01f427684cc85670acc13644cd8b66175c26646cf890211fc23c8cc08d9b20e41d989728d3b0a9c15285cd0302111a342c68507dd19e625a8c8481eb03d41fb83998b9e17542ed839881df220c11380ef024511863438460839b19e40e646958a5a169c16e801287c70f8c0b8841e8d0f09041188c3c88b3116412082311875116664e8235184d10ee343843a85ab08ec5db41218d2a048213cc459102e240413c88ee8423084434e82d488b31164138827f12691b1e2828d6c8d2b027404d80f11a9d0b5610886948593151c2bc428185020b2416a45cb96020cf462f458382da33dc2c140a9802e02a42dc427391da172c443827312451b061c8867d014e0c6a2f0c38116250bb617687ab0bc2205a353c24118bd168e40186a70ffd0b0e16185a284f72174463885f04f62352176c81d12950a0662d82ed15f1024e0c9809282bb1b04140815d11150a06140827d12b51b0640b8901050621ca0aec27f1165000606c815d0002008a359c9f11a691ac6296853305251abe04e809b086d1aa612d809e8d4b2c041218ad08d4708f41168af48d3b07bc1494115822a320a126c24d0fb23172344c4b5188512a625486888d37061c0ca81288d330614372442d81be10b2224c4fd08910ce6282826a866f0ce4592833716210ce61a2833919691a566c082928d2306046c0468f8a0a099a345c0bf05551a26624824118e515fe2dc8228881310242bf468787660ebc409467d87820e32161c67d129a0b0c468467f986a08cc5e0467d857e0af446f467791ee250c4884675993613f464c466b972608cc5ee4189831219aa336c3b3130919ae65e837f16e1164e2c98b6a8c4f13ac313453b8b56169c29d46598bf60a622abc5db0aad13ee11484fb052916e605e85b88caf31f411a8c1e86bb17e41ae44d989b2011231cc63918c119565d78233183d052e23c814a89cf0a6427346538d960f72273c52f0825135e26b84f909cd194622a8412874b0e941d9839b10190e9640a839d12290e8e1d28e5f101a0e8c40943fd8d620ff2326c2831ab9137605c8d6089b3137426c82128c930b6c2a4829888a7114c4d645fd8ada17f2323c37f06e22dda321c1370766264a31cc63918b60c8c6324639865e0cec629461f806e187a31bc5f50b6514ee16d853a8c4f13b42cb462196f2054c5e0461f805e00cc59d461b8baa17342b943fb81220fec10a443f8bb6175c28c83c0853700cc14d43cd879a10fa2cbc5f50b2d183e1e083928c0b17542eb84aa88b717bc22d438b88ca0e2a301c603047e08c45d24603985608cc5dc45fd8ad20a6402241f1837607c222dc28308b50a7e28a829e8347068c36645f780ea01bc0038022841b072410641e38486078a213c1bd084d0dbe11f8241176509361bd836f18d908860a28220811b1a5c45c40898112023412645f384d234c415945098a1206e413244379a6210da2f3c2c70d960f7a2f0c27d1135172e476827104fa21ea110c07d04420aaa2e4cc7706f631622dcc0bf0335052600d814913e916462c88c58856f16e42e48901056e24ea2e4c8c1057a23e22dcc8d3118223322d8cd9902b116965238bb50466309a21ccb7906fa32ca110c1ef04420aa215dc2bb11e905ce0b984388ab7156c58440fd81fa0fda204cc370812221a2d1c8bf11fe0b04488455b993e06cc64643c3878621b42ad43998732072a2cfc43d1449165e21e85630b4e072a14fc29f04490b960d082e48b2b175c2da458b960e0d1464c42df8bde0b7a196c58b06860cb4645420d80a208321e1c86d16e1024e0c580930565087e1558145043e0a9a180c3010785164e1b98c908af703d42458d23024503e607c857a8b230df45ae458b960a0ca4583430f861e008a2c3cb611191160e02f813c8aff222c714895a8afb2274443886106c62252204c409111d142628282688a0f1424283457b87960fd2285c4850b5209ba156c2ad0b26142a2bac5db0ba215d223ec47d1a29159e2c982ac8aaf17542ab4563887a15ca2adc36f16ed))))) (q (q (q (ReplayFast.packedGroup 6 0x36041df85d503fe220c67c826b03ae0d62090c239047a328a010c02100e9034618c836f0941028e07780751b2e10ec0038cef014601dc09081f903fe364c06840a380ea365c21d8cef014612a40fc8d930d96375c684864281b705741d8881a81a3036c0d889d71b7a06fc09f816c8147028c03a408d8a0a0a4c1e084bf03a20c242554075878601d40a1831b19de03441958e3f03f202341f040d1878601d40a18cef01a227b4073804304da130c1ac426d863601d40a183c319de039c13680d113da010c16d82b7071616244eb81f90aa61a5c19642b789d635f2108ccf51895034603b80d10986122c1ac40d1863601dc67483c300ea050c677826d03f234ec003821109d6352c00986c70a2e07646848d2b01a20adc26d8dd310a908461c585fb1ba208444eb44038a420aaa18dc07502860f0c0fc831b0b8633ba18dccef063605c44f6804307b90c6e03b81271a760c6a1e1c07508750c6e4418dbd1a960e2a18cc23b047208f45dd43079c1e0f0a03ac0ef0632247c003830703f207fc18d807503ae10b41f3431b923e107c0778319060e0c6c00381e5039e0f9c0ed84031a1211f417d86cb0856008a20fc91f0986383c18380ef0632076420f846184ce0994217c5cf1c35107e5ed8402860f0c64183891f10d6107c2e1831a883f0784077838b08a60c7c26183bf09a213540ec8221083e1a040b984b117c231442b48af68443089c1108224863703bc67781f9102e1a7418d442d83b611040498d90885733cc2204319885603bc183891f01ce032405b81f903c20a9418c442b81de0c1c48f842b085a11042e7844306b2060c02189ed04d110b607580ef08a6171a215c30701de247c1c583bf09a2135421581d90882173c1358267031602d4705442b81de0e2c441886b0d3a10760b98c4a874b31e4637855918e90e560ec8bda865b22e41ee431b82e6136a18cccef02e6136c40b4307883a01dc0da891f071603bc09386990d3634ec0f48227094e1734154817300ee1a6434d812703d20e2c1138129000e33bc40b84db09860efc70784d503fe10b214cc153175909b625f81d103c90916281842e838b0c1c32140ef8286368c07741238406162a077c0bb04da122c17e800f1a46050c0fc81fd01de17e40918dd109de114c1c58649048a089c0b9841f0bf20bf40058e0d03be1b84729831b0659048e05d848b000e13ac14c40ef817609b42458e0d1a46050c0fe891f03b63744229838b038a06d42bd81231a820e146b7853d01e60e5407783a4838b02ec24581fd028609b469182fd001e247c1c5845309de37440ed81df001607e40ff828d03aa07142158a8704520c646d68d80838b151c26480070d820e94114828f08c207122a3c5a3075a0b0a18ece25051907165b38c0d038a1912136c31d050a09b2230c59316da0dcc649431d83f209b42fa8143036a040c1c5831f03fa07740ea80ef0d3a05cc2308659194509b62fa838b0176122c2778dd103b6050c0fc81fd04da17e43248531048a05cc11281dd03be0c741d2c41f07490c762fc85730a8e155422980eb063a156a136c0bb091617d4277814303f207f414681d504da342421584430d221b2a136c1f9051a07fc00380bb0bea076c0a181d505f6024c22085cf04da27b42014593873615642c9465997da15a45844645976a199c64e45f5923e050e0a184088ac7122c691846e8533077c2cf42898916348a101c34106862c2a0a1c1fd03fe080c0b780bb0916050c101838b05f6076c00385628407080c0fe828907c217d41438170851302ec0fe814304060bec1c5829901720a244f6437d82e6156a101c1430bf607e40fe80bb09163744277838b06fa091410185f5883e10ea101c20304490df60a180bb091613bc6e885fb03f207f4122837c8ac70364322832a86fb0e2c4eb829988c210ea122c4d105b21a0410f820385b6097c14c4143800e02ec24584eb03be050c2fa85628287077c0ee84eb03fa02ec245843b06560d5c18481430cb2107a0a1c1fd03ba077c1ab832b06121b6c2e9830b060e10ec1228143000e02ec245804307ae0df405c814f00460e44047820301ba190c64b824119ad196628b83e086b70d6c5b640d19baa0ebc1d880d0885f10bc5da440388060f822dccab904862b22219c43300f10f3e00d80c3079e0daa1d0c1b50b710e7e1cf8909074119160a783c107210e7e406839f102918fe51d83450c1501661de80588c0f19cc4f545fd8bfa101c1cdc39b07660e744c4439b90b20e6c42145fd8bfa0ecc1ce89768bfb21241cd883a8b8705c41f045b399e6008a2c6c6cb07c1162632c84ee88132944204456988fe053227fc28d1a121012273c0070716383c272c67d0655128e25185c3190513360b1815f041d0c4e18983af0762216a25cc14f0725113e2d586948003058400044398b4e16ac137440999da0ecc1d7883281a32004428884901a2208a1f4c4791b0e28521f1c09b013a008a07fc38b08a603fa1e9c6711a12387a195c4e506550df600982b90a310d9636589d907b904ce69f8dca817707740ef82bb017503fe2fe8dca817704cc07f80bb03ba0d646d182c2866f0b640b942bf929225cc16088dc8267077c07f82bf0bf204cc2b4837709cd0afe0ef80bb0716372c099c1dd03fa075425a813317d2011c58140ff83be077407f82bb8dc6) (ReplayFast.packedGroup 6 0xcd206ac0c101a908160608204841f00f4107416182c2030419940f7890a03da000c03f0001087e16c821e866f0c7c1cf433588ae0f320e6c1cd13a10c662fc857906ba14fa15bc4c3056d06760ce819f03421fb214ccc4b05322d7218bc8970fde0eec44c425386860d0457f42179b460caa010c1fd004211da0f9ca13042d06561168c3c82d306340c28168831f174c0c38446818303040ff812882ef0c7c25a412994be0dec55440c1818207740c385d3088e04a406081770bbe06641258391065505de0ca82db0da60a32094c0c1062e174c2ee81df0ae5030618b8dff01820c5c0ca85d905b2177c2e9818705b617741eb8a9507ee111c094807701ba27dc6de840d19de05da094ca95080a0d3c5208dd4818301440e481e5090e06540c381290ba6111c54a83170bb2177c0cc818f0bba0f5c1fb8425080a094c25f8349072634cc0f98519052617642ef81ff01810c5e1ed8a5f152a0cd41ed8376861f122421c40b7816e0cda158c4710b2d00be01783fc84d3034440b4251817209446de425987320fca108c49300f5083e029834b00f106c60fe8cee835f0cf4214417588f205d4578417f8156113a09bc0eb009a002c0bf8161041d04860908b3116320cec594412182420cf419f8cda824333041a38cb8818307dc270409d813a03cc05f85c8813b027443582cb01e6390204ec0f3017e0b2c03e85b70a66363c3be80fd03a20ae42da8137013a026c09085f3004603041ef4137859603cc6c780bf00fa11bc67c80e104d20d441b240fd8d5e33e413540f39b2e03c61108408817f02fc11084d4817f0b2c03e8d29091a03c407e809d1a0a08dc05f81b106321b4a05fc2cb01e234a407e83d5046e363c1fb852f0a3602fc6cb80f3026e07dc6c9815d087637540d7898f12b2386442941af8cea0ecc15841379a5214bc1658d9707aa03c411b8d8f07ee190a079c2cb1a5214bc1ea80f1046e363c1fb8d97026e036c0d780f2826f264c1dd8136832307dc6c940fd88de03c61ed8d28817f0b2c0c885b703220b2c05f820108de0f6439e8091032202fc23783db0d5902fe0ef82cb0322363c0ec86af017e03c403e8317013602742628d9710d6084468780fd061d0846637821104b102fe0ec81910596363c28881f703be1abc05f40f1859601f418b809b013a01dc07886d2862f365c2044191859601f427684eb067216ac2d38021062e0b3c24c826f093606440c3835e862f14a418b433986720274070846e86730ce416584ed097a10aa19cc1ff0596008422880bb059e127424f84eb09da01f467c833903c2160c0d883c289ab27dc2b140ad835602b2158c82705622082269c58f16f5106620c828c89932fbc11a8bd6894f05c46f58dc48457069c2038539050608aa0f5c4cb03d51256269859d13a90f1e2e8859485af0f1c24a84470baa32b212fc1cb04be0b5a250c06b1a7511f60c680c288d7010c22844698c42325a228c48705f90d8e4a488dd12d20d8c4b9444f89fa11aa216c5bf0ac110866c1842082571204095440380fa100a215c07d057218da0a2c1451a7e14d220fc23104822bd2138c27104fe24da20ec45111e1018e0318a2488272e0466f838119750496078836102490f3e35d8a590a9e35121e2c55f1af1030e0c980c3029d0e1629c84f486fb2f3c1c08b4086df2e4c1c08b3481fb006c1e580fc866f057c071432d858a2762193ca2f10bd0ab615682cc860f21f44444301965208d457742a596fe08d45a8422183fa0082108cc4b0462307209ec13d0a4504c60d58131015902c615280b1064d04fe432886310d1048606c8054811302241b040ff985208b4625408d82420842010c021017603bc1ed848b03ba077c0ff800702de0234275859f06ae113c16d8093870a0a32046c0ff152a0cdc7178a1f1356293468389ee80430c1c09f834b091600f403781d703fe07e40038093004219441ed83d509d6247c296808d017e13941e28301078212e43078193079d024e183813f0696122c049852f1c96139a034c611000a01a209fc007027e008432884eb0d620cb425f81e4827f0c1c24581ff03f2001c2628e0108e2024c6a4862707b6076c229841307160bec0b7836f027e0884340841c827f05bc6a484710a9209543be813f06a210721b7c307098a380400384710c4e076c245809308a607fc1ed816f05f60e2c20981e51a9215540fc836f1c3e0884340837c86df05bc6a48471000e152412a835d0efa04fc1a8817305aa10ea1a8c21b0b650c1e183836f000e19442758351097e1ac21a8c00706de0c1c328841f0bbe113c1a8441f800e0dbc183865109d60cb40f28077091207fc29d83c390d61642183c4c51c02001c238862706de07fc244830686df0084049c4c50aed0236049808d07890cb629685a70b561ba213bc2390d4d06fe0df827682ff063c0bf42c98bf20b22181c1bd08d103de28880f685d30ba4181431b8b5a142a0bfc18102fd0c660368462861308f462142b7897e0a4a14bc0d1110633ba049c093067109b62908ddc837f0a0c492416d801a27ca0a1c0e101b2008a0a0c2270d16089209fc09304d103ce1d88828817f089c11280bf1a95028e0e481e480eb275c44180f3052d0086077802080ab07240288054804301d46d1843b01460e2c0108cef13ae114c003807503f23774290848b0282)) (q (ReplayFast.packedGroup 6 0x325c1a583d70116030e0f8830f0655022e72e83108113022c03c80210112370a045c07902c201b40f0807d007a01e41eb8053002a0a8401083db0402022c6f582150841022e10084df02220c92044c07d00d60d840448205040101e603681e1007a022c1a5805304d20f541e780788117078401e808b05fa1234134408b976e01b403b808b06560da40f8406d864601dc036832305f20d2c1a7803d00fa035c06c8193031a013419081d703ba0f5418d852b1a9206a422580c30122050206cc38f09ae0e4a06bc0d70646368c036834b05f200f403e83210636043c73080910371035e191806d176e022c03e803d06960be4321884508460f2c25c408b86960d3c0108c9919360a6c645406d86460be41a5803d00fa0f6c1eb806d0116035c0a784b90c1e13dc0718a6d012234b40dc40d780fa00f4191834b05f20f6c1eb808b01b202e44f883fb0371022e1c6839f017210fa036c06d01ae022c1cf41119946323464b820d02223252192cca516d60de4648432386460c940b08320864b37cc191c02119420dfc5b4432183c20774134431b8cfa0e3c287851108f90c4626d8dda84d3136c2bb8268841b325c1978c8c82ff0d1c1aa408b81160d820bac5cf0baa176c6ee820c82c705d45d64027804e11cc1a2817e82bf057c0b1819a861b2eb4121811f18f10bc61d683ab10b5098e19a8cde84bf088c2eb8226844b08fc1208bcc832b08f40ca41f380ee34ea0f8c5fd00cb0bc4452839d0fed00166fd8631000a01920e5c1cb0a5a0e2a0dec5b10d41051e08f86a4814717940a386c30146158436b85c50d71051e2f286b70daa051a019c5590066090c333884b0c5e113435a861c830f061c19e833b165d061e65f8347162d059e1e88534824b00fc0f986b2823f08ec0c340a9958a2c841bc8b26813b06d41b3409b8b5e026c16389d90bcd026e2d68441023e144416382250152026c131848d0b5a16a412a81bd04be1b2c684830d0452005c00d800f03ca059c3078185024a190c28882c7044a02a424685ad0b52095412f8229001e1b2c4ec809d05fe07c20b3c34b0949047e28882c7044a08a4054809b091a006c55786cb037a059a054c48d0a220b1c114800f037a0f0417e85ad015208943658d09002e37f42ed830d017a01d422083571346047c0db430d8a220b1c11289d9091a16b403a81bd061a0f040f080a90b5a110467481b6861b144416382250b5216b44ec825504be096c17f891f0d96342432181f181b631ba0b3c1f502ce155a0c8c3a31bb609fc4aa4075859601d204ec2fd07bd01d6299852f0a22064467b816f0c76276403a83d907b61cf4684809d02de03846c984d30636005467b8075078e363c6cb81bd03aa07740ef81f103de0a4c1b58311061a0dd218dc1bd06a107c60de8419095607c414941918322276436580bf07bd0c3606e8404804b009436e409b8b5a16a40df4001813600020b0c20501aa19a40b08dc285bb08840e5c2dd0b5e072c03e83a885bb0c34229831a83970b742d381ca86370ea424282cf06360a4a16bc2d70b9e1734190417b867605ea18dc4d1039507ce04f8117023a07ca0b0c04f009a0582187c3f5085e0fca004c5f900110c1e116840b17450bae2f782eb06ed042e0858bcd023308cc61e410b846a042a016c02d02310ac601682b085bb00b4187408b805a022a16dc02d09990966016825884bf00b412f42d9805a1362044c02d01110b4e01686a8800300b400040f5805a03d214ac02d0afd09be01684fa84b700b418d4257805a14f2080c02d0201084e0168212843300b416e420d805a0a52104c02d04dd07ce016825a83d300b412b41cb805a08220e4c02d03d106fe01681ca833700b40cd41b9844208020cecc43189204ec57b4199845a08ec5d28b9f064a2e820c7c22d04762e920c3c23d179902a601684fb003602a2052c0a5028505360da82d2825312240dc85111c460a4c2d385ab0419045611089f6822315644b240ef822a03bc1988323160503be640833d1609030670289a7080e086205dc04313d9028e1af85a0812b00b41d089c6812701ac03883fe80a319440774047869a0442016c02d0ba6061c2238408806b06fc18388a6805b011c01681990bbe0d2401a4047805a177c0cc8047069600d2023c0510392079402380c114120c7c02882db012a0ff42aa8092812b011c0fd80c1031e27f4526823f0875011e1108047012a01444f280a313c6124c0f940a3808e0254030831f03be273c34d83c280cf11ec0a64047812a0144023831f004e088405181df0156019c306862d0176149455940bb80a2011c68e40a3831e00b42ef819901460d241c9832a8147025403080a2812b00b404a834b133e08841bf89c2812b06642ef80358726063c1954031833a342c193402d805a07f4094402d812a00b405d8a3c805b00b4551802d1362297c01a805100622a54311833b13d1028e0518050812b297c04a8035806a277204ac2d9012a384410a8494805b00b40f089b8805b077c52f848100a200dc0e186310c222a540168a3c87870b6c43584c504e500d6060803485cb17c4172439f829e0e3a1cccbcb1942054c5c143778342044a1b2c3450d790d7e2dd842c8673124419784b680d300cc3338dfb00d218c219ac371199d06be21a8d09044d04de0608136805b00b40d7433388be) (q (ReplayFast.packedGroup 6 0x138c03483ad102a20243fe85a3100a05046ab84f106c901a60b788bf10160b0c14c8d5706b62edc23f810500d103de11089f703fa05bc0ed80e500da1bb472e82c305b20cda051c221006303940188035923e1bb2018c0f7091607e40ed800d13ee146c072805103fa05bc0998535040a1bb472e8443088200c40b98023014606142e8812304fe00d41c88e3881ef039472586ec81cb039402880f703fa17b2072c3db01c903fe2f680f7847208fc5d640e580a206c206dc47f0501031622f849f1351028e1668173176d027e17782730d1101f65b98379198901ee1ae8549001a37a203cc487098d019e249834700f5019614d819a80bf2d741bf8c7680b70884167891f08a5015e22084430b9e3592011c2cd05e1007611d822d174d006e0008d34801b019c00681c70036247c15480da8037077c2e481df18de0aa4006891f00ce0b6c32183d5108a0caa006c1e1000e0074154800d090a008c00d80f30a6a07d416683c90316159a011c1df15fa31bc011822100ae041c5d683db0b91015e00d81f5001a0aa424280f300ce146c02b88b510d222dc44782e50cbe1afc12788af0a82042c44240578036077c00682a9090a03cc15781d900ce146c25680570bd6016c2b086c90cca0b7c44884e90145016e29b82670709015e43388ab05422232011c2a900f10036154807903c20aa4242801b01e600340ec802300ae0b6c1ea82fb07b6296c0b4805f000e04f202bc1fb0035008e00d81fb000e0d4c00d800d0046015c0af805b0285015e154848507e1008e02b814302d1006e00d807d003b0aa403381df090a076450d845502a9006e154801b003a07841a98078803b077c1548485093a131c11085c90037006c00682a9090a0f5416d807d0082007453d83db046e05ac0f081d90456017c0c0816700450076020800d013d006e07f83db07aa071c0f081df040205bc0b28065062a161c0ef801b003901963238398803b0aa403381df04f603140ec82ad027d006e283837f0981003600d800d003a0aa403381df090a01940ec82b5056d01960328067001a0aa41248387095e376a032c067001a0aa40ef81d9055a21aa00dc2a900f2006c00e84850552106c0ec8305001a019c0ef80650412163c114815480cb019c00682a904b612140ec8305003a077c435868f19e603da01ac57d112a221c44e81530115003601a825903be019c0f08afd003a006c006806506a6072c072406598de0f6c2208bad0ba2041c25c806484b3096401a81e105720d4c20442b983be078457e8c6f00ce0f6c5d68107070d09660ef8c6f006a007400d800d0552019c24284b904920f0428782590c8500d615481df05b6071c07282a9090a127401a806703be007412481d905260ad6288815481cb09340438b56806b0aa424e801501ca03140e38485098e0b6c03381df006a0ad4043824c855b110422185cf18e10aa62b58441098a10220f9c3b30fdd019e03380a681ff071c0c440a79cba1022033c2d107b6001c2428067097e0ae40e382d1014e037429686b1078e03fc2708401040103fe0fb8d510d59029e03385af014d019e26282d101ba001c0ef8485097e07cc50d806703ea0ab2033c485098a286c26282d103be0aa407f82d1098a0aa40ec81e1038e0c7c0818b0917da019c65042a983be07cc06e84850a6a05cc28682a885a3077c17f42a18a720baa115c16f046e05ac1ef834900be01f40208462831b063440341558d1e21aa053c1fb0311012630c86830d8600961508a9b009217a4168856507de08ac29c84751432124428e86ab0c0217fc31481550d2613cc01240a5814e02940b440518442014420442f182e601b20bfc55902fd0146725891f00a10b6e24383491c890b6601e843284af385469d8256838f08840e5400588f6041c00281c6856b08845ab42a1834e1a14089429b8766206a01ac7eb07120e9c01a4295852a0edc1dc88b0852b1fdc1da87f48193271c6e182db01910a0623d8e3684ff12cc258427985561814201427582be03aa138c49b059d09b64b882831291081e2bb88168217161415a40c583be0e52061c10b047a030a039c0c5055e01ca04ecd3b0d320272097c609025e081a0b2c431012100060ee816503be01f4134800106ad09a66d18408845f2b1c2f08b2a842b321c5f48211160508361778239050107a60f484a103a503ce04d8a1a80eb03cc03a420588da0cca0ddce330cf1058603e826c816301f4058411585e21b3206ac1bb05b1030e5e68c3d045e042a041c18303260a52008c195002102060838bac8067152c6b4402d9cc207840ff802d03ba0cd463d402d806619a40408083018607fc016824c818700cc3348a93044207741264033840a0dc40618033041a0d04637403381860d2c6f989f7041a05846378c7f00662eb2061c20503ba31bc08a8c67065e19a40408479095a075c5f2821507b603541eb8577071e030a10acbad0c0e2bc2106c669041e0204041802c840b077463441f1975a08fc627418d84f20eec0c6419b95d2193443a827f116906360c68929120609d44ae418d84e210720a0c1a103561ff2088c117023a066a047c14f0046023c1c8410f87d613dc27c8044811f023c0cd40d98a9210da06bc40518dd022e2f483f90c9501e620d8d6680db077403680790113392c195407980da078403c83db0112) (ReplayFast.packedGroup 6 0x24c3fd80590fee392c3f6801f0ff1024e3fb891f00b5023e6d187f700b70ebc3fa405980b60164050809f012610ec48f892111860b0405286610cc61a0c3128df502ae04b409a88fb1236166416b842512320ef41f6808e814b10ec48f8921013e230c16085e91c8e024a050c0590876397443a409f9b4610ea049c81500b310ec02c808f9c96205a02cc3b300b2203c21d891f103200242748e5d0fd2101c66a4059876610ec48f88190aaa397416b805b1036368c408844108861ff42e7818300b1022619e8c5a80d703cc1b6406582ee004a01ec12f0079012e1d883af0fed00f66b88d8101d1006600c80df011d00a620f8b08800b2bf401480a5000900ce009834718dd00b65a18233166900862c8806500bd004e62c800b95fa00f40358c6f0042155401680931cc2021c009820f04d2002c2fb80f90c8500b61b88c6880432bf4035837118de0784010804b019631ac1a0837f004a2d641a581e1005a11c41c68088805b0d2c016839b00663752025c04b15fa024e010805e809701ac57e847b18de00f40f08e61010e085c0098383041e024c27e8c6503f6075c0fb832917c6302c24b804b13a2073426582e90cf6091c280863315e207045d683db052d024e57e8e61007a021c009820f03c2024c0058dd4812715dc68683db14a2318c0b18c7480e3090c5d6406b95fa008463b405b92060ecc404404984aa06fc10f81ef01ed00d606e810080630144100401381ba0412007c1ab0091002e6d1824a801303c4005800f00a208840fe8cef0dc2003c01884830442002c02d8051006a00240098e0307ce005600a81311a1a03aa009c00f0062120c1108013006b348c01a40138062016c028800b1bd215140f08543002607e42fc81fd00f615d42de821f01de34340b9405b80b600c611081fd01e2024c02880310dc2027c035809d03ca387c518406b812607e4007800b00a2028404f80711b4601ac058844502e5027e00580510aee024c40b809518de103c3f483b910e9025640d83b90335024e028800b001e06c2018c00f051200d2005c221001e00c400584eb091201440e3812501e2003c2d5844703061424222886b03fe1642005c65101e2343424484ef09a2003c6f881fd054e05cc0ff805107160b74164822108a6024c005813d1c2a11dc04b8591132209ca005ce1f03a6075c005801505fa04c404f409380a203c41c5865105ba0d72018c3db0061003e04a800f044e0e2c0788093012a003c113845f00a202f40da81e881270254007822708be115c0fc82231bf207f40b0809302e202ea05ec095001e37e40b88d970175024e04a800f044e144c22b846508be37e4111817100a203d407882211bd206d4167825703ca024c22b81f903fa09e2007c0bd03b203c405e8017012a014418c8221001e395c00b88e70252137205ec0b900a202f41108143012a05c409e83e082870144078817d138d025611080f100a2050c1ae8095029a07f40a0414d8a22372c094845d0025025607880510286053c04a81530b9e09ac6b680fb03ca370c23b83e6812b05341c5805101e2050c0c08183030a09ac2ea81e5012a08a40fc81fd0555054e22380f0829b03c46bf8051030609ac2a6814c829f03c4028814306ba144448f8dca829b154400940bb87ba02ec1f0414380a201ec02882cf04e20c1424f826b030635fc1df4141811a205c09fc3a5078a33842ae8cd2827b00340f2408f8392023a052c23f0476312a003c0070149023e003808e821f001c0874133800e0f8a098c0070299024e0038092825f001c1ff4125800e0ac2089c0070565042e003814e81eb001c07a4109800e1b1a083c0070c1d041600384668033001c00c4013800e004a022c007008903de003843c81e7001c1e040e9800e0a4a065cc6b09fa31b202cc05907ed011e0238008818f0d5c0e2832a81570594100401d803a12ea04bc06d094500060008124811711e450a892b157d01ce63f8235184101260d680f71b46251a023c00d0591009620480471292368c46e81a11c9625c401289690582022c28f890e804b33b40128047923e25ca012c09719da0b5c4b18835004a34344a4889912e2101c2f180e9050601240398046804b025c44c80251291025e67689911b46025c4a4404992e2178c44c81a50f5225246f68e470cc219940244025834e17a42cd82bf05c6198c312869f11ba02ac012896b034628740ac81790212041c0988834804b02ac2cd8363034e17a415f82e30cc21b0c34186190cca1ea416b89631c9625c413680248157069c2f4859b057e0b8c331865b11ba02ac4b483731a4102ae20488350156031c7258970818f166c15f845b05ae258a04bc09711b902b607981a91bf1028626d8206813312340794097881225c441a809903421ea408281130cc6197432f88e50c4a184c32086bf014202b448782bd088a25cc0ab81bd1992031c04b80cb0b82160409741059cba041414188991cba041414181f2820b20dc72e889b076609b207bc19f03562342051c45f03a2220a032c065123e03c2034c295062d0196110848b00a203c40348043007a049c27781fd0146392c22a806501a231bc12986e0814707f424580691ba2088402180f103b60144006805b01a214c45e840698916088417e4035844201a4072803480d303dc11081fd014603944fb816f00a2)))) (q (q (ReplayFast.packedGroup 6 0x7c02880d1004a2fac1708210804b18b4300817f17d9007e02c8013044a2edc1228b09193e090c101821117dd006e010800d003e009402180b904a2038c12e8287003500fe028806703662d145fc837917ed00c600980a9142a18ac31a829117fe2fec1bc8b46804b00842e18051001a003c0098ce701a218ac31a81f503aa016401880250b19009e6008027165100c601085c3048e0144006800f0026339c068862d0c0218ac31a81f503aa016412183e10d960a3c01b803f0062079c5c48b9500ce2b3201fc243002602f45c9817f1789007e00680451b46007c01f404580420a146d3800d007e010c05c811102160caa01fc021050a170a012c247001a003c147821b043a009201bcb411732079c5e74031802600dc2dc4025804a2e1c67281e7182500965e68013004a00c40f381e305222f4a01bc291166900c600985b905222d22012c013017a0a446014021801a003c010857702810086006800f0026079402c80bb0146008401281b5013a07a2012c00d001e15dc09f8dd480430034007801303ca016405d80430aee02e412880e304c2006e05f82c502be001c1378da30bf5003600681df03aa016401b80250042090400d863b096a00e200dc059004209040068025017200dc0ef81d500a2011c142801b096a00c401c804513b100e60098cb919822c640338bf4804300dc00681df03aa011c25a8020804b00dc00681df03aa011c0124037801a077c01d402580b2004c25a8021047e2e345df821115a900860098214801b0034023804f004218ec00980470012013c05c813d00aa08040e780e100710086023804f0172004c006800900b2009402d8037010a18c402681d90196017c0fb823904822d8c1c08c7e801b014c023800d0c760084029800d0c760132006c053008e00fc006802183b2016402d8037001204ac0128013038618c402f823904822bf45f385cb1402040c359802080bf19bc3088b09117a0cf45f7842918a100fe029804d0012276400981e5039e074405c8047007e027469a8201008b0f646f580910d5900fe029800900b2011c009804500be00fc1818087037608e4126405f8012011c10080df00710116004805913b202e402380131a6a0a741ec8da11a1201141ac83d301ae0834176404d808e016402684b500b709dc1848c8880a7011c027c05b001a004c02c808115fa2eb411f8c43193e0cfc344404d80b2004c090823d15fa31bc1a38088808f07ec0fe81888077004c15d40238486046200acc3d0ab230ca009c1dd00b2005403080650046020411c806d063e01bc01d8047096a004a023c06f01ce02e4099403b80b20184032823900da08f4110803b16da338c1c08c88807701640308065010200ec11c806d045a08840dc803900be004a01cc9d9084e18ea011c01500c20194011807700b2075c0cd804710f1008e026800f002a15dc0fa81fb03ae0f6c02c806100ca08ec1168221004603b400e4023801e15dc2b7805900c2019411d8023058a296c0d48e0880470884011828f0071013600a807700a6013402c801500c201940eb819b10f2206c034804f08c20eec0ae406980b2065407382c50ca5014e0268015098a15dc2aa81fb00b20184032822d063e075c02784b5005f30cc5a7802f17b1013e19680e6809b07ec30f8015044201840328059023e003471a81c30c6219bc11d831f03ae013417b8bbf0abe2ef2026c61f1c6a070c3168601009a01c459e404d96762efc0178b8c802b029c00a4039967e2f2c0f38b96802701640308013047208b4612401580b201840f081dd138e075c00a820f00162b0411c822d0476013c026806d04ea047c24680ad04ca01ec5d18ba1065e09ca00ac1dd03c200e40648dc300a604dc00a859100b208e404b82ec802b370c00a84088073075c4e381dd03c200e403481f703f6105c06d809e80d3002471a80610c3e070c318866f012a01a201cc1d71526271c0ee81e10072002471a80610c3e070c318866f010601a6009806918dd020e4e38059081217e41ae8579011e02941394039807207dc0fd841701b2097c04f408184720b5203dc18f0ca901c61be862306dd01a60bd8e0680bf2d341c08c2c804b12a402c400f83c2121c007834903be13140ec805f0d3239740128191031a041c232810880bf003c26281d903be00940cd886b008f206c1dd82ad02b90096007802503be07ec110805e804b077c02c800d0119007e0218e5d13d9003e006807103be15d42358093001e07642e181a917b615240c980fb1c0637a41c98396801f077c012846b03c2049c040808300f2221c2f8801f001e016c15782e30cc2193c049820b00e201a4023807b112621ec1398db4810711ac0f0814700b10206038846b03c2077c09380e918dd01e6086808080e3077c235805b03fa024c20d807900b2020c03882c7018a03ac08f8c6e81d711ac0f080590686051a062c02509d2045204ac09505d9020e24d8083018903a626281df00b20094139807b01d209f41d7889681d3009441283bb128d036e12f817501f9034606d81c28197080412f81750d5d030e72e8a50817b338c1218ade8177047c18640b184662bba044cafd011231ba052c4cf033218e2050c1870a4d01ce0ca807280e3047c0388c7e813f03fc02c409381860162047cdf90235016e0688058803f1fdc02d808f0fce) (ReplayFast.packedGroup 5 0x6414380070069006600283d700b2004c6ea80190a3e009c66d4019818e13fa00bc0b703be038c03f80b50baa186c18e400d80a20b2c0318d5502da044c146400b83be075400582c7000a0474145805100b2000c2218dd50626147c2b8837f19c5002e00280dd059a0144513891f022e047400980a7065604e400c400580b2000c01180130c1628ec5e68235171618fc1084003801a001400f83db07aa016400d800303fe02040058c6f175a07c40158079047e11ec0e18c470c6202cc30b80cd02a2092c1b88c4480070034002801f091a0104001825d050e0a1450d891f00ea06dc1694003803e0034002801b091a0f6c7048df900420a342aa8017051e07540ff804100b2003c0fb803d091e009411f8045179208fc0098479068212dc0a586ab000600ac31e8adf03d62b32022c013171e2f0c56c8345042100960098b09193e048c1f44021891a0a2c0fb8144803f016400d808d00360034002800f03aa000400f401b83f6001600d800d0012004c1ed8059001e00940408021175a31bc0f8823f04060012010c025003600341ed8059001e008464f823f1791008600d8021001a00941ed81d500b200de0098037161208fc56d403780b2019c018cb91047e2fb2010c01b001a12340128511001208040188a1b0aaa03542b682871c12129c15181ed0092086403580208063004c006801b07b6339c004802507ca18c430b846903aa0f542978037048e02ac0184037802637e414680af0206030c0668b8f04222b62012c013001a006c1ed8ce700b2003c0fe809b03ea0094022804b009a01e401b89cd059a02bc0a8804f0476033463d8b5f0c2a18bc292404f801e2f22026c01315fa08ec56e4037801e01640fe828f006e08ec63a404b98de08ec5e14045801a006c1ed81fd00b2009404c800f002607941ea82f30aaa339c23c83e50c5a1804022833900962bf4534823b07a62b7c18f844880970f94318868d0aaa01e41a3804b0829011602c803f98de08ec5e040258036003404c851107aa06bc24683db0aaa07d40fe800f03aa0a1c7048df9053e129c0a4828f002e084c087806b1bfa098c0098ce708f20f94315862d0c7a18040108339007e2b0c58f88c515cd008600980a9036601f4665401b801a003c01081d5003633840098027165a01440338b4906fe300a00dc00d001e008400d81d5008a091c02c801304822c2464f808b0c5618d4148802517d50116006800f003e129c4418dbd08ca14540228ce1004e0134069836a809b014402680671692300c1bc8bfc809b004c6718ac906f22c8a013c05100262dfc0138cdc808b004c02c8241161200ac0078c9f08ae)) (q (ReplayFast.packedGroup 4 0x4301400d80b20054000800d00b1005e0fd800a802b000c0098e33067e0d1c1188c30801700140288013045e077c002800b00a2104a005c1df000a014400980cf1c6a070c318866f05ce077c00281d5007608445f94005800a07540ef801503f6002a00ac3db00b2000c2d280370c0500361088030801700141ed800b03aa077c02880590006004c0068015002e006400d8525157208cc55d401b88f218b430084fd032d0066001801315c5005e0018013132e2b2a006c00b03aa077c006805100b20064001801704662d541bf8c3e8033014402c800300ce00b41bf866a802f2d041bf8bce801b01640018b1d04222d6a005c00b03be001402c83db001a0d0400ac0030026056a006c003002602c456c400b800a0f6c0ef80590006002c1a18b1c801700141ed805900060d1c33f40078006004c584823f04622b3a002c059000e07540ef80030026001400581fb0052327c2648e330421002e0ef800503aa002c01d84b500b2000c01c8235002a00ba005c05100b2000c0098301054a379c1c08af3014208445ff400580b2001c0ea81df0006004c00281fb0015001602c800703be07540018013000a002e64f80290992019c22c400780061a1a002c1df03aa001402180030016003400b800507ae004c6d1832b08120c4c20883570616) (q (ReplayFast.packedGroup 3 0x8e4612837b18590036001813b182d002e023800580b2000c0078001000a01ec1ed8003032a195a002c00100b2000c0028cef07b6027a003c00318de08e41168c26800b000402c80030026001457e86a3045a08ec1ed8ace800b0014000805903f60f6c00180e500220dfc03940058002004c00781e5142a18b430086310c2218ac2ff802b08f20164002800b007e0304003400b845a08cc5d6400780060164072801d000e1554224400780060164003805d1c3e00fc009812700ae190a003c003174208ec60c40058006000402c82f5068e0c1c019400183aa077c02c80050016005c0068001000d003602c8003001a) (ReplayFast.packedGroup 1 0x140008059001600240018013161208e457e4003800e004c0018231045a0672001c003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19312 : (runProg 6 (evenMask 217) (s19312,get4 s19312 0) p19312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h38 h40 h46 h82 h84 h86 h88 h90 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u102 := (R u38 Z1924 38)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s19312 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4765 u72 72) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z6162,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2249,(R Z7391 u108 108),Z2249,Z2249⟩,Z3320⟩,⟨⟨(R u65 Z221 65),(R Z4988 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1410,Z6622,Z1410,Z1410⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7688,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3703⟩,⟨⟨Z562,(R (R Z5538 u90 90) u96 96),Z562,Z562⟩,⟨Z1787,Z6828,Z1787,Z1787⟩,Z2912,(R Z4010 u72 72)⟩,⟨⟨(R u79 Z742 79),Z5830,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1943 38),(R (R Z7031 u46 46) u110 110),(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u63 Z3126 63),Z4482⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4845 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1280,Z6407,Z1280,Z1280⟩,⟨(R Z2342 u110 110),Z7576,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3452⟩,⟨⟨(R u15 Z308 15),Z5031,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1490,(R Z6686 u108 108),Z1490,Z1490⟩,⟨(R u113 Z2632 113),(R (R Z7728 u46 46) u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3763⟩,⟨⟨Z612,(R (R Z5585 u90 90) u120 120),Z612,Z612⟩,⟨(R u40 Z1819 40),(R Z6858 u108 108),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2980,Z4076⟩,⟨⟨(R u15 Z761 15),Z5955,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z2037 40),Z7098,(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z3199,Z4568⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4880 u72 72) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u18 Z1306 18),Z6482,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),Z7631,(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,Z3536⟩,⟨⟨(R u65 Z452 65),(R Z5111 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1516,Z6721,Z1516,Z1516⟩,⟨(R u84 Z2688 84),Z7767,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3858⟩,⟨⟨(R u79 Z647 79),Z5670,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u40 Z1835 40),Z6898,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u63 Z3037 63),Z4152⟩,⟨⟨(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),Z6019,(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22)⟩,⟨(R Z2105 u42 42),(R (R (R Z7163 u46 46) u108 108) u110 110),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u63 Z3238 63),Z4686⟩⟩,⟨⟨⟨Z141,Z4911,Z141,Z141⟩,⟨Z1381,(R (R Z6555 u46 46) u110 110),Z1381,Z1381⟩,⟨(R u113 Z2532 113),(R Z7655 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3616⟩,⟨⟨(R u106 Z503 106),Z5166,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1629,Z6747,Z1629,Z1629⟩,⟨Z2750,(R (R Z7850 u46 46) u110 110),Z2750,Z2750⟩,Z3882⟩,⟨⟨Z708,Z5775,Z708,Z708⟩,⟨Z1913,Z6980,Z1913,Z1913⟩,Z3093,(R Z4420 u90 90)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R (R Z6088 u46 46) u110 110),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z7332,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,(R u127 Z3263 127),(R Z4722 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R (R Z4815 u72 72) u90 90) u96 96),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1154 u24 24),(R (R Z6278 u46 46) u110 110),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2259,Z7423,Z2259,Z2259⟩,Z3328⟩,⟨⟨(R u65 Z232 65),(R Z5004 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1430,(R Z6655 u108 108),Z1430,Z1430⟩,⟨(R u113 Z2572 113),Z7696,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3726⟩,⟨⟨Z581,(R Z5543 u90 90),Z581,Z581⟩,⟨Z1797,(R (R Z6835 u46 46) u110 110),Z1797,Z1797⟩,(R u49 Z2930 49),(R Z4032 u72 72)⟩,⟨⟨(R u79 Z746 79),(R Z5835 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2016,Z7053,Z2016,Z2016⟩,(R u127 Z3151 127),Z4500⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1286 u90 90),(R (R Z6434 u46 46) u110 110),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2347,(R (R Z7584 u46 46) u110 110),Z2347,Z2347⟩,Z3465⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5043,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1496,(R (R Z6694 u46 46) u110 110),Z1496,Z1496⟩,⟨(R u113 Z2636 113),(R Z7736 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3774⟩,⟨⟨(R Z616 u108 108),(R (R Z5605 u96 96) u120 120),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u40 Z1823 40),(R Z6877 u108 108),(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2992,Z4098⟩,⟨⟨(R u15 Z765 15),Z5982,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 (R u38 Z2041 38) 40),Z7106,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,Z3210,(R Z4579 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4891 u72 72) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1343,(R Z6514 u108 108),Z1343,Z1343⟩,⟨(R u49 Z2509 49),(R Z7638 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3566⟩,⟨⟨Z471,Z5125,Z471,Z471⟩,⟨Z1536,Z6730,Z1536,Z1536⟩,⟨Z2700,(R Z7788 u108 108),Z2700,Z2700⟩,Z3864⟩,⟨⟨(R u79 Z658 79),(R (R Z5714 u96 96) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1847,Z6931,Z1847,Z1847⟩,(R u127 Z3051 127),Z4186⟩,⟨⟨Z917,Z6030,Z917,Z917⟩,⟨(R u106 Z2112 106),(R (R Z7167 u46 46) u110 110),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u63 Z3244 63),Z4694⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4919,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1390,Z6562,Z1390,Z1390⟩,⟨(R u113 Z2536 113),(R (R Z7663 u46 46) u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3632⟩,⟨⟨(R u15 Z519 15),(R Z5509 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6792,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u38 Z2767 38),(R Z3895 u72 72)⟩,⟨⟨(R Z719 u110 110),(R Z5780 u120 120),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1920 u102 102),(R (R Z6988 u46 46) u110 110),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3101,Z4438⟩,⟨⟨Z1038,Z6110,Z1038,Z1038⟩,⟨Z2191,Z7343,Z2191,Z2191⟩,(R u63 Z3268 63),(R (R Z4737 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4821 u72 72) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1239,Z6291,Z1239,Z1239⟩,⟨(R Z2263 u42 42),(R Z7482 u108 108),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3357⟩,⟨⟨(R u65 Z239 65),(R Z5011 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1452,Z6663,Z1452,Z1452⟩,⟨(R u49 Z2597 49),Z7709,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3735⟩,⟨⟨Z588,(R Z5550 u90 90),Z588,Z588⟩,⟨Z1801,(R Z6843 u108 108),Z1801,Z1801⟩,(R u113 Z2947 113),(R Z4046 u72 72)⟩,⟨⟨(R u79 Z750 79),Z5858,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2027 u104 104),(R (R Z7064 u46 46) u110 110),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3162 127),Z4510⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4863 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z1293 18),Z6450,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7592 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3495⟩,⟨⟨(R u1 Z414 1),(R Z5051 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1501,(R (R Z6699 u46 46) u110 110),Z1501,Z1501⟩,⟨Z2658,(R (R Z7744 u46 46) u110 110),Z2658,Z2658⟩,Z3799⟩,⟨⟨(R u15 Z620 15),Z5628,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1827,Z6882,Z1827,Z1827⟩,(R u106 Z3005 106),Z4108⟩,⟨⟨(R u79 Z785 79),Z5994,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z7116,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,(R Z3224 u110 110),Z4634⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4895 u72 72) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1356,Z6534,Z1356,Z1356⟩,⟨(R u49 (R Z2524 u17 17) 49),Z7642,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3578⟩,⟨⟨(R Z484 u42 42),(R Z5138 u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6736,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2731 113),(R (R Z7813 u46 46) u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3874⟩,⟨⟨Z671,(R Z5727 u96 96),Z671,Z671⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6966 u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u127 Z3062 127),(R Z4370 u90 90)⟩,⟨⟨(R u84 Z952 84),Z6058,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u106 Z2119 106),Z7171,(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R u127 Z3250 127),Z4704⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4973 u90 90),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1395,(R Z6583 u108 108),Z1395,Z1395⟩,⟨Z2541,(R Z7679 u108 108),Z2541,Z2541⟩,Z3641⟩,⟨⟨(R u79 Z543 79),(R (R Z5518 u90 90) u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6815,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z2815 63),(R Z3974 u72 72)⟩,⟨⟨(R Z723 u110 110),(R Z5786 u120 120),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R (R Z6997 u46 46) u110 110),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,Z3115,Z4456⟩,⟨⟨Z1069,Z6130,Z1069,Z1069⟩,⟨Z2235,(R Z7357 u108 108),Z2235,Z2235⟩,(R u63 Z3273 63),(R Z4743 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4825 u72 72) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1260 u17 17),Z6338,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2318 u46 46),Z7569,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3434⟩,⟨⟨(R u38 Z262 38),(R Z5018 u120 120),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1471,(R (R (R Z6676 u46 46) u108 108) u110 110),Z1471,Z1471⟩,⟨(R u113 Z2621 113),(R Z7724 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3758⟩,⟨⟨Z599,(R (R Z5574 u90 90) u120 120),Z599,Z599⟩,⟨Z1814,Z6847,Z1814,Z1814⟩,Z2961,Z4070⟩,⟨⟨(R u79 Z754 79),(R Z5870 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z7079,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,(R u127 Z3166 127),(R (R Z4542 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4867 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z1299 18),Z6470,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7625 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3505⟩,⟨⟨(R u65 Z440 65),(R Z5102 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1507,Z6713,Z1507,Z1507⟩,⟨(R Z2672 u20 20),(R Z7762 u108 108),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3829⟩,⟨⟨(R u15 Z632 15),(R Z5653 u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u40 Z1831 40),Z6889,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u63 Z3024 63),(R Z4134 u90 90)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6014 u46 46) u110 110),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z2049 40),Z7125,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R Z3229 u110 110),Z4676⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4901 u72 72) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1366,Z6546,Z1366,Z1366⟩,⟨(R u113 Z2528 113),(R (R Z7648 u46 46) u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3595⟩,⟨⟨(R u106 Z492 106),Z5149,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6743 u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2739 113),(R Z7846 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3878⟩,⟨⟨(R Z696 u46 46),(R (R Z5747 u96 96) u120 120),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6974,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z3085,(R Z4400 u90 90)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R Z6082 u108 108),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u106 Z2172 106),Z7322,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3256 127),Z4714⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4980 u96 96),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1401,Z6591,Z1401,Z1401⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z7684 u46 46) u110 110),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3649⟩,⟨⟨(R u79 Z551 79),(R Z5528 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u106 Z1752 106),Z6819,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u127 Z2849 127),(R Z3998 u72 72)⟩,⟨⟨(R u15 Z732 15),Z5826,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1934 38),(R (R (R Z7027 u46 46) u108 108) u110 110),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R Z3122 u108 108),Z4466⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R (R Z6155 u46 46) u110 110),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2240 u108 108),Z7368,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3296 127),(R Z4749 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4767 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1141,Z6163,Z1141,Z1141⟩,⟨Z2250,Z7397,Z2250,Z2250⟩,Z3324⟩,⟨⟨(R u65 Z225 65),Z4989,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1413,Z6623,Z1413,Z1413⟩,⟨(R u113 Z2568 113),(R Z7692 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3719⟩,⟨⟨Z565,(R (R (R Z5539 u90 90) u96 96) u120 120),Z565,Z565⟩,⟨Z1788,Z6829,Z1788,Z1788⟩,(R u49 Z2920 49),(R Z4018 u72 72)⟩,⟨⟨(R u79 Z743 79),Z5831,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1977,(R (R Z7032 u46 46) u110 110),Z1977,Z1977⟩,(R u63 Z3127 63),Z4490⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4846 u72 72) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1282 u90 90),Z6410,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2343 u110 110),Z7577,(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3454⟩,⟨⟨(R u15 Z320 15),Z5032,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1491,(R (R Z6690 u46 46) u110 110),Z1491,Z1491⟩,⟨(R u113 Z2633 113),(R (R Z7729 u46 46) u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3765⟩,⟨⟨(R Z613 u108 108),(R Z5598 u96 96),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1820,Z6862,Z1820,Z1820⟩,Z2983,(R Z4078 u96 96)⟩,⟨⟨(R u15 Z762 15),Z5958,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 Z2038 40),(R Z7102 u108 108),(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R Z3200 u46 46),Z4574⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4881 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u18 Z1308 18),Z6483,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),Z7633,(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,Z3540⟩,⟨⟨Z455,(R (R Z5112 u90 90) u120 120),Z455,Z455⟩,⟨Z1519,Z6722,Z1519,Z1519⟩,⟨(R u84 Z2689 84),Z7768,(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3860⟩,⟨⟨(R u79 Z648 79),Z5671,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u40 Z1836 40),Z6919,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u127 Z3045 127),Z4168⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),Z6022,(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R Z2107 u42 42),(R Z7164 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u63 Z3239 63),Z4688⟩⟩,⟨⟨⟨Z159,Z4915,Z159,Z159⟩,⟨Z1382,(R (R Z6556 u46 46) u110 110),Z1382,Z1382⟩,⟨(R u113 Z2533 113),(R (R Z7656 u46 46) u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3618⟩,⟨⟨(R Z506 u90 90),Z5167,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1630 u24 24),Z6766,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2753,(R (R Z7851 u46 46) u110 110),Z2753,Z2753⟩,Z3883⟩,⟨⟨Z709,(R Z5776 u120 120),Z709,Z709⟩,⟨Z1917,Z6981,Z1917,Z1917⟩,Z3094,Z4422⟩,⟨⟨(R u84 Z1016 84),Z6090,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R u106 Z2186 106) u108 108),Z7340,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R u63 Z3265 63),(R Z4726 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4816 u72 72) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1235,(R (R Z6280 u46 46) u110 110),Z1235,Z1235⟩,⟨Z2260,Z7431,Z2260,Z2260⟩,Z3351⟩,⟨⟨(R u65 Z233 65),(R Z5008 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1440 84),(R (R Z6659 u46 46) u110 110),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2573 113),(R Z7700 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3729⟩,⟨⟨Z583,(R Z5545 u90 90),Z583,Z583⟩,⟨Z1798,Z6836,Z1798,Z1798⟩,(R u113 Z2940 113),(R Z4034 u72 72)⟩,⟨⟨(R u79 Z747 79),(R Z5854 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2019,Z7055,Z2019,Z2019⟩,(R u127 Z3152 127),(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4857 u72 72) u96 96),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1287,Z6438,Z1287,Z1287⟩,⟨Z2401,Z7585,Z2401,Z2401⟩,Z3488⟩,⟨⟨(R u40 Z366 40),(R Z5044 u120 120),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1497,(R (R Z6695 u46 46) u110 110),Z1497,Z1497⟩,⟨Z2645,Z7738,Z2645,Z2645⟩,Z3793⟩,⟨⟨(R Z617 u108 108),(R Z5606 u96 96),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u40 Z1824 40),(R (R Z6879 u46 46) u110 110),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u106 Z2994 106),Z4100⟩,⟨⟨(R u15 Z766 15),Z5986,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 (R u38 Z2042 38) 40),Z7107,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,Z3214,Z4584⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4892 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1349,(R (R Z6519 u46 46) u110 110),Z1349,Z1349⟩,⟨(R u49 Z2512 49),(R (R Z7639 u46 46) u110 110),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3572⟩,⟨⟨Z476,(R Z5127 u96 96),Z476,Z476⟩,⟨(R u86 Z1546 86),Z6732,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2707 49),(R Z7789 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3866⟩,⟨⟨(R u79 Z659 79),(R Z5715 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1848,Z6959,Z1848,Z1848⟩,(R u127 Z3056 127),(R Z4356 u87 87)⟩,⟨⟨Z934,Z6031,Z934,Z934⟩,⟨(R u106 Z2113 106),(R (R Z7168 u46 46) u110 110),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u63 Z3247 63),Z4696⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4966 u90 90),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1392,Z6563,Z1392,Z1392⟩,⟨(R u113 Z2537 113),Z7664,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3633⟩,⟨⟨(R u15 Z530 15),(R (R Z5510 u90 90) u96 96),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6806,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u86 Z2788 86),Z3923⟩,⟨⟨(R Z720 u110 110),(R Z5783 u120 120),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1922 u102 102),Z6989,(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3108,Z4446⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z6118,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2192,(R Z7348 u108 108),Z2192,Z2192⟩,(R u63 Z3269 63),(R Z4738 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4822 u72 72) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1245,Z6310,Z1245,Z1245⟩,⟨(R Z2264 u42 42),Z7487,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3397⟩,⟨⟨Z244,Z5015,Z244,Z244⟩,⟨Z1464,Z6670,Z1464,Z1464⟩,⟨(R u49 Z2598 49),Z7711,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3739⟩,⟨⟨Z590,(R Z5562 u90 90),Z590,Z590⟩,⟨Z1808,(R (R Z6844 u46 46) u110 110),Z1808,Z1808⟩,(R u113 Z2953 113),(R Z4048 u72 72)⟩,⟨⟨(R u79 Z751 79),(R Z5860 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2028 u104 104),Z7066,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3163 127),Z4512⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4864 u72 72),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z1296 18),Z6451,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7594,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3496⟩,⟨⟨(R u1 Z415 1),Z5052,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1503,Z6702,Z1503,Z1503⟩,⟨Z2664,(R (R (R Z7759 u46 46) u108 108) u110 110),Z2664,Z2664⟩,Z3800⟩,⟨⟨(R u15 Z621 15),Z5630,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1828,Z6883,Z1828,Z1828⟩,(R u106 Z3008 106),(R Z4110 u120 120)⟩,⟨⟨(R u79 Z788 79),Z5995,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z7117,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,(R Z3226 u110 110),Z4636⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4898 u72 72) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1361,Z6535,Z1361,Z1361⟩,⟨(R u113 Z2525 113),Z7643,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3589⟩,⟨⟨(R Z485 u42 42),(R Z5144 u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6737,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2732 113),(R (R (R Z7843 u46 46) u108 108) u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3875⟩,⟨⟨Z688,(R Z5728 u96 96),Z688,Z688⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6967 u46 46) u110 110),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u127 Z3063 127),(R Z4374 u90 90)⟩,⟨⟨(R Z969 u87 87),Z6062,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2135,Z7306,Z2135,Z2135⟩,(R u127 Z3252 127),Z4706⟩⟩,⟨⟨⟨Z182,(R Z4975 u90 90),Z182,Z182⟩,⟨Z1397,(R (R Z6587 u46 46) u110 110),Z1397,Z1397⟩,⟨(R u49 Z2542 49),(R Z7681 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3642⟩,⟨⟨(R u79 Z544 79),(R Z5519 u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6816,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u63 Z2820 63),(R Z3978 u72 72)⟩,⟨⟨(R u15 Z726 15),(R Z5787 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z7004 u108 108),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,(R Z3118 u108 108),(R Z4458 u120 120)⟩,⟨⟨(R Z1075 u87 87),Z6138,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2236 u108 108),(R (R Z7358 u46 46) u110 110),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3274 63),(R Z4745 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4827 u72 72) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1273,Z6346,Z1273,Z1273⟩,⟨(R Z2319 u46 46),(R Z7573 u108 108),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3437⟩,⟨⟨(R u86 Z281 86),Z5019,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1478,(R Z6678 u108 108),Z1478,Z1478⟩,⟨(R u113 Z2622 113),(R Z7725 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3759⟩,⟨⟨Z602,(R (R Z5578 u90 90) u120 120),Z602,Z602⟩,⟨Z1815,(R Z6851 u108 108),Z1815,Z1815⟩,Z2965,Z4071⟩,⟨⟨(R u79 Z757 79),Z5907,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z7095,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,Z3177,(R (R Z4544 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4877 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z1302 18),(R Z6474 u108 108),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7626 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3506⟩,⟨⟨(R u65 Z441 65),(R Z5103 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1510,Z6718,Z1510,Z1510⟩,⟨(R Z2673 u20 20),(R (R Z7763 u46 46) u110 110),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3830⟩,⟨⟨(R u15 Z634 15),(R Z5659 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1832,Z6891,Z1832,Z1832⟩,(R u63 Z3025 63),Z4138⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6015 u46 46) u110 110),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z2050 40),Z7127,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u63 Z3232 63),Z4678⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4902 u72 72) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1369,(R Z6550 u108 108),Z1369,Z1369⟩,⟨(R u113 Z2529 113),Z7649,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3613⟩,⟨⟨Z496,Z5153,Z496,Z496⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6744 u46 46) u110 110),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2743 113),(R Z7847 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3879⟩,⟨⟨(R Z697 u46 46),(R Z5748 u96 96),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u38 Z1879 38),(R Z6977 u108 108),(R u38 Z1879 38),(R u38 Z1879 38)⟩,Z3086,(R Z4408 u90 90)⟩,⟨⟨(R u84 Z1004 84),(R Z6083 u108 108),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u106 Z2182 106),(R Z7327 u108 108),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u127 Z3257 127),Z4716⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4981,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1404,Z6598,Z1404,Z1404⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7685,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3651⟩,⟨⟨(R u79 Z555 79),(R (R Z5529 u90 90) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u106 Z1753 106),Z6820,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R (R Z2855 u87 87) u120 120),(R Z4002 u72 72)⟩,⟨⟨(R u15 Z734 15),Z5827,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z7028 u108 108),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,(R Z3123 u108 108),Z4468⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R (R Z6156 u46 46) u110 110),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2241,(R Z7372 u108 108),Z2241,Z2241⟩,(R (R Z3316 u96 96) u120 120),(R Z4750 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4799 u72 72) u87 87) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1142,Z6166,Z1142,Z1142⟩,⟨Z2251,Z7411,Z2251,Z2251⟩,Z3325⟩,⟨⟨(R u65 Z226 65),Z5000,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1428 84),Z6626,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2569 113),(R (R Z7693 u46 46) u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3722⟩,⟨⟨Z579,(R (R Z5540 u90 90) u96 96),Z579,Z579⟩,⟨Z1789,Z6830,Z1789,Z1789⟩,(R u49 Z2921 49),(R Z4026 u72 72)⟩,⟨⟨(R u79 Z744 79),(R Z5832 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1978 40),(R (R Z7033 u46 46) u110 110),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u63 Z3128 63),Z4492⟩⟩,⟨⟨⟨Z35,(R (R Z4849 u72 72) u96 96),Z35,Z35⟩,⟨(R Z1283 u90 90),Z6414,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2344 u110 110),Z7578,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3456⟩,⟨⟨(R u79 Z341 79),(R Z5033 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1494,(R (R Z6691 u46 46) u110 110),Z1494,Z1494⟩,⟨(R u113 Z2634 113),Z7730,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3767⟩,⟨⟨(R Z614 u108 108),(R Z5600 u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1821,(R Z6875 u108 108),Z1821,Z1821⟩,(R Z2989 u42 42),Z4084⟩,⟨⟨(R u15 Z763 15),Z5970,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z2039 40),Z7104,(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R Z3203 u46 46),Z4576⟩⟩,⟨⟨⟨Z88,(R Z4889 u72 72),Z88,Z88⟩,⟨Z1311,Z6487,Z1311,Z1311⟩,⟨(R (R Z2503 u108 108) u110 110),Z7635,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3553⟩,⟨⟨Z459,(R Z5114 u90 90),Z459,Z459⟩,⟨(R u86 Z1534 86),(R Z6726 u108 108),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u84 Z2693 84),(R Z7771 u108 108),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3861⟩,⟨⟨(R u79 Z656 79),Z5683,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 Z1837 40),Z6923,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u127 Z3049 127),Z4176⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),Z6023,(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R Z2108 u42 42),(R Z7165 u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u63 Z3241 63),Z4690⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4917,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1388,Z6558,Z1388,Z1388⟩,⟨(R u113 Z2534 113),Z7657,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3619⟩,⟨⟨Z512,(R (R Z5470 u87 87) u120 120),Z512,Z512⟩,⟨(R Z1631 u24 24),Z6782,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u38 Z2761 38),Z7852,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3884⟩,⟨⟨Z714,Z5777,Z714,Z714⟩,⟨(R Z1918 u102 102),Z6982,(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z3096,(R Z4426 u96 96)⟩,⟨⟨(R u84 (R Z1020 u82 82) 84),Z6094,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R (R u106 Z2187 106) u110 110),Z7341,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u63 Z3266 63),(R Z4728 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4818 u72 72) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1236,Z6283,Z1236,Z1236⟩,⟨Z2261,(R Z7439 u108 108),Z2261,Z2261⟩,Z3352⟩,⟨⟨(R u65 Z237 65),(R (R Z5009 u96 96) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z6660 u46 46) u110 110),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2575 113),(R (R Z7701 u46 46) u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3730⟩,⟨⟨Z585,(R Z5547 u90 90),Z585,Z585⟩,⟨Z1799,Z6838,Z1799,Z1799⟩,(R u113 Z2943 113),(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u79 Z748 79),Z5855,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2024 u104 104),Z7058,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3153 127),Z4506⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4858 u72 72) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u18 Z1290 18),Z6443,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7586,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3489⟩,⟨⟨(R Z374 u24 24),Z5045,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1499,(R (R Z6696 u46 46) u110 110),Z1499,Z1499⟩,⟨Z2647,Z7739,Z2647,Z2647⟩,Z3794⟩,⟨⟨Z618,Z5613,Z618,Z618⟩,⟨(R u40 Z1825 40),(R (R Z6880 u46 46) u110 110),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u106 Z2997 106),Z4104⟩,⟨⟨(R u15 Z767 15),Z5990,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 (R u38 Z2043 38) 40),(R (R Z7114 u46 46) u110 110),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,Z3216,Z4626⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4893 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1350,Z6522,Z1350,Z1350⟩,⟨(R u49 Z2515 49),Z7640,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3574⟩,⟨⟨(R Z481 u42 42),Z5134,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6733,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2719 49),(R Z7810 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3868⟩,⟨⟨(R u79 Z660 79),(R Z5716 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1854,Z6960,Z1854,Z1854⟩,(R u127 Z3057 127),(R (R Z4358 u87 87) u120 120)⟩,⟨⟨(R (R Z941 u17 17) u20 20),Z6050,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u106 Z2115 106),(R (R Z7169 u46 46) u110 110),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 Z3248 127),(R Z4698 u120 120)⟩⟩,⟨⟨⟨Z176,(R (R Z4968 u90 90) u96 96),Z176,Z176⟩,⟨Z1393,Z6566,Z1393,Z1393⟩,⟨(R u113 Z2538 113),Z7665,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3637⟩,⟨⟨(R u15 Z531 15),(R Z5511 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6807,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u86 Z2797 86),(R Z3931 u96 96)⟩,⟨⟨(R Z721 u110 110),Z5784,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1923,Z6991,Z1923,Z1923⟩,Z3110,Z4448⟩,⟨⟨(R u86 Z1057 86),Z6122,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2212,(R (R Z7349 u46 46) u110 110),Z2212,Z2212⟩,(R u63 Z3270 63),(R (R Z4740 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1248,Z6326,Z1248,Z1248⟩,⟨(R Z2268 u42 42),Z7567,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3417⟩,⟨⟨Z247,Z5016,Z247,Z247⟩,⟨Z1469,(R (R (R Z6674 u46 46) u108 108) u110 110),Z1469,Z1469⟩,⟨(R u49 Z2609 49),(R (R Z7719 u46 46) u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3741⟩,⟨⟨Z593,(R (R Z5563 u90 90) u120 120),Z593,Z593⟩,⟨Z1809,Z6845,Z1809,Z1809⟩,(R u113 Z2956 113),(R Z4064 u87 87)⟩,⟨⟨(R u79 Z752 79),(R Z5863 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2029,(R Z7077 u108 108),Z2029,Z2029⟩,(R u127 Z3164 127),(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4865 u72 72) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u18 Z1297 18),Z6452,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z7623 u46 46) u108 108) u110 110),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3498⟩,⟨⟨(R u65 Z434 65),(R Z5054 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1504,Z6706,Z1504,Z1504⟩,⟨(R Z2670 u20 20),(R Z7760 u108 108),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3823⟩,⟨⟨(R u15 Z622 15),Z5648,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u40 Z1829 40),Z6885,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R Z3013 u90 90),Z4114⟩,⟨⟨(R u79 Z791 79),(R Z6010 u108 108),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u40 Z2047 40),(R Z7123 u108 108),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R Z3227 u110 110),(R Z4638 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4899 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1362,Z6538,Z1362,Z1362⟩,⟨(R u113 Z2526 113),Z7644,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3591⟩,⟨⟨Z486,(R Z5146 u96 96),Z486,Z486⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6738,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2733 113),(R (R (R Z7844 u46 46) u108 108) u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3876⟩,⟨⟨(R Z694 u46 46),(R (R Z5729 u96 96) u120 120),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1868 u108 108),Z6968,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3071,(R (R Z4378 u90 90) u96 96)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z6070,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u106 Z2170 106),Z7320,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u127 Z3253 127),(R Z4710 u120 120)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4976 u90 90) u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1398,(R (R Z6588 u46 46) u110 110),Z1398,Z1398⟩,⟨(R u49 Z2543 49),(R (R Z7682 u46 46) u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3644⟩,⟨⟨(R u79 Z545 79),(R (R Z5521 u90 90) u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1712,Z6817,Z1712,Z1712⟩,(R u63 Z2826 63),(R (R Z3990 u72 72) u87 87)⟩,⟨⟨(R u15 Z730 15),Z5824,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1930 38),(R Z7011 u108 108),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R Z3120 u108 108),Z4462⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),Z6146,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2237 u108 108),Z7361,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3291 127),(R Z4747 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4836 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1274,Z6402,Z1274,Z1274⟩,⟨Z2338,(R (R Z7574 u46 46) u110 110),Z2338,Z2338⟩,Z3439⟩,⟨⟨(R u86 Z290 86),Z5020,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1479,(R Z6679 u108 108),Z1479,Z1479⟩,⟨(R u113 Z2623 113),(R Z7726 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3760⟩,⟨⟨Z603,(R (R Z5581 u90 90) u120 120),Z603,Z603⟩,⟨Z1817,Z6853,Z1817,Z1817⟩,Z2966,Z4072⟩,⟨⟨(R u15 Z759 15),Z5943,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 (R u38 Z2034 38) 40),Z7096,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,Z3188,(R Z4546 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4878 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z1303 18),(R (R Z6478 u46 46) u110 110),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2454,(R (R Z7629 u46 46) u110 110),Z2454,Z2454⟩,Z3517⟩,⟨⟨(R u65 Z446 65),(R (R Z5104 u90 90) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1512,Z6719,Z1512,Z1512⟩,⟨(R u84 Z2682 84),(R (R Z7764 u46 46) u110 110),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3832⟩,⟨⟨(R u79 Z645 79),(R Z5662 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1833,(R Z6896 u108 108),Z1833,Z1833⟩,(R u63 Z3031 63),Z4142⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6016 u46 46) u110 110),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2083,(R Z7132 u108 108),Z2083,Z2083⟩,(R u63 Z3235 63),Z4680⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4908,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1370,(R Z6551 u108 108),Z1370,Z1370⟩,⟨(R u113 Z2530 113),Z7650,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3614⟩,⟨⟨(R u106 Z498 106),(R Z5154 u120 120),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1627 u24 24),Z6745,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2744 113),(R Z7848 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3880⟩,⟨⟨Z702,(R (R Z5750 u96 96) u120 120),Z702,Z702⟩,⟨Z1911,(R (R Z6978 u46 46) u110 110),Z1911,Z1911⟩,Z3087,(R (R Z4410 u90 90) u120 120)⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R (R Z6086 u46 46) u110 110),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z7330,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,(R u127 Z3259 127),Z4718⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4983,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1406,(R (R Z6615 u46 46) u110 110),Z1406,Z1406⟩,⟨(R u49 Z2549 49),Z7686,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3697⟩,⟨⟨(R u79 Z556 79),(R Z5531 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1761 u102 102),(R (R Z6825 u46 46) u110 110),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u40 Z2871 40),(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u15 Z737 15),Z5828,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z7029 u108 108),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,Z3124,(R Z4470 u96 96)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),Z6158,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2247,Z7376,Z2247,Z2247⟩,Z3317,(R (R Z4754 u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4813 u72 72) u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1153 u24 24),Z6251,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2252,Z7412,Z2252,Z2252⟩,Z3326⟩,⟨⟨(R u65 Z227 65),(R Z5002 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1429 84),(R Z6654 u108 108),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2570 113),Z7694,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3725⟩,⟨⟨Z580,(R (R Z5541 u90 90) u96 96),Z580,Z580⟩,⟨Z1796,(R Z6834 u108 108),Z1796,Z1796⟩,(R u49 Z2927 49),(R Z4030 u72 72)⟩,⟨⟨(R u79 Z745 79),Z5833,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2015,Z7035,Z2015,Z2015⟩,(R u63 Z3140 63),Z4494⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4855 u72 72) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1285 u90 90),(R Z6430 u108 108),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2345 u110 110),(R Z7583 u108 108),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3458⟩,⟨⟨(R u79 Z344 79),Z5034,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1495,(R (R Z6692 u46 46) u110 110),Z1495,Z1495⟩,⟨(R u113 Z2635 113),Z7731,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3773⟩,⟨⟨(R Z615 u108 108),(R Z5604 u96 96),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1822,(R Z6876 u108 108),Z1822,Z1822⟩,(R Z2990 u42 42),Z4092⟩,⟨⟨(R u15 Z764 15),Z5978,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z2040 40),Z7105,(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3208,(R Z4578 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4890 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1341,Z6490,Z1341,Z1341⟩,⟨(R (R Z2505 u104 104) u108 108),Z7637,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3564⟩,⟨⟨Z465,(R Z5116 u96 96),Z465,Z465⟩,⟨(R u86 Z1535 86),(R (R Z6727 u46 46) u110 110),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2694 u120 120),(R (R (R Z7787 u46 46) u108 108) u110 110),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3863⟩,⟨⟨(R u79 Z657 79),(R Z5713 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1838,(R Z6927 u108 108),Z1838,Z1838⟩,(R u127 Z3050 127),(R Z4178 u120 120)⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z6026,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R u106 Z2110 106),(R Z7166 u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u63 Z3242 63),Z4692⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4918 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1389,Z6559,Z1389,Z1389⟩,⟨(R u113 Z2535 113),Z7658,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3620⟩,⟨⟨(R u15 Z518 15),(R Z5471 u87 87),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6784,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2764,Z3886⟩,⟨⟨Z718,Z5779,Z718,Z718⟩,⟨(R Z1919 u102 102),(R Z6987 u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3099,Z4430⟩,⟨⟨Z1037,Z6098,Z1037,Z1037⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z7342,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,(R u63 Z3267 63),(R Z4733 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4820 u72 72) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1238,Z6287,Z1238,Z1238⟩,⟨Z2262,Z7443,Z2262,Z2262⟩,Z3355⟩,⟨⟨(R u65 Z238 65),(R Z5010 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1447,Z6662,Z1447,Z1447⟩,⟨Z2594,Z7702,Z2594,Z2594⟩,Z3732⟩,⟨⟨Z586,(R (R Z5548 u90 90) u120 120),Z586,Z586⟩,⟨Z1800,Z6839,Z1800,Z1800⟩,(R u113 Z2946 113),(R Z4042 u72 72)⟩,⟨⟨(R u79 Z749 79),(R Z5857 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2025 u104 104),(R Z7063 u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3154 127),Z4508⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4860 u72 72),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1291,Z6446,Z1291,Z1291⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7587,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3493⟩,⟨⟨Z406,Z5049,Z406,Z406⟩,⟨Z1500,(R (R Z6698 u46 46) u110 110),Z1500,Z1500⟩,⟨Z2652,(R Z7743 u108 108),Z2652,Z2652⟩,Z3797⟩,⟨⟨(R u15 Z619 15),Z5615,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1826,Z6881,Z1826,Z1826⟩,(R u106 Z3003 106),Z4106⟩,⟨⟨(R u15 Z768 15),Z5991,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z7115,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,Z3221,Z4628⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4894 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1355,Z6531,Z1355,Z1355⟩,⟨(R u49 Z2516 49),Z7641,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3575⟩,⟨⟨(R Z483 u42 42),Z5137,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1553,Z6735,Z1553,Z1553⟩,⟨(R u113 Z2727 113),(R (R Z7812 u46 46) u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3873⟩,⟨⟨Z669,(R Z5726 u96 96),Z669,Z669⟩,⟨Z1860,Z6961,Z1860,Z1860⟩,(R u127 Z3061 127),(R Z4364 u87 87)⟩,⟨⟨(R u84 Z951 84),Z6054,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u106 Z2116 106),Z7170,(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u127 Z3249 127),(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4969 u90 90),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1394,(R Z6582 u108 108),Z1394,Z1394⟩,⟨(R u113 Z2540 113),(R (R (R Z7678 u46 46) u108 108) u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3639⟩,⟨⟨(R u79 Z539 79),(R Z5517 u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6813 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2800 u102 102) u120 120),(R Z3963 u120 120)⟩,⟨⟨(R Z722 u110 110),Z5785,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z6996 u108 108),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,Z3112,Z4450⟩,⟨⟨(R u86 Z1058 86),Z6126,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2214,Z7352,Z2214,Z2214⟩,(R u63 Z3271 63),(R Z4741 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4824 u72 72) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1259 u17 17),(R (R Z6334 u46 46) u110 110),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2295,Z7568,Z2295,Z2295⟩,Z3418⟩,⟨⟨(R u38 Z256 38),Z5017,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1470,(R (R (R Z6675 u46 46) u108 108) u110 110),Z1470,Z1470⟩,⟨(R u49 Z2610 49),(R (R (R Z7723 u46 46) u108 108) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3756⟩,⟨⟨Z594,(R Z5573 u90 90),Z594,Z594⟩,⟨Z1813,Z6846,Z1813,Z1813⟩,(R u113 Z2958 113),(R Z4068 u90 90)⟩,⟨⟨(R u79 Z753 79),(R Z5869 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 (R u38 Z2031 38) 40),(R (R Z7078 u46 46) u110 110),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,(R u127 Z3165 127),(R Z4538 u96 96)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4866 u72 72),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1298,Z6459,Z1298,Z1298⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7624 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3500⟩,⟨⟨(R u65 Z437 65),Z5056,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1506,Z6710,Z1506,Z1506⟩,⟨(R Z2671 u20 20),(R Z7761 u108 108),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3828⟩,⟨⟨(R u15 Z630 15),(R Z5650 u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u40 Z1830 40),Z6888,(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z3018,Z4116⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z6011 u108 108),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u40 Z2048 40),(R (R Z7124 u46 46) u110 110),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R Z3228 u110 110),Z4644⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4900 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1364,Z6539,Z1364,Z1364⟩,⟨(R u113 Z2527 113),(R Z7647 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3593⟩,⟨⟨(R u106 Z489 106),(R Z5147 u96 96),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6739,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2738 113),(R (R (R Z7845 u46 46) u108 108) u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3877⟩,⟨⟨(R Z695 u46 46),(R Z5730 u96 96),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6972,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z3079,(R Z4398 u90 90)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z6078,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u106 Z2171 106),Z7321,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3254 127),(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4977 u90 90),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1400,Z6590,Z1400,Z1400⟩,⟨(R u49 Z2544 49),(R (R Z7683 u46 46) u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3647⟩,⟨⟨(R u79 Z550 79),(R Z5522 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1736 u42 42),Z6818,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u127 Z2846 127),(R (R Z3994 u72 72) u90 90)⟩,⟨⟨(R u15 Z731 15),(R Z5825 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1931 38),(R (R Z7012 u46 46) u110 110),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R Z3121 u108 108),Z4464⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z6150 u108 108),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2238 u108 108),Z7362,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3293 127),(R (R Z4748 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4839 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1277,Z6406,Z1277,Z1277⟩,⟨Z2339,Z7575,Z2339,Z2339⟩,Z3451⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z5030,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1480,(R Z6683 u108 108),Z1480,Z1480⟩,⟨(R u113 Z2624 113),(R (R Z7727 u46 46) u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3762⟩,⟨⟨Z608,(R (R Z5584 u90 90) u120 120),Z608,Z608⟩,⟨Z1818,Z6854,Z1818,Z1818⟩,Z2978,Z4075⟩,⟨⟨(R u15 Z760 15),Z5954,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z2036 40),Z7097,(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z3195,(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4879 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z1305 18),(R (R Z6479 u46 46) u110 110),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2477 u46 46),Z7630,(R Z2477 u46 46),(R Z2477 u46 46)⟩,Z3524⟩,⟨⟨(R u65 Z449 65),(R Z5105 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1513,Z6720,Z1513,Z1513⟩,⟨(R u84 Z2683 84),Z7766,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3847⟩,⟨⟨(R u79 Z646 79),Z5668,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1834,(R (R Z6897 u46 46) u110 110),Z1834,Z1834⟩,(R u63 Z3036 63),(R Z4146 u96 96)⟩,⟨⟨(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),Z6018,(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22)⟩,⟨(R Z2104 u42 42),Z7134,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u63 Z3237 63),(R Z4682 u120 120)⟩⟩,⟨⟨⟨Z139,(R Z4910 u96 96),Z139,Z139⟩,⟨Z1371,(R (R Z6554 u46 46) u110 110),Z1371,Z1371⟩,⟨(R u113 Z2531 113),Z7651,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3615⟩,⟨⟨(R u106 Z500 106),Z5156,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1628 u24 24),Z6746,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2745 113),(R (R Z7849 u46 46) u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3881⟩,⟨⟨Z703,Z5764,Z703,Z703⟩,⟨Z1912,Z6979,Z1912,Z1912⟩,Z3091,(R Z4418 u90 90)⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R (R Z6087 u46 46) u110 110),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z7331,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,(R u127 Z3261 127),Z4720⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4985,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1407,(R (R Z6616 u46 46) u110 110),Z1407,Z1407⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7687,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3699⟩,⟨⟨(R u79 Z557 79),(R (R Z5532 u90 90) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1786,Z6826,Z1786,Z1786⟩,(R Z2881 u24 24),(R (R Z4008 u72 72) u96 96)⟩,⟨⟨(R u15 Z741 15),(R Z5829 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z7030 u108 108),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,(R u63 Z3125 63),Z4474⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z6159,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2248,(R Z7390 u108 108),Z2248,Z2248⟩,Z3318,(R (R Z4757 u72 72) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19312 ok19312)
