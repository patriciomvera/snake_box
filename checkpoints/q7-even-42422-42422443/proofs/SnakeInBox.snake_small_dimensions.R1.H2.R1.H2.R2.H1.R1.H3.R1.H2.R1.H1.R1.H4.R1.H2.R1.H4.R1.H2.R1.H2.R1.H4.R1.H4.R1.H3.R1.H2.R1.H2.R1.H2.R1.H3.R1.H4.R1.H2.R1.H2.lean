import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s34632 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 765688906225369100) (lf 57349)) (node (lf 127005875298439) (lf 136347495825443) (lf 9002983996548232970314) (lf 127005875298439)) (node (lf 63228026200147) (lf 1117015860944044072) (lf 63228026200147) (lf 63228026200147)) (node (lf 1639378441399517284) (lf 1044926379995160614) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 15944059559947) (lf 3514795) (lf 8560172037099036901396) (lf 15944059559947)) (node (lf 11289920815357025861650) (lf 783712100156669976) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9002984002601856041108) (lf 7896134310629814681664) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147447) (lf 891816086688284732) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046450943836164) (lf 878307490117713936) (lf 7969903260431649685546) (lf 10182981046450943836164)) (node (lf 68723839311901) (lf 1008922871206674456) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224371956382669815962) (lf 1135030259722092640) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 1099000918181838922) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506840682645) (lf 1008913530592428078) (lf 1098997064119550008) (lf 121506840682645)) (node (lf 1035945575395639430) (lf 963856089681149980) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990887) (lf 1004413776973873164) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 7231889363602151653384) (lf 3187075) (lf 3187075)))) (node (node (node (lf 106662426919046) (lf 3293509) (lf 7305793435686459179020) (lf 106662426919046)) (node (lf 1400875) (lf 1116971880478343184) (lf 9003056064037875679324) (lf 1400875)) (node (lf 8929188018558074372242) (lf 8265006131814288850990) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040911055) (lf 1004421475568648234) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 3441009) (lf 8707836061681529323540) (lf 3154255887)) (node (lf 2007229) (lf 113254932480024) (lf 2007229) (lf 2007229)) (node (lf 9076798002144061472918) (lf 9298140903429819285568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077785) (lf 1099000917242314812) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429642899) (lf 107215269134360) (lf 7305793456577180106802) (lf 14429642899)) (node (lf 16980123837) (lf 136347495825432) (lf 16980123837) (lf 16980123837)) (node (lf 15101305051) (lf 1004400582565707784) (lf 15101305051) (lf 15101305051)) (node (lf 9445872513900345131228) (lf 1062968266563772504) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 86441664369572614215221262) (lf 963877535123947578) (lf 8117477222917199183932) (lf 86441664369572614215221262)) (node (lf 1477237858288304136) (lf 963865983540641832) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 7047274535) (lf 1099000914021089292) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 990866690986672136) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3342667) (lf 9002758786880050085908) (lf 13355786375)) (node (lf 15906201741) (lf 1008885487810969616) (lf 15906201741) (lf 15906201741)) (node (lf 51133264076821) (lf 9297996782744185028662) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846332147) (lf 972882534818578482) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973577) (lf 3187075) (lf 1062940778772758566) (lf 1140973577)) (node (lf 35737953558569) (lf 927841584031383576) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901717) (lf 9298122896727891165262) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812360920) (lf 1044957722250641476) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1269787) (lf 963877533110681628) (lf 891816085010481208) (lf 1269787)) (node (lf 4362575929) (lf 7895990175650529263644) (lf 4362575929) (lf 4362575929)) (node (lf 14832803997) (lf 1004418174752014344) (lf 14832803997) (lf 14832803997)) (node (lf 2105591) (lf 1099005860212703327) (lf 2105591) (lf 2105591))) (node (node (lf 1318945) (lf 1135012667535679552) (lf 8560181070686570725444) (lf 1318945)) (node (lf 15906463941) (lf 1008908577555300392) (lf 15906463941) (lf 15906463941)) (node (lf 1908841) (lf 1004411578487455764) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 7969876220142187741192) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9664798854) (lf 3359067) (lf 1044916484390191124) (lf 9664798854)) (node (lf 8781505959233624260750) (lf 837748703044780048) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319301) (lf 1135007169977909302) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724918087124272316500) (lf 122609640030264) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10403094675) (lf 13086515224) (lf 7453286339975785627690) (lf 10403094675)) (node (lf 94902964506261946789871642) (lf 954868679756480536) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 136354476007636) (lf 9150593983432754987092) (lf 136354476007636) (lf 136354476007636)) (node (lf 16980598971) (lf 1062958370959122502) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 119859854393384) (lf 990900775847247928) (lf 8043618171440365453450)) (node (lf 1613893) (lf 8043645193033766928412) (lf 1613893) (lf 1613893)) (node (lf 106390194929471084095537184) (lf 747674510333100044) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067553) (lf 666607515399782408) (lf 8658067553) (lf 8658067553))) (node (node (lf 15101075617) (lf 1117009268907638868) (lf 8560199086184591867974) (lf 15101075617)) (node (lf 61028197523471) (lf 1135020364117164072) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315742795) (lf 860280998456541222) (lf 7315742795) (lf 7315742795)) (node (lf 3260715) (lf 9002956938666584981512) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548869) (lf 3350935) (lf 9002812825677532119052) (lf 548869)) (node (lf 126456052375686) (lf 1135043458626453624) (lf 8117540285406610391122) (lf 126456052375686)) (node (lf 102157552558725185994768402) (lf 1135043453861691432) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1941739) (lf 1062972118746890278) (lf 1941739) (lf 1941739))) (node (node (lf 1206980094371930122) (lf 3260771) (lf 8560181044298291658772) (lf 1206980094371930122)) (node (lf 12550824083) (lf 927827290380009496) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587207) (lf 9298086860234290741312) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 945860937725395004) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408787) (lf 981891930814890000) (lf 9002920928561263624234) (lf 14295408787)) (node (lf 12953559227) (lf 981902372551442456) (lf 12953559227) (lf 12953559227)) (node (lf 53332555816989) (lf 122610042732607) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 1004423677276291154) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117288054694580748428) (lf 878307492667850806) (lf 1062977062656868408) (lf 8117288054694580748428)) (node (lf 4765294601) (lf 9150566931048665137180) (lf 4765294601) (lf 4765294601)) (node (lf 1990851) (lf 972882532268441612) (lf 1990851) (lf 1990851)) (node (lf 3260675) (lf 801715504221143048) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 8560181039900245147660) (lf 1409392645)) (node (lf 10994736881380117200906) (lf 6862891436130552741904) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51133264076883) (lf 8265096203806836424750) (lf 51133264076883) (lf 51133264076883)) (node (lf 7584194665) (lf 1044957720505810986) (lf 7584194665) (lf 7584194665))) (node (node (lf 5301985295) (lf 3228021) (lf 8707908119275567382548) (lf 5301985295)) (node (lf 1499191) (lf 123151745089560) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 1116998268758130752) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445950943320) (lf 909834889686761540) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 963870385950048390) (lf 119859854393368) (lf 9002902918560800620594) (lf 963870385950048390)) (node (lf 16980091037) (lf 819740897712603164) (lf 16980091037) (lf 16980091037)) (node (lf 139103053766869) (lf 122604673761288) (lf 139103053766869) (lf 139103053766869)) (node (lf 9335178535360133824700) (lf 1098997064119607384) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1564833) (lf 1116999922454822970) (lf 9002956967253887303740) (lf 1564833)) (node (lf 12175256455500754599946) (lf 1135002771930857512) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986798631) (lf 860280997248581652) (lf 7986798631) (lf 7986798631)) (node (lf 3178773) (lf 7231970428395444469768) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355901063) (lf 3490127) (lf 8117333085738890510356) (lf 13355901063)) (node (lf 129754989936780) (lf 6715398548333900709904) (lf 129754989936780) (lf 129754989936780)) (node (lf 64327672045637) (lf 8265006136212335362102) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315731) (lf 1044957721042681906) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956873) (lf 3416479) (lf 9002857875967457067046) (lf 9731956873)) (node (lf 66524279136297) (lf 1008906378532012056) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288921) (lf 1008919573745631310) (lf 6510288921) (lf 6510288921)) (node (lf 1153058410315186392) (lf 1098986074036666436) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3959644171) (lf 107212853608476) (lf 1044938474622779448) (lf 3959644171)) (node (lf 140750441922748) (lf 6863008536317934354460) (lf 140750441922748) (lf 140750441922748)) (node (lf 1826911) (lf 990866691188293640) (lf 1826911) (lf 1826911)) (node (lf 2056439) (lf 1099008066416705644) (lf 2056439) (lf 2056439))) (node (node (lf 6509830173) (lf 981897981551394894) (lf 7969939303522319876164) (lf 6509830173)) (node (lf 1941701) (lf 927847081589604392) (lf 1941701) (lf 1941701)) (node (lf 8121032805) (lf 1004418175557320724) (lf 8121032805) (lf 8121032805)) (node (lf 3408159) (lf 9002893888271801679880) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1179785) (lf 3178845) (lf 7305757411287486660628) (lf 1179785)) (node (lf 4362461201) (lf 9150449830861283524624) (lf 4362461201) (lf 4362461201)) (node (lf 134705007239381) (lf 7896071256936496496698) (lf 134705007239381) (lf 134705007239381)) (node (lf 16712114419) (lf 120952655151160) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161207443) (lf 107215269134371) (lf 972870983906426922) (lf 14161207443)) (node (lf 94905178124557991190806554) (lf 105560632983576) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357961242) (lf 8265123247394833252438) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 945866978798223434) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237069845) (lf 7516741672) (lf 972888576092618808) (lf 51129237069845)) (node (lf 1630279) (lf 9298023790048298139676) (lf 1630279) (lf 1630279)) (node (lf 123709890961569) (lf 1004400582834143244) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658034753) (lf 7748299118475156291592) (lf 8658034753) (lf 8658034753))) (node (node (lf 417827) (lf 117655261069347) (lf 8117540278809540624454) (lf 417827)) (node (lf 13893198023) (lf 1117009263874179112) (lf 13893198023) (lf 13893198023)) (node (lf 16040960235) (lf 122606687027238) (lf 16040960235) (lf 16040960235)) (node (lf 3162419) (lf 8560280116893024223240) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 286739) (lf 3473729) (lf 972854491232010252) (lf 286739)) (node (lf 7046766631) (lf 819734300642705424) (lf 9003056058540317540434) (lf 7046766631)) (node (lf 133605092925651) (lf 7896026214343152943150) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584211023) (lf 882810541734133802) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246859) (lf 3178861) (lf 8560199058696801173524) (lf 10537246859)) (node (lf 133603213598867) (lf 1008892084880637976) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038939215052822) (lf 954868681635692608) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 1004421476776607804) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910035) (lf 1135014318145765392) (lf 1098976173398360114) (lf 1677910035)) (node (lf 16980091067) (lf 1135024762163740696) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057749) (lf 630578720997998600) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245757) (lf 1098993765584724050) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117414157133615890572) (lf 981891933365026870) (lf 8117450201319434911804) (lf 8117414157133615890572)) (node (lf 7047159877) (lf 9298167905236374257692) (lf 7047159877) (lf 7047159877)) (node (lf 7047258181) (lf 1004423672578670604) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 8560090965708674318344) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3457353) (lf 8117540246923703418892) (lf 1006706695)) (node (lf 12550758539) (lf 702640714223419408) (lf 12550758539) (lf 12550758539)) (node (lf 51132995625029) (lf 8265123225404600696878) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986913395) (lf 1098983323848310826) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892722831) (lf 3252619) (lf 7453250308979743342630) (lf 13892722831)) (node (lf 93694038668630720082395158) (lf 864786790262095896) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526963769431) (lf 8043735292514105196622) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955257345633878072) (lf 945863680263340100) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 31337759285257) (lf 138551552344088) (lf 7969939293626715226162) (lf 31337759285257)) (node (lf 516155) (lf 963856087935942684) (lf 516155) (lf 516155)) (node (lf 139103053766813) (lf 882780300131205128) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007735) (lf 1062970465587028060) (lf 1007735) (lf 1007735))) (node (node (lf 1564827) (lf 963877535526600768) (lf 8560280145480326545468) (lf 1564827)) (node (lf 14698537163) (lf 954863182198259752) (lf 14698537163) (lf 14698537163)) (node (lf 15638257863) (lf 846758098034458644) (lf 15638257863) (lf 15638257863)) (node (lf 3293461) (lf 7969840191345168711688) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1140924423) (lf 3277139) (lf 9002812830075578630164) (lf 1140924423)) (node (lf 7449468971) (lf 8264925050528321617936) (lf 7449468971) (lf 7449468971)) (node (lf 102762089264516544363790356) (lf 8265069186607118663734) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867123) (lf 105015977410616) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 720655664502898824) (lf 3539325) (lf 7969903258232626429990) (lf 720655664502898824)) (node (lf 66524816023577) (lf 864793387331960856) (lf 66524816023577) (lf 66524816023577)) (node (lf 136903762043093) (lf 8265105231896812109908) (lf 136903762043093) (lf 136903762043093)) (node (lf 8389615723) (lf 1004413780866187334) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537361547) (lf 107214597963816) (lf 909834881834975288) (lf 10537361547)) (node (lf 565315) (lf 9150404801462079504412) (lf 565315) (lf 565315)) (node (lf 778319) (lf 1044957718224109576) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 6936606350433440595976) (lf 2023663) (lf 2023663))) (node (node (lf 4362346513) (lf 1135020368882270286) (lf 8117540277710028996676) (lf 4362346513)) (node (lf 1941645) (lf 1008911876090232872) (lf 1941645) (lf 1941645)) (node (lf 8121032745) (lf 990873288056496148) (lf 8121032745) (lf 8121032745)) (node (lf 3162407) (lf 8117459179931387346952) (lf 3162407) (lf 3162407)))) (node (node (node (lf 5033271307) (lf 3293533) (lf 8117414150532183326740) (lf 5033271307)) (node (lf 7583834153) (lf 8043708236831480463376) (lf 7583834153) (lf 7583834153)) (node (lf 134704738771093) (lf 8265096210403906191418) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980582645) (lf 129755190755384) (lf 16980582645) (lf 16980582645))) (node (node (lf 1220629) (lf 136352529055779) (lf 8560136020396645777450) (lf 1220629)) (node (lf 9224227824150620029098) (lf 963883575726948376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003542139035) (lf 9150593984532266614870) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732084829) (lf 1004421477716131914) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 51131384569877) (lf 878301994572759086) (lf 972892974139195448) (lf 51131384569877)) (node (lf 47834057990151) (lf 7896161312436369653788) (lf 47834057990151) (lf 47834057990151)) (node (lf 843877) (lf 846753702135431180) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 9002677715489687502856) (lf 17249050873) (lf 17249050873))) (node (node (lf 56628540203047) (lf 1008926176385433690) (lf 8560280150977884684358) (lf 56628540203047)) (node (lf 8781650092016033906830) (lf 117655261069352) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250187) (lf 1004410480183771174) (lf 16846250187) (lf 16846250187)) (node (lf 3326259) (lf 9003056017858387312648) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1098955282677432332) (lf 1597575)) (node (lf 3825541129) (lf 963849490866044944) (lf 8707908156658962727000) (lf 3825541129)) (node (lf 133605361377491) (lf 837765195719196718) (lf 133605361377491) (lf 133605361377491)) (node (lf 7449927727) (lf 1004413778987139114) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187981) (lf 3309933) (lf 8560235087493820203028) (lf 1187981)) (node (lf 1466517) (lf 95660598951960) (lf 1466517) (lf 1466517)) (node (lf 135804250415303) (lf 963875880890449984) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 1062954528037240892) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659603) (lf 13086556184) (lf 8117414167024857743410) (lf 5838659603)) (node (lf 1581245) (lf 1135026961187029016) (lf 1581245) (lf 1581245)) (node (lf 12839492374438441861204) (lf 860278797419986952) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719037) (lf 1004423677678944344) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 221199) (lf 1135014320695902262) (lf 8117459208518689669180) (lf 221199)) (node (lf 1477237858288320580) (lf 837765192095219752) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 1892455) (lf 1062926485121916940) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 891787497708126216) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3195211) (lf 9003056020057410568204) (lf 4765048839)) (node (lf 1548459) (lf 864770297587630096) (lf 1548459) (lf 1548459)) (node (lf 46734814781461) (lf 9298167915131978907694) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896979) (lf 882810542271004722) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892706439) (lf 3449251) (lf 9002812839971183280166) (lf 13892706439)) (node (lf 1107989974220161190) (lf 1116988373152940056) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426882073) (lf 9298113889528636407886) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956283625) (lf 990899676537126980) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84628054144109948558278664) (lf 878304192388087836) (lf 9003001997752602951730) (lf 84628054144109948558278664)) (node (lf 1564859) (lf 1116978477548240924) (lf 1564859) (lf 1564859)) (node (lf 16980386013) (lf 1004411577682149384) (lf 16980386013) (lf 16980386013)) (node (lf 974943) (lf 1099000919389798492) (lf 974943) (lf 974943))) (node (node (lf 1826967) (lf 105560633008192) (lf 7453376426261984362564) (lf 1826967)) (node (lf 1810635) (lf 1116992771199516712) (lf 1810635) (lf 1810635)) (node (lf 16577781959) (lf 882810540257738772) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 9002857859474782650376) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1677860873) (lf 3359063) (lf 909808493555810324) (lf 1677860873)) (node (lf 855780147877691534) (lf 7084369458605781860368) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307530389) (lf 8265123229802647207990) (lf 119311307530389) (lf 119311307530389)) (node (lf 66528306045013) (lf 122608700391480) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5570207763) (lf 3441023) (lf 9003001991155533185062) (lf 5570207763)) (node (lf 67624059232307) (lf 102262098051096) (lf 67624059232307) (lf 67624059232307)) (node (lf 123159866687700) (lf 8265123246295321624660) (lf 123159866687700) (lf 123159866687700)) (node (lf 8255135803) (lf 990900776048754758) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 107215269134376) (lf 1044942872669356088) (lf 14698111123)) (node (lf 1614019) (lf 837755300114546716) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 860268902083624972) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 8117197971152999383048) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12953329821) (lf 1008922877850550356) (lf 9003002007648207601732) (lf 12953329821)) (node (lf 1062970471896088716) (lf 963883575726948392) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1908966) (lf 1044957719029415956) (lf 1908966) (lf 1908966)) (node (lf 3424553) (lf 8117477194329896861704) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13624369291) (lf 3408225) (lf 7305793440084505690132) (lf 13624369291)) (node (lf 1466419) (lf 1008885488885170192) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 1008908578629353530) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 134155384815672) (lf 2023543) (lf 2023543))) (node (node (lf 10182728842672787832836) (lf 107212047712272) (lf 9002893906963499352106) (lf 10182728842672787832836)) (node (lf 1548349) (lf 1117005965339246616) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675210) (lf 9298167939321234718810) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558109) (lf 1044957722653294666) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 85837127663781805736280076) (lf 927848737299611694) (lf 1098993765584617528) (lf 85837127663781805736280076)) (node (lf 127008023044231) (lf 9150539909450900865052) (lf 127008023044231) (lf 127008023044231)) (node (lf 942183) (lf 1004410478438940684) (lf 942183) (lf 942183)) (node (lf 17249018049) (lf 8560036922513145774088) (lf 17249018049) (lf 17249018049))) (node (node (lf 88859811120682653817520134) (lf 1135026965952036954) (lf 9003056051943247773766) (lf 88859811120682653817520134)) (node (lf 1843345) (lf 119854284357672) (lf 1843345) (lf 1843345)) (node (lf 68727060930667) (lf 1004418176765280294) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522871) (lf 8559955859918876213260) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 7453250294686092181516) (lf 90117)) (node (lf 100067236438150) (lf 136352529055856) (lf 9003002010946742485066) (lf 100067236438150)) (node (lf 63228026216531) (lf 1135030259721961512) (lf 63228026216531) (lf 63228026216531)) (node (lf 1639378441600868452) (lf 1044957720237375526) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 15944059559941) (lf 3539297) (lf 9002893894868871446548) (lf 15944059559941)) (node (lf 12550856883) (lf 819740897712504856) (lf 12550856883) (lf 12550856883)) (node (lf 9003002017000365523092) (lf 8043708263219759530048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986896951) (lf 1004411581171810364) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182981046451145187332) (lf 927848735286345744) (lf 8117477213021594533930) (lf 10182981046451145187332)) (node (lf 1423205656064114716) (lf 116555749425176) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1810525) (lf 9298276029010826690656) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 972892981051457618) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572181645) (lf 107214061568046) (lf 1044956066809086008) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 9298122869240100470812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892547) (lf 945860934504169484) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 7305676339897124077576) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3342661) (lf 8560172032700990390284) (lf 872488965)) (node (lf 32438747488267) (lf 1134986279256260624) (lf 9003074078436385194076) (lf 32438747488267)) (node (lf 8929206032956583854226) (lf 864786793483468846) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16040911023) (lf 990885382885965866) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 3457393) (lf 9002983966861419020308) (lf 5301739535)) (node (lf 16443220117) (lf 116553870016536) (lf 16443220117) (lf 16443220117)) (node (lf 9076798001593970114710) (lf 1008911877164236864) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 891820491177246788) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159239) (lf 113262784528408) (lf 8560172053591711318066) (lf 12282159239)) (node (lf 139101174472861) (lf 138546787516440) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103322218715) (lf 74771019005960) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131196) (lf 1062972122102333528) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319067) (lf 981891933633462330) (lf 8560199080687033729084) (lf 1319067)) (node (lf 1663051) (lf 1008901980485435432) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 860278798225293332) (lf 7449927751) (lf 7449927751)) (node (lf 3326221) (lf 1044909887320424456) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 765693304271880212) (lf 11208351879)) (node (lf 1548429) (lf 79172353720336) (lf 1548429) (lf 1548429)) (node (lf 64327403610181) (lf 7822284278442500816950) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 1004421476105519154) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140957193) (lf 3219847) (lf 7231970444888118886438) (lf 1140957193)) (node (lf 35737953558553) (lf 954863182198259736) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973385241) (lf 8265123242996786741326) (lf 5973385241) (lf 5973385241)) (node (lf 1153058410315284712) (lf 1062957277017636932) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3959660571) (lf 981870486713819164) (lf 945859281344233528) (lf 3959660571)) (node (lf 8657575997) (lf 8264925057125391384604) (lf 8657575997) (lf 8657575997)) (node (lf 139103053717661) (lf 972882532000006152) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105583) (lf 1099005867393450088) (lf 2105583) (lf 2105583))) (node (node (lf 2214830105) (lf 1135014321366990912) (lf 8707755023276515573828) (lf 2214830105)) (node (lf 14832722061) (lf 102262098051112) (lf 14832722061) (lf 14832722061)) (node (lf 7584161895) (lf 909808494965243924) (lf 7584161895) (lf 7584161895)) (node (lf 3490077) (lf 8117450172732132589576) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9664798854) (lf 3391835) (lf 1062930883168108564) (lf 9664798854)) (node (lf 4362461225) (lf 7822284257551779889168) (lf 4362461225) (lf 4362461225)) (node (lf 117112149942421) (lf 9298276005921082507318) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936101522781798484) (lf 118760074313784) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013707411) (lf 107212852977692) (lf 7748434245155675324458) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 963875879145439256) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 9298167936022699835476) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 1062972120894373958) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 123151745089571) (lf 1044943972181000248) (lf 1286173)) (node (lf 5704818693) (lf 8265006121918684200988) (lf 5704818693) (lf 5704818693)) (node (lf 12987084341976450695200) (lf 1004393985764278284) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067521) (lf 6936642379230459625480) (lf 8658067521) (lf 8658067521))) (node (node (lf 1008911880453062800) (lf 1135023667417153620) (lf 7969939304621831503942) (lf 1008911880453062800)) (node (lf 12322920488879339946054) (lf 963886874261880872) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7315742763) (lf 860285396503117862) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 8117540244724680163336) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 90119) (lf 3375425) (lf 846753699786588172) (lf 90119)) (node (lf 1035927981531652230) (lf 702640708586242064) (lf 8560262143176444936274) (lf 1035927981531652230)) (node (lf 102158438002440724053245970) (lf 6863008546213539004462) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2072813) (lf 1098983323579875366) (lf 2072813) (lf 2072813))) (node (node (lf 1206980094170578948) (lf 3309923) (lf 8707754996888236507156) (lf 1206980094170578948)) (node (lf 16308986035) (lf 954848888546885656) (lf 16308986035) (lf 16308986035)) (node (lf 65426781003847) (lf 7896161332227578953792) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130803) (lf 945859282216828988) (lf 16712130803) (lf 16712130803))) (node (node (lf 14295474325) (lf 1008913528579162128) (lf 9002956957358282653738) (lf 14295474325)) (node (lf 139101174472891) (lf 1008923970718318616) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718605909) (lf 118760074371160) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792886373586534460) (lf 1044957723190165586) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117414157133615939732) (lf 927848737836482614) (lf 1099008059235991608) (lf 8117414157133615939732)) (node (lf 7047159879) (lf 9298140883638609985564) (lf 7047159879) (lf 7047159879)) (node (lf 133056612319426) (lf 972854491702034444) (lf 133056612319426) (lf 133056612319426)) (node (lf 3285391) (lf 6936777487219280986120) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 8707754992490189996044) (lf 4630618117)) (node (lf 12550791339) (lf 7084252365015470014480) (lf 12550791339) (lf 12550791339)) (node (lf 48933972369477) (lf 954858786031042606) (lf 48933972369477) (lf 48933972369477)) (node (lf 8657969261) (lf 1062954526829281322) (lf 8657969261) (lf 8657969261))) (node (node (lf 9731956875) (lf 3277173) (lf 9003056024455457079316) (lf 9731956875)) (node (lf 31339772796967) (lf 7516520472) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882133) (lf 1135012667536048192) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950812216) (lf 909834883244310596) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13745439023113) (lf 123158389325848) (lf 7748542335944778924082) (lf 13745439023113)) (node (lf 16980091037) (lf 837755296490520604) (lf 16980091037) (lf 16980091037)) (node (lf 121510733455517) (lf 846751503112175624) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872510601273245884) (lf 1099000919121363032) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1826977) (lf 1135014320964337722) (lf 8117540273311982485564) (lf 1826977)) (node (lf 12175328513094792527882) (lf 837769590141796392) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 6912794663) (lf 1004400583371014164) (lf 6912794663) (lf 6912794663)) (node (lf 3195157) (lf 7305757404690416893960) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3539279) (lf 9002776801278559600660) (lf 13356032135)) (node (lf 1433647) (lf 6862972500923845558288) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 864791191529979958) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 1062972119552196658) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731940489) (lf 3441021) (lf 7969876236634862157862) (lf 9731940489)) (node (lf 66524279136281) (lf 100063074762776) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769369) (lf 9150593980134220103758) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410180968664) (lf 1098986069003329604) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 6107127819) (lf 1116999920441557020) (lf 1062952873400696888) (lf 6107127819)) (node (lf 1153027620231151776) (lf 7084369465202851627036) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 794719) (lf 1004423672310235144) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 5460866824533992112136) (lf 2056431) (lf 2056431))) (node (node (lf 2214797329) (lf 1008919579315667022) (lf 8117513256112264724548) (lf 2214797329)) (node (lf 1613965) (lf 954868679756480552) (lf 1613965) (lf 1613965)) (node (lf 8121098345) (lf 972882532805312532) (lf 8121098345) (lf 8121098345)) (node (lf 3440927) (lf 7453376393276635529224) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1138699) (lf 3195229) (lf 7453331363877431509012) (lf 1138699)) (node (lf 7583834159) (lf 9298023783451228373008) (lf 7583834159) (lf 7583834159)) (node (lf 121510599237781) (lf 8265006138411358617658) (lf 121510599237781) (lf 121510599237781)) (node (lf 16980549875) (lf 122610311200824) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161240211) (lf 119859854393379) (lf 990885382684344362) (lf 14161240211)) (node (lf 102816351084699) (lf 1116998268757737496) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357895706) (lf 9150566962934502342742) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 1004418179181199434) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 18143888187405) (lf 13087146024) (lf 990902974870536248) (lf 18143888187405)) (node (lf 5839118407) (lf 8043708243428550230044) (lf 5839118407) (lf 5839118407)) (node (lf 17248821465) (lf 105012756152332) (lf 17248821465) (lf 17248821465)) (node (lf 8657969249) (lf 8117233999950018412552) (lf 8657969249) (lf 8657969249))) (node (node (lf 1368103) (lf 117660831318102) (lf 8560262136579375169606) (lf 1368103)) (node (lf 16040714443) (lf 1135023662652096552) (lf 16040714443) (lf 16040714443)) (node (lf 16846266603) (lf 860290894061338662) (lf 16846266603) (lf 16846266603)) (node (lf 3195187) (lf 8707854069482969071624) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 990868890009927692) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 837748699420622864) (lf 8560280160873489334360) (lf 31338833174537)) (node (lf 118211795902611) (lf 8264961095818015064110) (lf 118211795902611) (lf 118211795902611)) (node (lf 7584210991) (lf 882798991828877354) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155211) (lf 3195245) (lf 9002920916466635718676) (lf 1155211)) (node (lf 1089973376620322962) (lf 85769423388696) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 119311441748167) (lf 9150539929242110165056) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 990895278490615868) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910023) (lf 85764256006168) (lf 7231970451485188653106) (lf 1677910023)) (node (lf 12685107357) (lf 1008926169741606936) (lf 12685107357) (lf 12685107357)) (node (lf 53332555767837) (lf 1004379691844468744) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180253) (lf 1099000918718709842) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270359) (lf 1008913531129298998) (lf 8560172059089269456956) (lf 270359)) (node (lf 5973254153) (lf 1134992876326748188) (lf 5973254153) (lf 5973254153)) (node (lf 7852630117) (lf 1044912086343999500) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 9002812823478508863496) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3490121) (lf 8560262104693537964044) (lf 2617319431)) (node (lf 15772115115) (lf 783705503087001616) (lf 15772115115) (lf 15772115115)) (node (lf 64327672045651) (lf 9298140893534214635566) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255348851) (lf 1099000916034355242) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745222795) (lf 3375481) (lf 6936777503711955402790) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 963865983540641816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348761) (lf 8265096221399022469198) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775554793) (lf 1004418178778546244) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 48929945329673) (lf 107212853018652) (lf 8117513246216660074546) (lf 48929945329673)) (node (lf 516151) (lf 981870486713860124) (lf 516151) (lf 516151)) (node (lf 15101305045) (lf 1004410478170505224) (lf 15101305045) (lf 15101305045)) (node (lf 1007727) (lf 1062972122370768988) (lf 1007727) (lf 1007727))) (node (node (lf 1826971) (lf 981891934036115520) (lf 9003002003250161090620) (lf 1826971)) (node (lf 14698504331) (lf 963870381587218472) (lf 14698504331) (lf 14698504331)) (node (lf 15638257831) (lf 860290892853379092) (lf 15638257831) (lf 15638257831)) (node (lf 3326229) (lf 8117414143935113560072) (lf 3326229) (lf 3326229)))) (node (node (node (lf 22541666164743) (lf 3293523) (lf 846758097833099284) (lf 22541666164743)) (node (lf 61026049777679) (lf 783705507516235792) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510599237843) (lf 7896161326730020814902) (lf 121510599237843) (lf 121510599237843)) (node (lf 66528306159701) (lf 122608163455032) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1204243) (lf 3359103) (lf 7969939287029645459494) (lf 1204243)) (node (lf 66524279021593) (lf 963872580610506776) (lf 66524279021593) (lf 66524279021593)) (node (lf 136904298930391) (lf 963886876006727764) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389615707) (lf 1004418178912763974) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550643867) (lf 107214866432040) (lf 945863679390810168) (lf 12550643867)) (node (lf 581699) (lf 9297978754052024352796) (lf 581699) (lf 581699)) (node (lf 1843423) (lf 1062924286098661384) (lf 1843423) (lf 1843423)) (node (lf 2023647) (lf 7231754255613330292744) (lf 2023647) (lf 2023647))) (node (node (lf 6509830161) (lf 963886874261880899) (lf 8560262135479863541828) (lf 6509830161)) (node (lf 15906611397) (lf 105560632983592) (lf 15906611397) (lf 15906611397)) (node (lf 108807751488355205487820840) (lf 990873288258060308) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211559) (lf 8560181037701221892104) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2885804043) (lf 3342685) (lf 8560136008302017871892) (lf 2885804043)) (node (lf 7583637521) (lf 8265096187314162008080) (lf 7583637521) (lf 7583637521)) (node (lf 134705007206597) (lf 954865383100809274) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114389) (lf 129749620613176) (lf 16712114389) (lf 16712114389))) (node (node (lf 15944596496403) (lf 107212047581200) (lf 7305793452179133595690) (lf 15944596496403)) (node (lf 9224227824150620029082) (lf 981897974504865816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855819) (lf 9298167937122211463254) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732019293) (lf 990902975072010314) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51131384569869) (lf 878304193596047406) (lf 990907372917112888) (lf 51131384569869)) (node (lf 56630151012359) (lf 8043735265026314502172) (lf 56630151012359) (lf 56630151012359)) (node (lf 876645) (lf 1004406080392364044) (lf 876645) (lf 876645)) (node (lf 17249050849) (lf 747672308692598792) (lf 17249050849) (lf 17249050849))) (node (node (lf 56628003266567) (lf 119859854573658) (lf 8707854103567829532742) (lf 56628003266567)) (node (lf 1843407) (lf 1117010363385823272) (lf 1843407) (lf 1843407)) (node (lf 15772246187) (lf 1004411579695415334) (lf 15772246187) (lf 15772246187)) (node (lf 3359031) (lf 666609714423037964) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 7231970430594467725324) (lf 1204363)) (node (lf 7046897705) (lf 981863889643962384) (lf 9003056061838852423768) (lf 7046897705)) (node (lf 120410953375891) (lf 9297996778346138517550) (lf 120410953375891) (lf 120410953375891)) (node (lf 7449731119) (lf 945860936517435434) (lf 7449731119) (lf 7449731119))) (node (node (lf 1286285) (lf 3342701) (lf 9002956945263654748180) (lf 1286285)) (node (lf 2007219) (lf 100059182333976) (lf 2007219) (lf 2007219)) (node (lf 9076798002144061571270) (lf 9298122889031309770816) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 1062972120223285308) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838659591) (lf 107214061027352) (lf 8560136024794692288562) (lf 5838659591)) (node (lf 12953559197) (lf 123152819290136) (lf 12953559197) (lf 12953559197)) (node (lf 12839366271999406669852) (lf 747672311309844488) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224653533) (lf 1044953873624399960) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 778267) (lf 878307492936286266) (lf 8560181066288524214332) (lf 778267)) (node (lf 1477229060987322376) (lf 864786790262095912) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 7449944167) (lf 1062972117002059788) (lf 7449944167) (lf 7449944167)) (node (lf 3178765) (lf 909801896486043656) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3244363) (lf 747678905762365460) (lf 9597689991)) (node (lf 1400973) (lf 954842291477217296) (lf 1400973) (lf 1400973)) (node (lf 64327135158293) (lf 1116988373153480750) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332403) (lf 882803389875388466) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892968591) (lf 3473785) (lf 846767993437749286) (lf 13892968591)) (node (lf 1107989974220161174) (lf 1135002771930857496) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288981) (lf 8265105228598277226574) (lf 6510288981) (lf 6510288981)) (node (lf 141303956283609) (lf 1004423676336767044) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 84628054252200188107210772) (lf 878307490923020316) (lf 9003056040948131495986) (lf 84628054252200188107210772)) (node (lf 1564855) (lf 1134992876326158364) (lf 1564855) (lf 1564855)) (node (lf 15101304989) (lf 909801897895477256) (lf 15101304989) (lf 15101304989)) (node (lf 909407) (lf 1062977062656868447) (lf 909407) (lf 909407))) (node (node (lf 1564815) (lf 107215269527616) (lf 7748524331441874059332) (lf 1564815)) (node (lf 1941707) (lf 1135007169977434152) (lf 1941707) (lf 1941707)) (node (lf 16577781927) (lf 882786897200971796) (lf 16577781927) (lf 16577781927)) (node (lf 3522841) (lf 7305793433487435923464) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2751602697) (lf 3408215) (lf 945837291111645204) (lf 2751602697)) (node (lf 1071961176664260774) (lf 819734304535265296) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330785989) (lf 9298140897932261146678) (lf 121510330785989) (lf 121510330785989)) (node (lf 112434676557187077582389332) (lf 122608834625592) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570224147) (lf 3473791) (lf 8707908129171172032550) (lf 5570224147)) (node (lf 67624059232299) (lf 1116994970222805016) (lf 67624059232299) (lf 67624059232299)) (node (lf 1117015867454570708) (lf 9150566961834990714964) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16980599027) (lf 1004423676470984774) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 113262784528424) (lf 1062957271447273528) (lf 12550627467)) (node (lf 1630403) (lf 7600923335263932383260) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 666609717040283660) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 8559919828922833928200) (lf 2105473) (lf 2105473))) (node (node (lf 15100813469) (lf 116555749425187) (lf 8707908145663846449220) (lf 15100813469)) (node (lf 1695823) (lf 981897974504865832) (lf 1695823) (lf 1695823)) (node (lf 16644907238) (lf 1062930883168428052) (lf 16644907238) (lf 16644907238)) (node (lf 3506473) (lf 8560199052099731406856) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13624500363) (lf 3440993) (lf 7748515297854340235284) (lf 13624500363)) (node (lf 11289668611578869858322) (lf 1116971880479064080) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9003002018649834406084) (lf 9298167921729048674362) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147507) (lf 882810542942093372) (lf 8121147507) (lf 8121147507))) (node (node (lf 83418980732527781374738436) (lf 878297594512916496) (lf 7453376411968333201450) (lf 83418980732527781374738436)) (node (lf 35738222026781) (lf 1135020364117164056) (lf 35738222026781) (lf 35738222026781)) (node (lf 8191345281055680184474) (lf 1135026961187209306) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 1062960569982378058) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86322065875085) (lf 954870335063883822) (lf 990910671452045368) (lf 86322065875085)) (node (lf 1035945575865442498) (lf 9298113862040845713436) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 942187) (lf 891789698409218060) (lf 942187) (lf 942187)) (node (lf 17248821441) (lf 8707610875103090622472) (lf 17248821441) (lf 17248821441))) (node (node (lf 100617059360903) (lf 123158389456992) (lf 9003074066341757288518) (lf 100617059360903)) (node (lf 15034073232) (lf 1117012562409111592) (lf 15034073232) (lf 15034073232)) (node (lf 68727060930661) (lf 1004421475300212774) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359035) (lf 9002677717688710758412) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3244349) (lf 7453286323483111211020) (lf 155653)) (node (lf 126456052433063) (lf 138551552344176) (lf 9003056054142271029322) (lf 126456052433063)) (node (lf 50033618214931) (lf 136347495825448) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980484331) (lf 1062954526560845862) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887580933094851559428) (lf 3162467) (lf 7748524305053594992660) (lf 9887580933094851559428)) (node (lf 12282388627) (lf 837755296490422296) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834291348) (lf 8265069192104676802624) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986798679) (lf 909830485197799484) (lf 7986798679) (lf 7986798679))) (node (node (lf 10537312403) (lf 954870333050617872) (lf 8560199070791429079082) (lf 10537312403)) (node (lf 1423205656265465884) (lf 1117009263874179096) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 53332555817045) (lf 1135043453861691504) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419772) (lf 1004421478253002834) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719730837) (lf 1116999921649516590) (lf 1062970465587003448) (lf 121508719730837)) (node (lf 5973270597) (lf 8265123215508996046876) (lf 5973270597) (lf 5973270597)) (node (lf 1990891) (lf 945832893937762316) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 7453250292487068925960) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 7969885229540465754124) (lf 1409359877)) (node (lf 10994736881380318601250) (lf 702640709391581200) (lf 9003074085033454960744) (lf 10994736881380318601250)) (node (lf 8929206034056095482002) (lf 9150449847353957941294) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040714415) (lf 1004423674591936554) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723147) (lf 3482023) (lf 8560280123490093989908) (lf 5301723147)) (node (lf 2007189) (lf 117653515862040) (lf 2007189) (lf 2007189)) (node (lf 1777753) (lf 9150593972437638709312) (lf 1777753) (lf 1777753)) (node (lf 66528305946681) (lf 891820484734795844) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642887) (lf 116561319460888) (lf 9002893911361545863218) (lf 14429642887)) (node (lf 1548445) (lf 1135043453861691416) (lf 1548445) (lf 1548445)) (node (lf 123709890977949) (lf 105012487716872) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345000124) (lf 1098997064119550015) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319063) (lf 1008913531397734458) (lf 8117513251714218213436) (lf 1319063)) (node (lf 58829979639883) (lf 95665028186152) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449927719) (lf 747678908379611156) (lf 7449927719) (lf 7449927719)) (node (lf 3375377) (lf 1062924286098341896) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3440975) (lf 6936741465019331723284) (lf 13355835527)) (node (lf 1941693) (lf 1116971880478474256) (lf 1941693) (lf 1941693)) (node (lf 48933972254741) (lf 7896071254737473241142) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 990889780932476978) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035172900632860393480) (lf 3375485) (lf 7453331373773036159014) (lf 10035172900632860393480)) (node (lf 66524816023607) (lf 963870381587218456) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426865689) (lf 981897975981359182) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058410315284696) (lf 1062957271447494724) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 6107144219) (lf 981891931620196380) (lf 972880879511109688) (lf 6107144219)) (node (lf 96718788228421268288241696) (lf 783712104586002460) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16980353181) (lf 972852292678778888) (lf 16980353181) (lf 16980353181)) (node (lf 2105567) (lf 1099008064269221996) (lf 2105567) (lf 2105567))) (node (node (lf 2214830097) (lf 954876383787122766) (lf 9002902928456405270596) (lf 2214830097)) (node (lf 15906463885) (lf 1116994970222805032) (lf 15906463885) (lf 15906463885)) (node (lf 8121032807) (lf 1004413777510744084) (lf 8121032807) (lf 8121032807)) (node (lf 3522845) (lf 8560172030501967134728) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9664798854) (lf 3490139) (lf 1098959680723943444) (lf 9664798854)) (node (lf 3154452497) (lf 8265006115321614434320) (lf 3154452497) (lf 3154452497)) (node (lf 134704470319253) (lf 7600923351756606799930) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724936103172250566740) (lf 122610042732600) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14161191059) (lf 107214061027363) (lf 9002812842170206535722) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 981890277923356696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278219) (lf 1117009263874408532) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 1098987168514957382) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944730714125) (lf 123158389325864) (lf 1062958370958917688) (lf 15944730714125)) (node (lf 11953940565910645915652) (lf 864776897878818844) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 12987084341976450662432) (lf 860280996711710732) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658034801) (lf 7231790284410349322248) (lf 8658034801) (lf 8658034801))) (node (node (lf 319523) (lf 981902379597906006) (lf 8117513257211776352326) (lf 319523)) (node (lf 12322920488879339945998) (lf 1008922871206674472) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449960523) (lf 1004400584578973734) (lf 7449960523) (lf 7449960523)) (node (lf 3326251) (lf 8560262102494514708488) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155655) (lf 3408193) (lf 909804095509299212) (lf 155655)) (node (lf 3825541159) (lf 79167521751056) (lf 9002984000946279481426) (lf 3825541159)) (node (lf 102158438020455122562727954) (lf 7084369475098456277038) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1957999) (lf 1099000915765919782) (lf 1957999) (lf 1957999))) (node (node (lf 1206980094371930116) (lf 3342691) (lf 9002902902068126203924) (lf 1206980094371930116)) (node (lf 16308920467) (lf 963856087935844376) (lf 16308920467) (lf 16308920467)) (node (lf 47834326425623) (lf 8043735284817523802176) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 972882535489667132) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558702747794) (lf 107212048302096) (lf 9003001993354556440618) (lf 116558702747794)) (node (lf 1548475) (lf 117655261069336) (lf 1548475) (lf 1548475)) (node (lf 51133398294557) (lf 127558314950719) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245805) (lf 1062964968028889170) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8117414157133615939724) (lf 954870335600754742) (lf 7305793462074738245692) (lf 8117414157133615939724)) (node (lf 5973270537) (lf 1008892085954936860) (lf 5973270537) (lf 5973270537)) (node (lf 7315726437) (lf 1004421473555382284) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 7231925392399170682888) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3375433) (lf 8560199054298754662412) (lf 4630683653)) (node (lf 11745452171) (lf 7822122127965194256400) (lf 11745452171) (lf 11745452171)) (node (lf 64327403610195) (lf 9298113871936450363438) (lf 64327403610195) (lf 64327403610195)) (node (lf 13577380161132323242088) (lf 1062942977796333610) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956871) (lf 3309941) (lf 9003074038853966594068) (lf 9731956871)) (node (lf 31339772796951) (lf 136347495235608) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106603545) (lf 9298276011418640646208) (lf 48934106603545) (lf 48934106603545)) (node (lf 113643491687329514818043960) (lf 1004413780731969604) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 31337759301653) (lf 13087146008) (lf 8117477217419641045042) (lf 31337759301653)) (node (lf 1564735) (lf 864776894657396764) (lf 1564735) (lf 1564735)) (node (lf 16980353243) (lf 1004406080123928584) (lf 16980353243) (lf 16980353243)) (node (lf 1056887) (lf 1044956066809110620) (lf 1056887) (lf 1056887))) (node (node (lf 1269911) (lf 927848738507571264) (lf 8560262131081817030716) (lf 1269911)) (node (lf 12175328519691862294538) (lf 864791188308672552) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040927463) (lf 105013293023252) (lf 16040927463) (lf 16040927463)) (node (lf 3227925) (lf 7453331357280361742344) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7305658333200028598407) (lf 3162451) (lf 7748434233061047418900) (lf 7305658333200028598407)) (node (lf 3154468903) (lf 7084333429808762830864) (lf 3154468903) (lf 3154468903)) (node (lf 64327672045589) (lf 9150449851752004452406) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 1098983324385181746) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805715085) (lf 3473789) (lf 7969885243834116915238) (lf 10805715085)) (node (lf 35737953443865) (lf 1116992771199516696) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901657) (lf 9298167932724164952142) (lf 8120901657) (lf 8120901657)) (node (lf 2056315) (lf 1099000917779185732) (lf 2056315) (lf 2056315))) (node (node (lf 6107389979) (lf 1135014318951071772) (lf 1098981670956531768) (lf 6107389979)) (node (lf 140750441922720) (lf 8043600157037493141532) (lf 140750441922720) (lf 140750441922720)) (node (lf 778331) (lf 1044940126038065160) (lf 778331) (lf 778331)) (node (lf 2056415) (lf 6124949611188743929864) (lf 2056415) (lf 2056415))) (node (node (lf 4362346521) (lf 113262784806990) (lf 8560235113882099269700) (lf 4362346521)) (node (lf 1941725) (lf 963875879145439272) (lf 1941725) (lf 1941725)) (node (lf 66528037642281) (lf 972858889748545556) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 7748524298456525225992) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006739467) (lf 3244381) (lf 7748479269057321205780) (lf 1006739467)) (node (lf 7583686673) (lf 7822347307946563190800) (lf 7583686673) (lf 7583686673)) (node (lf 134704738771141) (lf 864793390553235514) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662549) (lf 127556167467064) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161436819) (lf 123158389325859) (lf 1098971775351849002) (lf 14161436819)) (node (lf 138001260044443) (lf 1135012667535654936) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139091) (lf 9298140915524447191126) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 972888583004946506) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 136352529055784) (lf 1062960569982206008) (lf 33537050976269)) (node (lf 6912860231) (lf 8265069172313467502620) (lf 6912860231) (lf 6912860231)) (node (lf 15101272225) (lf 122604942196748) (lf 15101272225) (lf 15101272225)) (node (lf 8657969217) (lf 8559955857719852957704) (lf 8657969217) (lf 8657969217))) (node (node (lf 30239724216359) (lf 1117010368419266646) (lf 8707836089169320017990) (lf 30239724216359)) (node (lf 16040714439) (lf 981902372551442472) (lf 16040714439) (lf 16040714439)) (node (lf 15906726091) (lf 882810541465698342) (lf 15906726091) (lf 15906726091)) (node (lf 3277107) (lf 9003001974662858768392) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1044912086343680012) (lf 1138823)) (node (lf 57728185999399) (lf 864770297587499024) (lf 8707854113463434182744) (lf 57728185999399)) (node (lf 133605361361107) (lf 819750797209681966) (lf 133605361361107) (lf 133605361361107)) (node (lf 7449960495) (lf 1004410480452206634) (lf 7449960495) (lf 7449960495))) (node (node (lf 10537279629) (lf 3244397) (lf 7969939277134040809492) (lf 10537279629)) (node (lf 1548467) (lf 1116978477548142616) (lf 1548467) (lf 1548467)) (node (lf 135804250415315) (lf 9298113881832055013440) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880247) (lf 1004423675799896124) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691192343) (lf 85766403489816) (lf 7305757427780161077298) (lf 3691192343)) (node (lf 16980091067) (lf 119854284357656) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057693) (lf 666607518017028104) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719085) (lf 990910678095855704) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778273) (lf 107214598438966) (lf 9002893916859104002108) (lf 778273)) (node (lf 7046995977) (lf 9298275991627431346204) (lf 7046995977) (lf 7046995977)) (node (lf 7315693637) (lf 1044957718492545036) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 846751500763332616) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3539273) (lf 8560280119092047478796) (lf 4764803079)) (node (lf 129204361715851) (lf 819734300642836496) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132995624981) (lf 1008901981559586862) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679251) (lf 122607492333618) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706443) (lf 3408249) (lf 7969795171841569341478) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 1008901980485435416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901719) (lf 954876378217087054) (lf 8120901719) (lf 8120901719)) (node (lf 136905775554777) (lf 972885278027612228) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 48932092846101) (lf 878297595318222876) (lf 9002956961756329164850) (lf 48932092846101)) (node (lf 516143) (lf 1008892084880736284) (lf 516143) (lf 516143)) (node (lf 139103322218709) (lf 891817738707189768) (lf 139103322218709) (lf 139103322218709)) (node (lf 1007711) (lf 1098999263142838335) (lf 1007711) (lf 1007711))) (node (node (lf 1237135) (lf 1008913531800387648) (lf 8707908141265799938108) (lf 1237135)) (node (lf 8634058124478159274122) (lf 1008906378532012072) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911047) (lf 846758100181942292) (lf 16040911047) (lf 16040911047)) (node (lf 3375385) (lf 8560136001704948105224) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1677795335) (lf 3342675) (lf 882786895388934164) (lf 1677795335)) (node (lf 96218744414351) (lf 9150368766067990708240) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311307530437) (lf 954863184077553718) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727597867109) (lf 107764957872184) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1812111379) (lf 3383707) (lf 8560262118987189125158) (lf 1812111379)) (node (lf 1531963) (lf 981886979388424216) (lf 1531963) (lf 1531963)) (node (lf 136904298930389) (lf 9150548947436481200212) (lf 136904298930389) (lf 136904298930389)) (node (lf 8389615675) (lf 972886383981690950) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698127515) (lf 105557411561507) (lf 972885277557686328) (lf 14698127515)) (node (lf 614467) (lf 7822257242551085383708) (lf 614467) (lf 614467)) (node (lf 1827035) (lf 1098953083654496264) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 7305541231908302716936) (lf 2023615) (lf 2023615))) (node (node (lf 6510092321) (lf 963886881576763476) (lf 9002983993249698086980) (lf 6510092321)) (node (lf 14832672909) (lf 1116998268757737512) (lf 14832672909) (lf 14832672909)) (node (lf 16644907238) (lf 1004423673115541524) (lf 16644907238) (lf 16644907238)) (node (lf 3227943) (lf 8707754990291166740488) (lf 3227943) (lf 3227943)))) (node (node (node (lf 5033287691) (lf 3318163) (lf 8707709960891962720276) (lf 5033287691)) (node (lf 7583834129) (lf 954842293356625936) (lf 7583834129) (lf 7583834129)) (node (lf 121510330671253) (lf 9298113878533520130106) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549845) (lf 129757338239032) (lf 16980549845) (lf 16980549845))) (node (node (lf 15944596496389) (lf 878287698908119056) (lf 7453367404769078444074) (lf 15944596496389)) (node (lf 9224227824150619963546) (lf 1008919572671741976) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 120410684874907) (lf 1008926170815397978) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732019261) (lf 1004423676739420234) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85837127537679366701088780) (lf 864786790262095907) (lf 1044950569250865208) (lf 85837127537679366701088780)) (node (lf 56630687883271) (lf 8265096193911231774748) (lf 56630687883271) (lf 56630687883271)) (node (lf 942181) (lf 882810539720867852) (lf 942181) (lf 942181)) (node (lf 17249050817) (lf 6936723444023752441864) (lf 17249050817) (lf 17249050817))) (node (node (lf 56628540137479) (lf 1117012562409111587) (lf 9003002008747719229510) (lf 56628540137479)) (node (lf 1695889) (lf 1135024762163740712) (lf 1695889) (lf 1695889)) (node (lf 9224444023324234301610) (lf 909818390569893926) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424567) (lf 6936642381429482881036) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597579) (lf 3227973) (lf 7969840193544191967244) (lf 1597579)) (node (lf 7046766601) (lf 1008885487810838544) (lf 9003074076237361938520) (lf 7046766601)) (node (lf 8929206034056162730178) (lf 7822284274044454305838) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040943823) (lf 1004418177033715754) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 3285391) (lf 8117540251321749930004) (lf 1171471)) (node (lf 16443138197) (lf 102258474024984) (lf 16443138197) (lf 16443138197)) (node (lf 8191327264458147414166) (lf 8265123235300205346880) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 1098983325056270396) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 107214597963800) (lf 8707709977384637136946) (lf 5838921751)) (node (lf 16980123837) (lf 1117015860944044056) (lf 16980123837) (lf 16980123837)) (node (lf 12839492374438441861148) (lf 1004393985495842824) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664527037) (lf 1044957723592818776) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 188431) (lf 927848738104918074) (lf 8707755018878469062716) (lf 188431)) (node (lf 1477237857080344584) (lf 927837185984806952) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 7986815079) (lf 1098983321835044876) (lf 7986815079) (lf 7986815079)) (node (lf 3244301) (lf 945830694041878536) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3260747) (lf 6936723450620822208532) (lf 10134560903)) (node (lf 1941675) (lf 963849490866176016) (lf 1941675) (lf 1941675)) (node (lf 51133264076869) (lf 1135002771931398190) (lf 51133264076869) (lf 51133264076869)) (node (lf 7718199347) (lf 1004410480989077554) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 3506553) (lf 972868784883171366) (lf 1187857)) (node (lf 1107989974220062870) (lf 837769590141796376) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526963769429) (lf 963883577471844430) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641238745) (lf 1044942878508122180) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 84628054252200188107210760) (lf 927848736091652124) (lf 9003074055346641010738) (lf 84628054252200188107210760)) (node (lf 1564847) (lf 6862972507520915324956) (lf 1564847) (lf 1564847)) (node (lf 139103322218653) (lf 1004413776705437704) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138689183988937637950) (lf 1062977070374420584) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826959) (lf 1116999922857476160) (lf 7969885260326791331908) (lf 1826959)) (node (lf 1663117) (lf 864793387331960872) (lf 1663117) (lf 1663117)) (node (lf 15503777959) (lf 1004410478975811604) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 7453367386077380771848) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2751668233) (lf 3424599) (lf 972858889278521364) (lf 2751668233)) (node (lf 1071961176664260750) (lf 9150404794865009737744) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007206611) (lf 9150593966940080570422) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936103172250681444) (lf 111057050353720) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570453523) (lf 3506559) (lf 9003056034351061729318) (lf 5570453523)) (node (lf 32439015923739) (lf 1135009369000722456) (lf 32439015923739) (lf 32439015923739)) (node (lf 136354006221012) (lf 9298140914424935563348) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980599019) (lf 1044943978019749958) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 116561319460904) (lf 1098986069003108408) (lf 14698111115)) (node (lf 1663171) (lf 7822284264148849655836) (lf 1663171) (lf 1663171)) (node (lf 12987084341976450695256) (lf 1004384090159480844) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658067577) (lf 8707493781512778776584) (lf 8658067577) (lf 8658067577))) (node (node (lf 12953329809) (lf 116555749425219) (lf 9003056050843736145988) (lf 12953329809)) (node (lf 61028197556295) (lf 1008919572671741992) (lf 61028197556295) (lf 61028197556295)) (node (lf 2031849) (lf 1062972117538930708) (lf 2031849) (lf 2031849)) (node (lf 3162411) (lf 8117513223126915891208) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7453250302387237781643) (lf 3473761) (lf 7969876226739257507860) (lf 7453250302387237781643)) (node (lf 11289920815357227327522) (lf 1134986279256981520) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8117540287063797563540) (lf 1135009369001164858) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121147495) (lf 882808887433527356) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981046451145187346) (lf 878301992559493136) (lf 8560181056392919564330) (lf 10182981046451145187346)) (node (lf 68723839311931) (lf 963886874261880856) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956933029675162) (lf 9298276025712291807322) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 1062972121162809418) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572230805) (lf 963877534318641198) (lf 1044953867785797688) (lf 121506572230805)) (node (lf 963883583311200390) (lf 8043744272225569259548) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 106994141370981130044981282) (lf 1004411577950584844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563659344150720) (lf 765686707202113544) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 127005875364007) (lf 1117015865977405536) (lf 8117513259410799607882) (lf 127005875364007)) (node (lf 1728595) (lf 1135026961187029032) (lf 1728595) (lf 1728595)) (node (lf 1639371844329750628) (lf 990883183862710310) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3391803) (lf 6936723446222775697420) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3326269) (lf 8560090967907697573900) (lf 286725)) (node (lf 126455515504774) (lf 1135043453861691459) (lf 9003074068540780544074) (lf 126455515504774)) (node (lf 102158438020456222141603906) (lf 138546787516456) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980484331) (lf 1062940778773078054) (lf 16980484331) (lf 16980484331))) (node (node (lf 1206973497100812292) (lf 3228003) (lf 8117459186528457113620) (lf 1206973497100812292)) (node (lf 16308953267) (lf 864776894657298456) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 927847083871420480) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 1004413780195098684) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108525670547) (lf 963877532305375248) (lf 8707773023381373927466) (lf 117108525670547)) (node (lf 12953559227) (lf 1135023662652096536) (lf 12953559227) (lf 12953559227)) (node (lf 68725987057755) (lf 105014501302310) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 990907373118521426) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6936696433977169445004) (lf 1135014320159031342) (lf 1098999263142838328) (lf 6936696433977169445004)) (node (lf 7047012421) (lf 981870488190664732) (lf 7047012421) (lf 7047012421)) (node (lf 1925315) (lf 1004418175020449804) (lf 1925315) (lf 1925315)) (node (lf 3227907) (lf 8560054936911655288840) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 8117459182130410602508) (lf 4630585349)) (node (lf 10994736874783047434250) (lf 6420169578360718196752) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1744981) (lf 9298023799943902789678) (lf 1744981) (lf 1744981)) (node (lf 7584211053) (lf 1044940128319766570) (lf 7584211053) (lf 7584211053))) (node (node (lf 5301723143) (lf 3178869) (lf 9003001981259928535060) (lf 5301723143)) (node (lf 134153036513428) (lf 119852807553048) (lf 134153036513428) (lf 134153036513428)) (node (lf 53332287348821) (lf 9298167925027583557696) (lf 53332287348821) (lf 53332287348821)) (node (lf 66527500640313) (lf 1004411581708681284) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429905047) (lf 117660831105048) (lf 8560181060790966075442) (lf 14429905047)) (node (lf 2072765) (lf 783712100156768284) (lf 2072765) (lf 2072765)) (node (lf 14832853205) (lf 74773166489608) (lf 14832853205) (lf 14832853205)) (node (lf 9445872513899808129212) (lf 1098997069152944216) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319055) (lf 107214866874426) (lf 8560235109484052758588) (lf 1319055)) (node (lf 12175328519692063694914) (lf 1116988373152940072) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986798663) (lf 1004393986301149204) (lf 7986798663) (lf 7986798663)) (node (lf 3457297) (lf 1098953083654176776) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 7453250299084138692628) (lf 11208417415)) (node (lf 1941645) (lf 1134986279256391696) (lf 1941645) (lf 1941645)) (node (lf 64327403610133) (lf 8043645207327418089526) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880275) (lf 1004423675128807474) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956877) (lf 3391869) (lf 8560136018197622521894) (lf 9731956877)) (node (lf 31339772715033) (lf 981884780365135896) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120967257) (lf 9298140911126400680014) (lf 8120967257) (lf 8120967257)) (node (lf 1121531563521933528) (lf 1062972120760156228) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6107127827) (lf 1008913529384468508) (lf 990895278289027128) (lf 6107127827)) (node (lf 106115624304800) (lf 9297942725255005323292) (lf 106115624304800) (lf 106115624304800)) (node (lf 9298167940976811344028) (lf 1004421473286946824) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2105535) (lf 1099008059235991647) (lf 2105535) (lf 2105535))) (node (node (lf 4362346525) (lf 963883583041880142) (lf 8117477227315245695044) (lf 4362346525)) (node (lf 1810629) (lf 1135009369000722472) (lf 1810629) (lf 1810629)) (node (lf 66528037642341) (lf 945837291984273428) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359007) (lf 8707745983091911983112) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122438) (lf 3539291) (lf 7231970434992514236436) (lf 1122438)) (node (lf 7583686697) (lf 864770300809052176) (lf 7583686697) (lf 7583686697)) (node (lf 121510599237829) (lf 7822284280641524072506) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905641320661) (lf 120952453587000) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013723795) (lf 107214597963811) (lf 909820588183715882) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 1008911876090232856) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626072694859) (lf 1135023662652325972) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 1099000917913403462) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537051025429) (lf 7516520483) (lf 945866977925742648) (lf 33537051025429)) (node (lf 14228693186) (lf 9150449837458353291292) (lf 14228693186) (lf 14228693186)) (node (lf 15101305049) (lf 765688908842614796) (lf 15101305049) (lf 15101305049)) (node (lf 8658034785) (lf 7305577260705321746440) (lf 8658034785) (lf 8658034785))) (node (node (lf 352291) (lf 1008923977362178134) (lf 8560235114981610897478) (lf 352291)) (node (lf 12322920488879339913230) (lf 116555749425192) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7181262891) (lf 105014500982822) (lf 7181262891) (lf 7181262891)) (node (lf 3244337) (lf 8707836055084459556872) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3440961) (lf 945832893065134092) (lf 155659)) (node (lf 2751782921) (lf 783705503086870544) (lf 8560280157574954451026) (lf 2751782921)) (node (lf 120410953392339) (lf 7600878309163263246382) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584211047) (lf 860290894329774122) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731940491) (lf 3211625) (lf 8117477200926966628372) (lf 9731940491)) (node (lf 133602945163411) (lf 981870486713761816) (lf 133602945163411) (lf 133602945163411)) (node (lf 103367511432038939215151126) (lf 8265096213702441074752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 972880879981101116) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 1116999919636250640) (lf 972875381952938034) (lf 1237015)) (node (lf 12685107357) (lf 1117010363385823256) (lf 12685107357) (lf 12685107357)) (node (lf 68725718605853) (lf 860264503768612872) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245789) (lf 1062972121699680338) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117414155484147122316) (lf 963877534855512118) (lf 7969876248729490063420) (lf 8117414155484147122316)) (node (lf 7047012361) (lf 9150593952646429409308) (lf 7047012361) (lf 7047012361)) (node (lf 7852597349) (lf 990868890211549196) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 7305712368694143107080) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3424585) (lf 8560235083095773691916) (lf 1105927)) (node (lf 15772016811) (lf 8264843985735028801552) (lf 15772016811) (lf 15772016811)) (node (lf 48933972369429) (lf 8265105211006091182126) (lf 48933972369429) (lf 48933972369429)) (node (lf 1990771) (lf 1062972119015325738) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 3342709) (lf 6936741474914936373286) (lf 11745239183)) (node (lf 65424767508531) (lf 138546786926616) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510288983) (lf 7896161339924160348238) (lf 6510288983) (lf 6510288983)) (node (lf 113643749955258445145505848) (lf 945863686705791044) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 31338296188949) (lf 136352529055768) (lf 9002920932959310135346) (lf 31338296188949)) (node (lf 532543) (lf 954848888546983964) (lf 532543) (lf 532543)) (node (lf 14832853149) (lf 882810539452432392) (lf 14832853149) (lf 14832853149)) (node (lf 1056863) (lf 1044957723861254236) (lf 1056863) (lf 1056863))) (node (node (lf 1269903) (lf 954870336271843392) (lf 9002983988851651575868) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 927841584031383592) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577798375) (lf 122605479067668) (lf 16577798375) (lf 16577798375)) (node (lf 3277077) (lf 7748479262460251439112) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3227987) (lf 8117369114535909539860) (lf 1122313)) (node (lf 3154468879) (lf 7895990169053459496976) (lf 3154468879) (lf 3154468879)) (node (lf 64327135043605) (lf 9298023804341949300790) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 1099000916571226162) (lf 2007157) (lf 2007157))) (node (node (lf 10805715081) (lf 3506557) (lf 7748542329347709157414) (lf 10805715081)) (node (lf 66524816023593) (lf 1135007169977434136) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709622509781) (lf 8043744303011894837332) (lf 123709622509781) (lf 123709622509781)) (node (lf 8389615731) (lf 909835982755938374) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537361555) (lf 107214061027368) (lf 891820483057057848) (lf 10537361555)) (node (lf 1597507) (lf 819740901605031964) (lf 1597507) (lf 1597507)) (node (lf 778327) (lf 1044909887320743944) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 630578718380752904) (lf 2056383) (lf 2056383))) (node (node (lf 6509830169) (lf 1117005970372755534) (lf 9002956971651933814852) (lf 6509830169)) (node (lf 1810573) (lf 981890277923356712) (lf 1810573) (lf 1810573)) (node (lf 7584161833) (lf 1004421474092253204) (lf 7584161833) (lf 7584161833)) (node (lf 3522847) (lf 7969885227341442498568) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2885787659) (lf 3277149) (lf 7969840197942238478356) (lf 2885787659)) (node (lf 4362412049) (lf 7896134284241535614992) (lf 4362412049) (lf 4362412049)) (node (lf 119311307415701) (lf 8265069188806141919290) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104933028053) (lf 127558314950712) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7748434236364146507923) (lf 13087146019) (lf 7453331375972059414570) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 954876376337989656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733439131) (lf 1008923971792142422) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084845) (lf 972888576562495562) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51129237020685) (lf 138551552344104) (lf 1098989367538040888) (lf 51129237020685)) (node (lf 5302181895) (lf 9298086840443081441308) (lf 5302181895) (lf 5302181895)) (node (lf 9445746397716005191840) (lf 860290892316508172) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8657838145) (lf 8707529810309797806088) (lf 8657838145) (lf 8657838145))) (node (node (lf 30239724199943) (lf 1135024766928781398) (lf 9002983994349209714758) (lf 30239724199943)) (node (lf 13893165199) (lf 1008923970718318632) (lf 13893165199) (lf 13893165199)) (node (lf 15906726059) (lf 882796792805621798) (lf 15906726059) (lf 15906726059)) (node (lf 3309875) (lf 8707908112678497615880) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1062926485121597452) (lf 1204359)) (node (lf 57727112241161) (lf 954842291477086224) (lf 9003002018643323879512) (lf 57727112241161)) (node (lf 133604958691475) (lf 7084387489496965791790) (lf 133604958691475) (lf 133604958691475)) (node (lf 7449927759) (lf 909820589593149482) (lf 7449927759) (lf 7449927759))) (node (node (lf 10537279629) (lf 3260781) (lf 8117513229723985657876) (lf 10537279629)) (node (lf 16443220147) (lf 1134992876326060056) (lf 16443220147) (lf 16443220147)) (node (lf 119311441748119) (lf 8265105220901695832128) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 1044957721713770556) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838675991) (lf 107212852920344) (lf 7453331380370105925682) (lf 5838675991)) (node (lf 139100906021021) (lf 1117012562409111576) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725718556701) (lf 1004384089891045384) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719069) (lf 990910671653404760) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 221207) (lf 1116999922186387510) (lf 7453376421863937851452) (lf 221207)) (node (lf 7047159817) (lf 819750793317302312) (lf 7047159817) (lf 7047159817)) (node (lf 7852564549) (lf 1062954524816015372) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 882780298319167496) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617368583) (lf 3162443) (lf 8707908114877520871436) (lf 2617368583)) (node (lf 1053944579064422538) (lf 837748699420753936) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327135158341) (lf 9150593962542034059310) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679219) (lf 1004406082942500914) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222791) (lf 3424633) (lf 8560090982201348735014) (lf 11745222791)) (node (lf 855784546461073558) (lf 95665028186136) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973401625) (lf 9150539936938691559502) (lf 5973401625) (lf 5973401625)) (node (lf 136905775456473) (lf 1004421477313478724) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 48932092846089) (lf 878301993364799516) (lf 9002983983354093436978) (lf 48932092846089)) (node (lf 1581247) (lf 85769423487004) (lf 1581247) (lf 1581247)) (node (lf 123709890928797) (lf 891787499385962504) (lf 123709890928797) (lf 123709890928797)) (node (lf 974959) (lf 1098999263142862940) (lf 974959) (lf 974959))) (node (node (lf 1564823) (lf 105560632983587) (lf 9003056046445689634876) (lf 1564823)) (node (lf 1663173) (lf 100063074762792) (lf 1663173) (lf 1663173)) (node (lf 16040911015) (lf 1004406080929234964) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 8707709954294892953608) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541666230281) (lf 3424597) (lf 891794094777892884) (lf 22541666230281)) (node (lf 131403384971407) (lf 9297942718657935556624) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704738771155) (lf 9298122883533751631926) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727597867093) (lf 107758515421240) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 3408255) (lf 8560280133385698639910) (lf 3422724115)) (node (lf 33539064487979) (lf 1008908577555300376) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117015867454570708) (lf 9298122900026426048596) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 8255266907) (lf 1004421477447696454) (lf 8255266907) (lf 8255266907))) (node (node (lf 12550627475) (lf 105557613084712) (lf 990899676335603768) (lf 12550627475)) (node (lf 680003) (lf 8264979100320919928860) (lf 680003) (lf 680003)) (node (lf 1827031) (lf 1099000913752653832) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 7969624018563054534664) (lf 1958111) (lf 1958111))) (node (node (lf 10805813393) (lf 981901280086278228) (lf 8560280149878373056580) (lf 10805813393)) (node (lf 15906414733) (lf 1135012667535654952) (lf 15906414733) (lf 15906414733)) (node (lf 16644907238) (lf 1044916484390510612) (lf 16644907238) (lf 16644907238)) (node (lf 3309863) (lf 9002902895471056437256) (lf 3309863) (lf 3309863)))) (node (node (node (lf 5033517067) (lf 3375457) (lf 9002857866071852417044) (lf 5033517067)) (node (lf 1369155862459121680) (lf 8265123208911926280208) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 134705007206549) (lf 8265123232001670463546) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135043461982863572) (lf 134153237332024) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 46731190542357) (lf 79169333821456) (lf 8560172049193664806954) (lf 46731190542357)) (node (lf 9224227823600260169882) (lf 113257214492696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407790235) (lf 9150593986731289870426) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558125) (lf 1044946171204460618) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663781805736280084) (lf 878307492130979886) (lf 1062964968028782648) (lf 85837127663781805736280084)) (node (lf 98531217821735768159698950) (lf 954848890426392604) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 876647) (lf 882782499154460684) (lf 876647) (lf 876647)) (node (lf 17249018081) (lf 7969741112153366380552) (lf 17249018081) (lf 17249018081))) (node (node (lf 88859811084653856798556166) (lf 1117012567442522202) (lf 8707908146763358076998) (lf 88859811084653856798556166)) (node (lf 15101190289) (lf 1008926169741606952) (lf 15101190289) (lf 15101190289)) (node (lf 1941613) (lf 1004413778718703654) (lf 1941613) (lf 1941613)) (node (lf 3506487) (lf 7969660049559096819724) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597587) (lf 3260741) (lf 8560136003903971360780) (lf 1597587)) (node (lf 10920940896786378440712) (lf 79172353589264) (lf 8707908158857985982556) (lf 10920940896786378440712)) (node (lf 8043744303020015894674) (lf 7896071250339426730030) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040943791) (lf 972882534281707562) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973575) (lf 3375473) (lf 8560262109091584475156) (lf 1140973575)) (node (lf 1548437) (lf 105557411561496) (lf 1548437) (lf 1548437)) (node (lf 9076798002144061571222) (lf 981890279399964736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440393785) (lf 1098981670956818492) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12282159251) (lf 107214866432024) (lf 9002857882564526833714) (lf 12282159251)) (node (lf 12953559197) (lf 1135030259721961496) (lf 12953559197) (lf 12953559197)) (node (lf 123709890978005) (lf 860280996443275272) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104664395965) (lf 1062968272133914712) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 778263) (lf 954870335869190202) (lf 9002902924058358759484) (lf 778263)) (node (lf 1477237858288320520) (lf 954858784151683112) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 7047274567) (lf 1098955282677751820) (lf 7047274567) (lf 7047274567)) (node (lf 3260685) (lf 972852292208754696) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208302727) (lf 3293515) (lf 8560036929110215540756) (lf 11208302727)) (node (lf 15906349227) (lf 981863889644093456) (lf 15906349227) (lf 15906349227)) (node (lf 64327672078421) (lf 7084387493895012302902) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577896691) (lf 1004411580500721714) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973581) (lf 3539321) (lf 1044926379994841126) (lf 1140973581)) (node (lf 9076653868811560468630) (lf 864791188308672536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332377) (lf 9150548944137946316878) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303956185305) (lf 1044942872669577284) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 84628054252200188107194376) (lf 954870333855924252) (lf 882808885621522488) (lf 84628054252200188107194376)) (node (lf 1581121) (lf 7084333436405832597532) (lf 1581121) (lf 1581121)) (node (lf 16980353237) (lf 945830694914506760) (lf 16980353237) (lf 16980353237)) (node (lf 2105595) (lf 1099005860212703295) (lf 2105595) (lf 2105595))) (node (node (lf 8191210140627507527822) (lf 1135012667535654947) (lf 8117459212916736180292) (lf 8191210140627507527822)) (node (lf 14832722117) (lf 954865381221548072) (lf 14832722117) (lf 14832722117)) (node (lf 9076870068535266164902) (lf 891794096455729172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 7748515291257270468616) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79790579942186610048679940) (lf 3490135) (lf 990873288056438804) (lf 79790579942186610048679940)) (node (lf 1071961176664227982) (lf 7084387473004291375120) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785941) (lf 1116992771199991862) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936103172250681428) (lf 115461539381304) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10134659219) (lf 3539327) (lf 7231925411090868355114) (lf 10134659219)) (node (lf 67623924949035) (lf 927847081589604376) (lf 67623924949035) (lf 67623924949035)) (node (lf 136354476007638) (lf 1008922872280514644) (lf 136354476007638) (lf 136354476007638)) (node (lf 16980599003) (lf 1044957722384859206) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 117660831105064) (lf 972886377069330488) (lf 14698373275)) (node (lf 1728707) (lf 7896071240443822080028) (lf 1728707) (lf 1728707)) (node (lf 12986944728738600517664) (lf 860278797688422412) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658067569) (lf 6124985639985762959368) (lf 8658067569) (lf 8658067569))) (node (node (lf 15100813457) (lf 116561319690324) (lf 9003074065242245660740) (lf 15100813457)) (node (lf 43435743043599) (lf 113257214492712) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449976939) (lf 1099000914557960212) (lf 7449976939) (lf 7449976939)) (node (lf 3195179) (lf 8560235080896750436360) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1155085) (lf 3490145) (lf 8117450179329202356244) (lf 1155085)) (node (lf 11289920813158002606098) (lf 85764591550488) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9003002018649834406036) (lf 7822347334334842257472) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147479) (lf 1004410481660166204) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981044251920580612) (lf 878304191582781456) (lf 7748542331546732412970) (lf 10182981044251920580612)) (node (lf 68723570860061) (lf 981901273039798296) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029609626) (lf 1117015860944175200) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 1098989367538212938) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88521223348365) (lf 981891932828155950) (lf 1062968266563715128) (lf 88521223348365)) (node (lf 1035941177349128326) (lf 8265105201110486532124) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925351) (lf 909804096918732812) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 6936741458422261956616) (lf 3162371) (lf 3162371))) (node (node (lf 127005338427527) (lf 1135030264486920288) (lf 8560262138778398425162) (lf 127005338427527)) (node (lf 50033618231379) (lf 123152819290152) (lf 50033618231379) (lf 50033618231379)) (node (lf 1639378441600868458) (lf 1004423674323501094) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3440955) (lf 8560036924712169029644) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p34632 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b9619c92e4a5eb0d7c97a533583a64a9a960c5e725814a8632592a0a4eb0d4493a523b8a6248ea12dc33d04b5098619e826087e315641f844f98aaa13e21dac35d07690ae619d82b8857b0cec15e42bf86760afa20ec35f08390bde19c82f685e30ce417842ef86720bba212c35f0849107e1af841e87030d6c1c044a38aae128a250c5570941127e2ab849e856f0cec15b42bb86760aea1c1c35b07050dfe1ad837e86f70d6c1bd437d86b60df2211c35f0845126e2ab849a893b155c24e4349866e0d221a3c337068d15be2a9856e8a03155428044fd8aaa13f227dc55509f513fe2aa84fea64b0d6c99252ed86be4bb2191c1d9064549c62ab9270a4fb0cec93e533382764cc643d87b791721eda030c259016e02bc03047c98f9206823d8c8750f6203fa3ecc8b90fb1217e440885e8feb22e43fa532fa6561982996c22b05dd4cae41088aca65307641a55327a57a22b2992c04b0b7a0e0a059c0b701660082991c5830032081a990c54b0ede15828e4c76f097e144c07b9311253a4c7a84ad095085a111c221907aa12b425421d843720f9425684a844f239110861af8420a63f071c17d91cd828605da42dc44f087647320c9c7670a9e4c5c1ff886110c62354464887710b64ac40c9848ea63b1d9c25e851326224c6e0e48883263305dc3e2c8170f894c5e0a686d907fe13a298ac6e105e115962a585648957131425e84ab16154c4e43d88b7917222da988c54b0392144c2b0530fa61e4c4454f82c515354c4616882cb17594c3e16982c9059e2afa986d30d12320b444ac530d85a60b3c490530b9f6a3d6c0b68f6ca60f4c1c985817102e63d2a985cf6b02da3d62984c5b30bad4c1e7b18f5102de3eca8e7d08323aa10bc8e74bb98e821d2439044218c961082566cbb915994c161af835909014bfe97f894aa607377c78984391d9946a683b91a908724652210c0ed08414c064b689bd059a24ba97fc9bd05f626a297ec35d0be6162a97dc58300320822179c33905e54be601f8060989b178c037857d044e22343f2c8090fc92ee662682cd05862ee2626cbd5058e313297bca9516720b1c5a84acd959a2ab41608aeaa45748d491583ff19e14bd60728422a5e7006403052f18aae154c26d52ef807e0822976c5550aae1072975c5bb0b6e1d62974c22b05e109fe0f4827ea5cf0d7c0728420a5cb1b8417952e386be10823ccc8750f314b864ad8923059a26b296fc2bd0246019a96ec35b0b620dfa96dc5b304090bd619c82f4a5b30ce437082f4a5af054c0c6425f867a097a96ac33703b20d1a969c0c325a328cc51c826b14854b3e12d92cd8c46187c2c551eb83ce01bc11451d3a3d6474c1c791bca3d70e541c491ea9fef3fdc09b81331fe53fde80881311fed0d363bd834ca597494c3cd52c99efa410c09990e8a58f1d2439f86c8a58b1d7c38352c380564afa960c1e700ee08a295fc59506c91f762ca85e306a2079c037802b04521f741b2482190ea208295ec8750f614aee1698660a5730d440b792751186208c3d9c8090f653fb67ee8fed086e3f0a95bc57f0b021baa95ac279256703c415352398b7a48e2958c4bd0ac14abe3ba8726a55b1dec0f0834a86470c8c955c77506954aa63b18344a54f152c3b58562a54b07741a5488f8b26223a951c077044d1fa646087e8949b099c1388a4ca54303b421242b386660aca40dc79510354a7e1ad804501760e0a147c021247a0a3c15d529d90f21efe46487be8dbb1b7436d858aa5370cdc3bc834ca5330cdc1a65297828a13aa94ac81310ff220443f5291815e06460ee80d0831f063c0d18190a51715f494586009187113c06b81008f2b230c3ca46cba5223e7a363c6cb0e821b1a949c85911aa1ed2948c39522a94a3e37d8600a51b15f4945c89111822212944c6290bf94a1e37d844d0cc54a162f085fca507178c2fe5281870e455293fc81d112b22c444a527b8dfa198a3eed27b0fb91e2e3c588ab0cc549f634d8127057520de41b927b9182206293cc0c31f3d49de0658062a4eb165c016844f06c949ce21d80d9020149c634d8127093d49be0e481a10ac21f1c46a8876a4db0d5c31a80d908191ebe44e87aea4d720dc460879a8d671acc35c8758a4d305bc0465267822e19fc09e92658d5e498e3dc8881117949860d381a504be1d4415e525f8baa497635b86bf0eb1180e02382088bff180c2b985fea4b717843005259a0a60a84832525785420a54828525581c2037c0df425d867a0972395c5590c4a0fc2394c7290e7e1caa923d2470fb9209646088368f031e04412525391821f72928c0070006178c113488f8dfa1802428c78b10a11e163c2888e8fdb1e2c3f648278f0a209a927c83b1162213a3e9c7d311861faa926c78f0fc5492e3009249906e491e4608890a48b0f24124483f91861f4a12cc33d04b11e3e3c7883ea4871f4c46187dea4831d94355523f88de0d9a3e8c8c10fa10d9e1ac83668f4f21f445287a6824304840928020a47b048c08f802086970cdc1a5523b8dbe055427e52398096082291bc7fb11aa231291ac4bf097a129c58752338e8a1d0c1ad835d07e148c63a3874502fa06040df522f889210c48bc4fcf870e0e541c88fcea45b48b44c18269121948b6135827511f548ae91584bd095633a2915ccf7094e33aa914c42b087a425a913c1d50689) (ReplayFast.packedGroup 6 0x5096a108b1d284712d45855421896e1334678541f8992131c25d8b04a83b13242638a94a837172c6045419807e019aa06c4c92819505e2578aa4a50345f4940915ea82b049c251536b839e4daaa09c507152d50463699356a81f073c09e540d898e502e2578b0ea81319fc35540e981d603a40df54078b9e0e7aa02c1dd2531500e00a8066a8030c749d453ff863a0d229fec33902a606fa9d5c05927554fee5928507162d4fae2a093eb00414dc608e9370a5af14f40ed92d6a5b3054c96c53f9816e07ec12f53f7881e127a9fac54b0966045c95c8564a7bb18949ee53f380b204f29f8c6d30e114f669ec8176a7df211c43e53ed81360c4c96b53eb829e041c0c453e98136061a9f2c511039e4f929f3c12709414f9625f93e38ac24ba438353578ec24d5a9f0c0b304bd0ece1d9840f0e9213f29efc35f06ba13ea9eec0bb04bd4dc634482b28767103c27d849f07660482422d3711089212e3e5884aa7b71f140bc53d98f8620023e3c7b70f8d4f5e3e28706a7ab08b412e53d386621fec3c882e5021e4f4613c82baa79f16f40258380a6ff0c249bf533981764ce29e6c08727971e8c41153c98f1a1f8a3c3c83b0f0d4f1e25f9320a78b4aa401053c3a5d2158209fc1c9097e03dc09f9310a7831efc0bc53bf88f20d9a9dec1550a4a06329ddc85d10f54ee64318878a76f1f0c409537fa70608ac1a581a3034e4dfa9dac74b26b54ece42c88770ac94b6611592d8a763044c088827f275f1fb43c4537d82864df29d6c14f02a200829bec2ff26f94eae08a813ca753077495553a78aca04fe998813ea74b1d043a48726a7471e8c44d53a18d261d629cfc61b07c94e763a1825ea737204c43f8564a733054c9c053978056022a9cac04100c54e4e20784fd0e92127a9c8c6df0a461c9a9c7c1410f214e36115935b035e4b629c5c87b271320bc1cf5387838a4e1417bc2ff05ed4e1628a87610ac54e0e115873f0e860bd40d7935aa70308ac9bfd35b0e960bd29bec6d505cd4dee455880ca6f320cc274537787424dd6418887ca6e7222c9b8c85d09214d2e04e819926954dbe3d187cea6db03c409c536b8aca4cc409e53018ed64c0499a533f868a4cfc09e5369a47a0af29b3c0a907cd4d963748500811f023c010536386d64d863448619823a124217bc6d502860cc428a87610392152c43b88790ff61efc45582e705ca05dc0bc87090e0e49bc03785e30c6e035c2fe889124a61fa4442822704fe1a1c30c888885231b940ab829105ed4d7e0548790a6bb02bc9adc22b04b91f163e288d0a6b3053436c82e6a6af4c042b153558b66081a9a9c15509fd4d4630883e489d7051428786d309d54d1e0e49346a69f057c37484fea69b03dc0bb534b85ce088412e5349815e09729a3d335268b4a740bc5343a52a158a9a0c61106d60f9a99fc7b910254cf61b5839ea6770ffc27453398c4a0972996c851103d4c5e36984e8a61b1584980c70925d322ac43c434d866e0d3296fc8210f994b3e3f287cea57f222443b52b98f2221da958c1d925314aa601d803d037d4a8e3c687cca52f068444648a58da62292947c761250f14542b048039006220a937c7070b261c22626c1e718990a3e19d828ea4d3152c93741938cfe064a933c33b25bd48ae255922aa4c30cf496752578972499a8e7d095239d489e3b392b0959b00a49344a4d8b264a1a46fc593251d237619c932c91b7153498b48d9a61a4c0246ac33d25d123269878acc918f09cc52648c3865e4aa2460c351257d22e601692b89163179c95148a58a9a4a5a440c1a924c121d601688c290cb0a7c92b427b83d209ea112c1e7044908a60f38228844f079c11343af86aa0eba2b1c54b0ac50ad619982b483f307940fc41f783ca07da1d5c35507550ac619982b085c70cc4171428183d20a0213ec1e904f9205e1979226868b0cbc1a2436586a20d92205c35708150dde1a98376880f0d5c203440986ae1022275c54d09d50f962a883e48f97205c3e54815902e2052401c81710051fe640b87f88f77205c3dd41a1910206823e1c8810f8521264408848906722044324809910220ca3dcc8810f71004e4048012900f202440347a390121e8a3f8c8090fe11e3643a878c90e321d443847a190ea1e82429c87510a5228e45288a2908f22944234831914a20c242bc8b910ad217645c885c905f22e441748ab9192231a431c8c910c51ff646487fc91132354444479191aa1e42430c8d510c1216646a88589087235442147fb91aa1fea3f9c8d50fe5227644e88aa90df2274437486d916221b241dc8b11075201645888048fcf22c43f3479d91621e72442c8c111091dfe460877e909b2304426473d91b61cf246bc8df0e79234e46b873c911b237439e488b91b21cf2444c8d30e7915f6444857c910f221c2be4885910a15f23e7c88d0af91f36445857c83431f340d047cb8f9e06823e3c7cb03411e463e381a080271e44009478d8f1a004a3c4c78900251e1e3c380128f071e0c009477f8efe004a99bc3e907690ba619882e885c30cc417042e586620b92173c33105cd13a62a684e8891f153c24744918a9e12421f1c55107c50f9e2a883e687530d541d443ad86aa0eb21d3c355074d10361ab840c8ac3152c2b0455d8a9615722afc54b0abd48a62229228a6430754990531586724c521a6c1e10699)) (q (ReplayFast.packedGroup 6 0xd9a074c0e908ae4b8aa55c03903ed52a62bd840ca94f04043d7879ea94b21343d454a391be225c44e86351499528670d949990a61fbaa0ac6df09f14b5e061924aa4ef0f6c1d5524b80e2021a8f6c1550a013d16270868f09b10eae03885e107553a7693d816d115a4af49394e99871e47b23c1c1f9107e1e0a744d4810af939de42a8e718f6603fa72fc69b28291f9e03885e124960eaa3eac31725ad056e118815b05dd09de0fb82770fce1f52728d32d06c938c62668b8e9c571da41a28da90d55386e06e863d0819383e93b888c9b67003c1404dad8bc618026d4c815117d367644e88969b2f0a043f887ce80e704043d7881f06c900de0f28073006e004a6c1c0e5021935be2c2867698830ce419d8337187e31041808b489acb13942064d59a9322264300416b9aca0a647a28d5f052a365c0b58e551b5a397c6ce8e5082d7365c14a8d6505360a647a28d5f02d635d473d823b1ad638420b5c16b1ab236cc11d8d6b1b5105ae3a385f70e9e1c8c6c1816b1b3a35ba0b5c0f9066e08ec0b58e0f0dfa08341a08bd682d7036431a844f005a03e419e8337041a093470d816b1735386e19d833d172d367693d94991159360e6c18e89047635ac70d4d97852a0a6c6ce8e9d1cee08ec6b58e309acb35946cb8e71052a3a6411d8e2b1ad70d0407c820d067a0cdc9684d65848e35ac14a823d1aca03e419e83371ade0834126834117353d167a285970b2635d41238ec29e8b52842ca829b1b3a091c7a254a185363b22a4fc365293b49fc2fe549b886e0d92a4cc82124e9525e019813100bd49ee21d863524f5525621b8660a8eb1a8c330545b819601a2969c62f0cc14b461268b9aa48b178c46f4edd80e213941d64e278a1e496a6a6c13501fd349622b86c89a1f343c01380231ae9343e697802b1a1d347e31485d2841722643d0947e81f3082c19c833d01f20cec102857f0406005411b8edd1c220f2c19c833d01f20cec102857f0406005411b94951c4e516c6928d1f037606a40688d4c9dbb4b4407c8339067a0cec102857f0406005411b94951dba3af41e59244a5a30ceca4a87470eaa0cdc15086c31dba23247364edd9dba03e419e833b067208142bf8203002a08dca2d9495037606a40688d251a9a0f246974d4d867a0cdc10e92d3079235d2692c1bb035203443a3833b0eaa0cdc12482a10d8623246b58d250186353276ec0f928ea516c12382431dba0f2c6974edd9dba0f2c71c4edd86720f2c7618e7b043a18a416b8bc29a9b0cf419b821d25a1082e07c945b041534d6043826d044d082e07c949504163b7469a8d4c9dbb525407c820b072a0e2476e549581f20cec19e92daa927190c97154918df6496aa47c585046d52363808304a9171af42ea548980de01c4708947d1d51521e1a086ff0609521634e85d4a583179c96792c09a6b0e1c1ca8d34a907498c09d5481913a1982232c64301ca1194971547586720cec19e8203040a005ca3a547f80de021aa3ec339067a51ee2f9807b046d51e642f888ca8ef179c1d554758b020a4aa38c4cb19d151be2598cf6a4ef154405481a084170cec19e85bd0096082a705c49300820e02702c0770bce0eb26f6c071011537ae2498de78ace13626f1c62917a5378602092768fef1fdc3dc813a9b47190c33b4d5f86720cec68cc0ed0c960a4a683c131153d03e66f380f9048637ac11d8de1048e0ce419e83370682346414d8de305ae305c5de82650432341c52f4d199bd60d04702874f0e8e0cf419b8e0b0e461bf46138bd704ca08645358d078196346207ccd5f28de368c0148de728e237ac19382950542091411c83251bc6382c7028de10b2603e46f6824f8c6e035c0b5827f0fde1fa495e88a701fe0b44330416b858a0b0ca3940f98b26035c6af80291a0e0ce4196833b067a0cdc07c816502d637b495d8bbd175a2e6c5eb82df055a0abc128824f0dee4a5a95dc63701ae51d413f87ef0fd24af445392bb01fd51d616382c928e703fc99386609bdb109c6f640f980520cec19b9467165a2d2c3cf82c70f5e03e2a38cde71b46357c0d481b1067a0cdc17c816d0682061c5968b3f04ce2d92a37c29f1bd60a646f18de7054a0ce419d8337068251bca38823d1bc20b5c61f82c715a151c66f58de71c161d3c3a3833b066e381439186fd189e0b1c576546f853e37ac14c8de3054a382c3a783390e8e0cdc5de82d71bc208f4702946d8e461bf45eb546b8b1a4a226f6c44f06ce37b2a34d3a30115519e037808aa3d70b5c2f191eaa8cb124c9735463892616c41c054618c7a0374205545f88da0d9aa2ec6370cc1516e19d833d007e080aa1dc4b92875516619886d511114fa60d381af27d1515e36a8708a7ab008405993d4a73f02a49cf545582be1ba427e54538ee219bc36253e38ec24f8aa28c7770d89513e05580ad004151363bb9446a897050c36a82e4a89314e43b9860b062a1c9aa23c1db0add51163bb85330add510e0e98564a8831a2408e82b4a87f077494d543d8a2a05e2a1dc1170cfe123aa1cc62d11461cf2a1bc51517d550d60ee8319068d50ce2e6943180ba3e8aa16c4cb039e50b2a17c87b10fa22dc45186af0e6e18b2a16c56528521fe63fc8882a85748f4010828505754d160e481450a124d142b054298596045434082b4a84f509c8c486a52449509e35086a72315) (ReplayFast.packedGroup 6 0x373c35392f69c5319cc03885550f360a846db8daf02e6022c0158dbd08c211b46e48dcf09ca1a9c5c44dd989ca386a4a1c70124b51e26a3393cb11810efe3c48943077e3c746cac5530aae19cc26f4d518d5222dc4454b7182e204021dfc3bf1ce23b021dfc3cb12861e242308f0b08da3c741df84791bb204cc6a893fb1dbe12242398f2f0aa6155c0d581b31b2a06240b784c916fd250e4a183671d81250e2a985571ce22dc23c4c78929d60f2c76047899e8653ac760878912863c74a378e29076e3be2714ce29078e3cba714c3bf09ca3c2ca1c8dd9026a39ba4a1d3fb1dbe36542a98557035606cc2aa855909b2119c22a846f1e5e3c2c6ec818902de250c77c8b7d89ca2dac1b58b7c9287154c2ab84d908de376422a8f0b08ce3cbc58383c11c523cf42f194a28f131e2477c94eb076e3b023c4cd951aa2008ca758ec129da3d0c1df81ab036615541aa8071264e3cbca77845b08aa11bc7858dd9031218d427280d902de250c206805510a21e22a77c3bf1e3a51bc09984e51bb250e47855327a9d64c9aa76cf430aa6155c21394ed1bb2111c5b854ed884e3d0c2a9855728723c2c2168b70a9d739c478e94e98e8a154c2ab87532999539e3b3856129cb4c4c357532fa65e0d92a38c459298551be1df87450aa6155c3a985551e3a1b04a38946f19d551c62a985570aaa12e4a3854e3822e073c259876126661582a70c2d324ad537e33094dd8d3a137aa6dc837118153662f0884f10a220ec40f83ad00062302a6bc0330efd535637d8cdca9a71184a6053fb8aae1564a5d478b8f16207a738d3fb1ce1533e06b80fea997022c3cf87af020550e623194c29d2f11541b34e71870a3b7a724c5850849335e2a9855516f633742848ce2986709ac6194c2d992a339c1358c2c960f15542ac89d380f617cc1da43c58e3e151a1dfc3c5077e3c744e9842708d6119c22984691bb23b047858f4301b212360168cd724e9122e246848b07be0f7494b49d3877e3c7422dc5530aae13621dfc3bf08b6532c3a984a50e8a0efc3648e7088b70efc25287450ea63a5c3608dd91ce2530c78543bf894a0f144e985570ab250e41ac847508e6116c1ea83d3077e37647a18b071e16365479e8ef91c920d5c2028489005201c42f085931dbe4c941bd837d1c06166401781e5254550e64e984af287139262ab8555080618dc78592a11c9150e6a1c8753094a1d1436089d30aa612d458e54399d820f144e9845d1e16122476f93fb8aae15641c9837d0082354257cc5530ab22be2993c3c71d81029e05280a70efd48ae44e865a9ce3274c2a985570aaa136c78e922b1ce13a5e7a189d30e8a154c3a98f1d0d82111c738cb0509622c0257ccaf509622be2583c5530aaa2c4c4e987450ea63c743608b069a1b4dec3824ad58aa6155456a4b198aae1554a5e4b098aae15542ac837b06fa15fc00a83b4960f12c458b4affa64e198a1e2cf2f0e9a1d143a985551cde0f143618aff0e4a0ca418e8b09160e2c5c2848a94960f3cbc73787450ea60f143618aff0e9a1c843928329063a2c241888f431a1a15543b3869f160e2b941678aa6960f17dc2a485590a122a2454286d9160e2a4a584c553163a2b9c1678aa8960f1844a1c4aff9e5e154c3a28753078a1b0c7a18e6f0aae2c245838aff16392c1e2a98555151e06ac0d985070a0a2c1c0858b0b81360622584c5530aaa1d143a983c50d863d0c7378557162e2bfe3528b08878b3cbc2a98555078a2bfc547ca8f16162c4c28a8b18961714242878b1e95ff154c2ab85550cea19c433592ed09b63c2c78e842915ab2bfc580850915150f167378f2f0e9a06e43a285530aae06ac0d987530aaa39c474b834b031a062c085829d29860aec1798f0b15aa19c439384db078a3c7477c842909ca2bfa56ac55516162b9456a82fd163139c60dc85530ea61554194829706360aec5858b13158e2b9458c82c50a222c5c3398afe9617154c2aa8b0b163e2b9c564850b058a2c043398b1c9617141c2828aed159e2c1c162867327f52c2626f8f1c93a7154c2ab855513a62c245858e711e5e14242838a8d162219d43a6874506521c92738c9d30e8a154c2ab87531ce211a4a66c6c309bd39c62ab855316161d143a98f1d0d92503266bce711045274e4e98cd71e5e154c2ab8555161214145854cd793a6154c2ab83c71d8253346ec94c31e1610ac5b8c4d91e39274e5b889d31d820f1c5b8c5550aae333c2a98cd10e9a1d140d581b31e5e533c2848cd716e2534c77c84e51e164bb4a61864303120f4439054d39e5e155c2aa8ccf0aa633442848b71299e335c3a68745035606cc1de83bb03125346152872093a7274c1dc8ef893a7155c4e987450356334c1e683cf1e7a3654961802b10461e8c92582752532322aa67c5570aaa141c2888cce99af155c2aa8cd70a0a33b2a66c44f08723d0ca65d4c11e151e5e3ce8796a99302f41fd54c7849a07daa62c0e50849530e2ab8555297d344e6898d94a983190c97654bf81ca107aa5ec35f254152ee020837c9a27155c2ac83871afa0e541be80411a251c2e3b0870aa88f1dcc29e9446a9731244a5bc38f0d5d52d62838b72a9671ba40af82f4a9630c0417f8ad0a95f1784a4fc595293d18ee31d86d50501489e2a585110cae489c98986aaa8270c449724a8f951e504c54854ad88c2))) (q (q (ReplayFast.packedGroup 6 0x227432d863508e9196e583865a8de30e4470a465b854a38ca23ac6fb0cb504661db83bf023211d43178ef919d60a9458b8f2a88eb046466783b7077e16343a687450ea60a9439086c108ea1bc49158ec08de30d442f181e71d12221479c8f191032110c96144758bc6079c2c686f11d763b3437d8a07251504660f383b7077e1634583947119d628047388eb306ae11d444881189ce30efc1db947119d628042c68e711d120a94789863d0532393a500ca01077d3a2601583510bc6079c443888525161e7440c94670a2e4b0a675c5e303ce163467583511d123b0478484370c6a4b7c9614ceb8bc6079c2c68eb30de23bac75d4ccf876e33ac6674eeb86ae1bec31a928a999f2c1c1df8ccf0d42388475b8f191d130d44224924524fe4b0a667cccf054a3caa738c2a51e71333e1df82a5162f0e44766484b877e00244258ddc878b155c2ac85a10b3e0f12425cb091dc60e2c1c38f2310963b1a2e2cb17070e370223ac5e3110a18f431a8e3d053a3b32202ccfb0803142468041199d8e38542f19288801304642e28405079a0efc0158b7308ea00241e38eb280130f1c2c6802b0012000c00385571d5a1bc42f08629251222444128885075a18d420184011d9a11dc66944759d8e11d41b34405823217141df8405199e34f47918391078e3b1a69ec46b08b5342614f8e9a99b703741404ccf879a0462657c3652796022a4f4c29f1d4110162e283bf080a27a42f0858d0aa6156494488990f422be6a64924a940316842cf82a51e8527a61528f00880b0efc2c681190b8a2dcc50089e91dd610141ab86350c520f1c756843706ca276c40c881d110a22542f185ff1c321bf411c8e8693d30efc2c68b73195e0f1c2f0807106aa193c1df858d0aae2be475986f10c6a18a49448891104a22141d689db07fe27a2657c5e100e2154c2aa8823103a1e8c6574a01877e04642e2847508d628042f08ead07223bc2500c1190b8a11d421383bf0b1a2dcc5008eeb1d5a0d5c314949d258528063a9864f0e8a04642e2846b0d8211d421383bf16e60d54667858d1d661bc475b86350d424a24314889114022212667c629295d32be44a808b0c02058c5bcc6ed0a8d0f1677193251c1106160c285530aaa11dc1e24b7388be530a57cc3bf0e8a154c2ab875315f213643604af986ca0e4421392f11d6e3caca4d8f048b8b04642e283c71b7a0e1c1df45c582320efc6e093fb1a2e0f1c1ca8dbc82330efc5b981191baa37142e28dbd15f2370458bd3fb072a345a57cc3871b7927d657c8cda8b8b377c1df85c513ea373a57ccce10a122de24fac3970716345c9fd8dc08b8b163c74b8dc90c6a10cc4fa8dc10b3e17124fac5570ab20dec2cc85c580220f242f08ddc82332dcc6578af91a7a17144259439077e1d143a986c1023250e458b84e5072e0e2c6a093fb1da504662a485551a123cac78284e513ea4bdc08c45c5995e2dcc57c8d3d28720efc7388ccf1d12163c3508f050c6a109c1df85c500224bde2f083c91e453a262a985570aaa3cac78984e5098e12d46744ccf8aa6155c2aa8e891e563c4c2148cce9d130efc3a687450aaa1a84782843309ca0f2439094d51e4539c634e85530aae11bc26b4d3d877e34f44258ef09a7b0e5c1c58d3d27f63b42425c46f08b510162ab85590b42167c6fb93251da10f9642583e486e310141b8877e95f32dcca748af899d7154c2ab94dc997f0a6471a401189ca0d5476e883d0f1e21443e6801108191bc62ab85590b42167c2cecdf1264a3a9a08cc43309ca18d42c783551dba20f43c7889d10a21f3432d8407081a166c2ce859f0de21be408c937295f332bc5b983bf0e8a1d4c3608cbf1d5a3b3475b86a11ce237c457c8eb7162f154c2ab855519d633dc2598b1695f316840f286a1087e163c1aa84e51d663be457c862f1d1139c675b85570ab24c941c58ea6997f1d4c5b987450d8232bc1df8cbf1ce21a8c3508e64a5a7155c2ac8dfb264a3b5a65fccbf077d333e2728cd90962333a915c02b0b22154c2aa85790b42167c7a192d3089211ec1b28cdb19c2207c283922aa5a700aca618427265d3d0e2ab85591c1a4c947734e719ce232fe1c88f2a95f3154c2ab8559074a332c65f84b315f13be62ab8555298939c601585910aa615542248365103e2274738847b19b6338428386649ce311242c885570aaa03949698424995f2dcc65783bf1e7239c477c8ebb0b1e109c1b288230f463bd40388f3d8aa61564797c3fb017a021a78ec5531e17155c26f4ef9877e11bc78c83970716352c9fd8eda9ce300ac0118ebb1a9611bc9fd8f1907163b6a657ccaf005639c2657cf39077e32bc738c3671d7532be77c94c31e1218d4760858f1dea01c41aa843706ca20644268885195e386c76f4cafa9863c241aa85570ab239c41d28cae9df307a476fc2991c8d3b062ab85590b42167c714cdff264a3b6a5b9ce29054a2dca738c4050efe39c476d848908b63c62738c02f0aae15641be4e6f886210a466ec45b1d6d2dcea60807f035606cc2aa8dd51b8a06246e484e519ba39bc5b94cdd9b8a3754a608dc909ca01fc2a9855502e636dc7388cd90a2a337438e836707b139c6a608dc91cdf10a422d8dce9c5301fc1df81ab03660a946ea8dc5031238a44268673084e06e43a982a1053636dc6d58daf057605cc6ec8dc908ae) (ReplayFast.packedGroup 6 0x49fe93f88c0a487490c0fb54ff83aa4e6a69ac7a31a6920b61b5933d0922216441654fd80524c9c965947ea6eb4dd42b254c98eca5322a79c1cd29e553960ea94e4a9f70724a7254f9a6661592a7bc36b092153d60ea84c7273553ce265939aa9e306d406851c3871e0e548e15295a6424a5440b539b8ede4e6c40b54ef89aa0feaa76c6a3243953ae2b383faa9d314fc39054e5898e5376a728564811b21fc2ae40898d021aba001c08d0006022296fd2df24e9535602092dca9a3075c04b80d0a9931a0431686af116e2282a62c3cf01a152a60578258a94721f4451862ca93b2f4c60282d11555456e8ad83951f49526e0d181af01a1525e0eb8186a8eb01041bf546f8c6e035c1404ec18c4a3b02a32c3ed1d8151260eb80d0997f035c67d411986ae0462074ccbf01d1511626a9444a74f073c9d353f5839e4fd2147c589051d50f62c79474a13b132484e49438b2a250aa11c06f0de111d62c98474a843084ca4b52278eba489a74ec5931d3950462839410a7cb0724a1e53ab8ec24f92710c1cb2755064e258819299e3072471044ab895633c25bec4b116f9344e21a8d12a81700ac1b253e78b2a496a9ccc313273110be213842ea78f0bfca2553bd88b251929d9c6e128914b6618a92d8a70b076c9de537383924e12961c351258522c60f388b0902f1dbc40b532f81e20f1291dc5552475380e0088e02a64f01bc2f18226a60314149e352f78d364f9a969c6bd26114b062d685af0eb14a8628a9300a44f12f491342b38d020aca944c22b296548d62b193ef07cd48ae0aa84fca13b0174163940e9e87160c2ea4f2380920df277cc1ad034a0622775c5410a5e108a760c5b506fd3a8602281be9d13075c05681be9ce316840fb4e33839a04ea710c5090ac1249e493858a9c3b071c0e881cd1415382634e9421284535362588d4c9bf321b44274df7897e144c84e4cf1a46a2c7491a84ad19e1187630e858a8ef707843bd856e9be70eac1ed83fa9bd319cc363442f885e111c2228ecd29823aca6f2c1c902ed36de0e481789acb028c053879b010d358e16282c3163935363b394089a133c045838e3299f718dc13f4b7d8ece073c9d9943a88b716740d581b30b82116c67d94d31a9a34246c68f05001203c41e381890b82002478c816f0aae15542ac83b716fa3bc26a6c3cb19f5344e06c8d6499f7116c425859c99d721342054cdd8912518222dc45b0b820f140788cdd197e00442ce8eb319f633aa22dc46d08b500462ce8d130b82004400483cb1ac500462ce80111a25281e27294a91db900466a68df9140e34246fd8b171b6e11b42338e0d1bfe163c31a83cb1ac60edc1e48df71c1217840084db79a12116c6fd4d4d9a1237ec2ce8e971a270e1c6f84d0987161672675c38f1a6533761c3859c940f28042e08cdd084e33ac7668447140e3ada675c427089e11145038f2a99bb337421380f10b3a1d5c0dc81b30ea653046fc8ceb071e350266eca01084e10e42178cdc99f70ff43ab81b903661d4c675c03f05360aec07792fb27aa080a619c1870e46151a503c7450aa6155c3a986c309b5280621383668b3b28042c8859d06ce28042c78f430b2235342ce4a0199d6281c2e083c5186604c45004c339a12344c1ac8db71e8633ec21385c1078a30cc6758a07004a03fc95e88ad0cc21a8c5004db79a2634246a6cceb140e17041e280f10aae1564236847325a604cc6db93251db6154c0d581b30aaa35326dbcceb140e17041e28d091a2611b4969813301e206ac2398553036615546ff8d4d854219d40c58a8e9a2733ac50383950b3934266758a070aa6155c1cb84d925a516762ab85590b3932fe22b94c09867036406b8d091866192c65f4d098aae155406980d9084a30ca675d3fb19d533ee2ab85550c6a18dc61992a1197d33aea0c8df2999f03642178d4c997f155c2ac8cbe962f170458b83c4997f38fc9928de4962f2c5c2cf85a125a6280409a87530b821d1436486a70aa62c742ab940a9867155c2ac8df9264a3b4a58bc7450aa6155c3a985c1299a154c2ab84df0ce61362503c5570ab234e49928d1c9403155c2ac8e5b264a37a22e2c3bf001235742e283cb1b7910066e494bd1b550f161e283cf0801212e1c583871d6d10061e280091aba35b42008d9b077e1d143a9821b0c520a943618da10d463012200cd1307a635e21e2c74d0e8a212c50094d11402212c20083c493d33d2479c87011d41100615284011e923ce438089e88803100437d86ff1a11100679986fd053e3a521e2ca01109600241df874d0e8a06ac0d98401078a36447998243047618a41a58e951c4a0bd46558c7d06820b5c65f44018eae06f43a281ab0aaa33ec3148d9b048608ec1a5825d186632821e2c5570aaa10043148d9b078a090c11d83bd1d3638bc77e8a0703ce0d541af92a128723be47258ec70c5e0b5c2c892c08803154c68084010a0a042c673440188022e4a503cefd09ca3c3a202c405172528066ea884b1bba00246ae83bf0eae1d340de87450356090c11d80991b6e1c9c12e834b0e0218a46558c3d04d229f2425c00907a2344c1e48d788233037431e8d96801300241dd81188de305cc0454119877e046400485c5076e36f232dc45d29810466425800907720edc1df858d160e333c08c8e251c2a0d443788e2128e2387421892c3103e)) (q (ReplayFast.packedGroup 6 0x182c29f92ae89631d9c33f84b129b9581e1358a26ac0b03b421156038a461c82b00c319069157fe1368b3eabfb1d2c3a8830d2b930a0cae482f2abf732ac1368c26abf31a041628da8aa5f00e4a9754e58ed25392afaca5704d629f2af8d5f12bf209d4afa55f1abe229e2afccca304d230d2afbc4c714f157d61368c20abe7149c2128480abe329441358a6499c313346705025a04a0e3c8194cdb8c6e336aaf7c26d186157b61928105030d57ae54382c51505557e0a1955eabd32484162891cabcf1d7465349bd937a0b0c4cb53c38a2a4f0a9bac76d06890e7e9ba839eaa57073ca9555e58ed20d12af1cb6318d60bfc65355e18cea1c92aefd55516450ac608a82b0987309ac61c4da98ed236a2aeec0ad0099576e8bf862922f9433601a80332199545e0ea81c9039e2a1a8c7d18f07220e5c7d4518fa3260e4c7da4cd5a35a463c1ca8fb0961f2c3c25b84cd09863352587d517160a12a45874b4396862d8aaecd2f72819575e2da837aa9e30694a784123815a048c026542599562d9417f8c6c99431d4465051e1963650945734ca1894647841af861c96d32da42848ca0a84b09ac55a540da81a5092aead1e924260e3c7f146b1ab0e1ac2704cae703862d8a255c4ab283e38225a1cb8d04d62d0aae9d1d924420e1c8fa55d18b963fa4ae7d1f10712475a61bc26b186d0116022837ea3a719fc1b591d30921573660084af17e5572e14194132b9306b415d4ce18992130c67055c780360432addc2cb2b75571607b85170ec212fcace54b985a252e2ae1c2d1098a56caab7c4bf0a2655baae0c509028a49a2adfc52728a956f61af945513f1558628a956127c956ee3ae81c3098a03dc32b95b085c307240a1954310060b828f0d1e1094556e6335864ca63b03dc98e492192420b2c4c455b791fa0b2c47953ef86d64fbc2b255b58b5a1762abbc51301ee12fc0e580590abe563c43c81972aed4fbe9f79366a973045c33f84cd039a1da418088c3267e203c42e88b72971548e0e19523068956ce07b81cd0602145c4619523901e204c3db87c32a4556c608a8681290556be0d2849e840f0aec15c8123040d47868f084a0ab5b104424f55ab83460d2aad4c67328a1569e0f4811888a30e242285227839e489a3f7c7990fdd56960a9830f2b470a0c17955a18a82063a989d3130d59567e3a587430a7e1c92acec1c30ac221ec43c87b70f7e548ea91813aab371ee445e85cb0d5d566614a87228baf16b42eb5597a78e0bfc0a193d8ab2b41742b3905eab27172c35646218ce61b1230ec6210c3956463ae86570d55563e28980f70abe56369988138a13f4284314909e83c3078494d558b82a6504aabed57d2a8d56263a58751082219b432655818b9656023e9c7d30501561e1af835b0935561614382baab0721249a05581858a0222abfc52109f155c63a187510cd21b0aa04c1cf099655c4ab3887aa66712fc0e780f726664c425bec4bf022e2df4a04843b29f155f633f885911661aba8f0c41109c11cb628184848d63048425046ad8d621cb435651b99f9647841ca91b8aaf7195c38354fb8ece53eaaafd55f0abd427608a909caaf3073c08a956eaaef1efc6f248458152047442247c58f8a05da171c6d505c54f0e9e19456a9e70b44a79484586d61a244225575822a13249b55573822e4dae3b0936aa6a7115425145318a624d4a45ac8b50d55520ea4186aaaae3132c3b38564aadf4ccc2af556d850649f2ab5c1c30eba1454265870ba7861c2aab4c11d091d559e08a87b7116e04f410e8088a6374c6c2b15565822a045c5d95563839e072c5205561a53a1582aafd29d1b6d53262e594c8aabb1d0c3a886c2aab7068c27e4845908a0f9aaacc3ff091d33fe26484cd19fd540608b9500aaaf045caa39293a52604f2aaac51506024a52aa9c1cf2a71554608a936aaa8f133408b9546aa9f0a0ca09554d822a0acaaa5c36b179955262e584c7039254e29a1c76f2686205aa16c7672859551e1b595458cfe124245ac8ab1169550e3b58564aa83045409d553f8b9654fa8e9c19d07cd3f068e98fc0aa7f131ca9c553d8966334a094d255025154ee34082cb0d5d54e63b594a30ac954de7f286291fcd54063b79500aa6b1daca8055338e021bf48c3553189c2103c26f552f8b560ddaa96c15f02ae108aa95c4cb0ece498e09e92630d5515de0378577044d54a609382bcaa4f134c364502ba06e3d741c7902a8f4f1d9c3d351f79fde476c1c491f68f4f074c26385650f4e0312a55c5ab295554960e388638602230a406c86310194676161939aa1533edc1c7919ca117422c1c790a8a7e305149ed93f0aa47065c0bb5521869a0fea94fd325253e0962760d50f00963b02a8fc4e109be114c251551d8ed24cfaa8dc2d315d142fe85f8fa304223dca85fc21d041e42faa8ccaab17a60b0c5db5517896a130457e515ba2b6462257bcb0d06d62bda99fc1cd267d545601e84a2aa272aac5f384bf17fd54462968720aa17542c5908ce5097e33faa87c04b040d54361fc8bfea4cb1a049328e209b530d146d486aeaa17542c58d84bd1605542e26584c519bd3f3e34092269f833f947e78fc09faf3f5c7f883871f91542602c8fec9c13382467055078eba54163408115252d4e6e0e684c927350afe01f803d057d540e3b381cf09961592a80c4c926d5) (q (ReplayFast.packedGroup 6 0x101ab73c54d0a961bec2198518a65b15342a784370c6a4cb446056e58df61462996d32d080d5b8e2a8854d0bc20e9ab70c07107515b7e92796d8adbb05bcb6c8df90a355b6e0b7851aadb315342a780d908115b5e1d496d5904a21a2b69c1a509395b4631e827ead2f1514b4b56cf8eea0d22b66c5e107594eeeaa193bb09214b3e0f392cea68707549a156cb86761a443ac56c9899a4992a70c1cb00ae5382b63c4cd2a7543de02596c6a1e71a3c3614f81a1e643dc1c78f80ad8f16f41bf56c58d2e12822edc57f0bb54f660a193d926f92dbe1b58b6e8c8f19243238758ad871a4c3ac864909455b063ae92378daa4df491b87068c7f190431f8758ad7f1b4c2858702ad7b04140594e6586023792731ce651cc606fa345c68d0d16162ab5dc6070b154ac63bc92b0ad7345c48c0843722a91b0634784d10d815ade925926b0755551608b84b92a894fce0e593f2aa6b0174a9a54438ed6510ab5ac5ff2746000ab59c68f09415ac6b548ba5148609a45e945ed8bda0ed2b57c37b2bae5ab62dc8758ad574b042ea56a9ad5209d41358a32ad532e6c1368a38ad4f4f3c12f86252bad5a9601080b3007e097ab51cbd5148a5a8613a8c04a4230d741ac83d8a40b481491084e52421474e3a882bc90bf217c42491d2ad3f190c20e569d8b021752b4dc5b10ba95a663098888ace359c48ee40458b020112336c48508fa19b4212569786565a563058728abdb069c0d780952bda513ab49c6750a7e1ca2b48c6712d1f0c9c394445b81e24c7a081c45b077d03f6081800501f95a362d885d8ad172c9c59b826b16595a2617e8b2a95930b341608ac898cb2d6c63282ff1911578e5968bd705fe2ef25c9c2fd17252d5e5ab95e2ad0f1dac3b08caaac632d8cb0fcca70a1e3272b07ccf51a02143c5c655e79806143c59a55adac7a587a863c20d0436431aa10c025284149ee2c9927a9d3b00a474e41938a0a064aacfc1832c8d56163b395e6aadf072cb07554d8d2656b29ffc77527fd54a634a9584aa2b0b2caa653678c364d9a298c6df0a61543e34d9528a76316f4a87448b8aa2122a6b2c06d1ac90f962a883e486e30d4c1b84d9783d2365a1d9d3df07652c3e08a93b08cd70c9cada96312802567c3a587430ea2500c335860b0e4619d41b3956f00ce0afc02088c90d622c3c940466bac62567cb4083270e961d0c3a8860b0e461c9c33586752ca2148c26e842300ce3b0602095148b6f16dc7605685859a0b3c58256838ece158286ac20d04364352ac6c1cf2b195a0600b8066acff00640335627ac4e4b32b3ec04100cd59ee8e79095088a10ac84d553daa7a337a646cc8f16ba142464656798b9e54e227ec1ad09f959de1b285192ceb21b440e567397322c9c17d8b9aace3484421c90aa9857098c1388c2aacdf0b3c58e559f87f2567ab36c0af01a159ae8be8211217959a62db8204ac1708acb055667822e3112a9ed53d160659962538b0caa7b12fca9e566398920b1c573566198960b1c574563dac7a098c1388c34a59f179c96788b0ab3f56d4193940101321d2c3a187512c62567c30587232ade19d41b38ce129e20aec46486cb8d9645f2acfd5b52c620c9cacf539f97364e7c5e4565f97560bec594561fac3e2f42b2ecaab153e09ac54c531585064c52b2dc4ad17dd528e3b594a30ac55966b1c8bd2acaf17842f190e6ab3303dca91556f8e961d0c14d9598a31f072407b956e99ab463c66a559f89c219d4acf565580ba04f2b29cf55070e3d6a8fcc395071247e2b28c6750ce21382a3bc07728ed3f8622484311fc14aae18e92aaa54700e4951564f973e2f2c1358be6ac9b4154832843720b5592e22c8d82ac935924227843922f159268ae843b22a5591e22f8d82ac8b2274b21c6350cc55906574963f84ce2ac2b1ecca32c77099c610563997860bec59b561f97fe09ac5d14977ac3e58e44dd826712ed58e613882631305587e4b5894f04d62562b02ce5f09bd57ae5e88b3505f62f02ae6d5cd096a131c5f755e9abd2131c2648aacabd32aa42668c00a9d3192cb024e098cea53a263dcc7b1c11557e0e4955ea6a713849a984deab730b2cad84b51ab722d42704d5171c1156e616895ea9ac7358cb0f82d1159126f649089bc9bcb05142848de4a83f1d2c3a895b899c3507c6708b0109822c72490d5e905a22482b1bc0e3021958d61c490289bef03dc6fb56338266414ab18c7430ea258be33886c2ac5b19c4362562b88d6138263dd517039a071c5484b5798f60bf41808b5698f731ec17d8b90ac53138420984de85eb08ac0a9831305e91f1636a81430f89589e193822b05164c52b12c6d3028a143c27447c58f8a1c225a8cb5105862a52b11c0e50c99588633592cc90074dcc401937cac3f358c62e5223894a488a4dec9bd125d58367d380c3203157eeb0682752bf5587632b84bd0a224f8a710c4cd1c41586e0a293f4ac3300e40fc5617a7a621dab0ac10b031d584e08595a0a69b145c9a652878eba132c943482d80b2172c33f8117105958462a7867f252d297e078813a945328a451582ff14bd579e3b495e6a4471ac4a064a2985fa0c04514521da43a159c9114c2984da30a2af0c74b0e8614d4af0560f839a070c515560dabf609a461e560b861a0bd25b0c50716c158260ea8564abeb57d453552af8642182c95754dd8642) (ReplayFast.packedGroup 6 0x155c9d04a95952a2c765758b2115b709c45564a95964a3c2458e876126fe2b6c799887710f21fec3df88ab1d462a5428a82ff02864df4a2b8db7044217dc03f831904913cce7848b1d1e663a8c54a4f33a6e62c9278cc40f2b7d3c261fc8a21164209d41a68aea9deb1fec28a86d502864df417f945928ae49bc9f286830d0e313276fca2104ea4ffc5754edb8c6a0364a394ec9861a4a22761c333022a1f2a75ec6550bf61c0a754c1ad05e51f5637087730faa0c5c1e88726960b0c647548b051d771de41a44ea986323aa49568b009d532a8c34e9435142e156c03484e119c2016c2e885dd1fc93a8e0ec831f068d39ee33886c69cab1a443644e478992159220ec4ed083938e6b24964c9c2353a472f4dff864a5c0a6dcc0dd2da104a609481be9aeb16542c88597244934be167951a9a1f2c841668ca89817478c8de4b49a5ee4ec4a874b2b8d220aea3efc285056d07be0f7877e83db03e419c833b165607b45a441f181f20ce419d833d03e238446ff87df1aea05ac71c8243181639ea3efc0f91b7207c47088e471d8637fc99387df107e03e4a558ea31caa3aa40f88e111c8e3b0c6ff932724a622442f1946b1d7a38940f88e111c8e3b0c6ff93270fc61e84a44807f1a5e343c74ac0c3010d39560f88e111c8e3b0c6ff932724a622443f1878f0f4201fc2f183ab28d60f6c75e94d51a5e343c96b41f19c8e3b0c3a78747067a08ec0f88e55047239ec74a82a51d921c8c37e8ba89d2b0be419c81a903620cf419b81872ce5395607c8db9841a39520f8c0f906760cdc0f8826304ce07b462541f19c8e3b0c11d8d7529121d3c3a3833703e209b413482391cf63a5444c87a11d5e36e4152946d1d913abe014816d01153a567238ec304760cf419c947b1d52178411c8e7b035206c419b888f0bfe3b2437682a5030e578a0f8ce471d8608ec6ba82391cf63a540f88e389d2b0ce419d8d1905360a647578ec91d3a36e20f8ce95047239ec19e833928f63aa47238ec30bc20d5407c81e50e9e1d1c19d8ebb054a3b2439186370dfa4a2c0f88bba9d7739ec19e833928f63aa47238ec3047635d4a4485e106aa03e40f281a903620cec19b8db9030e00a406b816d24961e6c3d1877f113607bc2fe826b16953a5611c8e7b047635d47238ec3035206c419b85931d920a946dc81871caa05b41a08b2c9c8f391c17c81a903620cf419b823d048e38446ff8d751d2a38e414c8db9030e05b459f83411ca93a5607c833906760cf4605c2d718160aac72a4e6b817a018a723c2451cf538961f494d49bff03e41268e109bab07340e88a1c908b186c4224d91ad761c8a6a5c1e700de1dfa2cec59d1d76352c76d8dff1dea2c1c1de8e251b2201bc1dd8f330b2a4b0c2f18e47103a375444a82a5053e180479c86fd1d2937fe2ce8ebb1db6352c2a985571bfe36440388e471baa0a9479c8e6b0b2e5c4ca05881f113a198434e86a509be3c62723cedb23de3b7c79c85972e2649d440c8823103e1fa43d9889d01fe0404330816d1d2a0a547238e6b059633ea76fd1ef05423a540b681010f5a1e740454edb884e51c479c82a52982375421c8f089bff167475d97150aa6156406583fa9a97167475d80270056352ca2d8d908b3b1d142a985570ea60f2c1db83c91b223bd4799835500e217842ce83bf1bfe00a46ea9717247e3c64714c6c5281937fe1b384272e323b6c7148f3929a6517c23c8f091e3237548f78edf1bfe19cc9844edf8912079401c801310aa5c6c2054e29ae323b6c2c99713162e37fc2d592a323de3754a1c8f0901ba3b7a58bc5b30bb116761e48f33076e3bd42f083cb1b2201c41aa85c1162e16341e291ef005216746a593fb1db638a479c9713254650646ff52a383ca4a8a714d3fb1db6517c1c58f188b3b0f2c6c885c1078a00a48f783c91e66163458b83b71dea178403883550aae15542ac8e29071e3b6c2ce81e506f60df40098581002e1f3c21297131e123ce4b8dc63d0536391ab8cc5570ab25bfab8ad7151a955c5e9df8dd4a8e3110c22784371e323754a388f089c53155c2ac8033006a38a2b8ac5570ab20e541c483bf2dfe3b6a8f7c0d901ae47bab89c6370c6a47be7238b191e111c2e3b0870aa3c747bc21b91e2ae23036421d970f8c6a1032826d70f20a210dc826570f889e10e489a5243a486089ab86d3b1017643dab85c51503924f8ab84c15503b614940c557078d1e126a333c6670b155c1619e86230eb15c0e0eb809503195c0614b927cadff16c41bd415d8c86118433b415982ba0562b7ece931cfa112c6da56fb85420a6c17953dba7b61c1aaf2c1dd068d2b1eaf282d1058a2b1aaf2cae50596311a9bdc70726f65792915c6410c8648aab7cc15f0dd20bcab7bc89125054f5e28b93d726995bd6a2f8ec482b3056401056f396265b2616596c8ade314cc65853b7a76e0d129b2c15f26c91b9e29684f88dc71b8c373858aaddf15442a6854b1986133c65846938b5e1a4c2c556ed88c60d9ab75c4491e2d4ef6b70816f107a21bc28d4ecf89263b3a429c8531159382e6c293bd1af634442c08e0a875f15442a680770bce0eba705ce0b1b155ba6b7196d52dc95b9e00b810cadc315442a696e0a77b36146ad8d7b277a362a97ac45f25e95b962a6854b2dc9101e2a6854f0c6a101a6fcc54d0a9e18d421996e71bf2))))) (q (q (q (ReplayFast.packedGroup 6 0x75417e9410a84b501c49253a986b60d7405080a32751503e95689aea80f0d6c1af8115022e4ee29f8c09b27e11cae05d872aa7e306340ec81d7135e241413a89dea7cb0d641ae83d9279b17dca0853b9931a397c4ea53a9938a1cac4bd53a1a0d641c4272906ca717195c26295b0a713076418d818a8ff3073c94387f92a294de6b86825ca5af0b4c1678aeca5474a8c60084c117c94a8e26384bb17d14a4e17e961ca5132f046018b3526fa4e243ff522584ea2f4238dc53f090513ce3ac84f324491c4e38d87130eb149461418b2aa48f0fd487b52258c8e108a8ded1bd17fd484e3b585cb098e0e7a8f7c2fd28ad47ae28a81c926ad478e5cd936717910ece29383b2a37b29041368ba28bd317a42f587589e73132c08a82cb281d3cceaaa8a249e4f2a641368a0c9c3f387c139827114293c7e304858a9e3729f41378caa94c709c45314f1584de328a2f7d2cd0b1617bc12e4f09864a063a720ce4115553c0e5bb8c9119be55546734df797fe2f9c5558df7166d31f639f864c9727132caaa4b59a84a2e4c5ac830118f92e4e17d8b92846b08d430f93489ddb28c41348b449dbf03b49384ed5834e1d0c12e4e8d897e33ba720ca1f04de2ba270fca0d153e09d45554dcb8ea21d0c3644db3a9da48626c4d6a31b1209cc1388a689b1329ec1378ca89ad729d45f3826f1921357e13982751795350e59a8b39099629fa685cba704da2912631d153085a4572620d083087e41fa005c24d0bc639c4005822698574b0c01593cc960b1a3c24f4ae1985630741338c908de316143784adb918e2b6c132826314cd2b6e529826f18450a0631b8280950757cc2424a6b8e8256ba4a1ca39058a28d243acb0515c108a616b8db3045118669d89239267249f499244b98972045c949954489cf02bc12f448f87461a2430c848f06d2139c1f8860d111107d6369814503e91fb60e485090ac51f869c595428e9f550c43d882f280d1bc611792608b530a6c93e45a5853e09221b8c3e921ed0cee10492db00860972196c3e906fd0b7e16584cd299109ee0a182ff02f1089628793f083eb072428492a7277213a20f7c1ef148e09d45eb41f1a42618a490a41ef84e209cc53541ed849a4c9a0dbc47306cd00de01b827b1c8100de01b81f101f206dc3a781bb0e8e06a40d8833b0eaa0cdc0f68e8d03de0a947938e630d8a0aac11283d31e3e1c8c37e81f4844b03e40d481b1036e06ec0f78e6305561d543a382a50d8a3c9c0f68e8d0e9e0cec19b8f150e4a1bfc0facc63189e0b4456741ef83da3a3407c81e50e9e0ce43a381a903620cec19e8dcb01ae07d478a818b02e2089470f947b047a08ec7768f1f0e4e36241aa80710e0200a40f98b53168e07bc3cd422581f20ce419e822483eb00dc0f883d503e9089616b824d167907d66e581ed1d1a36240b681a90362061c07c81b7067206ec19d83371cc60aac5418b4b059a597a0f9c0710de107b60db81bb0e8e06a40d8833b0eaa0cdc1508224806f00dc78f824504f639040fa8dcb03e601fc01b8f1f047a387c19c81a903620cf4746818702da0b5c0f68b3c84f706dc0dd8747035206c419d8755066e0a6c112ce630d8a23220fac0371e3e08f470f829f1d1a06dc0dd81a9036235ac73141f3806e3c7c1238d88828f1124a054037806e3c9c0a3829b1c81051e01b8f27028e387c0f987e10fda0a8474682d701f206dc0dd81a903620a946e58e6301ae0aac13d41f3828e387c01b8f2703e60a8474641f38bc603e416b824d0449051e01b8f27035206c40a381f503e608ec152818683eb00ac11d8d8883e700dc79382a5028e3a3419e833928f63bb46e580d7047617841a880f903ca3624038816d01161e6c3cf87a3104a1dfc3d7889b075a00bc019810127ce250c2718d43084e1bb478a854703070fe40314147806e0a847934037806e10dc7818d5f1c82113c6e584491e2a193c2fb80f9036e1d3c0dd8747035206c414f87231d1a051c6c4823b0306387c16b8e63055631020a3c037089e372c21b8f03053e3a3437e8d5f1c8216540a38eed28fa387c6d6924723d5051e01b844f1b9610dc781829f1d1a00ac37e874f0bee1d1c32787231abe390431b859506a203e40f281b7037606a40d8833b0bc201c49f387e7251622641ed85990b561e847318ed528ea021c1558d4300b22b3a01bc59506a20ce419e80371c3e51ec77685e10476362401592c300e22064411881f104a1ecc44e83ad07560f6c0a38dcb109a178407c81e51a160cb40b58e411abe3c0c31a80d90816590c2738371110a198407f867f2a8a1bdc2d2947882d71fa40f2863701ae22143bf81f519f5051e07c81e51a160cb414c8e410c6e22142d585a10b52169476a8f1b29aa350c019801301ba051c33086630eba1bbc37d9379111900de56d85e30b2a342c07c832d1b9605ac961803703e639020b5cdcb0bc616541b08d0b01f20cb40b58e4124ea00de06b8637005a0d440f288191046207c3f488850f6600dc44e8cfb0502169443a80ff0cc2198c0a182df0386541a56dc59501f23b7c1b2824d24a2494c4488ada9dbf207444a8adb8bc6223c14f8e8c83e7178c2ca836106a203e40f282991abe05ac6e58f03005601bc96180d90c6a20643bf9253110a07cc9934a9596422a5476f8f0916422a549d48adb15d53c261938a949b6f) (ReplayFast.packedGroup 6 0x252ab9fc4c3094a546c260892eae7b130c493573b8b12161c2c19736ae73150429f894cae6f13244935735896e24aab99c61313995cc64f084cd12495cbe36987630e0d5cb61a688daae5713344f0572983661d62b93d72511b152562cb86371b721fc44579494ae4b1a4415c572185565c846dc572383c225eab90c7eb107e26eab8fc029049d5916b228896ae3759fcb0c520b86b20d6c1af8c0b070e482c21b921aae1b018cb0c567b8ef24a92b24c7612b8158b63b09560ac330d6c1ac8fc12c2f160c2ec54ed92be0dac4ad4ea985060ae415b87491d514f363098611139e4e1ea3989848eeb0d741af873f0eea13e44fc52fb8e921cfc36252a78ee258b24e1c4e51c0926ee2d59618936b0d641af909523aa26ce8518439241926b63a487229337397c4f649899332397c4f7493ba86a236a480c333066a25c2474c4a52cf5236e4bb81e191b607844809435138626cc4cd86d51276050c97d89bb0ebe51cc4d686110aa223a4125834f07f226d40e48515254e4c6c43b88790ff651643df88ab278e19e413d8ef501ae00a44c48d6527a526ce0f0890111b650d497d89c312760d7c1ae9365136608ac18683f9013226d412481c927994bee0f0890111b650d44e1893b015e0be417f899b26ba08ac12c874b05e20a0c97d49b1ab7e59244a648db83c2500430581e107f2236a291c523282926be26c8f450945236e480893b136a07240f080af06b20d6c1ae835f266a266c04c83d90a0653b4296853f10ee26cc4d7886111b626c43358e5f25f6097a99ac66b26b924060f0809503ae59fcb36430b8cd64d220f0c90103c24cd41858ea3270d4fd67518936a66b24040f0830b0a065c6cb0b933526fe51cc1ad835f069a5c344e889ab133227fc05183310286397c4f78a050ed64fd2b86d70d069a0c64b8f896504e627eab8fc2ff0daa07148f59373100617dc43c82210f7e092403f827aae1b4dfca2bc95304e6269a99ad61726fe0c2c0e2850328e60d741af8333022a0c641a6933528ae26744d2855101464dcc43b8791028205144d185010e7e5802a2bc11506660714281947302860bfca2b89cb0ec25c3493480bf2ac15c3626584bf0966273c4e2970d138d515e17f8143022a0ccc0e2855101463b0c3c881a111a21ef4400827b26fa01fc11082490bee515c3af876113f54cd60e289d1135627fc2a880a302863b0c44193351409585e18594732c2e028c4915617a8e65c849bf830b038a140cb8f8931123a247c36a82ff02860c641a68349125624b43a0961726695c7ea39972126fe5c7c0a1891eae431544491571fae3e220c498834d26e624aab8fc333038a1f2c087811d0b12161c2c1835b06be249c25187412c015c764949365123d5c6e9ff8900ae2f0d6c1af8115022e56de4c9957d9cbe279a185c30b069a242a185c30b121953260d3929886170c2cb39890e86171dac2818ea311ea0724a3989030ac621fc308855106b60d7c9bf88ff06620c2c908c88d0d0219fc190c8fd1cbe241a185c35d06be1b3436a86d9122224243ba83212b561402159c767098e15720f0c901242251cc481890d00320d6c0f0890f1e861d942e582b3120a0fec3bd84cf094a241c479806306d655f47e9821911f10ace48685cb120618442a8835b06be13048f8836b120e397c47e86810666172c3b2801906b20d6c1ae835f2b6e23cc03194c92d8e0454ae888b30fe6222415986cd0de609e427c89110616242436c88fea3e30d641ad835f23e2470421891e683c351cc0f083faa42324047519210ae2b5c544fe876b14055c563b2876713f55c4e50289d1141224c441689eeae1b1344a8d56d186b20d7c085847cad7728144d589d113f2282449889990c221d94198814d0aa2028c36c81cb2a094846480947324220feab24d64913fd5a8e1ac835f2be719cc23d5211abe64842b39c7792c01597e49b8e5f128157ce12192aca42348449c3c93304e62522908d5f3242217dc9c3896f26fe254c4b582ff0daa4a841a68964a70f57cc9bf8319255a09cc1a78a0511de269c9c389faac9b068c39f834aac9314244fc55f3863a51cc95683faa82b0d741af9414a5cb0bdc9b9430b8eea0c2cad592e4ab7f56fc287851513e156fe4a38507128956c6ad885170a2a2762ad8c93f0a22251a7eecfdd127d56be1158248aa371a3cac355078216120aa76c50326e6157c4e184bb0a7e26ba4acc67508f5240648089588a4b14949f84901937609cc480548985fe515aa3ec4e51fbd1b9e1ae835f0dbe1b9aa3cc52f27e151ce312835b06ba02ec1f851cb86b20d7c8f291cb087641fa8f2c35b06be51cc1c391e50872421aa39d20f08724292904d20923a210dc90b546d8976130c495540f81360f627eec91700320d6447a806300b23da47ee8fc308723daa7eec43508623d927b4c35906be3da47ee844b1f7d4fc60aa93dea7cb0d641ad91d7a3ae3f0c8dfc38f237d46668cc83891f654ae649f92b913b24f941fc8904a7cb4ae44ec89df04ea503a95cd3f102aa275c2a68153133e0cc40d7814128da24140e993a927ca26bc19189e30a0e24944ef940725724cd2a38c35b06ba183430883f113894f969f8809b242205544eb8153133e4f9430589e2a7cb075417e93e4a8db026c9f8815513ae054c4cf835906ba0f642fb860b13c650e4a1a89aea873)) (q (ReplayFast.packedGroup 6 0x94e1ac835f126e052e08585410905052631c86510d5500c63fa8429039e0d641ad835f006204ec08a89370216035683d8389210900c621481cf0ec2152c213834f06b20d7c07880250906140c2b08877110600c406a81010f521fa40a485c9029a052c0fb88e700aa1dfa0fbc6812a2a0a043554149869e0d741af93650a5624e447189370292535ca14403190c2140c012842708520d741af93170b924d94295893920da24dca2c86af2a2a3b0ca1482530b36035c018821703ee040495e87d68b9310a41ac835b06be2644a9d838f072a46ea245c48b2e7210a449881cf14121d9c24585030ac221ec45b87f50f6e0464213835906b60d7c3ba80f101e64c1443184871cbe266416595151e725b1c2e487030c6e0e3c1ca8663237633ac45348638ab6137a3bac429039e1d9c281856110f61edc0b3813b05a625ba245c93102ce28240e781190ab610a41ac835b06be11ec24180f12a0621ec3db813b059658144cc416786b60d7c08b8115131104663278119126228240b3950310f622dc38182d11d46236a0b3c119141224c4327894d09161d9c0e7854b08520d6c1af816703c2236c4c3833510c622f438182cb1332397c4f781172a0621dc3ba95c1013a0284054891113a248cca024775866a27e43ba93df280a050448880a10f21218e43f95028e071d9c214835b06be1c0a0b3c767039e10a41ad835f05a2059c381c6ab1a9a1036340898882cf10a445e88bf10fe205467883452b7a0bec4d541198c9e10a43b08db1091604640f08167081a245c83682d10d5622f443f9608881b10a41ae835f0602555428a85a305a21b3436984f91251059e1ae835f12960c0428a85a30d9a1b4c27c89f6823304646d8848b0ec2193c2ad842906ba0d7c82784f91362059c46d9517264221ec43c8883116e22ac40a840d129627dc180972e881b10a4206891720da0b44355440d8602218cb9782d11251059e1af835d09f2109c3b0864f0a9610a420682f92c021d040b3892f1252245c48d892d0da633c417f83350c2621dc444867f0d02268448e416785f20d7c1ae84f906b21d842a58429039e158443b8879115624d417f8167129227dc4c28a030da609b4381890f0bee02641ec49498852073c2b0887b116e1d044a48d4d0d5a1aac34089a1211f172c4ca49a186b60d7c72f95c9134125f61ad835f12e2397c4be49498e820b2c096894912e657244b849498e8210a419a9269013a02a4919899d2b92262a49ac94b126a25144a4906d066a1b4cb4c504f8c9e156c366873f209e4f7c4d885a3211e245c180960111b5423e32786cd0b460be439f87610a9610a40e7856110ee423c180834911b5425e1ad835f12be397c4a8508f8d9a252c49a833520da22243098948a0db0d6c1af867f0d02597a827c74b0d9a1d243b0854b06b60d741af8141035a06bc25183f1209e145448b894b126a250449e81cf066a045c33f86cea09f0d6c3a4835f035a128c0d1873f0d9a193c21485a32092236c990830110f6245c4a58941116e0b446a6504985f20d2a707c2ef2c9a0bc2367c61b1c1d10361ac835d06be168c36686d50da61b3c27c89a313ee251449483072ad603cc8c891a1234a53642064db1823215046d84dd182a64e226d8c0f10c75046624581190fbb042c31dc09b1e11169e4f28e5f1321122e21484692e350466327855b084e0d7c260847102320be414b848b1362425c82780dd0b461b4ca50863a8b4710a4b8593e3039e245a245c76108520d6c1ae835f27be13e40d687490d9a128c15d970b128224dc48b894b022e19fc16581cf290504663b0855b06b60d741af811920d641a46d8906d20e21454adf891727be13e40e78141035a06bc3a486cd0e96128c1f88941091624f208cc7610c9e156c2a5842906b20d6c1ae835f2b0e26c484b907f211e421c3ee82d50b46245c4a281cf0da6158443b88791156046438145a386b6421c1ae908f06b241fc1af90970ec2193c2a584290392158443d887710f222dc45581190e061cc436989f7070e1aa208ccdd10dea17842ca829b209e07a408c85a30b4e22223eec3590ab626c483f87610c9e10a400e85872d46247c49c89a3039e05141808cf103c221e411b87bf115641240ba87dd2ea95a8e2ad89b1003a161c17e81e1046e412416b829b209d561e1ae835f26ca4f7c27c81a30e7e5a8c17e9586ad4724e418095878696236a260d71b08530d6c1af84a5098210a4ac3849d0e8206942b79742aa371ddc2b74429898212942c485870b06546cb51892713ce10a4a2696d113da13144ea4429898212941ac835f085211ec152847c88535a8c4a085870b06162449384c1003e0d641af89d5021a03dc914907f085241eab51c4c1094a5cacb519746ae5712dc25a892eaa3716242c38583095e5cda631cc63088610ac8bc44c1898212bc260972b2e7551b605883f089831304299972b2e6a279a260d46d2e9212942c485870b061304a8d973d13a91306b9884c12e5627b2a36d46d13b15d5638197538daa1b4c4d15751865e0cd40f08980ae9f27c49b289a4ae9b1844309974b939651cc4c057498a665d1e25b84a912495caeb959742ae7f1844a51572bae5614ccb9f8924ae571294a8d85332e7e5caaba2c0a312095d0e252951b2e86132426689fcae871294a8d892b098e24baba0c9e10a6e) (q (ReplayFast.packedGroup 6 0x18cb0c84cf0106094c1ac835f0a4a042c29b81990906046422d81cb07e6240a22dc3f312450a06214801900c65864267808300ea094c213835906be5d04497894b121e042c0e581190905094e3af875d14050466292819906b60d7424781af023218341f889cd1246240c4e389cf0c26172c02c897924ae0b440f041198a4a0a04245845b0332193c214825309d204646a8852b0b962432295c0a10a5651cc0f08275139914ae2e5898289d3243c4e780a1270d094e2928281091e0504245845b04a60c940c7807f023224bc4f6890f022e01643c880c58f4a031208cc01900c63d0c2c485870b060d7433f8927120e27ac0a48118891f076c585448b865e0cc419a81e111b637444b9445b8a9e15344f2428188521b3436a86d32ea65694018890913e627dc4c885cb05964992129c5250332076c5858141252e0fcc4918117138d066600c80631e86044e1ac835b06be044c0a4836b0332088c1408059121a094c487428186b20d6c1af892f125a094e2e595d109ca479a111c35b06be3f442728fcc833310a448489f3125220b44fb41498b12161c1ac858306b60d7c49389ed120e27ac4f280590b9651f4ae841138b12161c2c1835d02260dac49389ed120e27ac08cc0590b963f6a089c35906b60d748dc40a780b2072c214955705a25cb203ac01300ea27fc041c42907f224441f984c1099e5c4a03ac01300ea24ac4fe81131216029c4c083f5139602a430d8082814f044c3ae81c32e2e23b4214834f06b60d741af947303c2272c18082d1017e1544407881310161edc3e188331c6603cc07a89fb2e9a020c0cc80a70f3604644f893650a4e13e44d293df0e9251640d684a30cfe279a08cc50f114a492c0bc41138102020cba689fa817f0b44a9240838eba070cb8b975106b60d741af808313e2149c9ef84f9028206b43a486cd094658444f340838eba070cb8b975106b60d7c2a686d3028a0684a82888d132619fcabe408181460284ba540758982133c1fc972d00ea0204a5c892d04ea23ca040c90f04ea280a03ac90704ea27aa018c35d06be5c72009c081091600c408c801300ea078446d84290a2a1d840e4856110ee1fec0b1854b069e020c4fb88eb12fe0cd405f80f101ea044cba989a305fe4f1c9be81430b4618dc1118b0f06321e44af280a11211044e183811313221fe413c82a682270c1c14182a6817f10a428a87610392158443d87b706b60d7c05f813b29c604542d340bf85a6258204fc2ff2399020e21485150ec207242b088790f7e0d641ae835f0a4e120c9ef84f901e205040d1873f209205da03ac4290a2a1d840e4856110f21efc1ac835d06be555416889f726ca149c4d4845b0905004e21485150ec207242b08879115621dc430834f0da60514452808301e603d400988db065e0c04aaa95610e120b44478814b1aca02fcb5b401386320cfc0f0808301e203d407985150da610a43b081c90ac221dc430814509d2229443d885d0a96109c1a78253050205244808113013a067403a80a10146027c472897112f2004c3fc848f10aa51820a4c4290a2a1d840e4856110ee1fec153827905064f1ca2b4113839210a428a87610ac2220c2a58ec301ea03cc43d88b7084e0d3c48088e724d2045c089812d0256052420588550f4e01c40094281867e078414095e511f50a0607984290a2a1d840e4856110ee1fec43d88b71106152c1ad835f066a0a049348ec3021e045c0968149081621543f88db9278e0c8495287410e7e128c4d0898e86eb0d6c1af898b1cbe271a190c35b06be0c82140c0a9013a579448192332c01094e19f81e1130a0cd40a580a90142273c1fa890e829710a40e485611106152c1ad835f24d23b0c08b899b132d020e21485150ec207242b088790f7e39946f281e111b60be404189852bca046e487826d1405020e21485150ec207242b088790f7e379417c8e6511b60784369887b0f6e020c08d814b022a0b2c09d414b92e209b44ca411b8ec214540a284290392158443c87bf1cca07846f286d311b60be4041817510f61edc1ad835f0552397c08d8117018604e208dc9eb04da25f2041c0832bca2432041c4290ec2158443f854b06b60d7caf288fb066a184c90840818852122c01885150ec207242b088790f7e21dc4308119084e24bc04189290da60514452808109d223cc08d8e651bca236c17c95e4823724bc08d83011275046e21487610392558401480710235020e1ac835d06be4d94293891f09060bfc0a180f102ed020621485150ec207242b088790f7e21dc43086d3028a229427482530106020408d8e650295046e47084290a2a1d840e4856110f222ac0b1834f01b205b407f85a30e1249bc3d487ad0ca2178442688850efe2254205867d02360dd49dd928484a710a43b093450602052e0f0891b04da24b2018c11906b20d7c018814b122d00c608c835906be00c40a5894a806300c43db887b2a0500c6245811900620d6c1af8e5f0ab607de21484df2e3500c601882cb27ea26f2018c1cf0ec210a41ac835f03ee120c281856110f622dc0188f390a8224da0fbc42901e2042c09d8115126d00c60e787610a9610a41a7835906be1fd4018814904a6045434095152a7650a409d86ab03d2035c2c782170b4200cc078802524e6120c3d485030fa21fa444285611ce207dc43b861528b1) (ReplayFast.packedGroup 6 0x7c1ac835f0cae1c1c4688815021a46a418c88db11b254921a7c6e706620204009814907ca153436c814d06ea0fe41d2834f07c224144ef81c501461d943089425252d0d3e0a483e506ea0cc436c83f9074a14e4376850d1e86058c009801f06b20d3c08680f723ca41fa1d2c3a5091f004c214801909ba5c321d2c14906620f9436c83751e8614e40a6854d0dda020400c835b06be397c031834f0a52123c1d288f48a530204009890513be2634274c7650b965b22247c0a30396016422d8995022a0b2c3e38e2088b70d641ad835f0b9657447e284311fbd0e961ac835d0c16503a1a7cf430a9a02040098429069e2494496811911c223cc3b286110e7a028c2e58847114647c46a893510c5a0db432c8653074a4a2a1bac14907f2116c1f98081002624f4481944709ba248c4e684870eca172cb64837488b70f940a48081002600641ac835b08b627142868539139a3d0c03195d088b70fcc0a4440d8ed20b44acc43e18102004c1ad835f07c10f9604089f30eca004c4eb814906b60d7c1fc853907e624247a189c90b9647c41b589e51cbe2644b64892886430cc4214832087c319fc34093b88643222443b855c85671b642a683310102004c48281930a0a0c8434083e1111221dc15943e18c22184c481947311f5088e308861b1305060e1ad835f0cfe1a042d340818102052600984290291052e214855c82931384b8d411380261382040c01313c216247a180810cee282408989f70a4a252c28b8521003e0d641ad95d3021a472a089c08114121624009867713c200641ac835f0a1624bc08983f900c654244874113885200642b381832c3102061f989cf0a72148c7a18a03279a00641ad835f07f2020403189971cbe044a040c92f00320d641ad83f9121e018c02c808102373f0c7e883871fd102061fc890f0396028c08a83330a4627dc2a6801313c210a4286894b0faa26a40a683e50f2213943da936d1ed1004e040801303c2116a009c0810296243c49780130a5227dc1978223081a0f844fe876f091e273c051811b130a4b640a4894a891f0204a39845b930a046e040814b02350f86009822327661032111c0810296243c11189cf28e609a44c242238102052c48780a30446116c4fe42238102052c487892f002614a44fb801906b60d743b9853507c227b4031805906d6088c7e5445b865e0cfc040892f002614a44fb842906b60d7c3b794ff137a397c24789ed2c36252a0a5c081140602040a5898503c209c44b6440d867e0204009848f25fd0c7633584e682970204009940111b609ac5014149828a14240a5408182920204009831d11b610341fd92ab06b60d740d281a719420fc2206c615063b10341ad835f0292397c040831d067e26f41ad835f1cbe1d9c21483592c1221ec45b845b0c9e120c07884e9123a560449644e983aa0d6c1af8e5f0ece10a4a7c810f022a128c847867929c9116e21486ab0d5a1a048474403839e53e20a4c08100260d641af84df0a7e2562040c5870b06020400985890ee614d41f0892713d6172c0a480190305052600987730a6a0f847a1852907f20d74483814900b23f6a1f0c35b06be133cb69856e863b0204009842906b60d7c03a89e71cbe264c49582cb2e2a27ec24789472b3624ac0e1835b06be397c4c98115002610a41ac813b01e219d438d428186b60d74a364081890e004c33a808100260d641af853f09be11ea040c4870102004c29a845a810313a4009852908520d641af81170cea02044a281c305021ed443b83e1090603c418e813a87c314a421485030a6a5a0c4f8428190b20a0218ec2d10a550a060098529010219d408b8487050217244f842818a52551c1f989c88103004c33a811709d219fc2a7842906b60d74381831d08060a04295832f0ed20b44a8e813d09720be43da87b70fe602043b985352bc21c9436686e1111614dc3c8809d07c20fc44ce82fb127914de0a285368103251cba8890b028a02043c84403863a004c31c8615022e19fc2a786ed084e10a41a7832f0ed2073409e92630972495c3da87b70b1e167c42c943b0806590c44e85cb070e1794477857c8bcb0d641ae86d7111617948a8431d8e0619fc00984290e121ed43dc8859117a551418e86390c2a1da4a5b431d90b25514214867f063a1da416894b68e131c0c00981170eea1c2418ec1e111b60c74956890b130209b44fd47098cea10a41ac835f05a21c223bac429002619d408b835906be18e430a87099c6603c438d46158c2a004a381c0130cea045c243855b0b93137c2e4463985a21856a0088da8b93073c214835906be5864982847b009e03c428181390b374cc4b4145378282053449c94132a9e09e4a8a89368a574ffc46d45298a525052274c013091f150c1ac835f0cea541a245c1d7012a59b222dd41500320fe40318f430226116a206c53f00250a060e181cb11e9094e1ad835f0cfe10320ccc35d06be2224a2c86d32e9d04662c485870b060d6c1af867f0d02249c72f891c814f186c9f7408380ea5d44214974d0b96354203ac35b06be19fc34095b68027004c0418075128e042c4fd974d13fe27f43ae975108520d641ad835f0b961504b6893f10906137c4f8864f1cbe15343698d510d02264a041c3f900ea10a400c80632c32133c1408083122e23d44a080a707e624f2041c4290032)))) (q (q (ReplayFast.packedGroup 6 0x142c04183cd243901d604181930102195c3ae82b3022615442c480130cee00741ad835d06be2694ba8807526ca27c428596bf05b223140cc83dd03ee0f3490340838566064c00e835d06be020c285974f0106064c28586f30a2e020432b875d022615442c480130cee00742148f430642060c4f986110b963cfc6a8432186ba0d7c9b285251271020e0c980810cae020c1908589002619dc214801906b20d6c1fc8f4300c6574c2b3961886eb02041ae835f0ace3d0c8479204869f3c942b38f34868b10a41ac835b06be302c2b391f48643064c04086570eba0acc0898551003a10a41ae835f134a5d4403a936513e21b4c38388cb118a22dc0cc95910c3626040f082d11255020e0c980810566044c2a886f501060c6e26081930102195c2c480130cee0d641ad856706350b6e1ad835f1cbe0b6a18dcf432ba50b6e00984dc85b347d41e691fa85af4c8c4a982832e4d0ace2ad81488227064c04081130cae0b5c4e841138566064c2c480130cee10a41ac81131e86482c8ea42d7a8e6261c1fa891104da2812159c1930b12004c33b801d010210a41ae835f07e627347a189d1133a172c32b9365243627242b392048327004c0c989c528e60fd44bd890504da277a0c9c19300260fe44ef890504ea09b4b91419380262764214808113c60d7c1ae801d133e4d944eb8507032615343ae88770da60f8415988890c22277a162c6550ca24b7a159c32f066a5c8a111c3350d9d0536340814c83ef0d641ae835f238e47f421b920283271d9c2ae414b88520d7490185672401046634082c50d5502368f792e92641007600e801306b60d7c1298e5f07f202342948924811b007404683f906b60d7c1298e5f0a4a02040a5972d0daa0cfc17e8921023207440e688f28233195c3ae8429068a4dec407850b116e060cac840bf87123ee2046c013003e043405f8013127e16241a7867701020d641af8917011a24dc1658e38811b02fc2c48013069e19dc49f8429136a0d6c1af8e5f09b9007604680bf0102052c4a38013127e0e940f0801d05aa161c11b86570b120d3c33b801f06b20d7c08c910b21f210e4086904a823302fc040814b128e004c49f86572b621b542c4834f0cee0b54214801f06b20d6c1af971b021a136c2d18e5f05ae0a4c8269124811b004c08c93f1011a0b6c4ec408d82324fc40a580bf0102004c214808d2572275c2838193131a0dd418d88da811b02040a5875d0daa1624009834f0cee0b54214801f003a161c32b8511074a064c0f08293046e44e488682d70119053616592268233140c040814b0eba1b5419880130852064c08c83e113b226342a582d88233140c29781f7032602040a5875d0daa0cc4214835b06be195c16d854b074a078446d82230cf21a040c184a312e205340878119039e4eac2b082f910ee1e444ca80a12bca0aca111c5030446152c3ae86d50641088e1d288db03c2195c281875d0daa10a41ad835d06be183411183f1036a157425188790e8222ac38382f92651088e111973312f10236383808d119d0e9636a81d525250dd617e82c525290b6e0a580810daa27c42a6808393f6195c3ae808285b30b644e2808d1026223430d897b03c20bf41ba42d9885251cc1fa897b120a277ca218613257d064e1ad835f1cbe07da0a5c0bf069e0204009835b06be278c4a6814b1cbe27bc12989ff032651e44fc425387f2123a0b3c1d50ece0b445be414b81020cc41a780bf129a0b644cc814b13fe14944fc816705aa0fe4b5d891082cf1534129842928e6261c50283e50eca235c3dd893107ee059c16593f31221052e1a780bf129a0b6404082530026278c198854b0ece14ac4fc8505029621dc44483a513a251cc16d452b869e02fca3c894c874b18445024375858a205a16dc3e5130d052e3b3814a85b30d741af86cd0db247b44fc40bf8b12004c1a7867705aa0cc40408429003e00742c38143017e278c1ba83a513fe1d9c0e4856110ee220c40a852b0a6a078411b853705260b6498e893085b30d641af82db05b2437c872843721c514de05f834f0a6a236c04083a513fe072421487670662004c4f183750ac221dc44188150a561b341ae835f0db227e428081a30a6e0be41a34537817e0d3c04083310026278c1ba83a513fe072421487670ac221e43df835b06be397c0a185890cee05dc07884d7136914d61a780bf074a27fc00989e3239224c2295c7670a96094c198888907ca261c0f082fb102e0b3c4b743e58c2628121d2c081069e02fc1f283a50eca28121f2c35d06be1b3436c957f13f10e961a780bf074a0fcc4e843a5869e02fc502834f017e0e941fc8910874b1544040834f017e094c198861102860714051929702ce24c21bac25308520d6c1ae835f0a06143428989f913fe4f7c27c83f3035a1d2436689d1140a128c2a886110eca27bc42f888c817f058c198808100260d6c1ae835f0daa1d7405f85032b62143c28b83f913ae0f8448289df27be13e41f981ad035e1d244e293a928e2128c2a8888d2b06275205fc375002624941ba83e105fe02043ae86d502860cc400981c3280e02fc4bd83a5138a0f941fa80a112090f96214926907e627621d2c5510d9d02fe009940703860204214947303c227141689295017e15444ec881303420fe4ba2437585fe02043ae86d502c61624009834f0cee) (ReplayFast.packedGroup 6 0x4924702404980923a820afc15f0dd20c34ad141d58a2614445988bf50a8a075404d884688cb02ecb534323947a09d45f841d5ad2e07545f7944708e219c426e41d58ce22fcc2ad8aa52b9a0c8c5e681d50ede03c432795b917660b44232923b17da22f43558679118e1edc09d810f053a0aea463c323179a21ec980810b17c522f61918bcd117a21fc980867517c522fe05c8020914b1a6434a82330b15219e0a28301262e20344338135263120360a29317101a5492445c5b30b6201340104863967e2d2c5ad884516bd217e3698507111221dc01840c58146045c02c834f0189215628f84cf0ade06949fb48478656063a2f7c5b52d59004e00985ee9067004c78f482d80264f8240bc0132c411bc600986f08ccf004c33347f180263642371c0130dc51a4e009869282b3004c0ac47df80265a923eac01327591f1e00995ec8d17004c34547c580265af23d3c01326d11876009861c8f4b004c9ea47918026513a3bac01328551cf600993ea8e37004c966470980264f12047c013011d1c0e00992608dbb004c36e46f5802648f2090c0130241008600980208b17004c2c546e78a824fb236cc6fb0bfd1b5e56686fb0f3e1e8c44e889b0cc615ec46f46cfa75e33ea32cc0d70c6e365a32ac5d129f5194e07c8e03037d19460d89728811b1d8c046453d839214f2324c1c92c5914de25f85368a6b1d9c29a4315862a4e3231cc1cf1c8d185646396a88bcb12bc42245c98ede582220ec6490839051e2cb81468b4f07546ea45a3823e1f7a2c4c76f2d0d0c4618893148167004c0594587858e559a2c1c2ff0f8915860e4931a8a7b1d849e145378386563a29ac2cb281114ae19f8b508a53070c9a640a7895e029a292c4c92aa5148e308955281d3190c074428f8d2a0a3a260c1c3250d123e99c929e88b71dcc9c8442982aa14bcb8143ff8056519a1f2c1a506950f8612c874329910f76266882c86eb026c9c2435f839e12fc2b2435d83864f1c28a88012b2e21fc09a803086b71d243a083072b560bca1acc0132c4d0d3e1b5884310b20f9c39b94f681131d9c04443458b664bba190c493279d0c6e016859725750c5e26896b2861f1334ac042df8d6a1aec3ac42db8d1a16fa16cd095239e23a44d942d78a1a145c2898cf885672b6cb58425397ca2cbc5e5955517d50666093869b2a3e4bda0a4cd6b0143357c5318a3a803b387c720401980323ea41c7919280330e241c38fb48027028400c8271002625941fc80a1003209d413888f88027004c0a4801d0ab6094a00ec019003a09c449d401d8026066419f967f12ee02bc00e842929fe5344499955505f625bc99a895285531dac2014281871e453a129c3fb28e648b200cc96b125a007400c83590b060d6c03385d900ba07847cb41f7871234a20f0cf99070e3e8a089c389072a458a06ac3f107f5007600e80a18226236a00ec01d123209c4496401fabfa4d7200ec0d507f2007406a80130142066200ec1e1085259fcb0c80d5003a004c2c1835b06be0aa472f8691003e136446d8673039a0b344b285d9212e254c0a586c32a8625bc3a1887705fa1b5414087fb10864b844bb934b2681078606a801f11b60b344b54199a87e236a0c9c5210dd5060e7a2814b8ee258ba0a4d67311b5035606a8977022759cc00940d583c20b3447c827512d5020e3a5872481030e5487e401d81aa020c040801d059a004c1419251035a043c34895cb06be0cbc19f835d26ca0b5421482d712c223e44b7876307f205244b2408380261a441ad835f1cbe020400e82cd06ba4d9421480bd01060f6c08992510506572c08781ad12c2257c979896f2c32052c4b284d512ba53b402c83ff1f99052e3b1835f06ba4d944b0832f08520526ae08933061e2372089c01d059a0cfc16a82d681070074166808300260d6c1ae9251036a044cafe83f0822709a44bc4083a8e6256a040c01d059a0b0c04094730106028c4ad40838106035600e80a185860b344a84083803a0b0c166808111f20d6c1af8e5f00260a0cb92869124a206b42149617283258641fc84d90ce61b0c39f960a810302049168083130602a44e695fd0501020e135894e810325c405080a911fa0fd44c540758d220af2018c7610ac1007ea1f8012803b236c1838ebb0027052403a801d0026007c00c8081124a247c018808307f214e408689171e86143403191e527c902061fc80750a72094c00c806301aa0d6c1af8e5f00ea148c0408013003e3d0c294814b0106043408980f7030627cc486850d00b23daa0c1c35906b6172cae884312101052e00e8081134e052c47f40d580ea0074040801300320fe429c8f4300c603543ea899f134e23fc48f814b80b2116a06ac253003201d41fc80631e8614e41ad835f1cbe00740408013003e0d64086811301aa2494018892d0a1a5742089c01f021a3f7206ac52906b20d6c1af8f6901ee0352041c6e10ee60c5c29e958b03b6054c392829d031501d6159807513fe02041ad835f04a6397c49883f9140a2664274891080eb064c00e80750306145c190814b00ea020c089801d01020d6c1af89f304a6184472f803105be26420c1c31b00e9052e04081130aa21d7436984290b12004c33b81930cae01d4285834f01065afc462834502960f7444486810306485c16d8374830702042148589002619dc0c9865700ea)) (q (ReplayFast.packedGroup 6 0x3b4c236874d0e8a1c841e5890902de361a097c12f02d207dc31082d700d611b43a2874d0a0617dc390846f2e32155c2aa855909ca331c676836b1dce370431a8d1310a629320fbc62105ae01ac23687450e9a140c0b485f70e4204bc23797190c760f2c1db8d811b8a3b440b7890882d301ac1e4812f0c420b5c035846f1bba5c64771846d0e8a1d3428187210c7624240b781711b36090c74d412f82d21bec37f863500d604bc0fb81f909ca344c427883b1c0a0f2431082d700d611b447282391c5d07e677e82451d0d07de1db806a82d3188416b806b08de11b42138ddf02d203646d0816f005204043d487ad025a1e74a338d0882d30f2c035412f8c420b5c035846f07923772096c825109a281a035c2d700d6042c3108471025a3b3472c85030e9a06e43a28553035606cc3a9855502d20a6414f82bd1be238f41a587251cfe0bcc15586ff16ae316c2848b52825b04bc0fb812d0c42140c0dc87450aa6155c0d581b30ea6155403484df28320af494c88d71bfe2a3c16382cd1696311c2878c4e83ef18842a9806b025e155c26f812d1232129416b85030eae06f40dc87530aaa15640b488d700d2042c14f82bd151e59ec481825f03ee0b0c431850f17ad07de5dd8507176904be31082d700d611c448c81f900d604bc0b4c5b305ae188422c84710eae1d340de81b90ea60a6415d864d25b6162c117825c825f2464482812d05ae18840358459123204bc37f859705ae109c14c83891a823484b2182ab114e1fa46dc412f80d6246414f83891a5904b6035891903ee188416b84711cf2165c22c8e610c6a109c2a9855709be1a7433088ad1042051c03480991ad901ae16b8503123a120c58c806b048217b4016812d1cf238d431b88b90f1635b41e88e74825b17b401681b90ea62c6415d834505ae109c0968e4f1c1a0aac09788c11e920914153412f81ae155c2aa88190fd209fc3179681084904b60dc875316320aec1a2862105ae109c2ab85550b2e49d440f889d025a034c21285810c5e5214330412d85ae109c93a881f113a208c3d98597005a12943ab81bd0aa6155c2a485550ab21234080812d025e05bc0b4817109be1a74330866504be18cc31886f90df619241128c310446330a03bd27510321fa406b80768bdb06e43a98b1905760d1416b84271b5e377c6d58da70b2e0aac2f68147124235722f6c6370aae155440c881f0fd2227467d866101a61a74b4e8424848301ac16b8503123a120c48c891f04820e2468b424183ee2c6412080d707123482120c5ed04820b5c21387a9103203fc93a81311aad17b616b84271a42393c098848c84831fa416b842703f201de31b8077197d07e61c48d5680ef165c93a848d103e0b2ca40406b83721d4c16b8503123a120c58c82bb12320d4c21385550ab239646de8ecd1c7a07a406b8637124607e46998035026203fc3d492bd0efe22b40358a4d1d8e17b4756807100ee35e41208e1483f3035c72c8919068a37c42d58039055633ec3f5883f041a07e2491cdbd005235e4490c243054d247e48f802d004e345a48fcdbd004a34ca48ec62112371af478e49198c42246435e8f1d0c412466b8c8ea71cb60b5c21385031dce165c48c84831b822c6493a8e3f1032207c06b86370fd222742468cbf0596198248cc5970c425c6416b842708b23b4c48c8365103e227414f96430dfe3a0a48cd7190056009c6be945b1a71245e1558db8922316cc104490f8d8a1772310c2d70e8a1d4c31085dc921b503473148f3837a06e40d581b311e5242e1e58d8c9213155c2ac8b6f1705239628188e513d1241e72483b4920b0e2468e49038aae15542ac8bdb06d62fb2480c84b0aae156475b8ea7072e52ec69948ff8a0e2cca47ed6cd001e5c3a47dcead160e385247cccf309922c4247ac3cb1b4123ae2ab85551c9652f478748e78cc615ec44747278b96173c59c45058b2200b41b241918132064216bc5050e4e0b5c2a985570ce2135a393c5550aa61c9c473874503564a6464688f5037a06e42a98557035606cc47c88eb09560b4473148f98e4e239c2a9855513e923d6282867105ad23ce6a38dcf0262398a475c72711ce2b52393c3671cde1d3416b87450a0623ac393850529820d9c759844b05463722478c395077d23ae30582d68a0b1d143a6850305ae23ac39042d791ce0b5c4788cd685af154c2aa82d711e614142858b9091e715542a982d7171614445c248eb91e623ec47a94c311f2113447548f99bbe112c47c48fb886610c447cc3c91d9923d6789844907923aca479c8e711e2182c66b48f191ce154c2aa88f1296a2dd2478c5530aaa14542878cd891db52f473048eb91da23aa477c5570aaa034c06c841f1e2523b66ef84330892372474b8dbc91d710fc6e748e98d7a4bc2473c3250a0606ac0d9809b0319239637d86ff1d35238e77884e51e092386326858a8fa718d431b8eb3163238f2337c53f0cde2ee2062c1cb01891a2629d944c89231a249b883e5092218f43e994aa91b752c454282fd150d236638d882c87cb1a24ab4435b86b6572415d873f07c9235e305969091a3155433586710ee21b7c39087590c0a1a2a467c6690b15232e31b85930dfa178c33188a724a61fa411448c782623b6a45ec0d90872102a3c5c59708921bec3c588c0896b19fc25a8da8901b143c40644dd9b5a) (q (ReplayFast.packedGroup 6 0x2c64976841f03d20aec2c280d300360d141da8da71b8a00e415580710d9d04be09781ab00120d842ac855702d252ec76b884b077e1d143a9890e835704bc0d582a51b9d06ae0788169025e09fc6c681bd03721d140d581b30ea6398c033941905360a8415f8dfb1c863a440c3834b05560d040b68b4a825f00241c2812f077e0e44004412f801205a4008859d0ab25354097827f1afa0ee41e68ed11dc6040e0388103258504be0048361002216741e2842b0801040e004802b0ab2154c41187a31e5d03ee1809342801304bc07d8eb704fe35e40c28dbd005205a408180bd05ae4fec753821700123b343e980110b3a0ee41e68ead1d8e164c2f08223052a021cb5b8e3d0f361e8c0f480d70f9e0dcc3bf4185802234f42ce41038aa615641fd40fb801212943a285530aae1d4c714406b8b021762004c4670aa6155c004806b09b23ada004c5530aae503423380091af200442ce85530aaa19cc338809b0a8d002600486730aae154c004940d00d5002623385530aae040c75b80fb1b7a002425584671d6e00442ce865b1d6615640b494d51d4e12240c28e7f1cb21d140d580110b3a06141a5874d0aae06cc1ab84c315c60a7433882f316220bf456943578e8a06ac008859d030a0d2c0dc85570ea6322c57e829d05860aec62940fb88ce040c75b80110b3a196c75981690aae156421780fb29aa3a9c2448e59026a2bf207dc4671d6e03ec1df410388ce0b5c47480090052040a16bc07100de23ea081c0110b3a196c2338eb301b205a49fd8ea711d2040c01c8e59077e08540f283570f1a1f5c4dd82ab05ad119e00881b70b39100632d8ed287af155c2aa8400878b00442ce842f078a3b346ef842b16e63c4a1e2c42f00221674221842d1b7a2dcc75942d7853638f2120c1c30971088e008859d0482119c22982231d9909fe00883cf0b390906008859d0e9a1d142a981ab0366155461942239cfe36f46bc8ec71d3a3aca10bc35106a63a9a0fcc46706cd07de00883cd0b3905a6008859d037a154c0d58559298a0fea097c011078e167207dc391120101ae008859d08d211cc75b401180d64cbc07d806b077e0b5c21385c502d204d40fb812f163207e479588f31c86035c31b943d114e1fa413f82ab283200420fcc55300d61d4c3a281f70d863c2a0fbc2d71b2a05a403583bf020608542e280fb026a0b5c21385570ab223cc0fb8eb703f2141415588190fa226eca5d8ed683ef01ac3a981b9020607ac15e94d300d61d143a986c90b8a03ec0b481350a0606ac0d9855507960edc0c48d8d11c605bc5c482cb169905a603585c505ae140c2ab855502d207dc242866d01a60a8410b41f78aa6155c0fb84de842f01ac16b8427077e05a472c850510461ecc0168b711ca507de03582d70e8a1d4c33986c282d301ac16b87450aa6155c3a9822300d606f40dc87450aa6155c0d581b30ea61b2448640fb82d201ac16b87450aa6155c3a9821701f634cc0fb822388da53320fbc06b0e8a154c2ab87530d9250346a340fb80d603ec08183bf042e4cbc1e2822302de140c0d981ab00fe06241208e59042a0b5c21380fd0f521f449fd829b1d4e07dc71e424180d61d142a985570ea615649fd945f0d9250345468a8906d63b5a111c0fb00d61d142a985570ea6088ca2f86c9281a242a111c753037201ac07d810303d60af41e2932f042e140c3ab81bd0e8a154c2ab81ab0366156472c82a10696062c73f825f02e22d0c1a08b4b16be2cfc2f28b5a81f701ac1e2932f042e0efc16b84270a0603ec72c84831d9a2c6471e8637054e50f445692bd01fa05bc1218d7881f701ac3a987450d860efc16b84270aa6155407d82230a92090447a858f0d461994287851519ed09062a4822301f623d416b806b078a0efc213858f0d4650f407e86650c6a18dc3d486ff0df61fa412083d711d5152628181b300d64cbc0d5807f03121d143a685530aaa0f243908a8e84474fec03583c5265e140c3a68745035606cc73c8e5b079635b40c4816f07921c8473a86fb121103ee03583c5115a4af42f6854901f60f2c6b640fb85ae109c2ab855502de00a407d822301b223b471a45ed915a4af403583c505ae109c2ab8555079636840b7802901f6088c06c8e4f297a3c4a2a4c8ad257a229c3f482d700d60f1421380fd02de05c41e5824180d60f141df8757037a06e43a98d73052a0aec6b48cbf0556004401f823904ba080a10bc06b042e00b41e2421780d64cbc16b83610a061d142a985570ea6085c36184df0909088e16b8427299d085e03583c5077e164416b842706ca208c3d980fd02e20a6ca6782a11c6d07e616b850308fa2c6472141f7855626ea0b4c06b078a01ac16b87450ea603c40b481f703f2349436141f981e205a40fb8b19035606e4012806b077e0b5c21381bd0aa6155c0d984df281a390c73180d701fe0e5495e8eb7115a534c7958637287907de03582d70e8a154c2ab8753025e23c4759846d0d925034782416981e201ac1df82d707fa04bc081821702d213940fb867300d60efc2a9855709be2c24a06838f1dad07de03582d70e8a154c2ab875311e23ab423686c9281a238a0b4c555154d04be03582d70a061d142a985570ea61b0c26f847e80d7188416b806b08aa11b40978f1307923c3c37d85030c420b5c0358455025e11bc31d8dc92e32) (ReplayFast.packedGroup 6 0x247623982029237075c0c441f7867a096c12e804303ed08260218208920b2414b2983952c69246602c8a42921f1a440a5490d941a0b0c51a490b85862eea484c4a52bb107de0fb8208920b4084811838f1ea5240e0778020920317ac372858a91fb36dc34b858a91f7125424148f990ea322c2598c8e8207040c25f84ad192d23d68128f56909731244258ca491e7016457348f1839e28523abc7571ede04d47f348efa84e36ca476cff71e9604d47ab48eb8a7e0f62474cff71e9d2396472844b089a4572472d157089e461a471c44920bd22f62228447088247621bfc41f06fd22e645c90811eda0e2484448b991720e541c38f6691733d941c790788d331a6434a858a82b3056427f48af8ce60d9a454d58d0c71221e1cb838b1ea9221607780b290a70f340c7484b85962b9a3a9c6dd0e410a3614682a68e9f1d4c09b874e907f3e5489f838922811a86350883f236e1a948d6483f8d461a9c8d74831a45246ac225906e8fd72bfc08047d7a3ee470c7e383871fa902067c087d701023e0a3ebc38707123e1a37cc68b0d85006600c86f923191f4e1a38349034e4e72350d14d22921a848a247cfa936525a3cec1430c911e3639087838e92052a1a9c35306aa465a3acc1af034e1f140c34757826e04c485047539ec604d47d8474f826241ba3a6cf952c6645123a2d0a923691c8633887710e451c4e8c59185089a418a384c7490e7e1b0a37cd19b072a3eaa373d24f1bb11b6607180208d9f051436993da8b8b1b8c2e246b38242128a356d43f0bb919b637184f88cc301d415e85af0ba9196e8b9816f201d191e2f986670ba918fe412884d2d9a003c20446338eaa1d1c362463184e218be1338c268c43188425b84af15222c7c1808ae68c431884317830111f118be5e68c1f04ce3262310cb311682099c5c04605ab6a097a2f8d47f1a961e6a2f7c0d902da00a4a5380028bdb308c64380a7193117a625b8cf28b8b17c41da45b78e0217fa003c00700d11676038816f0052532a2bec5930df6591436c455785da08da181c5e106aa164c31a928d250909f62c986fb0db23674332400787920f1c033803f007a005ca6a83670b820d8402783f90bba56d418b882d000e48fca1f95ad2d2218ec2c4951704f904b606c816f005204b43d48100800f019c01f80172b6a20b42ec85af0b3216042bf836729aa00f42ee8317019e0f2c1fc80bd076e0f241e380150b820d8402786732536001c11b8249064a31ec362875b2b5a09f613e8557106221f42b284af06062c322abc39d07422bdc2578303954a09c457140078bba5a4494d867329aa00f418b869d007e005c21385c1009e0b5419c86e7061a4d3c10b8c7b0492109417682eb0ca21d6cad6827d151e158c43d8303105e001c1ce83a115ee12bcb9f8af08607485c86c9187095e0834552427d8aae4ddc31c40078b2615f43308007114e22bc3f4880704fa336c88b9005225a1c040b9830284fb433c8b3912b055609f22bec6370c6a44cc8988557151d001e2f083550b26198445388ad115222143d08895000e0794447924b1ff915662f095a68aaf12dc2648c2f17de098c64b45558b2617841aa84e50c6a221c2be883b10a223f205cc15700410196ada83b707ea0fc405c80648aa7008c74a4549816a02ac1fd44f3839e01743a744b98d261ac21adc283060e0d6a244c7730a7215ba0b4c51702d111ce0238043030911b62db9379276105ee0bd818488cf173416986ac885f1b5417f970a80935a7433b40098012012220fc0090bdd0b7e00482de880300242f443d7801213ca1e2c0090e2504a60048128877f002492e437380125c121b1c0092d850d5e00496aa869700243234345801218fa179c0092d5d0b5e00496ca857f0024744427f80124b02120c00927f9088e0048708842f002495441f780124baa0dfc0090d6506f6004925e8367002492a41ab80121d620c2c009037d05a63ae957a825f071c17d93b7263d040e57384a715c501de03b810317ca12cc5f14103897e596a03bcaa3154a129c5544005801e0014043401180121c3438a860525d6162a004c077025e155c2a984d900120efc2ac855702d252ec1c3859102061714016812f009e00442ce842708d2114c2828ee71da62064411881f0c6a036442687b3113a50f424688bd24e609043304103830a04ba03bc12f002216740c2891b035607dc03b810307723bf2081c12f030a246c0d581f700ee09fc0048595020600ac96188191046207492987a3112a06cc68485e300de089c0dcd47f04da4a0a0d9c009035609fc09781851236155c0fb807702064b0c40f889d0b2a154c0d9857b29bd06ce00481ab04fe04bc0c2891b0ab207dc03b81032586207444a88230f4600ac008859d111e53ac1dc80bd1d0e51fc11c8e18820700442ce83b91b0101de13f81b30bc2040c6ae8d6d1b42002403b92751ad2207414a8895111e35ca081c103001106ce13f80091b3637747a481b3279649d20d9c00900e200ac79e41ab825e05a40c2891b04fe15642ab94bb00120d8c0d58ee7089e37020d5c42700120d841a881690372155c3a985550ab206ac73c93031b42377c4778b1925da107c72782bb0b0a006c0f48345076a383478085ab0072083415580710f0506ae213800906a205a40dc85570ea615542ac844f086e36bc6ae8dc907ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x346415380f112fe48c41a186332a3225845d68a9f022a22a24b0c26b0cdb2e5c1618a988c6756b42c493a714ae2a641358aaa868756b45708343218e0d0410d820d12e6144486b43438b124e9c4fd83432c811056b40940300d2584c1dd83cd130e058420a866c8447557431188ce828318cc24280f104461ac40a085610a2a25845f08aaf0a46301a544caa1175e0b0c5e449fd93fa2f5a53dc2fd1781295e5e88a9f0b124e9a1a1c34304e2295c63c82fd1a01295e9d38ad9164650e458a49fd84d62ea22afd68b2b5a094c2c4855e92cb094c63d95ad0b1227f453d4401a9fe262a0d8c9651352310c1638874830f075c0c7818703620f1420049ef97962fac1808b2e8e17144c3858ba904d625ca2c1d5ad0b1231ec2c189ef218e086c1a08a5716b12a1616082cd15922b2c5608a8f2e7d160ead6858904a6160c53ecb591342099c4f6813f156129ee2c1968b0a2604fc94a8a9e8b07094cad6858913de4a544b682670b05298e1388a6494af5cfc632425395c2094a253d5ad00ee2b8425384bf0206098c5594a5596aa2dec17e8b5c802719a4009436386c62826a1a8068940b1384a8f9615134521f686a966a8e4f21f43934a0384da2e5a4ffc9ff04ce09cc52b49ff94fa099461e453d966e301c5ff853d178521f643e826704e6295243ecc3b04ca29ea393cd0b18091a5e5f88c0717fe55cc55545bf8e36097a1b1c06907f2091411e806906c612942fb860b2cfa1774a0184df09c2019ca0c81212c26543ca548c7b119256b42c483c907ea159443b887d10c2228c4fd89fd06720a2ca5989871066050434b85bf1d8218341fe89ff0c5a59e4a9f872713e6555460449ff93ea10146559317193d27f64cf8b592cf209c43088c6493f745048a48387227d27be57089fb04ce09c44f78b3e93f7160c4f882630a2e30f24fcd6810dea50648e987de93ef4fe43d249f593e20c0461e8263180d27ce2e785cb17a927c6b458263168927be57082670a2e309a4f6d68b04ce2cfa2c1cae916ca32ac63681c301ee145c2c149eb8a2a2c8a1b1c5dd079201a44f588c92cfa182c304940300ce00f494083f924461df43a8836293d7182434c89e9a832499a4f3c1fd0b15279634c87a685db0bb44c3455f827e157c5574977884e25da4f0c8b1249a3812463c1a5030d10162ad84048f1310ec46347698eba2782279c4c909e504663b481188637113c18d46e580561e22145c6e5051524ee3b2893a80cb0724947400780ca001a4f1c1c327ad2786165938a93bf1d94a17430f8eda0c3a206c4c5081927663b28ebc93af0d5496749d585fe5b024e8c2ff27b1273e22b8da293970b4c53448cba2fe46048a2910f119643a249bc43d126d22f64e588bd188127368aa820d2195272e8e891d5089a41f249bc443126d26164d080a68c8b19144c249c9979a0dac5e449c79c3652646dc49bb8dea0aea4a9c953137527165f48bcb05a22a8a4dec2cf059a2ae24a9c953059a0b4c65249bb97a230041688aa8936b1a6415e49b3871a453a4d8d15722c20e247d0484b9ac6212a4c7c2cd11b6263a4b2c965154526ae92593a3250926a616682c11585269e7d0821d230526968a4821d1f29268ea01968100ce137c10b8ec12a6205824b8c7c729a1029e632897110c60bfc3b081c9182e029c634495b80ce01044ad49a1934a268a1b1d40d24461d541b1499f9342267a4b9c97315d9263e166898f15b9242e4858aae933725ac4cd49a584c60c0417d8c1a9347098c59e82fd168d2686af1830105f62f1a4cfcb3b2d122cb24cec28905dd0a2e14582f09337300c5548be517a256cc59a49998ec63434461499795ce12dc64b4995952212dc5bf49938242127a4c8cb3106022fd22f2c5e51735013609084930099263e17d894a8abf2a7caaa8a7e827b263c0e7855f10f61edc09e8115022e315a4c7cafb16222aec2f28ace931b2f64a808aa09317156c4b8873d0ec24dacaa89666931309e49e34987819e03240c248fd91fa06aa29ec2ff0a79261632180ee88b3137c27084591cbd10060aa8400930704140104401836219440a98400869f045c09e834f0f6926060b7901c8417082c94146938e921a4a34dc4df0d364d4a4bfd681021925f621a812c92f750dc5974979835a01f437a497788420b624b9cbd7058e313a4b8cc89189e326c2f28c2692df1d84986473d924a2b9a15fc2bf0e7925b66138b3f18425714558496b95522f441618bb492cb2f2c1618bb092c32fd455784b31805257e289851116750d8e1b196c50b1516fe34b85be92bb066426f495ba806488a4acc5810ced231e01288c692a759bc57342f38e1243cc179495185822b124a7cfe71d3248624a6c01525b9252e46d8a9692932b9c2668ca4928f0b4c1658a3491db1a6415d47f7822a1fdca1448e991da23a24a2d4171551250602c8a24891b113c246493f97821b54601493d8eca1aba49dc7670eba340249cc7330a4924de45e90a6926b1844a9c473d81561cf2202c4050a2a141c5c349338ea21d0c36249319dbe49f2349c5f50d2524be0848020925b45ec0998fa092471d24491492bac5203ba494c4c709922baa493c51516c1249655f8ae31562179456f49238bea1a62490ccff1642131c58d440188021baa47dc4df11f613820ddc34b25c506a60d481bb01a1247e10c820d1eed) (ReplayFast.packedGroup 6 0x13c01b84a5007e019c01e80752d0201a43c8940300c20fe4ad6854b2cfa0fd4067824118f607c42c4856510ee21ec417813d02820924106821b218e194c86d8341052625cc0ea86fd07b20bac86e4141861a0a8414a829f02825a2ca8c896115122a7c5d68bbd17360ccc08a814326bd0506106821b21ba42dc81f831b074104f6053803728065a04b3e80690f22019c01e9419007e01841fc80cf04820fd4ad681f100ea12940278103049227ec0a0968b0abe18cc0b8813c82831294ad6967d2d02500c034804f02821a3c26884a312fe094c2008339130e0a4ca968669054d10062c48a7c820756b425282f902061004a7f84d10abe094c133896c84830c94120961304923d1426c947b046e128c1ec85851dd50b66a8c968b12c20b621cfc2d917ad0d8e4858972868709242fa82950d16238210bc1ab130e4adc27b821685d719cc33486b509b23b04277842285270baca47829285b3200c5de42d5845e279a10bc4f107b107c6193878c82c31a443ba40618fbe55c42df403f806e01a401f9681280601a4b3e8037014e033c0308067007a3a5c0fc836708de0edc1fc8f0909be4d4c3a087490ea21d5427c816080c301a40538037019e1774b4094032cfa07c403383f507f2137c27080612b5a085c1ec84831e120b5425282f9061a0a84a7f88fb13e639b44d1421789c2137c01e83b90a7e1504293951f0efa1d243a8875502c323f410b85f5046605820f8c069014e00dc067967d094a013c0339419007a0fd41fc84df09c2543c03095ad03e20ee42418f0902060b5612489d31e3251ea081c2f9064e53fc2c481032aa2312a0f8d5ad09c212941ec88eb0a82547c2c4810305e219e4aa88c5f0caa2eda030c067007a5064b409403067a01843ef823904561d44502403f91920fe426f94192a1d00de01b967d000e03240349435006e01a4033803f007a0054b3e8007014e0b6443e82d5119201dc4f489f9056e0f1c3a08749050607c41b3829505323824b09909f133e2604b4542d5817a45f4808917f0c520f1c1fc8c0517a645ec5ff82d529e90b6603485230ea20fe44ad42d58e0205ccb5a40c9915e1b1a03bd49d1a5e343a01bca09014e013c01b87512b6a372cb3e8069280619ac03b83f9283227a4358887d1192576c34b4077a80601a4b3e83f9244500de053804f2cfa01a4a019681019e03242f68077006e0d8c2e0841900ce50643ef84b913ca00f410b85d90d1616042cc83f907ea0b540df82a10aae092216ad5ad254e1b1416a92e3068606c416c8483021a48c41ec4343a2aa45fc200918122e21bf421b8c2c85ab56b42c48a83053e0a64241810b04920f6463d82370a4e117c2b2839f05aa21ec23d882f07420d0c2acd51915122584aa54343841a0d0c85a90d321a216542ac436380ee17b40349681280659f436383f907ea0a6c03394190fbe00f443e9725250256b4b599519151225845d685e5179901de0349681280659f403b83f907ea1064a0c87df13ca12e41b144198afe176203bc5ed00d2500cb3e86c70ce60fe403b868f0d6101de03b84188bdb5a04a01967d0bba148c03394190fbe00f443e928111924bdc15b952905320a6c4bb8a832c9d160e5e695471791148eb40940300d20fe43ef95ad0992131c58e44a7919e24ca1b1c3632b59120e14f829903aa092223dc4010282262c4c6836b132104f62c484a50aba220c40a84d12c2605044c5813d2a4a5a2a081ca932bbe2ba203bc427020601dc138847b2cca2c6a23dc4ad1d1910a61398a62883354f447c827100ed1056570964e86c712bc2648925161a09c455242ed846e0ce417681aa86a70104a3241d583aa51ea178c9f116c9079e34081152a550756b7c89d2830f14cc24240a7879201a411e83632ce6182ca0c80612d020fe4ad685890c121a2c033803d00ea0914b3e94030bee013c17885c10bb256d42c080a70ce60a9435e86b90d62061c97184a718f60fd41e6856510f620bc1d081d529660d0c2af81e71bed075625395ad12ca06c44188985133d029e1b18069047a59cc17885d90b0256d4304868b2832019c01e807500c2182cb40879107f20914b3e804f014e07544bf82a7052652cc21184a309b2129c4bb81b104a50756b3995ad00ea182c30481d708520fd412083cd0dd6108cb81863b0ca2128c07886bf094e0d4cb2786332412302c544836b03a90d4e57089cd24121124218920c814f0d8c034823d2ce60bc42ec85990b021704304868b28320184b4083f92b5a019c01e80750c160914b3e85f7009e584c18b8c7b019e0fd41dd83cd014e52cc212848308f603c4252834306a618ca1a1cc7b2b5a16240a08a850e7a17b416382670a46303a0a0c401131609c44fa40a798f656b42c4967d00d202f4b409403009e0a4c053968b133e05041a184a506a754640f3c9351511029ead680a706a60d0c10690c31ffa42bc86490b3218a00aca3f81e70b2e18dc2f3936e868710048a08385227d029ead689a10c42029a178c6092ce6506411e806100d25a043c883f92b5a019c01e80750c160914b3e85f7009e0d0c32786690ce60a9414d88cf05b61d2c6e5861d05e212944298c7b0b065a2cb27899f0a7a1c2c2af43438c1659cc03483f92b5a1624304868b007a01d4b3e85f7009e1b1caae86c3094a0b6c3a3858b0516105426c8ec10832)) (q (ReplayFast.packedGroup 6 0x31ea478c1d311e127e65208511148d257e70e8a869207152c2a78551197523ee4af88fb18051f5632596b282b71f5448140b985de056c05c42e982860ba2480cfe3018640c245fc9010dd5219e56496628423143c433400b8422002a19cc4a50671031625b80c48ca3156c45f44918eee194208ec11d0921217e3b08ef4869f12dc1a746938a9a217a162c35105890bce3a88692814f029c17948a9899222a2367c50f0d9d1556219855491a314b44684867839a219a212c425171e2e542838b8893eb0d2476a834693e70b2c09e4945a6fe1c9a361c6c314fd192e0d681b5128903b6076864b13cd1ac64f8817302e23fca113c06f28ce4b2c1134107820e0082212c6b10a2a142467e418b8316053c0aa842493e3414c8a3816f201527b606f84a293d348bc8ae46b798022ed41658aa88d2b073c35b42078b021a5410349e78166273638d825c93974fe40fd87510f4d1d563a08754938b4c24b4e8702937b26f461249b38cae3622491c9231fd9268e7d38f97086e3e72362c6c5056d26868139035071e3d624cbc7650c590b3e16782c914b12656ab186b6932309d4aff498d84ea58e2021d2390e56010a406c3fd101907be0f78f1b180d25ee116897a93170e1c7c749879f963f6c1c38fbc930b27fc5d48c0704da291a4c0c449233102fe8ca80bf233d25fe1f9837c910b57ecafa4715ad4e02dc05d837c85231c0c148897a8e1b287c1338a0e882f105c44243578e1a1c541ab495f92be243220bc703082e25ee05982588d631ac4681497384e625ca4bccc091802145459c497794062eda4b9cb4504ca2cda4b6c7670d55259613982651869076e0ed853b27d925860ef966c86b30d6418a495b82fa5b9a4a5c091004125261ca8f62927730e4680484796b2267c0f782731451011699c90f70e06011412c45438a86211a442c259035e06d444240e384b61c0c12c87510e9602cc071962291fb02cc12e4203932a13242578a8c80874ec4101966900860fc2446c613111922fe49d87610ed6341205ac0b5117d020e3a18082830b23f451241818c2618445ce417d830205f40c2494580fa0482392c6dd0e49250e5bb8b5d04ea28b249bc16d206924d6269837c92530d2c9734925a836301a491cfe11f7e10cc7e4490d92f62f92485cc0314f62f4206ac3bb01a923f652382ff146d1d563a487510eaa23f2130c26124721caa42dd67110b6426421b908091ff3f5c8fc91c5071e477247dc517166923e606196b691cb3e54061900a8dd3346437494e891c73ea4061901a91c31b7439148db843208347ba48c7a4fe17fa328c68f2a4d18ee1638b4a85031a8c2c7878883c349e480841138502044c0f045bb8ca216ea241c4830c7522f602c8f9e915f54cc8c586ff230921f643e82cd058e30fa43ecad105822af2429ca4714720bf451b4831a0e204c47d94815921a28e23efc059153d1df651c8a411e66291a3a3ca39144a0c04523470b91ca415447190648a5714ac5a58a8705962d9a140d15905023e5a36bc02b293d1b160da89788d872ce41658b288d73071450e46b783a6072450546b18a1e33da34cc51511fd1a5e4cb84c9095e2b8a336c99f19a9199651c93431481197e54491e326ce19b232acc632d71194e4e2968510ea0b4c64946518ca20b344e54651942a0b3c510463ba2be3e7c1c491548907120c4d98f968c67012c3d346219f4a083c860457d886615f21b1c8db12962bb417d8adc80c325cc03083628bcb43dc2f24609872e3eea301c943148917b610d8fe485ef0bdc03245e5aa1e0dec79185b90579098631280bb04c116ee5068a4505a228e219dc5b3067516164a284c9096e2fba2bac6990571157e10392da85db12cc16682ec8aaf009c0168f608a7f1c843a492a68a4706bc13044f98366043227bc01b084513c633285750cbd12e62598a3c88e711cc9aa449da79e49c491c849b093a16ec301448387260e147cc447b87923e92200cfa10df63e921a1c92912910ce649b88bc863f0c7c52a8c9505fe319a18fca5506020bec63a42eb864e0baa18dc1ad118d0bc601b80f70829001ea2d800685db0b1c62242eb8c165a4a16cc75112450906b2e8241156e098c57442938eee3952129c4c309522a92120c2712c7d029e3aa87470d8501a60538068842f0c7c0c741d584721f4a0a0c7710d8504f67938aaa8207113436b40f9845652a2067cbbd04d62e62053c5d113e632a2034c9f317a5019e0d383f080c30b341608ace807f2584a8c403785e227b4138968a800f001c751834d066e00dc034943f280a57940ee8741060e268a003c037094a029c027803f00d2500cb40967d00c20d84003945f00ce5064384955d007a139c16d807503e20fe4ad685891d2e07e41b384d108de3c2463d83b707ea15941a1887b044208e441782a707420e6c149847b130e086c19c82d906c50186b3e9681280601a401f8037014e013c03086bf08321adcada80670f2227a43ef803d0bb20fe41fa95ad019e09041768249064e0c34081821701f20834a8c836312c24b4416c4103864e040a030d67d2d02500c034803f006e1294053804f00ce50643c8803d00ea07c403083f92b5a152c2c480cf07ea090463d856510f621dc417813d0282092411081d52a320d8c4b08a8905b22a7c5d68b9b06720ccc08a80a9271e261a0eac0a72832) (ReplayFast.packedGroup 6 0x8ec041800705320a7c0d9814903c220b408280e5108e0d9c53d41e18ea21d2c38d82570c9a03946c18021270a0134a5f41b385664f7408484cf08de20b4aeb8129ab6a044a070c2b3054a038c115823b010608f414c86f10aea0074003829f154e362446480df098a05240858109108e20b447d86a081bf45fc85e81e1228a46047cf86fd041e291a041c29f054a11d411e87290a720a9414f832b08ea08f44d682b30532020c070882d01be0bcc6c1822f2dce08b4147858b025216c425185750366136495341b38292232426d83670ca904a6159832b08ea08bc152829f0532020c179823d0e5205240708575003a001c3c68d891192131485f85392c5609da070c475054a0acc14f829901060bccae396e7000e360c30589ad0eea1ca408680e101be052400e833d2472244412a84a30f1a06cc0948d89119215a42628ad488eb0a9414f860b0e520f3c124428f8db60a3c2408723047a07da179c299053e042441688fd0f4a08f411781ff0e5223842c5845f0901020e38d80832c8e507a0dbd3b511a9064e4d2821b04323ed20c6c5810afe12240c9856e8097012c0038f848097063402590f5072a0e24882968d21f5012e873836708de012c880418da08e06340db90ee831b063485880bd05420a5414f90e72212438482382ab28421fbc65f42ef879a09220dbc2f921ce579410c83411a0d063692390fb071e2c5c882405f8b62522a025c2ef0796012c01190028097017c88486a500961e5202fc479078e0634823404b8796400c2138137009642c4019821307920f1c8839103031a411c23190ff0c6a11d445687990186017a025c4a500964f3c1799047036e49f448842f38796118c1e4864b05e6127a0dbc607031a0a540db418d831a0f2c801418da2061104098816f01fa1e5c95e90ef031a22b488486a50dfe13c23cbc441026203f495e88ad0f2e0a84884479788821a9427886fb048a441a3cac38d21f506de87781b702da400c1c983d521e906de0db8607872643d20dbd0ef0262063488486a5088e03f495e88ad09e21bf41e99106831b06dc07890ef0262440c2208171078a1ea43d5884d0f2a06341e5818e831b04c45458461053643fc870946119ba121c0c690fa878b11040b880fc85df0e5c882418da79e42c4a1083cb0186400a0a0c691028100be0038f93222208641e2912505de44a4017818d2012001c7c980232222181c82882a7026208e487280c328fe1e5c02f4607a47e0e3489b43c585de44a400383891f250bbe0038f932d1a44ec1ca912506ce0f1c89c82ef20a211bc1cb9136805f001c0178f92870708b414782d4805f00bc01a8033225242e491c93b10b7a49f41c142ef831a40241b383b7225e25f41cb913508aa44da0c6c099031a44f4888823b0486439488f82a7068203c417790b901c608341268b9b069a3a8c9ff8e0f130a282459389950e02565a177c23b0c3244a497c8f9307960e24892418d831a0f44804418d800e4444122911f06820a9c11e807f1c9a3e4c061821915ee5794a4d94f105de0634596899f02e6181c335913911da0f1434588c895ef28e475193ff1c1e0612578c6d505fe47aa564d50309964c4a4d6c74113590cae195809b2d2e0a94564488b835e053c4454aeb87e6274a570d67506c92b7e2f28e5e95bb51141fd4ad989921722514c145267524c640c83648fd718dc06b87ea921b045c25b96548b37132c0e7859b02750aa626482a891f724cc2eb46b38d1e1aca0f1c4b7267900e62d580388253078c09448bd91f62432365c6cb166a300c5f7840f14511b2e36585150a122fd42078bfc8d972cc459d840f0d3109de45e82b304ee1b2c1db872a8d970acc13b93dd0c4a1b2a45ec2b304ee4f743128fc10d971c54025923912621e9213bc8bd04ee0fec56c86ca917b0acc1fd83c90c163f0402287150bca08ac11f849119aa007446488bd10a509de56e83fb07960acc125801d15b23e7c8be917f217a078402a86290b4209da56ed0f715ba4be47e083671bd200746c482d315a92b7687b8add000e3f0256ed2f921ee0fec1e48ad515b3007456e82930b762b6403b4add803a546440a8ad980b254da56acf9f22be0e3c8be432d8b620cb242ac51f081e21542b787492ab52b4e3808600959f1af40244ac98a8a063a561c39315852b1647f88b9089e11348eb4ac3870a3f4a1cfc39f16592ace37d84f11b3a496a240c74118f90afea78949b03ae0afca24446588d611bc1ec418d83ae06340828ab2870711941c1447f88fe0f1c2404ac1a78e2b6249dc93b194d00e612680392485137627284dc957b106c95b4ab38f2205f2553c2a50d1651421c0c41f070107c630581f0819f033c5e14a8d9f5e52547d44a85a2263e2c1c491149507384493e4a7d9cee49b253dd143229a10dc89f4a65a3e60e3c90f4a638d7a177252cc5930f11295e3aa84a2920f35d448391dd0b26476a483c58d0b1e477a40dc5931ab119be01383651036017a27ac66f28a503ae37e87d680f303ac03c84f5120d29568c1906102de405248ec33729364a4448e4a2d811e53c2081c593020523c604780d08b4f169c4784a058b4e28140e58a649453143c28a8bf6932b2654ab18aa88d73070c35c4a0997862e641368a36940b169c4788ae6924f249c5b44a038d2a539a209c01b0826264a4fdc1c10312))) (q (q (ReplayFast.packedGroup 6 0x1b723e2c7c50fca3de410690be8fcb086c85f47c5843242fa3ccc4610425002e92987d10015134e9ee871509a60fea128c4490425068e0d1906704a241cc003894884a3001c7b181a320ce0e24b4690688347068c83985dd06ce1a743398213002241d42c98427078e41c41db8ab320d5068e1db906b07963fd40d180071ec5068e008907500731634011879880230f341e4801120ce0f441dd83f907e641ac3e28f63047a3fd40389053208a179c97c903d041a00e49ca9068802300441e883bb07f63fd40c7906b00e2419c01583db20e2182c11e904504a251dc1a4834710821cfc0d187e50f4613fc458808704da0a3a128c07107b6411499c94772be2221442085150f464e5a008c1a920ce41c42fb80bd047a41141e883bb07ea3fd40c7906b005651fc3cd87a324a6209441188b11c0a051c126825109c64e84109903d0c8643dc0089069051e2a3c1c3826b2bca1494b1847c5872a0e241c9907320d241bc2d896ff09a61752148c22b05211eae26897068f530cd444640b9845602e2177c3cf05dd1bde35182128ddf50747188a90897304c40b780fc850f12e4ab7895e84ef1a044b641a984ee0a1c00381a88abf16cc2af46638926524a32ecfeb243e0e5c90a45df8eaa264a15ac16f1fd505ae110824880db113c01683510c6e035c33192c3091a01cc37b86ef1032207c0e181650fd2227465f946f28ba04549be86810ffe20043fe87f50342234c15a806d0bbe05aa2bcc5790cb91e762f08071111e4e8c75747998c52030c4d54797a362488437e921e8f2b1e540b8816f203d1e5649b91b08f1b036453e45d38052174a3b9c6fd0bfe367427847518b262aca2e9c025005a3d4a29ac5d30ea2099c528853514911d4652d853514f1174e4b2826504e6174a0c6c5bf06e6069c0c6472384de2632386c6fd0b26239a36ec6630af6206a331c5930cc64cac96146dba10e0e3c85242298dfa164c2f18dad1122494c3f486370451174e5d28535182915e62bc85d28d7305244d981ee8d63112c28246938b2a4a12332c50d145114063b98500806314440184655899e21520abc1571339169e502855b0b4d05fe0e486b882f705fc13b817a823b0474a20464d8a96217a303c33f131d17d63b086928b8b0b2c3fb456f8a725a522b4c5e525ed140636f96028063073c25f80308973070c0e281c714291266655851516c9122624c871488eb1ac44f8901302da417a109c2132106001c7b883952156084c84185d90b6211d2216c6dd037910161f49474842710141099064880b1014216908c880b5a34202442da0ca0f2485683b72126178420280071ee20f2c7fd8023078e429c58b9041085a3a5c84d8edd2e42210443287a303e641da216c38d2145084e20280071ee2084c58b9040880b101421690ab09120f2485644898c5216340618023076e26ac849420b8b2a082a23ac389211910b61e58ffa880b001c7b843d587721caa19ec4d32d650cee243946085bb1b4c283896e855b25342e24209836a0aec10441218242295a147c4052c1d04de1a38a6b0691038607089e9230d03860709173086e455a070d22f0866454a049c4130e921d442fa8754810730a466f404d8532013411d8247077a024c147404d85320a9411d82470486013475192ad2ce64ffc70789f5068e0d240d187410e7e1d0c03f89850106095c1e1959f0a02151c213846b0126232c4c9940c81071c9c04180e105a61c3416482731595038636182ff1411020e393800701061a9407081930676236a070c6c314121e748de40838e4e3ee410c86c3141204f48de80e1085d013614c8007054a08ec12382430136013404182b3003a48e499c80b9108e07bc19e8137085a3ee209bc01d01e20b741ea84751f6604dc8d5964b07960ab223ac6fb1f6e10b610c805910290f5688e86fb22310b76078850307aa567c54282ada61e0074ab7842d102a546454482750ebe154430880a3175a2ef45968333055a0abc36a929705ba2742216c219058e2a3219ec25707aa20fa19bc977146902e605c80b7036d0bce464811285b32d944c88a2a851f0b644dd4287867a0cdc1594277867a0cdc04c82b284af22bc8a691470df6452a103c02b195d07862258073805a01ca0d9d28500e251a2082c84b0a56142456340e38b2e198a070c2d3094a57342658b490d6d037e1438206817f10a453c404d81060acc14c829f054a03c437880e30aea088411580bf009a23240f08933105a041408480e0809b02fc15982a501c608ac116823b010608f414c86f10aea0074003829f01e2095c0a48277020a1f1441688d900421d443a5864d009a42fc0d9969c809b0a3c48584bf0b12100c06f804d2ac90a3e7ca88e52176083c4fc866484ef052400388471b063e548a688e52176450c107842d0ef9095e05f82b3054a038c115823b010600740038299053e042c0848847105a23647ca88e521765624107877d097229020f0c0bf05660a94071822b0106088414c86f10aea4f7414f80f1119206cca7780e083670acc1528105105a188c2ec955c81c3018400e80072ade211c46d8815117a546413a8b2d13a22ef205fc2b3054a038c115823b05321bc42ba8083000e0a7c07081b311921ddc37c84d509a60d9c38a95b5029220b4082884711b602fc40a85671302238a0d9c0e105660a94071822b045a) (ReplayFast.packedGroup 6 0x2d613084271bce125cb2580e50ace05f405a85510a9a152c2978cc284c3280401a860700f23ae4015932d1e0e0984015855107123b6400488f91de505de50080350c0e01e403f830502ee3ae4015932d1e0e3ae41ec800907533b641c48261800e35220bbc60700f21bf425280350aa215340cd8195033e152c2b3826115ea330c2978b6d01ee05dc3e087b7027201745ee42618ace181c03c803514020ea41dc854d0a960fd4130852f0b5729dc67a827317ed09862b3842709c259cc37e84a50b261544130802b265a113c2fe85ab0c7d17f66e1964b1dd116ae0158551033606540cf854b00e20eacb5b88410f464e5c0bb87c10f6e09d457388f3027109862a88e7d1d5617841d5882511220a5411c85fd24fa098430a43a9884e379a01ac4270c0e1124219844d075200d41b38eb0875310fc224842706ce3ad201ac0790c0e140c03f803506ce0c14752800907b100d637d854d0a960d9c6dd88550a3a21a43c08693006a15442a7838f06ee3afc2d58b171bdd01e618280791d8a28041d448e180e215442a696d7106d0ea618280791d8a0edc77d8071060a01e476286070aa215341d4883d10a221bc2038f0d2dda376c41b83c71e6101e618286070b2e01e479084430722146479d8efb070a3b8471283931aa501e63038597060a238477088e51e1a124c0048efb0a32109c2248de71e61002624983e906fa240c03c856d0011239618286070b2e10dc28c84071df621441dc881f028e3cc2471ce51080d2386182838911a3001c6a9486587723ae224ac3b900463aac2a888f886970eecb708eaa835711ac1a5886525ea125427681aa91973afc1c78d309163110cb75485582e60a7c73e48378a9a152cb6d46ff8a9a152c69d93bd1a910c161e483048cb301c4b70926b0aa51466b70883728150c1628c86070cb2395c1e683bb1d723aacb708841060a091473e46598a321964303854d0a962152182c6ff02e60c1242ac59700560f341dd83651032207c412886f2dc23bcc28d824502e63a12390c0071a21146630383d10cb208f41228d671ae20f341dd8d8f1afe1bfc1d796d50a3119661e886070cb21c846bb4305900e091473e834106091c861dd8eab00e25b8442087a30d9f154c349c0071a6119662218449086e0f343298f171b1e3c1c01583bb1de6196411e8e228cb31544a3b88410f4637b40b1964a8a3315342a585188ca711242278dd28c0f181c7a383c91d96181c7a383cd07a20eec79b8d9f1dfe01c401596e110821e8c04581f302de3a7c14f82128c13008c47c46078c125a347a0865307963b2c31486070c7718ecb7146539e8217dc2a88d9f000e35541cb83951e523b2c1db8e9706ce3bfc788842708ca0eacb6f82128c7f0eac31dd2490d25182677286091b3e0f2c7658389000e3552304cee50a9a153c2a580071aaa0e241c68ecb1e520d9c1e383b708de11542138f371dfe084c788816f0c7e21a428d4607877a3bfa29fc5d92b6a177495b83be809701bc038804a86c70d8c303863a882b598416682c115950c567e0831507222b0a18ac315071a0e2c7e243158c124702170c1c50d9d052620a814904960b82185c00925b90ba6174833f082a0b8617082e9062a0c9c335830b047a1c8432989a92d0a243c9fc83f510aa14fc96e865909b11c86185800704762582329c31d000e0fd487b8367162e044a18ac0af000e534417082e907f2194c138833f16060b3418a465384e2337a170c2e9173e0b841fc8be485c302bc00394d10ca62cbc5518be7067e0264a7884c929e653fc5f481b1165609e41418bbf06ba0b844658bea8ca72cbc19f89ef05f60d645df431f87ea32ca18ac4c91e050ba61fc83f510ea194c458943f183a02bc4698b5d191e073c4688c912a8621ec43b87b70ff60c7c3358671062a0c2c1938c67044208f439089ad01321b345e5800705d24274a7882790576310a18fc653116250fc60e80af11a62d746478c950a2a0c7a469c00729a10c7e43a8653116250fc60e8c7f192a32444688c8f039e550c43c87bf0c2202f40b1809911a617dc46a8c67063e557c40194fd013d235618695ae91a721d40e78c912cf22f2a468c87507f213246474653a86a1a7443a8c910b96133432985dd07f213848be48cb84420c2a458d435192522be457867506cd22be29c888d8c165a3a442c0c315990ad67b782b51eb910b60a182e4835306a4216435783520d5a1c0c1a9070113e60d484f8857f06a415f4865835224a242fc1a912b505f60d4817c88e706a423941bb835206ea1bfc1a906fd21560d488d0801306a4004441f8352107a16fc1a905bd0f5e0d483d6877f06a41df434b83520d2a1a2c1a9068909fe0d4827e837f06a40df41bd835206f20d5c1a90355012635e8457009113f69fb840f09f9212e13c883f8c9e4aca40dc51503924dcc94e827a84a3112c12847ff87621caa075c8ff01d600623fec71b269118c631889fc8fef018417f887d133d1fbe10c820d1ebd070e0e195408233545408c82790c9e0a9a3d4c01b12f506de18681b68da30c349c140fb8a2a03ea32cc4d11505171e268868f27ed166e265806510f622dc309887f10ee14542a5876505961fe43408115285a54eca2c92410f52166c2d085c70da219623f2c2c31331078606b81e081d306a424980e88f8b001c3e246dd8dfa)) (q (ReplayFast.packedGroup 6 0xf246cc4035804e00d46c7803b018e364c56786bd0dda0d5c6cc81771aee22bc27041778a9a152c225802d0b2a59da063c0c71af60d9c1c38d76819b20a441d96e2818f031c688839506ce35da063c03b006a363c2a7854b06ce35dc225850510322134b6c8d85092652ec1f98cd08077001c6c583671aee0e4c6884035806a0f1c6bb4035806a009c21c84451b0a362c01d8d9300f32b3c35e870f0e2e09fc2ea403b8ace009c1ca83871a2235ec1a98493083a0b7c26b4035878e35dc01683b91afe0f3405a8d98804f00d4013803b00f20f1c6c74079806a00ec03c8d5b060a36640138607089a5ba41db8d7e80f300ec01a80791b0a0c146cc80270c0e0f1c6fc8d8e80f3009c2318367004d00ee1e58027806a181c03c80c7004e00ec6bb8eb9089a01346dd403dadc63aaa01dc027018e01e401a86070892194c0268d8e804f01e401e803b004e0c7c1828607019a0e4c1c48825109a101c1de83391df60ebc11d8e2c819b00f401d80270c0e165c498403d80f200d418286071aee3b140668eb8807701e401a83050c0e00f46bb8ec51d7200ec066d6e9077a3aaa01dc03d1a6201e475c80351aee031c303843f089a10cc75a8dbb00763ac201ec0c700f2181c0668177089210dc32988b11a923c1c01dc0632c9600f401d817a82ef0334063807902ee077c0268dd283bf0c1403c8f31005a02d42464177860a181c0bb802d03be23420bbc0c702ee0332130c0071a2905de003804d1a29033630380c700f200d41828d991b1e34442248df92dca0c7c434802d0f022094b718d7f25f235840728e0b1af60e447128d92818f031c04c80350e41031e0bb8079006a0c1402782611aee3b1475c8dbb018e03342428eb1088e3ad41828ec50c0e01e475c86fb092e22b443896e4892f13c43528e56890b37e430340cd80f205dc13080351aee36ec06380cd009e109ca6884f884c3013c01a860704c2121424b8449086e194c6c78f07018e111a24bc0270c0e0c7c05a81df091b0ef477941df8b2e077a242c0270c0e22c418f80b507260ef47774261860a376c13083931e41098618280351b32031c02782611e1a111ea68964a84c3181c1828f310892009c2cb88e282ef02f403c860701e20984223813102ee165c3298219091a0034337417784c2181c0bb8079060a3b1475c8eb5089a125c2428ebe892f098422380bd162e37bca1087930f020394b468ea4888f09840bb8079088e395a242c54f0a9618a410e8bff17ce133c5f84447804a181c07886530b2e0c142a68365103221341c497111ce60ce6303859706ca207c43780b52dca3c1c7798ed900123c5a130c0f100f20c1430382610ca600b418f80cb1aa602d41de8d3a863f181c2cb8035060a36646c781df95c25b920bbc0f100f215442a584a5067212140bb81df063d098601a8d77019634c20efc4a503be0fdca8d84cd196d05de2a8854b16020fdc57740fd804e00b468a40b5a9b65b8a03cc035060a181c1e783b91b3235dc6bf85e12dc6209440c889124ea356c14f888f1ae100d630380790b2600d405a802b265a0d9428c881f10de5b9407e8ee907723c1a07ec035016a181c03c85930a3215342a580fd02ee0ee46e1845f04c23bbc2b38cd90a5e592a130c5930a320e4c0c3c0071a7505de015859306ca207c43796e50a3205da07ec60700f200d405a802b0b260d9440f886f2dca146407e81779de6098422340fd8c0e01e401a80b501fa1bf42c980f10a320d842a8854d07723a140bb84970ace0fcc0c38cb0892f15442a6854b08a7330c1fa85aa82ef152c29085270bfa0fd40bb8a7281fb00ac2c98365103e21bcb7280fd04c20ee4223cf17000e0e4c6a4426180120ee41d440fd8056164c1b2881f10de5b9428c854d0a963bcc07e8eef08a6159c66c852d19c503f6015859306ca146440f889d09e21a9472e40b5806a01e430380b504c2111c1db83c71de65b9443987b3092e05bc74b8eef000e34ec09980fc892f02d413083b7088e5bb46e1444784c202d401a80790c0e111c7748407109e21b4b7283c71de5111e1db8261816a181c03c8eab04c202d4755803500f20c1430385510a9e111c75c86fb2dca21a44378781112e4914709849715d614041d88cc1081e32e224bc497076217f62a8854b1206103c659449780f617cc2a6854b13a64cdc1fa8ea514ee03946f78b1325f201646984447816a125a130ceb11bf2219205ac0350c0e01e42a883ab107a21bcb7280b51d720e8c03f83050a9a152c13088eb0a4e14cc67c8cc30dfa0fd473e8cf514ee08e499c95ee84c315442a682610a420fcc65842618aa215342a58cb319b20fd42968a7319c61bf473e81778472020e99c8082816b15441d5883d10de5b944288407016a0f1c74b8f06816b0f1c2a883ab107a21bcb728851080e22742c98f171e0e0d9c2318dd30f3a3a4c14a8e451cd21a94a2e40358c0e109c01a80b502ee22c41b38eb882ef02d403c860702ee09841e38447092f0ee475544478aa217841d5882511220a7c4478e7c84c305dc1308447078e36ea130c3c71d6905de2c98551089e110c6e683b91dde1f9c37e829f1d1d02d630380790b2628040bb8261016a15441dc87e71d5502d60bb82610c0e01e42c9855100564cb42278497077202d43f38dc2892f15441dc87e71dd103962a8854f2a5d) (q (ReplayFast.packedGroup 6 0x4015864f0e761cd4397854b0022338c66f804b02da1c1c46688a302aa02d428c85910c59055601382a11d09012e01d8035000200ac6e180b51bb5004600284ed09de009c321852d0a4e04e401d854b00220a84b7d867703463aec5ab40118aa2152c07b8af50002111401a816d000a13b401386430a5a149c01382a10cee187416f8e8e800b004405e81390aa2152c1fa8b6d19922bd40258195000a3334a008c850aa2152c1388bdc800b15442a5813916da05cc481803b006a00040158361004e193c39a854d03361cbc2a789e30bfa32cc961945508fa20644118c6f09a221343d18ccb000a51fc4ea840902de371a025c5510a9604e41fa8b6d02e62bd405e803b006a000401580270c9e1cd40cd872f077608f4305804b199a021c4f1879b0bfa2094b708062802300041b083fb07620f640aa81390a960c640088173145e2e341398b34802300ec0008361006a3a1400896fd11c23a4a0b9c03b006a05b40b98dd2832b00ec0ca803482ab05541d883fa832b376c0b78f3082ab04e40008361004e193c39a872f0a960f649a785f70c160fec5ab815503b234040ca8c7883b34d3c2a581d904ea09c452041d9804e193c39a872f0a9631ac65381958e0a23143fd937d0442085a0aac54b145e2e3413a8b62827300ec2a5819507ea04e41e6818f047e08540aa818903b2085e99c95f0842b04e401d83cd032a0fd42a6854b19ea29dc13a8217193904e60b18001004e15342a7854b02720ee429785450a8233a466c814f088a10e40df8acf03e700d4000802b03be3bdc77480c71d9d06fe01a80010056077c777414f807600d4000802b03be370a09cc19507ea00ec00083610a9a1cbc2a58ef907b20fa41d8813919ea29dc0a796b325ee33dc62c85cb2de5053e2a6819507ea152c1d88a7719ea04e41f483eb0076063c17c8ef902c600d4000802b004e193c39d87390e6a066c39784a5037e053c0a98c7703e633dc2e586a9116622ec3fd88a305ce265c13685e3044d07ce34786bb09a20f5c25141bf8a9a06541fa854b14ee33d401d818903b209d464e419f870e3cea0cac19f0a9a152c2a88cc302aa240c01d800106c2009c3278739032a0ee40c7818905f22bd40ec8c85037e103c23e84a509a2332c1688e2a837f152c2a8854d198600ec0cf83b9031e240c0008027196606fc6e98431087a371c6e6841b0cc636fc19480c7159e375a0dfc54b0aa232cc2a68cc30076063c4818001004e112c22284391e0e3c5c20d866306523b6456780c71e59067e2a6854b0aa2330c0aa8903007600041b080270c9e1cd40ca8531199a14bc1ec818f031217dc17c8af503b25c0464287e518a105ee32a8741042904e62a6854f0a96240c1d88ce8818f0e1c000407b883a0e02031c54d0a963bcc6e196dd1dd1000e448946a800300041db8001006a018c03d8027277e370c1e38ef302de15342a580071a76030c001879f10de280428d407b804e4efc03d865904c101ee0138551078e0d9c213846111c23c1cb6c884f10760eac1d78f31047e388a031c001078e0f240138001277e00d40318dc31de63bec74280c710d2213413f836708c23ba2031c02700024efc01a80631ba63a4c014816d03bd018e0138001277e00d4b70883d10de018c6ed80c71b69018e01a800114022382000c0011d7e05ec01a806300f621bc75c83bb1d8a031c0cf8e7c80c704e46f7803502f6000475f807b10de009c75c8eab2dc2196441c8d3107b2209c03180e51d4a16c41a985d5037e19042f586e3117d04e60008b171d7d01ee3cf882b107a5b8475581391c262c5c2f9807b004e3ae46f780e51d4a0cb471285b107d2005c69892fd076a030c9158acd0c8e04346dd413980de1e7c367400182f600d400081f31d8a04e441e834a827321bc2138eb9004e15342a5851b02e604e210ac73f09f907ce000842702f63ae401a80270a9a152c0f9886f018e146c73e816f054636ea0f9c89702f63ae401386290bfe1c0409c400182f63ae401a80011d8a067c73e8701018e21bc44b86290bfd067e1508026800300d40008d31077619647554063804e15342a586ed0e3a14740b98e7c800308540bd8eb9006a018c752859f0aa2153c1dd834b1d56210441c87a3104e0ddc000802703e604e61508e7c80c7013c2528369073620d43dd804100c63ac4249897f09b1018e02784a50aa206540cf854b069620f4428827f0272018c1fa83f915e909fe21a96d8842b3ad41c58ea5072e34c401a85511cae1a9c13f886910d620943c2834b1d8a16341d58eab06e210146f78599042a347a13fceb5072e34c41c58ea50b8209fc0bd8eb9006a009c76280c71cfa0c7c20283050e221c6420f431f82f60f62182ce57004e15442a583e906e21014a5d85e51bde25642488c51052e0aac71d427f9d6a0e5c698838b1d4a05ec01a804107763aacb7088410f463ae41228e7d02e639ac001417b82f600d424a869283bf5b849358dec82f70f3476240c78a9a152c0b987010a3900ee1528026806b009c01a82a51ab500d601385510a9a00d4213803b1aee00b40bd8d99077635fc0638d8b08ae3614b6c884f10a220ec40f83a70ae60d920bdc03b1aee00b401a8427004e230440c884d2db2361422b8d8b018f00ec6bb83930e4100ee01a8427004e11846c296d9109e20ec1db8d7f2dc6) (ReplayFast.packedGroup 6 0xf2c82a905d000e0e4c7b0419ba98e09342bb41738b62109c71c870b0926159c0208172832b1fbc7b0820f2075061e310820d04323dea0bbd4052a4105cea318493002e06ec35f84d682ab4b5c55782d117ad053e433896a8273045caac40fd84f210b2008d3c1002103a611e934881cb0f541fd40cd953a0b0c5d54097812e0afa063c0150c6502d60fd81608107221c814838d1eb501b62dc83790043104c0104063ab0a1aba025c57b0f1501264c8960680830fb41bd4001800201b201ec0011d8500ee0009458804f00049e9401180021f22006c0010341002e00087ca8013000444440058db226ea000c027001600142d880012916018a000c041000200240088041001200040068027008200242ca8001077a3bbcb7185e1104a224456982a11d1d0026005800500be009a002c027000a00041e58ea500123b84150803b1d0236fc05a8082806b115c331400b804e0a840058063018e39f472b803500923ae40b8803d108200241a08807291a5bd2005c00b072a012c00040b58e0205da005c0010016012e01d83bd1bae3bdc0168009079e3cec796844b0169002e000804100160ef477780cd0019002e00080050016039469b8d1b064200ec69f837101fa345421c804a81cb002c00494190002381c1de80cd1be9002e00083d1000208ec00540cd8c5218ea005c001001638b41de86290c76385a005c0010a9a093400583bd13c23bea005c591001618a4b7b40c7a8be009a031c04100020f2c75a4035806a0002020c063000e0104222802d004e0a840638d271a5604d41a08875019a34fcb6c94a5199d0336003806300821114013854d0a9611746a483c502e21eb4436851a818f0e4c020c0050002031c0008041019a378469840cd80820e5cb468ebe80c700040318035807600d2063c3cb1d49020e1e78ed880c7001401d8dbf01064e5401d8062810700ec00080cb00c70e4c68a404b87a234ec05a8d52801b0f447904005801a01040028eb5071a1a4a002c00d07120e14002400d801a001c074400d80960e24006808300c6031c072882910765b8c0c340c7800e346a025c027001a1af4020803d1072209c07293091bdd0036000800d07a20104063400d800204e406580830082003475580cd0095003600081390196020c1c38ef72dc620e441380e5001904e609c83870712353a09cc041119503a602080e900123b12074c3890012354a063c19f1d8900f600083d1077a00f47624083877a0002031d2d3004d012e0728def1d7e0e3c97c8d3080930f3c00040418796000201ac3cb1b7500461e78f16801b4be4700400987a20002002c0071a89000600883b9000a00043bd80490aa20fcc1fc8009001a05ec63f8a6d04ea32d2006c00507f20fcc000877b0aa2153c6408cbd04ea29ba004c00507f20fcc000877b0aa215346418cc504ea29c2000c049002200d4000854d0a96012c006804102de146c434886f109a207c13f92c30776004477080091e19010601d8001004e36fc0208d15072a017c6eb400d806a0004008803b004e031c0068dd70776376c96180831031003601a8001005615442a6854f0a9605bc28d886910e621bc3c087b3103e502c2b88377001a0402025c0490022000401a804b00823b641c38f2d01d21e041dd881925863cc2020c0050ad6004401383e900825194a5d893506fe0d1426796ef0dbe19da025cd490002012c1ca8f2c8097009c6a480010d7a17542d883891db10126000804b0896012478b84391e0e018c1d440e9804e03949698dfc8097012401d8001004e374c6e684311b8e018c6df80c71bae012c43480838f0203949698da480c70024008404b804e00ec0008dd30092373421383610a9a152c56786ed0a3a05cc15096fc809300ec0318000802300ec00080110092012c031c445087a374a025c0350022012401d80010726098400386fe8093004401d80350002009c2a6854b00963bcc6e18eef02de112c031851b10de207c28292c31dee3bec35e83570091012e0088035004e5b8441e886f0096020c5318001006a14642c8803b1e5a20dc6eb4083800a15b4008803b0002009c21380e91ba610c46e381391bae0e5468a8387010636fa09cc01100020d8409c802681d3109c008800106c2009c22584391e0e03a47968139959e1af41ab83d881d300142b680110002009c1ca8d49070e3b64041c49329760fbc074404b8076000401a8f171b9a112c41b4011800a148400880050aa215341f996f08023004400285510a9a0fcc29d8b6a80230014013864f0e6a15442a6819b0e5e004417c871f07e6331c4f18af28023109c00285670076000401380111b9a10ac6e383f30c86108c1c88385002e375c96e8dbe8023000401a816d088a3a3a002c54d0a9600142a88452800b00d4013864f0e6a15440cd872f0a96001428183b9079a149c296801126ca04e40a78cb319c6012c63883f502da29cc38388c50ff60b9c1108082829f0044002852d0a4e0f341dc803b000200d4013814f1b8e370c6ed842b2dc217846e68825159e2244a358dd6829f04e40088001006a009c0b6843905423a2a09cc011000a149c1dc8139006a0004015854b16ea053c0ef84391dd10046002852d0a4e0ee409c8001004e153c2a583fd00222dfc5ba814f088a06fc02481f28023009c002852d0a4e0f341dc8503006a))))) (q (q (q (ReplayFast.packedGroup 6 0x4da07fc379200e40541bf82a1207218dc07f8f5b06ce3a5c0fc9419084e40bc81a8fff122e0aac3f489c7114e13941c040ff86f2401c1bf82a1207218dc06b9015004a04c41b381f91d2e109c81a902f01fe0c4495e84e5115a0e068168a4d078240da1bfc37901e2517c1534379800e0a6c81c837720660a5480f90151eb600940988e97205e10ec06c80ff0f5a4af440288ad24f640dc1e990350f2a521a1bbc4a50c9e1b1c80a86a503921f1410c94191eb50d967ad82192029038e31b86fd01c5047616581c281bb4dc41f280dd02390d5e26a835686c7160c54f432386462f3c5fc8275147d0c8e0bd8323179904e6332873102710c0e31a859306064a1430b889100122134342840a86af1a44ad443538392132c1a5427face6579413f434b9192013a1a2c2e726b21b5467c420ba84e23bc0274153861a054a0f3c2cb03cd04e62568138835b00ac1054151835a0542020c5b5008105ee267817a820b1a7408243398d9622f2196c1dd123905460a8888a8107020c47a43299042051a188c43b0f1907260b58c01069a36240b583f91801065e3e388d282d7065c59c81c91812156c4bc8311178a0ca4602816b286a29120b5c6d502860bfc9a392a100fe17dc401831902d50ca60e48197038d0c460cb81c9038e0c241888ba72bca29141368c04862307240cb937f038d072618881c9128a3622188c1c9180a50045ea826b06b22e9a144d5cb114a0c420e4c1c927fe36220e4c2eb17d22f140cb8b3928022ab48e48bd482771dbc98880f70a26072409f80c30275065e7518c0517aa36241358ba7000e122a0bac0b927320a2405b894b0eb104ee43d88790f6e1efc09d819702e90c16141830d0171071e1828c0517aa071c1358ba6838f301459c8bd51812300413a8a45155a25e40e385f70bf64dcc07d887710f202643fd87bf2bd223545e291c9278e4c7c217831f81ea093a0e3cc0516722f546048c01155a25e418081c72bd20c7c49c896e863f30146048bd516720c040e68305180209ac3148ba715e250445e28ec917f50c165ea96a107f22912167c91915550b06192961482a7054c14188dc857f013c2228032850f0a1c0a481ef05460ab45968b3704ea2892156c51713a10a8e51b8bbd04ea2f0a146c57f03fa15d2066c87d019a2ef213fc33713e61c9a128cb170e0506c65da8bbb10062eaa0b9c691061a57f41418ea92b924d742af92c6829709442528a892a3223241fc814f18f6550c43b88430cbe0dac0b9868f09a2052c0d888c907f22a240a7951918f6550c43b88430cbe0dac0b9868f06d221ec42b8099000e22f41208037007e53c41788bad094604541fe826188a214da0b9c17317660b0c5e64251aa32001c4648e7b00c21d7c4648de90362094473d806107f2053c288855d10ee210c32f8369062a0f1caea4253ac1608ac2914251919212ec26184a9029e1244129895115c5048e0918074849b4a9c3b88671064e1d242d787f0847f503426f804e844f129434442178bde45d210ac737132d08363ae88b50e0d07ce35d8717139d077e2708ce1009d034e0fd8382816706bc05986450519022e6c484cd0039013e02780071f3d021e1528032809f013c069808703be08348088f9f076e45a40388023277e0f1c019917b02de022c3cd83c9104a45fcb6684e5295a45c2043c1df010e0f248bf4087a2fa46042c786c703be07cc10690111f3e0edc8b48071004617841e3917b11be1bec44c87e70f420f6c04383fb00b622bc49240d39f3e077c0f9820d2022008c1e383b7079245ec8b4917f0bc22c5cb4685dd00d6176485e90cd0d1a0794069918128a2164c37d83fb07b61f9a069c07106aa4efc019816f01161e6c412877f075a3b7406984e322e2118421141df83be3e7a106cf9f0796077e0ef915483e707cc04c901083e702f47cf802307920f1c1db917f22f645a492585e10f361e8c412889b1dba237c8b894ad2301077e1c4839522be5a348be41d98fee0d8c4cf41bf8ffe0fea0bdc51f02f506f658884af163d06ee00b92e2834319442b241238246047e08f8a2c833f00a40128f508197180c16780ca80cf019c1fd419b9b06108415341958286003440082e682e72a8454c8aa50b0a211454d4125893e126c09292dc8197291453482c114b900be01780071f4d00be1e3918700660f2c80c8885078e0f241e58367076e45bc01991872032462c2f08427004a1e6c3cf88250f5e3b748bc8455230204cc017405f81b2281a017c0ff078a035c8a68295005d00ce019805f078e415202fc03300be0f34831405f8066017c1e78ff280bf017c065906080bf001c7b0802b06c200cc28183890726415c82e95950b620ee4a45905902e64b0c40c8823104a1e8c1d583db15f100ce02f8ff320be00cc0ca9063076e416403885e1000e0d9c7b085530f361e8c412889b1dba237c3cc905a832b0f24019d055000e3d841ca9061162e017c7f9819f000e3d841dd905900e2154c3cd87d124a640ec0ca8033033608f4821419fa0aa017c1ec80cb20c2001c7b0905507120e4c82b905d0b620fa415695b50379032e1ca8f612cfa0e1c82b405f87a2067c1e5905520be418c1de90590196017c2f090550b2a496c56986fb24b1017e44c8821000e3d842ab88c10712094402f9056819741841ca8f6101960e1c9ca9056833f) (ReplayFast.packedGroup 6 0x200443f84c1028905763ae85d129c1047608e96731921054e008813b02720d34648415182763a8c6b5414d960633944ed89dd19be542c17b84c118e621ec1ad83070f6e31543fc82cb256a070a0a2c34d19bd04eea1a8148827309bc53a412f823a4ffc648411d867e052208bc2cd002103760de84c90bd1036e22a80a389260572046c1810a49019e05c884680cb01944c58f9080cb0e241ca9126806316c40a881891236019a013c3bd07e100460138065155600445f3808b166e03740468bb70062072432b84c50d02053405182cb17fe2fe408e86d3041900c6555808d176e045406e808b166e019408b8a43039600445f392b117a65464461881310fe00c45ff822700ca2aac08b8763059e4cfa046c0dd00ca00445f3812f17fe544c28880db17a64a5403b801117ce01940978bff0a22544c0458b37004e045c958869117a60acc0a981fb178602342fb8091049208b40b0409181220582097c0dd01162cdc013811d022e001c167853b1f650476032801117ce142c1ba8bf881bb022c59b8065022e036c5e982fd178603740a982b281bb004408e951301b9047603280db17a60bf45e1808b03b62cda06ecaab176e045406d951900ca2f4c17e8bc301162cdc0138011022e290c9f987b5056609a43f9885901724e6411582f501ba1ba40da80450e92128c5f840db81160512051c065022e290c55581cb00222f9c3b482cb1f9e03c4b848bfe81170194555801117ce022c18082ff17a62f0c1ad8bb72b7659cc0e4408b80222f9c55581171486022c1a6957717fd022e0138aab00222f9c07b81a302c6045c0458bc3056658dc05c408b80ca2aac0088be717a6570c0e4876302c6571cb73851701ee04bc0b09518804f019408b8a431556072c0088be705f20c64192830d17a62cdc5e1876301ee145cae181430daa0ab404f812f039208843de951905664ce43488bdf0146009a032cc07064e01945e98c0706562cdc555801117ce045c521808b17fe544c8e4813b17860a24a8c408b980e022c338856e81172aac08b8a4300222f9c0328bd3180e0cac59b80770392131409d8bff0566022c305840d08b614345fc4065a7fe301a008c01117fe036c0e484c7155600445ff82eb180e04e4032887b116e1edc0af80db03921d844b4896705ee2f0c1ad8307176e1a043fc82cb023a212c355415f8272036c0e482eb180e00445ff8bd3155601dc5c941459d462cda06dc0db2ce62f4a06dc0db02732cdc092c5410fb9036e19f82eb180e00445ff811712d2259c07d82b301b64b945e140db867e0c14a8c40c58c3e24cc311866680230bac008834d17a5004608b8011180e0cfc0628b370a1e0c8c0628b37022e290c0e8833f07e62f7c0518aab059e52e41a781c906ae5462062c0110a061f72045c163022e290c1ac87228023031459b80110115031629987dc80230bac008408b822e0d341594011869a2f4c60383010ec6109c1978117148607144b380c517f20514369808b05c208940bc87bd10c213acb1283f317be028c18180db0021022e5fc8533069a2f4c08b8a4300fe0fcc5ef813917e2133c55580071202084404583fd0eee19cc34781250d8104e62438138818b14cc08b8a4302f60fcc5f88bdf018a04e638a836b0186001c7e840c587e62f7c0bd8bf1022e290c0628aaa822f045c5e98319022e57945e941178272045c1758be68273059c59b81171556073419f80bd180e0fe45ff81390a2a0194aaa88792a321efc0eb8bf902be2f0c29e842f013e0d742c9831e83af019443c88ab0f7e21dc430851506021d8c0e68e650da60b749a284eb01ea49bc4d54167822e2f9c04ac5410129041e0eb81af020d02560eb8007012a5344a4d8107815602b4083818882732aac25284cb0572072208bd50d067e2aac3b784bf027254640cb8b3723924c445e1887b10ee55b442e8861022e2fc209ccaab097e1dbc19f813906be53fc15c887b03920d4c45b8167032e2fc4ab696588273156c213830e822f2aac08b876f067e472409c933317862fe40af9518861f2f9c2528bff09b21384187833f1556140c0cb8b37239203dc5e1956d176e5464abc430f861e065c59b430f87f22ffc19f8aab23922f0c46b956d180e546407d42b987f22aac5ff82b905b3132402742b9867e2aaca8c8691254e301c376855b067e001c16c84270992013c1a0951902e625c45e1853d166e050c1ae842f0b261454324971f05710b66003855b067e2f9ca89804f2a3205cc4b88bc323922cda15ec5810ee20c9c3a983cd0e490ae698f929d264107ee00a81fb0f4d012616c80491dd901e623480788557026c3ac420b84160aa636381c883771d3c3a640b1a86a0fe411e804501622e945e98aab06d22ffc3b7863910ee210c9b383f517bd02c611e804501620da41fc8bd10ed6090431c80e790ee210c1fa91e281630da411e80450482073400393b104d606ec2f2950f01620fdc5d085852b5a045c9dd8679057a031c15c81a501ce23c20ddc26b06d208f40228241000e00fc5cb811507f256b42648ad90552013ca7f887b01e2217445b9361061e2e840e484d105e2025417c87ce82bb0dec1be8581037504de3aa85df0826104446c40ff81fe3fe4152903906ee48fc81940ffa02a03fc819813506ee40e4150901f0682001c1b28a9f069a59cc9ff95cd02ba)) (q (ReplayFast.packedGroup 6 0x8c02783f50106179448480a706cd021607d80970405020e1b380830046013c1fc834301b61a5a041c0850106008c02783cb076e0fe404a8133281a192caa681370ffa2ad209bc3f904d62c6a099c3f9014f021404180c523c102560428023009e0fe425b80951242036c67740958046013c26684b7026e0734042808300620f1c1e583b707920fe400380951026202c424826b0276029c308813309ea036c06e40a78046013c1e583b707f25034053864b2a9a1ff209dc3f918263174062c0c5269104de04283f507f2332c06d8cba826717ec3b6832f009e09ac09980090d061a1c09b86fb0276275c7cd838d07c504ee87693bf259104de809916b21d60d5462641338de61b4c8b589e121d502569ba82f904910216011804f09920f24042809509ea0d9a04ac023009e0fe4049c2eb19c1021604a80830046013c1db83c906ce021406d80930f220fe400384c7164a03eca6886ee810b008c04a8367078e0f2c1e483f90582021206dc08307960edc32587d5160a1184b4686c6812b008c02783c907f20d0c34b82d90129020e011804f00da020c26483f90046013c34b834300da0f2404ac4bb10ea13d45768ae90796001ca4d94f1012e0ecc5828a8715ca0ff40fa408380da001c041809506ce025c06d8023009e0f24263826b15722a0427a80fb1575036e011804f07920fe44908a9309ea03ec59140958046013c125809509760ba204ac3f9015e001ca6883cb29e2008c1e483f5045e08b40428755026e43dc2504085809e08fc10184f501f60372041c06d00460b62036c023009e020c03684c3027501b6011804f0106021404a83f90442036c25b83c707960f24003949b29e2025c27a8b431276549440587fb02664df41358c7919de08c411996b32a9a01b42c54133985e4e4c582880d1861036e1fc8921014f133461b409581060f24011804f07f20d0c2618c8f09ea1a5c1e383cb000e526ca78809727262c145b184632c3e24b401940858106008c02783cb07ea0fe4003824b29e2025404283430d2e5acc26190f705d2031427340958496248426184b7045e08b41748cef2d6643dc09b4085800e0f2c05780d10382526c1fc94d10496020c011804f078e0edc1e484cd09860ba41158271010a1fec40595eb26e90216115822117822cd417d814326b20b9c04286cd09fd021663b8cf7028613d41a240838442008c1e383cb076e0fe40038ae71636020cb36822b0916526c0e08ad715220bec0a1937510161fec17393590d9a13fc589408387f2478202fd5b5162e139a011c023286a232402f80af01922c5c302405fa86a001c01183cb29e2020c02f83c7076e0fe4464814f11ae065c06480612d1a0d9cb59867325f60564042891f05da0902042c3f9029e0f1c1fa85850d3215648f4405f815a57740c8968d00bd020e58b832d00bf0324464402380460f2c0038b1729e21982011c0c907ea15a41e383cb076e001c01181dd02ee526ca7880d10e821cfc05580ad057613fca5e83670536001423f40238796001c01185db261253c44da402387f20fd42f2890900620f1c1e583b7000e02f403b895303ae57540418fe523fe008c925807106ce1e6c16082eb104a5b34284850703b62cea018c3c907ea0fe4003803100be029c042943511921794484894e810b0254053808500620f2c1fa83f9000e137c270845515be232494880110302072436195490d6d025604a8366814f001c05383c90062017c36393bf0eae4b1c1e383cb076e0fe4a4d84ff1236197473d8a8e814f017c053945f2ab9029e91f943f07960f1c003949b123653c402f808500620f241fa80db014e43dc2f284e70295036e01b8b2d14fe4d241618b292a520742053d02b056a29940b7908a80bf56d42e0808507ea0fe43568b170022139c02f40858792001c0428b17030d021601883c9000e086c10c8fee806300c434e80850bba0572042c0310022172c018869d0bba0f248c4405f830256b4292824080630f2400380a723122c5c31083c9014e4624b4685dd07f20d9c018923f2dda013c3d58584806302f400383c9078e02141db916d0796405c05391891f4a1764ada8023230a0fe4019805f006205bc027813314fd029e00383c91f4a0f2c80b8023078e46141db916d010a462c1fa80bd0b82079c0e4820b071e017c8b2846f01b6029c8bb8779086605220f3c5c102bb001c1e481e6810b0f240038fa5010a4624a2f8397009d02169df80072b6a1ab458b815d09ce090202fc071230a00cc389816f010a1e6c412884d1d2e017c8bb41e7a31208747d241db843217b20ebc5cb0b9e07220e8c2d509cd072e1fd83e908c904360868d8313da136a0e2c6290021070e15d88ed16564e946b741bd80de4f2499341898fbe28e20bdc44f0db904660e6811514be04620bcc8770d3e00ea0b3d68d09b2106452b415f87c2096a0aeca63028a013c099803282a706d452b84de82a303dc019414d8dca3df20a2c14514c65a342414145878e0edc7d08f9b28be013c9df83cb00663d3c22093bf00660d9c230812d1f3904e67ca816f053e00ca097c09907f5047658181530276004409c8c9114ea015c0a2812f19ce0474672815116ee337c0a6864f03cd05160978ce7023a3394008815116ee04ec53a8c55160604e4648835b18e60bfc0a186d502ba334c93e827905ca) (q (ReplayFast.packedGroup 6 0x49f44c48c6a80fb0fe4ad683f900fa001c040814f0d220212040c3f9001a2b9c5e88081000e01747d2408180620fe40068c850c222b9c653819716c62f4403e8c7b000e02f404c88d529e2173c5ab8c6b010207ac27395b50f8902060a1805d190a022c3e1880910920204294836921ee0f9c1ce8f4d014a30aa045c7db043d02063e187b90a5224346478317192d00361fc800d0102300a006c19707f2020459a808b2a4a202c3fd880f0fea204c180832f006209ac1fc95ad015e1f0c5548197166a01f463d8095176a045404b8279036e24fc5e081430a520034174934b0ce6031204bcaa905624f1c0f580f9178102561fc95ad032e2cd403e80070d2207ec08f9251165624fc07e8bc081170fe403e8007029e1a44ad6808583f6047c03a8b2b03fa0a140b0823513ee020e46780c4810309c4018407d80620fe403e8aa904e22b9a03ec03100fa0fe45e88ca50b9a254c00385dd286101f60cb803100fa0fe44a98271166a258c0e39525101e204445b88a30bba57a40eb9593127a0854a92880f116e24f433e83010ebe002c37d85f92a460b148ac407d87f2300c1388ca680630fe46808ca3032e2e341808b1b00220b34a92880b0ff658f41fc8b1b00ba0fe40cb8b8d0016001c7ca830d18f24df41109349008a04a2017cfa51f2e05347a74013805e004c0038123002600c427386f1044500c6a1f80070016004c3e2802f12e20204089402f800e004c3e28971287e0084252802f006201f4040c3f5029501f634885a300ea031c516403186d200441fc8c7b0016001c058915b0c5618c401b95ad0aca5554073402f8026139c37887150e8616d446790f28027004c9d8846d01a648e2009d43f07f2001c4b88021005e004c01b95ad048200c400580070226004c11e8971287e0fe41e883bb079a526c1fa807d010201840a5851500ba046a040c20102c101f62a4807c8063004c10280df1065004e05780e92aba188c009402f805e001c4b8943f0042002c04c88d500720924110803080730a8411c80c5269100c608980810472034c0ec8018805f002c00387d712e20fe4089802f1172592c01888ff08e21364ae386b280631294a1f802107f256b42c4800712e231ec2b288790f7e090401b869d001600c410c80110c62145437e809f00320c3406740319172592c454810f135e109c235811b0a2a18c413e402fa87e001c1208971006e002c08987d705e204c407a80f70ce6241c1fa800b07f2001c05e812f120a05bc08d83b9130e26ac038862918563f12010c1f10cd60efc37086df005e19c418e832705d60082017c66b005e16cc0d4402f85d60fe40c14021911a106403583f9000e0f3c17794f1046e13dc0b3400b804248fc01083cb07f2001c00581dd287e5794a4d94f101a21e4414a892a8017001c1e594f10042517c74b8031078e0edc1e483f9017a0254019802f0b26002c26f8083010a00e437687290472022a041c5db2d36295a005c3b707960f1c01880211d2e0254a2f802f0066029c1fc8007293627ec27d8367012e020c21384a507ea0d8434e84d1018a22342c480850aca170458b887b1106139c41783a10732002ca7f82f92a661dcc23a826b168d002e05588630e7a399c809916b02ca04ac30483df0015025605383cb07f20f1c003949b13f600841b3808328be129401883f506c22324268888d0b12159443d882f012a02b410d8de2815b0e841cc8219139102561e3802128be029c464888d012a00841a0945f1d2e0f1c00380c5015a09049a484e704722c5c0d191b11f66469414091b2815b0084a2f80c50682029c1e38007015a4d2411c8830818b56d4aae40ad859a00fa04ac021094a020c2e4887b105e3a5c1e383b70796001ca4d84fb06ce025c1fa836107f2041404a828f151e10942e095b5162e09ac161839909a2139c608836b181d02ae4468926814f001c1fa85e500420fe41e594f10d36048c58b945f028202142528083078e526c4fd85890aca21ec417869d1d2e0edc0188095017a029c2c68629134202ac36d8f6a815700a44d58fd924061e248fe40a7a4423fa48528a59241d02560108e97078e0edc1e58007293613ec1b38097084e517c252803106c20fe41478a8f0c520e8409882130ea24242042c0211d2e0f1c1db83cb000e526c27d8367012e020c21384a500620fe405e803300720a3c493862929fe085c07f4039a306404c8b580391f41020e0428083000e0f2ca78802128be0fe4a1a89532b5a053c03a955d01a64d22042c3f92b6a2c5c27395ad0796001ca4d80211d2e0fd41fc81dd287e064418585db02a5020e1db83cb078e008474b8031010618a4a2f802f0066001ca4d84fb07920fe4042408bacae180444c87a1159a400480784dd20190216a2f80bd286a5a3cad688d50a7e03fc081918281070084a2f8e9706ce00c41e383cb076e0f241fc800701062e340428475006600bc32d949b2d1e022c186857d09f614fc4d3408587f22c6c08b94351945020e08394d080db173c1d0826700ba2ac2011c4e32bce1a642848b3a80430f2c1fa83f9000e008c027806d03ba05dca1f80d10e82503467080ab015a0082036c023009e0f241fa83f9000e020c2f2856912121a5c1b384f501ba021404a8023009e0fd4041856907f2179448483670d2e12dc677826b00da0314617409587f2) (ReplayFast.packedGroup 6 0x274a78812301a654a44e64063aada49f44c48bbc803f00e400680530062065c00583f9000e05ac00f8063286a2a7c59695030a2a21ec42e806d0bba0fd42f2808506c501b654f950310f622dc28a84cb11922eb43fc86812af209e441f896c80c750d45eb401f806200340b5803900a6065c19f801f155e0554a7984cb2a0618c44cf887b01721edc3fa88b7050604645dd401f867e00c4006816b0072065c1fc801f133e0c0453f8d4305a2540c01b887b01721edc3fa88b705060464594401f867e00c4006816b032e53cc53f80fb261e0904031801f00d9018e0068197006205aca798a7f26e621e445587bf10ee1fec28a80fb00a61dac00580070daa0e949e3931f24de4b1404c80558ba6093a01cc00d00a61dac018819707f20be4186803900aa01b4031816b29e60fd453f95e9154203ec9b9842f0c2205e2031c05500720be4018800d00c62aba036ca9d00c753cc0b540558072065c1fc831918f60c3417c800d00a61dac018800b000e02f41218bbd153e2f5c1cf8b2d12ae05ac28a881b028615842e980f307ea17c45e4805506de484a01cc19707f20c6463d830d05f20034029876b0062002c0038039052a090c5de8a9f17ae2cb44ab895529e214549b9881b02862cac2b08883175a174c079803d07ea35945e4403980c6003403680fb063200c40038295048653c45958039007d01b60cb82f9006200340038295048629fca788b2b233a2ca2031c031032e2cec186831905f200c4006800b000e0a7c14a82a104862abc5e394f123922cac5f5806129fe4d0c252872c80a70044018c00d032e002c1fc8007017a01b4125943518f6018c0188cab15d22d944db89b909324dcc43d88770fea1fec03c805318da0c3411580b9295209e414181eb0562312a029d37310f21efc57888031036027c03f81ad0ba603cc7cb8053037901e6a1a841500ee1a440fd811f1656494413c93c718d900c603e8063001a01b4a1a8589032e0fe463d80070062158c9a188770ff601e203ec06300da50d40cb83f9000e2d649ae874b0c4a582c097949a80f350d420a8077059a1a440fd8a931646047c595925104f22b02018c063001a065c040806300da50d40cb83f9051e3b245ac800d273600c2031c5cf04e2018c006806d286a16240038079195a2bb41fa8099191259b4a78863909e621ec1b4836b0f6e326c84e96b3189e004c58b888080f3020c1388063001a01b4a1a8589032e0fe463d824b000e0fd404c94f10112158c43f8079152a177402e87c503d6022a03cc06d0132065c006943507f231ec1fa824b00c6001ca78808900fa17dc46a85890ac621ec3ec87b70bf659b403c8097012a2b4204bc00d1006088401c8248812b50d4125805d2aea2434279813f06d20ba418b821f188a07ac4404079832e0fe463d856310f620bc3db800b000e2a1c26484f3213a54d402e890d274e0e841b48b4b02222d7c0398569089e26c47d180791f4d020e138806300da50d4125800d032e001c1fa809929e2020c044c9270a2a14445b38a8716b60ba42e384f306d62d7a041c09907ea09c4006806d286a16240cb83f918f6158c044887700fa17dc31380950c3e188c041409580da23543fd800d286a1624057819704be4d24110822d012a025c066880300760b8c1578b4a812f4fe40b0409591aa034c0ec407da9465cfc399860d26ae4d746324063801a50d40cb869d0b9a018c03e827105a62a1c28a8089843223241fc800707ea17741a185e503b625747f4407d80c600340cb83f9286a31ec2e684b104e201f45438ae326e6145443d88b70b9a1a7400583f9000e0fd42ee83430f8a022487b8abf010b0664ae8407d8d3a001c2ee943280c71734a1a800d07f24b5c1388aed0996540c56489df10f621dc2c988b71086018c33d867d138226fc57683f5251632242f09535033a4d42036c00d032e01f40428097286a09c43b583f918f602542b1887b105e22dcb1f862f04ce00dc4ba8c2509961734233806313be1bf433e85f92b3a0b14036409780fa0214a1a82712c7e0b4c13389bc810b01f41388085032e0fe4a1f8c7b00fa0034005800704ce18c41208037012a0b1c9b98c0d10f21efc4558097182e0bfc578881b0daa050c1ae809f258a17ec03f85290ba64aea04bc691061a05cc1418ea90abe004a042c085032e50fc006807d04e200dc3b5826715620ba402e813e810b065ca1f807d001a021404ac6310a2a00da042c19707f250fc63d800d00fa1dac2b1887b0f6e09c41208267121a132460f84d1009d020616689eb152501f604081a5001a01f4a1f8589032e0fe463d8085094a004c2b2887b0f6e2c5c03a8415006242746308c4b01f62d3a042c00d00fa50fc0058007010a025412084c9162e247c2414095800e002cb468084810301f400580070102004c042c7c527620c52040c007010211cc04c949a8103003403e943f0b12065c00580070bb216c409184150062120c252805d2aa230541318c4a80fb0fd40068651032e002c1fc8007286a31ec03b807d0102308c5b28c870a2a186c054923506d21774089408181f600da03eccab04c630f2018ca93164603ec574400da86a0fd401883f9001a329c3af8ae7032e2d8c5e88007190a184403e85f70b9e017431688a1113e20bc3fd81e3192e02040a7963b1f4656d40744081aada)))) (q (q (ReplayFast.packedGroup 6 0x2c50e406d80162862032c00b1421018e0058a2080c3002c523405f801628aa029c00b146101460058a0a809b002c52e40498016296a01ac00b14a500b60058a148047002c50d401780462ff434c8bf6801f003c7d4801707923eda00bc049004a18a42c6800f1f5201347a883c7076e3ecc7d68f9503264a1444c889711261e8444e8785005a3ee41528016805b163435186fb0af1005e0d19307033e37b2007c00f0092064c008400f801e109c0268f510056012401285910c523edc11e83bb1efe3eb403785e72816206441192531a69003e007804906c23352007c035009200942c8804d1ea2005c14c829b03463ee4227802d260e01cc0078206805b159c024802507723eb40288504802f00d47c58053005a3ebcb25802d1f5e01241b081a3054e112c00b8fb2805b10dc21c802d1f71014e01a8f95009a3d4401580531f720a940d180d700be208c3d98101260e159c02883b91f5901460268f5100e20184028405f809200942c8804d28163d42029c04d1ea2012401285910d4651744568821281500d67ca8049004a16440268f51006a068c02f82991f160a947dc80530d4651747d983291159014e02480251f721a8c0d18049004a16441b082991f1651744538053109a379c19d8fae80bf01241b0805f1f7210dc2248faf00a63eca02fc02d006b01241b0804d01e2063c01a843900bd00d60b18049004a164401a8fb905363e2c06b8072806b3e5402480250d4600d40c981c8806b4ac40a4401783e6006401a8493002e01ea030c5e1103220744128895075a4f9c2718b7880bf3ebc029cdeb003101461e68fb6809b014411d8f7f0bc60124012800b009a068c1e783cb1f663ea4358881d112a51aa028c3d11f6d01260288fb100923e5400580530c2a2c5c02987a905221bc44f288c90d164a9c02f85ad094d017e46d882d04b6097c00e823b044204d40dd875902120a1a029c3471d7606940d393090bae176c4da825f11b609fa028c049162e298c7dc800b0bba56d475d86bf00a20524a7793dd0c29014621383671f52113c224843703463ecc0d58fae80933e540088b1711b500f6032912322420e3c7c6402d854a068a012d149005a009403c402d804a464c0248053034600b401e901f00a246c422588c110461ecc25c805e80a3012401e901f0772468c012919300a6068c01680511182206441283ab07b6002ca754051807a407c1dc91a30ace012400687a300a6068c0129193089e46dc21c91a703e600f480f83b9234601c400583490aa63ed4a0c94eb27ba0aca006c841001900f61e791b1009200948c98053034600b422588c1103a225440c8825077a468c03f8595007a46dc11d90f1138638148d384e308ae53a488d8e2703c10126012919300a6068c02491ad088a04d48da83cd07760f448d891a30b3a407a024d1b500a6068c012919300160f341dd83d12362407c3ca818f089601441fd80490016014c0d1802523260f348d8844b07a2407c1dd91a31d760d241a3812d09be1d0c0d391a709260352024d1a30016012409693dd0e560c848d34051801646d41e6805303460f443ca818f004a464c8d8844b07e615b49568943288a14ac2f280070031009602981a3000e3ed4098802500160f248da83cb06ce407c1e383b72b4246c43ca91a31226245450585e100a201848d38461236e1ca437d8a9680c301c406c87871db9014e0038193054a001c029923f00320a94029800b009a407c03080071f6a030c026824900c60acc244822d053226ec91c84d30195018e1a68ebb03961382030c0070016013411e83c90532064c00c83bb08da0114362827f0565017e0038fb480a71a84154403f8016013201ec00b203e01340d1859724ea207444a83cf077a0f448d891a3292246d201cc6d502d100de3078c4c80634ce406993dc8043046cae78395237d007e0ab8abc802712ac26b804e801b37cc005c00d00260fe4b28800d2802004c338867500160fe40038ce10bba007c1a5401380260034a00800b000e177401080311192007e00f831480630fe40068093009d0086009800d07f20bac2704013801a008415e824d0025007e1fa85e4802700340108e7a801b065c00f943f001a00dc00f8031032e00f4009943f0072002c00380610cd900f60cb800d003e50fc02f8036801b014c018800d007a2abc03680630b8200fcada80e907ea0232031c031003e50fc01c81970026018c4cf807c80c7007ca1f803d0072018c029407d801601e60038cd480db17dc01fc01f287e00c401e81970072014c01f899f00c718c4030c22b0516055c4f3403f806200f4557801f287e2f5c01c8053001a065c00583f9000e09ac5d4803f1776018408a94ff231e4d0c25284b317d6140c19c95f2807f1a440fd811f165601d4142808f01a6092201ec01f287e00c40068007007a0c0407d809929e2018c58b95b500ea139c01f4063803e00e400580070026335201ec00d0062007ca1f8a9f09924dcc43c88ab0f7e21dc421887b10ae21744418515032e0fe463d803900a6001c1fa8099179218440318bad066604549b18bcd00da2e6c8f1939f01520e8cb24803d179e050c5de8f1926ca2f2c1fe80f704c101b64ab824b015e1934a4d93811779018e00f943f00620fd45e48099001a4dcc43b88430ff6014c00385e500c62f344e4934123c6) (ReplayFast.packedGroup 6 0x3e6a043c087015b18a458b8fa2810f17dc7a78f9700563e7404394af118e3e6c0568fa707721002056c0ad015f0ee47d040879f2e3e744d18439010d02b60a28fa31f2e10c4314811c805f3d3c7d085f70b820a94321803302de02b47cb844b005e0f6497e85bd022502b67a782a5006605bc014858d0c5206cc048409386ce0f1c2138f4f012600cc2c68fa1076e3e6c0568fa708c225f47ce40ad9f4205bc01485f708021e743f5800f012b0a547c440938b4207941e38fa106ce11e42318fa71f3a1554048c3b71f35023e33887712a210226074814080730bfc01c4015802a272a03ec00501b100062c9800080eb0014095406b869a015e11e80208063001c18a4021803e4ce4065401f8062007c1328020803f007c01ac0050bb9007e00280df00ae1bb401a8031003e01ac05880a700224ab41a48ea3068e04143a0873f015204240d284c10b3621dc09187fb2b920aec088810304f2512a035c0570eba00c400f826701aa4ab4751808900a603f400380db018a13040c9887b05fe161c052835b0091015e01a801f00ae0354b6780e680af01849ff80a6806b0cfc06840318062007c06892ad006a25940474035803e0344956800501be00c401a8273156e04a401880d100d6007c0038035006209cc55b8057001e03441ad8ea318320bfc4b9403581a23a8c01880d1006a01ae9ff80e6806b025403d81cf000a037c265803105a600d42e6876701a2130428a887b10ee045c2c387fb0e6219fc049807d06b649f405e827902860bfc172403180622e8c056801f000a072406881092a0621dc3fd804712ee4ffc1ad83491d460d1c08381110e822c9c0d286d502860bfc9e882e4808f540c43d88b70fea132c3b382cb022a545413b884b080500c600f92ad01a100861368010803f0c640684005800a59cc068401b979a09d40574005808e006c0358021003e00143e280310b524c9200fc669052e5c04b92828d05aa123a002c01100421a4400d86690e3607ec002801f05be01ac14982d70ce659cc0a4801d03e2001c9c181bb020203d44858091031e12fc47483cd018654da010c01f003619a438d82df0ce659cc03581f1008e193c91c80750f521f1438185bf04a61d6c3bb8221016e0084192898327d1011e00f801b008e1ad435d82df06e6187c46740759b961b240fb822f0d15011e035800701920c52021c3b70e56032a00fc01b00d61d2c00f86f100860b6c467404380d64b1c096801f80d64b1c02180cd008601ac87b80470036001cb398075003e08bc46781ff0c8208bc375822d05420a6c152823b047a02d4080818f063613b40ad40b5804a064c0e28744803f01d40a4801d0c821d2c3a4800704ba06bc0d381b505420a6c15288fd041203bc95b801f09da062c08081a3032603dc04ec13f002101d6186829b0171010e99c822f0456006c32080470dd60b541d88042808f01ac3c140218202047c0088135117a48dc09f401b80d6557403a801b016a1b44035955d00424ce403a801b016a1ddc065402180d6557403a801b016a1ddcb398021017e001c0f8811f045a095411c823d0326040404e810b029214444c180c1008e05f204ec06b03e259cc003955d00ea006c05a8777004208e40c9809d0201030612b821b0f2d02d6aae870903ee08bc37c4021ace604d4035955d00ea006c0f88021133e030200dc0b5003627da060d673002204fc0a1811b003a001c03581f1023e1b1c25280e109a2559409d86d50662088411c8803032a003c060808281c3004409f811f0ebe00740a488bd133603dc2b0402180d65574192802105560972010c32500ea001cb39806b03e2047c363822d04aa034c11e923901c2260c08580470292217c12b923f029e144401040e180ea034c04ed239047603947844075ace601ac0f8811f0f8a55743848253026a1b54198825f036a01d404e825b04420044378801d047608e437c87590eee043c4cf813f036204540ca406b962e052c117868b047208ec115822d2ce64f744f2806b0b1616fc00385b1034e06d43ac801d019604c43bb833d031a05241b38a631bce066c0708923043203ea059c2590e0606d4059414b80d609420a0d225010503ee02c80fa827f02a413a8b2c827b1bdc01940058f4a006c00240bf817e03a478a413ba6720332005c00b031104de0058f2680cf002c033413580160a8a099c00b128104c60058adc81cb002c072412f801606fa096c00b09a504ae00586b88253002c29a412380160cda08fc00b03dd02fe00580be8237002c2d34119801605fa08bc00b140504460058a08821f002c4ca4109801604f2083c00b1309041600591bc8207002c0c241018016211a07fc00b0ef903f6005869481f7002c40a40f980161d1a07ac00b10a503ce00585ba81d3002c21440e7801627fa06fc00b0e4d037600589468143002c05040db801657da06cc00b1b1103560058ada803b002c00e40d180160aca067c00b2ac5033600594ee8197002c1fd40c78016285a062c00b143d02f60058a4a8163002c47b40af801628f2056c00b146502ae0058a348153002c51240a7801628e2052c00b14c102660058a36812f002c50940958016289a049c00b1491023e0058a50811b002c511408b801628ea044c00b14f102160058a668107002c52040818016283203ec00b149d01ee0058a0e80f3)) (q (ReplayFast.packedGroup 6 0xdc053801100fa1a7403485dd153e002c00384e91fca2eb426781272a5219dc03a8ff080772a7c1ee83f3179100de03e84cd153d00b65e8801100fa1a7403484c7014e09b45cd81d30dda068443d88b70eca00b4a9f87370c1a032c35480bb267201d49ad8221024a0e7a016cbd1002201f434e84c7014e09b45cd81d30dda068443b80570eca189c0168b2d010e2ef401d867f0d022f345d6832500e6034ca87402d97a2004403e869d098e029c1368b9b03a61bb40d0887911561efc43b805712ae00b45de822b061a01ca016c5150bf600dc40180911035009e03e800b014e156c34e84c7005217741368b9b0176189409780e5179e009c54f800709d23f947f48bad09c214242838459165a150c5eb40298d3a01c2011c04d01ba0026004802d018a09c404040098012008c1a68078804700a401180c727fe0234062809b01fa014404b937f06b601ec03283350c2659cc03184bd012501469ff808d0052008c369809b00a203f418c82ff2c3a3aec0314009811e0c2404a808d00124ab403c4009811e00a401186d3013603143b5937f00f6184c19a830900a21fb443b80091d76018c340867f00ca55b4036408f813601441a680790232025c04d805105d6023401c80c4805300a400f4039a6e621e445587bf10ee1fec28a86d505fe4f1c04f92c504f203c43278319054d00a6014808d00fe01e402b86df01360144296808f255e018c01684c705d60c9c76480c709c2025c28982fb235500a60148079069a0072014c01d013601449b9887911561efc43b87fb0a2a03f4125937f012e206c5788803013e4f1c99387e3007200a406b87b08073026c02880392ce6018a04dcea30039025637094dc81271a042fa40918cfa19ec62640378ff61dac13d86d5278e522401d82ff100627649628637006d021e189822b00e5017e02f831480ff14e4193860b08b622bc0398aeb00560f62039c02b049101c62e8804a80df317c1638b20809b018c163804c80cf07540af4003a5aa000a02fc5671589014e01585a48097075c008400f801e0c52015c04b05d600aa025c3cb0476007c99c80050096090c123803f016627144fa811f000e43dc075404b800e026c0158673053608ec1218247007e007c0258417138a186405a40418dea0ada015c09b0486001401580410476091c01f801f053602cc4e28619283202d2015c0410476090c015829b0097007c4fa80668057010411d8243048e00fc002801f0536205c01596cf11fa097401781af036a03bc025927d038614b4b4f404b9192054400e4041800a007c04d823b048600fc15389c513ea00ac076801d00fa00bc07b813d0796216a017c09d005e2d941378052805f09cc138805e8057047400f89f501410066053805d0059004e00c800f8e2a007a006d23905e5000e75d83490e820432000c0011f2e11ec0008f97002600ac01980011f2e00347cd800f1f3a25f4001400f80023e5c03f800f1f4e05147d180931ee60f1c017400f801a3e6c0158033005217dc0008f970b261e7400783c71f4210040b7844d0fd60252015c0011f2e024401582991f1100ae0008f97078e3e8491f804f00563e9c21f85e1007e3d3cb768f9d0dce3b72015c001277e3e5a009c3cb1e9d003600083b71f2d000e1e38fa0800300047d283cd1f42000c7d380011f4a0f447a7814710461e8c1dd8f9b00e200ac2248597047a3df4a118139040d000e00180011f4a0a94019844b0019000e0008fa5000600361e68fa0800705147d18591000600fc15080330536003c0b8807301ae3e22001c1451f4616447a7940b10461e8c0008fa5054a00cc0b7823d07fe3df2000c001000600347d0844900263d3c015800d1f42230440e88950096237a009c03f000100361e7806f1f361784006801300020d847a7804125863e9c40e8895015901be1b08001002600341e180411f4e3d3c961881f113a0a647c480e300dd010623b80870081003600983cf0019004e000859506a2117c1e78f4f00263e9c05784430772013c7cd85e105320a7c7c4800f03d218dc37e87e725160f6c1b680a31f3102be1e780131f4e3d3c00092c3103a0ee444a8f9b0bc202b6447806f853e003a009c2a5000100367ce842b009e0d844d1842707723e6c7a7802b000216541a88567001a1e8c6f6816300261bb43f383db0195004e0a28fa31f3a1784038854709c60a74b668f89104a1e3c0f4863d11221f342e1928480070a947d3400186c2004c00180010472003a009c36100dd000600080331f2e16547a78013258605b440e8207112a01c40568f9b0b6e02ba000c0011f4e01060a28040800300cc7cb8d230162003c0378f4f000608840008094816300cc7cb817b1e9e01be7cb803300de01040a280b080df00cc7cb806f01633e9c2279275103e207444e88950e1a090c007406f9f2e155c01983cf05423e84007844b015a1c0446340419f461f140e2401381e23e5c213844f0872112c15f8fa71f3a3e840a285670226124c009841d00820b7a001cf4f1efa178c0378fa7028a3e8c058932724a6000a058cf971e9e3df4015859501621e6c44881b881633df47a7925300de3e9c4128145016207b47b9406f9efa01bc05b803280df3d3c7be806f0bc63e5c22792750dae30ac40c925304da4c9a05bc299053e3e24114800e8163044c1b890f724ee) (q (ReplayFast.packedGroup 5 0x76c10d834d06324c2c377400b800e001401081f91d2e0054005834d00d600a4019801109be006c0139239024100560158f09000a177418c8015005e007452a4021800e0014010800d801600a40198009002e00d40068000801700142ee800b002a00941a08017000100860158007000a177414a824504720c64483800b004200b408988ff117200f402f8054803f48e4009400d801a09cc011401d8012002c166801c8023004400f40398086007a01bc0b9003d00d6069801e806727d400f402d808a007a014c7d3003d009e117801e803708b400f4019801600bc01d827105f6029200bc03700110056014807c80271f140044011863201cc1a48015045a1d043ba400980260d3400c8007002600cc0048011019e001400f95e926fe005c02c813300c2020c01c8098802f001402581c9006a007c00880cb2672088400b836924264a2200bc12f002e010200ccea30027001401981c90026007c2ee802900320c940ba80f5004900660e480330026018400484cd001600a42ee801f05a200640e6801101f202a401688c3004a12d4afc880b061a006c05587fb026a133c97b937d04420112009c01300150066013800b00660044002803b0112006407980fe804f001401340338656004401980a904ea00fa019c03327fe0024008800b04ea0bac04591c9003e0d6409a403fa7fe002a019c07f00122cd400282eb17ca03dc01993ff12a500ce03f8005254600ca004c01d00123a8c53f4009803a0044004813726fe2a74554803f00724ffc5574009869a00440048275001501060728fe8807f074c0e780088067013c0018032801b004403782d305922b2a001c4a5001a000c02b8299053e001c0788053000a007c11680670082002c03e801d119200fc01d8001041e020c02380aa8007003402b8299053e0a9425280f103d6014c00f822d045e034c91c803f1d460d24001964b090224bc0ff858a807f046c005807d003a171401d80ab04e2012201dc26f002709d4008400d80260d3414c8007000a007c005807d003a4c24168923f02260034069861880270d3403f829f054a00fc0038013003e002c03e801d00ea0a44168960d1f4e453401b80f480270a7c237810b09aa133c1a6807f000e1774005802f023e0c04009403780b60174004402d80160524017807d023e570c00e4027804e04940ef4027801601dc13a80f2803301f4265801c80170014003800b003202146548d2f00b6000200cc007001609cc00c80f300010066005805b0031002e008807d0d3a01a40168bd700fe2f4426380a703a6032c013836900161f82016c037179a00b40538011007601f201bc02d0dda) (ReplayFast.packedGroup 2 0x2001400382a10019000600380050bba0004001829f053200dc00583672dda042c00480130326006424e834d0071002e0008007000a177400182990062003c93e801e800300ac00380050bba00840058367024a002400b8001003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34632 : (runProg 6 (evenMask 217) (s34632,get4 s34632 0) p34632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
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
  intro h24 h36 h76 h82 h86 h88 h90 h92 h100 h102 h104 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34632 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R Z6934 u92 92),(R u1 Z3 1)⟩,⟨Z963,(R Z4721 u120 120),Z7811,Z963⟩,⟨Z2089,(R Z5308 u84 84),Z2089,Z2089⟩,⟨(R (R Z2778 u22 22) u38 38),Z6283,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z249,Z3763,Z7134,Z249⟩,⟨(R Z1260 u26 26),(R Z4906 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2186,Z5726,Z2186,Z2186⟩,⟨(R u63 Z3025 63),Z6499,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4008,Z7463,(R Z484 u26 26)⟩,⟨Z1516,(R Z5038 u76 76),Z1516,Z1516⟩,⟨Z2347,(R Z5870 u120 120),Z2347,Z2347⟩,⟨Z3197,Z6628,Z3197,Z3197⟩⟩,⟨⟨Z710,Z4356,(R Z7681 u92 92),Z710⟩,⟨(R Z1815 u100 100),(R Z5180 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2531 113),Z6072,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,Z6783,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3639,Z6992,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1023,(R Z4749 u76 76),Z7850,Z1023⟩,⟨Z2133,Z5460,Z2133,Z2133⟩,⟨(R u127 Z2849 127),Z6332,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3828,Z7165,(R u15 Z308 15)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z4929 u76 76) u84 84),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2240,Z5746,Z2240,Z2240⟩,⟨Z3085,Z6532,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z551 79),(R Z4080 u76 76),Z7588,(R u79 Z551 79)⟩,⟨(R u86 Z1541 86),(R (R Z5054 u76 76) u120 120),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u102 Z2376 102),Z5980,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3224,Z6683,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z741 15),Z4492,Z7708,(R u15 Z741 15)⟩,⟨(R (R u36 Z1844 36) u40 40),(R Z5216 u84 84),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u49 Z2598 49),Z6100,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,(R Z6825 u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,Z7067,(R u65 Z118 65)⟩,⟨(R u86 Z1112 86),(R Z4780 u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2149,Z5597,Z2149,Z2149⟩,⟨(R u113 Z2943 113),Z6430,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3866,(R Z7341 u92 92),(R u24 Z359 24)⟩,⟨Z1399,(R Z4983 u76 76),Z1399,Z1399⟩,⟨(R u36 Z2256 36),Z5827,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3118,Z6560,Z3118,Z3118⟩⟩,⟨⟨Z618,Z4168,(R Z7634 u92 92),Z618⟩,⟨(R u24 Z1617 24),Z5096,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u102 Z2392 102),Z6008,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3249 127),Z6707,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z758,Z4551,Z7738,Z758⟩,⟨(R u102 Z1956 102),(R Z5254 u84 84),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2647,Z6136,Z2647,Z2647⟩,⟨Z3454,Z6843,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z3733,(R Z7115 u92 92),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨Z1181,(R Z4846 u120 120),Z1181,Z1181⟩,⟨Z2170,(R Z5651 u120 120),Z2170,Z2170⟩,⟨(R Z2989 u26 26),(R Z6472 u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3898 u76 76),Z7415,(R u65 Z437 65)⟩,⟨Z1468,(R Z5005 u76 76),Z1468,Z1468⟩,⟨(R (R Z2294 u76 76) u100 100),Z5848,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u127 Z3154 127),Z6595,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z669,(R Z4236 u84 84),(R Z7656 u92 92),Z669⟩,⟨Z1712,Z5143,Z1712,Z1712⟩,⟨Z2477,Z6039,Z2477,Z2477⟩,⟨(R u63 Z3267 63),(R Z6736 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4668,Z7773,(R u79 Z794 79)⟩,⟨Z1996,(R Z5291 u84 84),Z1996,Z1996⟩,⟨(R u49 Z2706 49),Z6234,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3522,Z6873,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3613,Z6970,(R u1 Z7 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z4732,Z7833,(R (R Z967 u81 81) u84 84)⟩,⟨Z2105,(R Z5312 u84 84),Z2105,Z2105⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6288,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3771,Z7142,(R (R Z271 u22 22) u38 38)⟩,⟨(R u90 Z1267 90),(R Z4913 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2191,Z5731,Z2191,Z2191⟩,⟨(R u63 Z3037 63),Z6510,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4032,Z7467,(R u90 Z495 90)⟩,⟨(R u86 Z1528 86),(R Z5042 u76 76),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2352,Z5934,Z2352,Z2352⟩,⟨Z3201,Z6660,Z3201,Z3201⟩⟩,⟨⟨Z719,Z4428,(R Z7685 u92 92),Z719⟩,⟨(R u36 Z1822 36),Z5185,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2537 113),Z6082,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3323,(R Z6806 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,Z7006,(R u1 Z40 1)⟩,⟨(R Z1048 u22 22),Z4756,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2137,Z5490,Z2137,Z2137⟩,⟨(R u24 Z2872 24),Z6340,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z320 15),Z3845,Z7170,(R u15 Z320 15)⟩,⟨Z1341,(R (R Z4933 u76 76) u84 84),Z1341,Z1341⟩,⟨(R u36 Z2244 36),(R Z5750 u120 120),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3092,Z6538,Z3092,Z3092⟩⟩,⟨⟨(R Z562 u76 76),(R Z4104 u76 76),Z7604,(R Z562 u76 76)⟩,⟨(R u90 Z1545 90),(R Z5060 u84 84),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2380,(R Z5984 u92 92),Z2380,Z2380⟩,⟨Z3228,Z6687,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z745 79),Z4508,Z7722,(R u79 Z745 79)⟩,⟨(R Z1893 u38 38),(R Z5221 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2609 49),Z6110,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3412,Z6829,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3686,Z7078,(R u65 Z129 65)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4800,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2153,Z5604,Z2153,Z2153⟩,⟨(R u113 Z2955 113),Z6440,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 Z386 104),Z3875,Z7352,(R u104 Z386 104)⟩,⟨Z1403,(R Z4987 u76 76),Z1403,Z1403⟩,⟨(R u36 Z2260 36),(R Z5832 u120 120),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R Z3122 u92 92),Z6566,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4180 u120 120),(R Z7640 u92 92),(R u15 Z632 15)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5115,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2401,Z6015,Z2401,Z2401⟩,⟨(R u127 Z3253 127),Z6712,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4632,Z7754,(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5260 u84 84),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u36 Z2661 36),Z6148,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3462,Z6847,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R (R (R Z193 u66 66) u76 76) u84 84) u100 100),Z3742,Z7119,(R (R (R (R Z193 u66 66) u76 76) u84 84) u100 100)⟩,⟨(R u24 Z1190 24),Z4857,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2174,Z5657,Z2174,Z2174⟩,⟨(R u90 Z2995 90),(R Z6479 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z447 65),Z3930,(R Z7429 u92 92),(R u65 Z447 65)⟩,⟨Z1473,(R (R Z5009 u76 76) u120 120),Z1473,Z1473⟩,⟨Z2318,Z5853,Z2318,Z2318⟩,⟨(R u127 Z3166 127),Z6607,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z678,(R (R Z4243 u84 84) u120 120),(R Z7662 u92 92),Z678⟩,⟨Z1765,Z5147,Z1765,Z1765⟩,⟨Z2493,Z6052,Z2493,Z2493⟩,⟨(R u63 Z3271 63),Z6742,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4681 u120 120),Z7787,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2004 104),(R Z5296 u84 84),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2727 113),(R Z6248 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3553,Z6878,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R Z6977 u92 92),(R u1 Z15 1)⟩,⟨(R u24 Z977 24),(R Z4738 u76 76),Z7841,(R u24 Z977 24)⟩,⟨Z2112,Z5437,Z2112,Z2112⟩,⟨(R u63 Z2814 63),Z6310,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u86 Z281 86),Z3810,Z7149,(R u86 Z281 86)⟩,⟨Z1280,(R Z4917 u76 76),Z1280,Z1280⟩,⟨Z2214,(R Z5735 u120 120),Z2214,Z2214⟩,⟨(R u127 Z3051 127),Z6516,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4048,(R Z7577 u92 92),(R u15 Z513 15)⟩,⟨(R u90 Z1533 90),(R Z5046 u76 76),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2360,Z5955,Z2360,Z2360⟩,⟨Z3210,Z6671,Z3210,Z3210⟩⟩,⟨⟨Z723,Z4452,Z7693,Z723⟩,⟨(R u36 Z1832 36),Z5189,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2544 49),Z6088,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,Z6815,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3656,Z7027,(R u1 Z89 1)⟩,⟨(R u86 Z1057 86),(R Z4765 u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2141,Z5499,Z2141,Z2141⟩,⟨(R u49 Z2914 49),Z6346,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3854,Z7299,(R u79 Z335 79)⟩,⟨Z1362,(R Z4955 u76 76),Z1362,Z1362⟩,⟨Z2248,Z5818,Z2248,Z2248⟩,⟨Z3097,Z6547,Z3097,Z3097⟩⟩,⟨⟨Z579,(R Z4120 u76 76),Z7618,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5067 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2384,Z5991,Z2384,Z2384⟩,⟨(R u63 Z3237 63),Z6695,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4532,Z7727,(R u79 Z749 79)⟩,⟨(R u102 Z1899 102),(R Z5240 u84 84),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2623 113),Z6125,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3418,Z6834,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3703,Z7106,(R u36 Z148 36)⟩,⟨(R u24 Z1133 24),Z4809,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2158,Z5628,Z2158,Z2158⟩,⟨Z2966,(R Z6450 u92 92),Z2966,Z2966⟩⟩,⟨⟨(R Z400 u88 88),Z3879,Z7372,(R Z400 u88 88)⟩,⟨Z1413,(R Z4991 u76 76),Z1413,Z1413⟩,⟨Z2271,Z5839,Z2271,Z2271⟩,⟨(R u63 Z3126 63),Z6572,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4204 u84 84),(R Z7644 u92 92),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5125,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6020,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),Z6720,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4648,Z7759,(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5264 u84 84),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u36 Z2667 36),Z6153,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3498,Z6852,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3747,Z7124,(R u1 Z201 1)⟩,⟨(R u24 Z1200 24),Z4878,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2178,Z5689,Z2178,Z2178⟩,⟨(R u90 Z3004 90),(R Z6486 u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z459,Z3966,Z7441,Z459⟩,⟨Z1495,(R Z5030 u76 76),Z1495,Z1495⟩,⟨Z2331,Z5858,Z2331,Z2331⟩,⟨Z3183,Z6612,Z3183,Z3183⟩⟩,⟨⟨Z690,Z4320,(R Z7673 u92 92),Z690⟩,⟨Z1783,Z5172,Z1783,Z1783⟩,⟨(R u49 Z2509 49),Z6059,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),Z6747,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z935,Z4696,Z7791,Z935⟩,⟨Z2029,(R (R Z5300 u84 84) u120 120),Z2029,Z2029⟩,⟨(R u113 Z2743 113),Z6256,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3561,Z6882,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R Z6981 u92 92),(R u65 Z27 65)⟩,⟨(R u24 Z987 24),(R Z4745 u76 76),Z7846,(R u24 Z987 24)⟩,⟨Z2121,(R Z5451 u120 120),Z2121,Z2121⟩,⟨(R u63 Z2824 63),Z6320,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3816,Z7160,(R u102 (R u86 Z289 86) 102)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z4922 u76 76) u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2223,(R Z5740 u120 120),Z2223,Z2223⟩,⟨(R u127 Z3062 127),Z6526,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4056 u76 76) u84 84),Z7584,(R u15 Z525 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5050 u76 76),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R Z2369 u38 38),Z5966,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3216,Z6676,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z732 15),Z4468,Z7701,(R u15 Z732 15)⟩,⟨(R (R u36 Z1839 36) u40 40),(R Z5210 u84 84),(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨Z2594,Z6095,Z2594,Z2594⟩,⟨Z3357,(R Z6820 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3663,Z7035,(R u1 Z104 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z4773 u84 84),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2145,Z5505,Z2145,Z2145⟩,⟨(R u49 Z2926 49),Z6410,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3861,Z7331,(R u79 Z344 79)⟩,⟨(R Z1389 u92 92),(R Z4964 u76 76),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2252,Z5822,Z2252,Z2252⟩,⟨Z3108,Z6555,Z3108,Z3108⟩⟩,⟨⟨Z587,Z4144,Z7629,Z587⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5071 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u102 Z2388 102),Z5996,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3242 63),Z6700,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4543 u120 120),Z7733,(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5245 u84 84),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2634 113),Z6130,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,Z6838,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3716,(R Z7110 u92 92),(R u36 Z159 36)⟩,⟨(R Z1176 u88 88),Z4827,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2166,Z5643,Z2166,Z2166⟩,⟨Z2979,(R Z6456 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z415 1),Z3883,Z7394,(R u1 Z415 1)⟩,⟨Z1454,(R (R Z4999 u76 76) u120 120),Z1454,Z1454⟩,⟨(R (R Z2290 u76 76) u100 100),Z5843,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u63 Z3140 63),Z6587,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4212 u84 84),(R Z7649 u92 92),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5135 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6030,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),Z6727,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4660,Z7765,(R u79 Z787 79)⟩,⟨(R u102 Z1975 102),(R Z5286 u84 84),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R (R (R Z2696 u84 84) u100 100) u114 114) u120 120),Z6160,(R (R (R (R Z2696 u84 84) u100 100) u114 114) u120 120),(R (R (R (R Z2696 u84 84) u100 100) u114 114) u120 120)⟩,⟨Z3510,Z6859,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3759,Z7128,(R u65 Z238 65)⟩,⟨Z1235,(R Z4898 u120 120),Z1235,Z1235⟩,⟨Z2182,(R Z5702 u120 120),Z2182,Z2182⟩,⟨Z3018,(R Z6492 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R Z480 u26 26),(R Z3984 u84 84),Z7452,(R Z480 u26 26)⟩,⟨Z1500,(R Z5034 u76 76),Z1500,Z1500⟩,⟨Z2342,Z5865,Z2342,Z2342⟩,⟨Z3189,Z6620,Z3189,Z3189⟩⟩,⟨⟨Z695,Z4340,(R Z7677 u92 92),Z695⟩,⟨Z1811,Z5176,Z1811,Z1811⟩,⟨(R u49 Z2515 49),Z6064,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3297 127),Z6776,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z941,Z4708,Z7795,Z941⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z5304 u84 84) u120 120),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2755,Z6272,Z2755,Z2755⟩,⟨Z3579,Z6898,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,Z6938,(R u1 Z4 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z4724 u120 120),Z7814,(R (R Z964 u81 81) u84 84)⟩,⟨Z2095,(R Z5309 u84 84),Z2095,Z2095⟩,⟨(R (R Z2779 u22 22) u38 38),Z6284,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z258,Z3764,Z7136,Z258⟩,⟨(R u90 Z1262 90),(R Z4908 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2187,Z5727,Z2187,Z2187⟩,⟨(R u63 Z3031 63),Z6500,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z485 u26 26),Z4020,Z7464,(R Z485 u26 26)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5039 u76 76) u120 120),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2348,Z5871,Z2348,Z2348⟩,⟨Z3198,Z6654,Z3198,Z3198⟩⟩,⟨⟨Z715,(R Z4360 u120 120),(R Z7682 u92 92),Z715⟩,⟨Z1817,Z5182,Z1817,Z1817⟩,⟨(R u113 Z2532 113),Z6078,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3319,Z6784,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,Z6998,(R u1 Z36 1)⟩,⟨Z1037,(R Z4750 u76 76),Z7851,Z1037⟩,⟨Z2134,(R Z5461 u120 120),Z2134,Z2134⟩,⟨(R u127 Z2850 127),Z6335,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3829,Z7166,(R u15 Z309 15)⟩,⟨(R u90 Z1333 90),(R (R Z4930 u76 76) u84 84),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2241,(R Z5747 u120 120),Z2241,Z2241⟩,⟨Z3086,Z6534,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z555 79),(R Z4092 u76 76),Z7594,(R u79 Z555 79)⟩,⟨Z1542,(R (R Z5055 u76 76) u120 120),Z1542,Z1542⟩,⟨Z2377,(R Z5981 u92 92),Z2377,Z2377⟩,⟨Z3225,Z6684,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z742 79),Z4496,Z7709,(R u79 Z742 79)⟩,⟨Z1871,(R Z5218 u84 84),Z1871,Z1871⟩,⟨(R u49 Z2606 49),Z6106,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3380,(R Z6826 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R Z7070 u92 92),(R u65 Z126 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z4781 u84 84) u120 120),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2150,Z5601,Z2150,Z2150⟩,⟨(R u113 Z2946 113),Z6432,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3868,Z7343,(R u24 Z365 24)⟩,⟨Z1400,(R Z4984 u76 76),Z1400,Z1400⟩,⟨(R u36 Z2257 36),Z5828,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R Z3119 u92 92),Z6562,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z621 15),Z4169,(R Z7637 u92 92),(R u15 Z621 15)⟩,⟨(R u24 Z1621 24),Z5098,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2393,Z6010,Z2393,Z2393⟩,⟨(R u127 Z3250 127),Z6708,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4552,Z7739,(R u15 Z759 15)⟩,⟨(R u102 Z1959 102),(R (R Z5255 u84 84) u120 120),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u36 Z2653 36),Z6139,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3456,Z6844,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),Z3735,(R Z7116 u92 92),(R (R (R Z189 u66 66) u76 76) u100 100)⟩,⟨(R u24 Z1187 24),Z4852,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2171,Z5652,Z2171,Z2171⟩,⟨(R Z2990 u26 26),(R Z6474 u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),Z3902,Z7417,(R u65 Z440 65)⟩,⟨Z1469,(R Z5006 u76 76),Z1469,Z1469⟩,⟨Z2295,Z5849,Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z6596,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,(R Z4237 u84 84),(R Z7657 u92 92),Z671⟩,⟨(R u36 Z1727 36),Z5144,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R Z2478 u40 40),Z6040,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3268 63),Z6737,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z810 u76 76),Z4672,Z7782,(R Z810 u76 76)⟩,⟨(R Z1998 u40 40),(R Z5292 u84 84),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2707 49),Z6242,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,Z6874,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R Z6971 u92 92),(R u1 Z8 1)⟩,⟨(R Z969 u81 81),(R Z4733 u76 76),Z7834,(R Z969 u81 81)⟩,⟨Z2107,Z5431,Z2107,Z2107⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6290,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3773,Z7143,(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 Z1268 90),(R Z4914 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2203,Z5732,Z2203,Z2203⟩,⟨(R u127 Z3045 127),Z6511,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4036,Z7478,(R u90 Z504 90)⟩,⟨Z1530,(R Z5043 u76 76),Z1530,Z1530⟩,⟨Z2354,Z5935,Z2354,Z2354⟩,⟨Z3203,Z6664,Z3203,Z3203⟩⟩,⟨⟨Z720,Z4440,(R Z7687 u92 92),Z720⟩,⟨(R u36 Z1826 36),Z5186,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6083,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3324,Z6807,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,Z7007,(R u1 Z42 1)⟩,⟨(R u86 Z1051 86),Z4757,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2138,(R Z5491 u120 120),Z2138,Z2138⟩,⟨(R u24 Z2874 24),Z6342,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u79 Z328 79),Z3847,Z7171,(R u79 Z328 79)⟩,⟨Z1343,(R (R (R Z4934 u76 76) u84 84) u120 120),Z1343,Z1343⟩,⟨Z2245,(R Z5751 u120 120),Z2245,Z2245⟩,⟨Z3094,Z6539,Z3094,Z3094⟩⟩,⟨⟨Z567,(R Z4108 u76 76),Z7606,Z567⟩,⟨(R u86 Z1546 86),(R Z5061 u84 84),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2381,Z5987,Z2381,Z2381⟩,⟨Z3229,Z6688,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z746 79),Z4512,Z7723,(R u79 Z746 79)⟩,⟨(R Z1894 u38 38),(R Z5235 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2610 49),Z6120,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3413,Z6830,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3688,Z7081,(R u65 Z130 65)⟩,⟨Z1129,Z4801,Z1129,Z1129⟩,⟨Z2154,(R Z5605 u120 120),Z2154,Z2154⟩,⟨(R u113 Z2958 113),Z6444,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3876,Z7357,(R u104 Z392 104)⟩,⟨Z1404,(R (R Z4988 u76 76) u120 120),Z1404,Z1404⟩,⟨Z2261,Z5833,Z2261,Z2261⟩,⟨(R Z3123 u92 92),Z6567,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u15 Z633 15),Z4184,(R Z7641 u92 92),(R u15 Z633 15)⟩,⟨(R Z1656 u88 88),Z5116,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6016,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),Z6713,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4636,Z7755,(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5261 u84 84),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u36 Z2664 36),Z6150,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3463,Z6848,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z194,Z3743,Z7120,Z194⟩,⟨(R u24 Z1191 24),Z4858,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2175,Z5659,Z2175,Z2175⟩,⟨(R u90 Z2998 90),(R Z6480 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z450 65),Z3954,(R Z7430 u92 92),(R u65 Z450 65)⟩,⟨Z1490,(R Z5010 u76 76),Z1490,Z1490⟩,⟨Z2319,Z5855,Z2319,Z2319⟩,⟨Z3175,Z6608,Z3175,Z3175⟩⟩,⟨⟨Z682,(R (R Z4244 u84 84) u120 120),(R Z7663 u92 92),Z682⟩,⟨(R u36 Z1770 36),Z5167,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u104 Z2497 104),(R Z6054 u92 92),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3272 63),Z6744,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z917,(R Z4684 u120 120),Z7788,Z917⟩,⟨(R u104 Z2006 104),(R Z5297 u84 84),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2731 113),Z6250,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3555,Z6879,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R Z6978 u92 92),(R u1 Z18 1)⟩,⟨Z978,(R Z4739 u76 76),Z7843,Z978⟩,⟨Z2113,Z5439,Z2113,Z2113⟩,⟨(R u63 Z2815 63),Z6311,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3811,Z7151,(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1287 u81 81),(R (R Z4918 u76 76) u120 120),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2217,Z5736,Z2217,Z2217⟩,⟨(R u127 Z3056 127),Z6519,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4049 u76 76),Z7578,(R u15 Z517 15)⟩,⟨(R u86 Z1534 86),(R Z5047 u76 76),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2361,Z5956,Z2361,Z2361⟩,⟨Z3211,Z6672,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z727 15),Z4456,Z7694,(R u15 Z727 15)⟩,⟨(R u36 Z1833 36),(R Z5191 u120 120),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2546 49),Z6091,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,Z6817,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3658,Z7028,(R u1 Z91 1)⟩,⟨(R u86 Z1058 86),(R Z4769 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2142,Z5502,Z2142,Z2142⟩,⟨(R u49 Z2917 49),Z6348,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3858,Z7321,(R u79 Z340 79)⟩,⟨Z1364,(R Z4960 u76 76),Z1364,Z1364⟩,⟨Z2249,Z5819,Z2249,Z2249⟩,⟨Z3099,Z6548,Z3099,Z3099⟩⟩,⟨⟨Z580,(R Z4124 u84 84),Z7619,Z580⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5068 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u102 Z2385 102),Z5992,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u63 Z3238 63),Z6696,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4536,Z7729,(R u79 Z750 79)⟩,⟨(R u102 Z1906 102),(R Z5241 u84 84),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2624 113),Z6126,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3420,Z6835,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z149,Z3704,(R Z7107 u92 92),Z149⟩,⟨Z1148,(R Z4810 u120 120),Z1148,Z1148⟩,⟨Z2163,Z5632,Z2163,Z2163⟩,⟨Z2968,(R Z6452 u92 92),Z2968,Z2968⟩⟩,⟨⟨Z406,Z3880,Z7383,Z406⟩,⟨Z1414,(R Z4996 u76 76),Z1414,Z1414⟩,⟨Z2274,(R Z5840 u120 120),Z2274,Z2274⟩,⟨(R u63 Z3127 63),Z6580,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4208 u84 84),(R Z7646 u92 92),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5126,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6023,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3258 127),Z6721,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4651,Z7760,(R u15 Z767 15)⟩,⟨(R u102 Z1967 102),(R (R Z5265 u84 84) u120 120),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2669,Z6155,Z2669,Z2669⟩,⟨Z3500,Z6853,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3749,Z7125,(R u1 Z206 1)⟩,⟨(R u24 Z1201 24),Z4885,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2179,(R Z5690 u120 120),Z2179,Z2179⟩,⟨(R u90 Z3007 90),(R Z6487 u92 92),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z460,(R Z3976 u76 76),Z7444,Z460⟩,⟨Z1496,(R Z5031 u76 76),Z1496,Z1496⟩,⟨Z2338,Z5859,Z2338,Z2338⟩,⟨Z3185,Z6615,Z3185,Z3185⟩⟩,⟨⟨Z691,Z4324,(R Z7674 u92 92),Z691⟩,⟨Z1784,Z5173,Z1784,Z1784⟩,⟨(R u49 Z2510 49),Z6060,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3293 127),(R Z6767 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z936,(R Z4700 u120 120),Z7792,Z936⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5301 u84 84),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2745 113),Z6260,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3572,(R Z6889 u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,Z6982,(R u65 Z28 65)⟩,⟨(R u24 Z988 24),(R Z4746 u76 76),Z7847,(R u24 Z988 24)⟩,⟨Z2122,Z5453,Z2122,Z2122⟩,⟨(R u63 Z2826 63),Z6326,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3817,Z7162,(R u102 (R u86 Z293 86) 102)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z4924 u76 76) u84 84),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2236,Z5742,Z2236,Z2236⟩,⟨(R u127 Z3063 127),Z6528,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4064 u76 76),Z7585,(R u15 Z530 15)⟩,⟨(R u90 Z1538 90),(R (R Z5051 u76 76) u120 120),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2370 u38 38),Z5967,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3217,Z6678,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z734 15),Z4472,Z7702,(R u15 Z734 15)⟩,⟨(R (R u36 Z1840 36) u40 40),(R Z5211 u84 84),(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨(R u49 Z2595 49),Z6096,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3372,(R Z6821 u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,(R Z7056 u92 92),(R u65 Z115 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z4777 u84 84),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2146,(R Z5506 u120 120),Z2146,Z2146⟩,⟨(R u49 Z2930 49),Z6411,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3862,(R Z7332 u92 92),(R u79 Z346 79)⟩,⟨(R Z1390 u92 92),(R Z4965 u76 76),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u36 Z2253 36),Z5824,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3109,Z6556,Z3109,Z3109⟩⟩,⟨⟨Z588,Z4148,Z7631,Z588⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5072 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u102 Z2389 102),Z5999,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3244 63),Z6703,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4544 u120 120),Z7735,(R u79 Z754 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5246 u84 84),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2635 113),Z6131,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3439,Z6839,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3718,(R Z7112 u92 92),(R u36 Z160 36)⟩,⟨(R Z1177 u88 88),(R Z4835 u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2167,Z5646,Z2167,Z2167⟩,⟨Z2986,(R Z6460 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z421 1),Z3884,Z7395,(R u1 Z421 1)⟩,⟨Z1456,(R Z5000 u76 76),Z1456,Z1456⟩,⟨(R Z2291 u76 76),Z5845,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u127 Z3151 127),Z6588,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4224 u84 84),(R Z7650 u92 92),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5140,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2454,Z6031,Z2454,Z2454⟩,⟨Z3264,Z6728,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z788 79),(R Z4661 u120 120),Z7766,(R u79 Z788 79)⟩,⟨Z1977,(R Z5287 u84 84),Z1977,Z1977⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),Z6163,(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,⟨Z3514,Z6860,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3760,Z7131,(R u65 Z239 65)⟩,⟨(R Z1256 u26 26),(R Z4901 u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2183,Z5704,Z2183,Z2183⟩,⟨(R u63 Z3019 63),Z6494,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z481,Z3992,Z7453,Z481⟩,⟨Z1503,(R Z5035 u76 76),Z1503,Z1503⟩,⟨Z2343,(R Z5867 u120 120),Z2343,Z2343⟩,⟨Z3194,Z6623,Z3194,Z3194⟩⟩,⟨⟨Z702,Z4344,(R Z7678 u92 92),Z702⟩,⟨(R Z1812 u100 100),Z5177,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2518 49),Z6067,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3300 127),Z6777,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z960,(R Z4712 u120 120),Z7796,Z960⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u120 120),(R Z5305 u84 84),(R (R u104 (R Z2081 u100 100) 104) u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120)⟩,⟨Z2764,Z6276,Z2764,Z2764⟩,⟨Z3589,Z6900,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3601,Z6963,(R u1 Z5 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z4728 u120 120),Z7816,(R (R Z965 u81 81) u84 84)⟩,⟨Z2096,(R (R Z5310 u84 84) u120 120),Z2096,Z2096⟩,⟨(R u102 Z2787 102),Z6286,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3765,Z7139,(R Z269 u38 38)⟩,⟨(R u90 Z1264 90),(R Z4909 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2188,Z5728,Z2188,Z2188⟩,⟨(R u63 Z3035 63),Z6503,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4024,Z7465,(R u90 Z491 90)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5040 u76 76),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2349,(R Z5872 u120 120),Z2349,Z2349⟩,⟨Z3199,Z6656,Z3199,Z3199⟩⟩,⟨⟨Z716,Z4364,(R Z7683 u92 92),Z716⟩,⟨(R u36 Z1820 36),Z5183,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2534 113),Z6079,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,Z6785,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,Z7004,(R u1 Z37 1)⟩,⟨(R Z1045 u22 22),(R Z4751 u84 84),Z7852,(R Z1045 u22 22)⟩,⟨Z2135,Z5462,Z2135,Z2135⟩,⟨(R u127 Z2852 127),Z6336,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3830,Z7167,(R u15 Z315 15)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z4931 u76 76) u84 84),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2242,Z5748,Z2242,Z2242⟩,⟨Z3087,Z6535,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z556 79),(R Z4096 u76 76),Z7596,(R u79 Z556 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5056 u76 76),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2378,(R Z5982 u92 92),Z2378,Z2378⟩,⟨Z3226,Z6685,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z743 79),Z4500,Z7719,(R u79 Z743 79)⟩,⟨Z1885,(R (R Z5219 u84 84) u120 120),Z1885,Z1885⟩,⟨(R u49 Z2607 49),Z6107,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3392,(R Z6827 u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3683,Z7071,(R u65 Z127 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z4782 u84 84),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2151,Z5602,Z2151,Z2151⟩,⟨(R u113 Z2947 113),Z6435,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3873,Z7345,(R Z375 u40 40)⟩,⟨Z1401,(R Z4985 u76 76),Z1401,Z1401⟩,⟨Z2258,(R Z5829 u120 120),Z2258,Z2258⟩,⟨(R Z3120 u92 92),Z6563,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z622 15),Z4172,(R Z7638 u92 92),(R u15 Z622 15)⟩,⟨Z1629,(R Z5099 u120 120),Z1629,Z1629⟩,⟨(R u102 Z2394 102),Z6011,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3251 127),Z6710,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4624,Z7740,(R u15 Z760 15)⟩,⟨(R u102 Z1960 102),(R Z5256 u84 84),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u36 Z2655 36),Z6140,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3458,Z6845,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z3739,(R Z7117 u92 92),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R u24 Z1188 24),Z4855,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2172,Z5655,Z2172,Z2172⟩,⟨(R Z2991 u26 26),(R Z6476 u92 92),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),Z3914,Z7422,(R u65 Z441 65)⟩,⟨Z1470,(R Z5007 u76 76),Z1470,Z1470⟩,⟨Z2300,(R Z5850 u120 120),Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z6599,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z676,(R Z4240 u84 84),(R Z7658 u92 92),Z676⟩,⟨(R Z1737 u38 38),(R Z5145 u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2479 u40 40),Z6042,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3269 63),Z6738,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4676,Z7783,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2001 u40 40),(R Z5294 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2712 49),Z6244,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3525,Z6875,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R Z6974 u92 92),(R u1 Z9 1)⟩,⟨(R u24 Z975 24),(R (R Z4734 u76 76) u84 84),Z7836,(R u24 Z975 24)⟩,⟨Z2108,Z5432,Z2108,Z2108⟩,⟨Z2806,Z6292,Z2806,Z2806⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3774,Z7144,(R (R Z273 u22 22) u38 38)⟩,⟨(R u90 Z1271 90),(R Z4915 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2204,Z5733,Z2204,Z2204⟩,⟨(R u127 Z3049 127),Z6514,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R Z4040 u120 120),Z7485,(R (R Z507 u66 66) u76 76)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5044 u76 76) u120 120),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2355,Z5942,Z2355,Z2355⟩,⟨Z3208,Z6667,Z3208,Z3208⟩⟩,⟨⟨Z721,Z4444,Z7688,Z721⟩,⟨(R u36 Z1827 36),(R Z5187 u120 120),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2542 49),Z6084,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,Z6808,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3652,Z7013,(R u1 Z44 1)⟩,⟨(R u86 Z1052 86),Z4761,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2139,Z5493,Z2139,Z2139⟩,⟨(R Z2880 u40 40),Z6343,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z3848,Z7172,(R u79 Z331 79)⟩,⟨Z1344,(R (R Z4935 u76 76) u84 84),Z1344,Z1344⟩,⟨Z2246,Z5752,Z2246,Z2246⟩,⟨Z3095,Z6540,Z3095,Z3095⟩⟩,⟨⟨Z568,(R (R Z4112 u76 76) u120 120),Z7608,Z568⟩,⟨Z1553,(R Z5062 u84 84),Z1553,Z1553⟩,⟨(R u102 Z2382 102),Z5988,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3233 63),Z6691,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4524,Z7724,(R u79 Z747 79)⟩,⟨(R Z1896 u38 38),(R Z5236 u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2621 113),(R Z6122 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3415,Z6831,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z139,Z3697,Z7101,Z139⟩,⟨(R u24 Z1130 24),Z4802,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2155,Z5606,Z2155,Z2155⟩,⟨Z2961,Z6446,Z2961,Z2961⟩⟩,⟨⟨(R u104 Z394 104),Z3877,Z7365,(R u104 Z394 104)⟩,⟨Z1411,(R Z4989 u76 76),Z1411,Z1411⟩,⟨(R u36 Z2262 36),Z5834,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3124,Z6568,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z634 15),Z4188,(R Z7642 u92 92),(R u15 Z634 15)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5122,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6018,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3255 127),Z6715,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4640 u120 120),Z7756,(R u15 Z764 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5262 u84 84),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2665,Z6151,Z2665,Z2665⟩,⟨Z3465,Z6850,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3745,Z7122,(R u1 Z195 1)⟩,⟨(R u24 Z1192 24),Z4876,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2176,(R Z5660 u120 120),Z2176,Z2176⟩,⟨(R u90 Z3001 90),(R Z6482 u92 92),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z452 65),Z3958,(R Z7433 u92 92),(R u65 Z452 65)⟩,⟨Z1493,(R Z5011 u76 76),Z1493,Z1493⟩,⟨Z2327,Z5856,Z2327,Z2327⟩,⟨Z3177,Z6610,Z3177,Z3177⟩⟩,⟨⟨Z688,(R Z4248 u84 84),(R Z7665 u92 92),Z688⟩,⟨(R u36 Z1771 36),Z5168,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u104 Z2498 104),(R Z6056 u92 92),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3273 63),Z6745,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z922,Z4688,Z7789,Z922⟩,⟨(R u104 Z2009 104),(R Z5298 u84 84),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2732 113),Z6254,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3559,Z6880,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R Z6979 u92 92),(R u65 Z24 65)⟩,⟨Z979,(R Z4740 u76 76),Z7844,Z979⟩,⟨Z2115,(R Z5440 u120 120),Z2115,Z2115⟩,⟨(R u63 Z2821 63),Z6312,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u86 Z287 86),Z3813,Z7158,(R u86 Z287 86)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z4919 u76 76),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2218,Z5737,Z2218,Z2218⟩,⟨(R u127 Z3057 127),Z6520,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4051 u76 76),Z7579,(R u15 Z518 15)⟩,⟨(R u86 Z1535 86),(R (R Z5048 u76 76) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2364,Z5959,Z2364,Z2364⟩,⟨Z3214,Z6674,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z730 15),(R Z4460 u120 120),Z7696,(R u15 Z730 15)⟩,⟨(R u36 Z1834 36),Z5192,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2547 49),Z6092,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,(R Z6818 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3660,Z7031,(R u1 Z92 1)⟩,⟨Z1065,(R Z4771 u84 84),Z1065,Z1065⟩,⟨Z2143,(R Z5503 u120 120),Z2143,Z2143⟩,⟨(R u49 Z2920 49),(R Z6404 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3859,Z7327,(R u79 Z341 79)⟩,⟨Z1366,(R Z4962 u76 76),Z1366,Z1366⟩,⟨(R u36 Z2250 36),(R Z5820 u120 120),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3100,Z6551,Z3100,Z3100⟩⟩,⟨⟨Z581,Z4132,Z7622,Z581⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5069 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2386,Z5994,Z2386,Z2386⟩,⟨(R u63 Z3239 63),Z6697,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4540,Z7730,(R u79 Z751 79)⟩,⟨Z1923,(R Z5243 u84 84),Z1923,Z1923⟩,⟨(R u113 Z2632 113),Z6127,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3432,Z6836,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3706,(R Z7108 u92 92),(R u36 Z150 36)⟩,⟨Z1167,Z4811,Z1167,Z1167⟩,⟨Z2164,(R Z5635 u120 120),Z2164,Z2164⟩,⟨Z2976,(R Z6454 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z411 1),Z3881,Z7389,(R u1 Z411 1)⟩,⟨Z1447,(R Z4997 u76 76),Z1447,Z1447⟩,⟨Z2280,Z5841,Z2280,Z2280⟩,⟨(R u63 Z3128 63),Z6582,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4209 u84 84),(R Z7647 u92 92),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5131,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6027,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),Z6722,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4652,Z7762,(R u15 Z768 15)⟩,⟨(R u102 Z1968 102),(R Z5266 u84 84),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R (R Z2694 u100 100) u114 114) u120 120),Z6156,(R (R (R Z2694 u100 100) u114 114) u120 120),(R (R (R Z2694 u100 100) u114 114) u120 120)⟩,⟨Z3501,Z6854,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3756,Z7126,(R u1 Z207 1)⟩,⟨(R u24 Z1202 24),(R Z4886 u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2180,Z5692,Z2180,Z2180⟩,⟨(R u90 Z3010 90),(R Z6488 u92 92),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z470,Z3980,Z7445,Z470⟩,⟨Z1497,(R Z5032 u76 76),Z1497,Z1497⟩,⟨Z2339,(R Z5863 u120 120),Z2339,Z2339⟩,⟨Z3186,Z6616,Z3186,Z3186⟩⟩,⟨⟨Z693,Z4325,(R Z7675 u92 92),Z693⟩,⟨Z1785,Z5174,Z1785,Z1785⟩,⟨(R u49 Z2511 49),Z6062,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3294 127),Z6768,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z937,Z4701,Z7793,Z937⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5302 u84 84),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2750,Z6263,Z2750,Z2750⟩,⟨Z3575,Z6890,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3635,Z6987,(R u65 Z30 65)⟩,⟨(R u24 Z989 24),(R Z4747 u76 76),Z7848,(R u24 Z989 24)⟩,⟨Z2130,Z5457,Z2130,Z2130⟩,⟨(R u127 Z2846 127),Z6328,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,Z3823,Z7163,Z300⟩,⟨(R u90 Z1324 90),(R (R Z4925 u76 76) u84 84),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2237,Z5743,Z2237,Z2237⟩,⟨Z3071,Z6530,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z531 15),(R Z4072 u76 76),Z7586,(R u15 Z531 15)⟩,⟨(R u90 Z1539 90),(R Z5052 u76 76),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2372 u38 38),Z5968,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3221,Z6680,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z735 15),Z4484,Z7703,(R u15 Z735 15)⟩,⟨(R (R u36 Z1841 36) u40 40),(R Z5214 u84 84),(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R u49 Z2596 49),Z6098,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3375,(R Z6823 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,Z7057,(R u65 Z116 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z4778 u84 84),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2147,(R Z5507 u120 120),Z2147,Z2147⟩,⟨(R u49 Z2932 49),Z6412,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,Z3863,(R Z7338 u92 92),Z353⟩,⟨(R Z1392 u92 92),(R Z4979 u76 76),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2254,(R Z5825 u120 120),Z2254,Z2254⟩,⟨Z3111,Z6558,Z3111,Z3111⟩⟩,⟨⟨Z590,Z4160,Z7632,Z590⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5090,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2390,Z6000,Z2390,Z2390⟩,⟨(R u63 Z3247 63),Z6704,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4548,Z7736,(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5247 u84 84),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2636 113),Z6132,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,Z6840,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3719,(R Z7113 u92 92),(R u36 Z161 36)⟩,⟨(R Z1179 u88 88),Z4836,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2168,Z5648,Z2168,Z2168⟩,⟨(R Z2987 u26 26),(R Z6463 u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),Z3885,Z7396,(R u1 Z426 1)⟩,⟨Z1464,(R Z5001 u76 76),Z1464,Z1464⟩,⟨(R (R Z2292 u76 76) u100 100),Z5846,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3152 127),Z6590,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4228 u84 84),(R Z7651 u92 92),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5141,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2475 u40 40),Z6032,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3265 63),Z6729,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4663 u120 120),Z7767,(R u79 Z792 79)⟩,⟨Z1989,(R Z5288 u84 84),Z1989,Z1989⟩,⟨(R (R (R (R Z2699 u84 84) u100 100) u114 114) u120 120),Z6164,(R (R (R (R Z2699 u84 84) u100 100) u114 114) u120 120),(R (R (R (R Z2699 u84 84) u100 100) u114 114) u120 120)⟩,⟨Z3517,Z6870,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z244,Z3761,Z7132,Z244⟩,⟨(R Z1257 u26 26),(R Z4902 u120 120),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2184,(R Z5706 u120 120),Z2184,Z2184⟩,⟨(R u63 Z3023 63),Z6495,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4000,Z7458,(R Z482 u26 26)⟩,⟨Z1504,(R Z5036 u76 76),Z1504,Z1504⟩,⟨Z2344,Z5868,Z2344,Z2344⟩,⟨Z3195,Z6624,Z3195,Z3195⟩⟩,⟨⟨Z704,Z4348,(R Z7679 u92 92),Z704⟩,⟨(R Z1813 u100 100),Z5178,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2524 49),Z6068,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3316 u120 120),(R Z6781 u92 92),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z961,Z4716,Z7804,Z961⟩,⟨Z2083,(R Z5306 u84 84),Z2083,Z2083⟩,⟨(R (R Z2776 u22 22) u38 38),Z6279,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3591,Z6921,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3604,Z6968,(R u1 Z6 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z4731,Z7817,(R (R Z966 u81 81) u84 84)⟩,⟨Z2104,(R (R Z5311 u84 84) u120 120),Z2104,Z2104⟩,⟨(R u86 Z2788 86),Z6287,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3769,Z7141,(R (R Z270 u22 22) u38 38)⟩,⟨(R u90 Z1265 90),(R Z4910 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2189,(R Z5729 u120 120),Z2189,Z2189⟩,⟨(R u63 Z3036 63),Z6504,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z492,Z4028,Z7466,Z492⟩,⟨(R u90 Z1527 90),(R Z5041 u76 76),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2351,Z5891,Z2351,Z2351⟩,⟨Z3200,Z6659,Z3200,Z3200⟩⟩,⟨⟨Z718,Z4368,(R Z7684 u92 92),Z718⟩,⟨(R u36 Z1821 36),(R Z5184 u120 120),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2535 113),Z6080,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3321,Z6790,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,Z7005,(R u1 Z39 1)⟩,⟨(R Z1046 u22 22),Z4753,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2136,Z5463,Z2136,Z2136⟩,⟨(R u24 Z2863 24),Z6338,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u15 Z318 15),Z3842,Z7169,(R u15 Z318 15)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z4932 u76 76) u84 84),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2243,Z5749,Z2243,Z2243⟩,⟨Z3091,Z6536,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z557 79),(R Z4100 u76 76),Z7602,(R u79 Z557 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5058 u84 84),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u102 Z2379 102),(R Z5983 u92 92),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3227,Z6686,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z744 79),(R Z4504 u120 120),Z7720,(R u79 Z744 79)⟩,⟨(R Z1892 u38 38),(R Z5220 u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2608 49),Z6108,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3395,(R Z6828 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,Z7074,(R u65 Z128 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z4783 u84 84),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2152,Z5603,Z2152,Z2152⟩,⟨(R u113 Z2952 113),Z6436,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3874,Z7350,(R u104 Z383 104)⟩,⟨Z1402,(R Z4986 u76 76),Z1402,Z1402⟩,⟨(R u36 Z2259 36),Z5831,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R Z3121 u92 92),Z6564,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u15 Z631 15),Z4176,(R Z7639 u92 92),(R u15 Z631 15)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5101,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2397,Z6012,Z2397,Z2397⟩,⟨(R u127 Z3252 127),Z6711,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4628,Z7744,(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5257 u84 84),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2658,Z6147,Z2658,Z2658⟩,⟨Z3460,Z6846,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100),Z3741,Z7118,(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100)⟩,⟨(R u24 Z1189 24),(R Z4856 u120 120),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2173,Z5656,Z2173,Z2173⟩,⟨Z2994,(R Z6477 u92 92),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z446 65),Z3922,(R Z7426 u92 92),(R u65 Z446 65)⟩,⟨Z1471,(R Z5008 u76 76),Z1471,Z1471⟩,⟨Z2312,(R Z5851 u120 120),Z2312,Z2312⟩,⟨(R u127 Z3164 127),Z6600,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z677,(R (R Z4241 u84 84) u120 120),(R Z7661 u92 92),Z677⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),Z5146,(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R u104 Z2491 104),Z6043,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u63 Z3270 63),Z6739,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4680,Z7784,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2002 u40 40),(R (R Z5295 u84 84) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2719 49),(R Z6246 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3547,Z6876,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R Z6976 u92 92),(R u1 Z12 1)⟩,⟨(R u24 Z976 24),(R Z4736 u76 76),Z7837,(R u24 Z976 24)⟩,⟨Z2110,Z5435,Z2110,Z2110⟩,⟨(R u63 Z2811 63),Z6306,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u86 Z276 86),Z3794,Z7148,(R u86 Z276 86)⟩,⟨Z1277,(R Z4916 u76 76),Z1277,Z1277⟩,⟨Z2212,Z5734,Z2212,Z2212⟩,⟨(R u127 Z3050 127),Z6515,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z512,Z4044,(R Z7573 u92 92),Z512⟩,⟨(R u90 Z1532 90),(R Z5045 u76 76),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2358,Z5954,Z2358,Z2358⟩,⟨Z3209,Z6668,Z3209,Z3209⟩⟩,⟨⟨Z722,Z4448,Z7692,Z722⟩,⟨(R u36 Z1828 36),Z5188,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2543 49),Z6087,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,Z6809,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3654,Z7024,Z88⟩,⟨(R u86 Z1053 86),Z4764,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2140,Z5495,Z2140,Z2140⟩,⟨Z2912,Z6344,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),Z3849,Z7296,(R u79 Z334 79)⟩,⟨Z1345,(R (R Z4936 u76 76) u84 84),Z1345,Z1345⟩,⟨(R u36 Z2247 36),Z5817,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3096,Z6546,Z3096,Z3096⟩⟩,⟨⟨Z577,(R Z4116 u76 76),Z7611,Z577⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5066 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u102 Z2383 102),Z5990,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3235 63),Z6692,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4528,Z7726,(R u79 Z748 79)⟩,⟨Z1897,(R Z5239 u84 84),Z1897,Z1897⟩,⟨(R u113 Z2622 113),(R Z6124 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3417,Z6833,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3701,Z7103,Z141⟩,⟨(R u24 Z1132 24),Z4807,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2156,Z5607,Z2156,Z2156⟩,⟨Z2965,Z6448,Z2965,Z2965⟩⟩,⟨⟨(R u104 Z397 104),Z3878,Z7371,(R u104 Z397 104)⟩,⟨Z1412,(R Z4990 u76 76),Z1412,Z1412⟩,⟨Z2269,Z5838,Z2269,Z2269⟩,⟨(R u63 Z3125 63),Z6571,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4196 u84 84),(R Z7643 u92 92),(R u79 Z645 79)⟩,⟨Z1659,(R Z5124 u120 120),Z1659,Z1659⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6019,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),(R Z6719 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4644,Z7758,(R u15 Z765 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5263 u84 84),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u36 Z2666 36),Z6152,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3467,Z6851,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3746,Z7123,(R u1 Z200 1)⟩,⟨(R u24 Z1199 24),Z4877,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2177,Z5683,Z2177,Z2177⟩,⟨Z3003,(R Z6484 u92 92),Z3003,Z3003⟩⟩,⟨⟨Z455,(R Z3962 u120 120),Z7436,Z455⟩,⟨Z1494,(R Z5029 u76 76),Z1494,Z1494⟩,⟨Z2328,(R Z5857 u120 120),Z2328,Z2328⟩,⟨Z3182,Z6611,Z3182,Z3182⟩⟩,⟨⟨Z689,(R Z4252 u84 84),(R Z7666 u92 92),Z689⟩,⟨(R u36 Z1772 36),Z5171,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2503,Z6058,Z2503,Z2503⟩,⟨(R u63 Z3274 63),Z6746,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z934,Z4692,Z7790,Z934⟩,⟨(R u104 Z2010 104),(R Z5299 u84 84),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2733 113),Z6255,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3560,Z6881,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R Z6980 u92 92),(R u65 Z25 65)⟩,⟨Z980,(R Z4744 u76 76),Z7845,Z980⟩,⟨Z2119,Z5443,Z2119,Z2119⟩,⟨(R u63 Z2823 63),Z6319,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3814,Z7159,(R u102 Z288 102)⟩,⟨(R u90 Z1321 90),(R Z4920 u76 76),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2219,Z5739,Z2219,Z2219⟩,⟨(R u127 Z3061 127),Z6524,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4052 u76 76),Z7580,(R u15 Z519 15)⟩,⟨Z1536,(R Z5049 u76 76),Z1536,Z1536⟩,⟨Z2367,Z5960,Z2367,Z2367⟩,⟨Z3215,Z6675,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z731 15),Z4464,Z7697,(R u15 Z731 15)⟩,⟨(R u36 Z1838 36),(R Z5209 u84 84),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2549 49),Z6094,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3353,(R Z6819 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3661,Z7034,(R u1 Z100 1)⟩,⟨(R Z1075 u81 81),(R Z4772 u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2144,Z5504,Z2144,Z2144⟩,⟨(R u49 Z2921 49),Z6408,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3860,Z7329,(R u79 Z343 79)⟩,⟨(R Z1388 u92 92),(R (R Z4963 u76 76) u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u36 Z2251 36),Z5821,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3105,Z6552,Z3105,Z3105⟩⟩,⟨⟨Z585,Z4140,Z7626,Z585⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5070 u84 84) u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2387,Z5995,Z2387,Z2387⟩,⟨(R u63 Z3241 63),Z6699,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4541 u120 120),Z7731,(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5244 u84 84) u120 120),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2633 113),Z6128,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3434,Z6837,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z158,Z3710,(R Z7109 u92 92),Z158⟩,⟨Z1171,Z4812,Z1171,Z1171⟩,⟨Z2165,Z5642,Z2165,Z2165⟩,⟨Z2977,(R Z6455 u92 92),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z414 1),Z3882,Z7392,(R u1 Z414 1)⟩,⟨Z1452,(R Z4998 u76 76),Z1452,Z1452⟩,⟨(R Z2289 u100 100),Z5842,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u63 Z3138 63),Z6584,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4211 u84 84),(R Z7648 u92 92),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5134,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6028,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),Z6726,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4656,Z7763,(R u79 Z786 79)⟩,⟨(R u102 Z1969 102),(R Z5267 u84 84),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R (R Z2695 u84 84) u114 114) u120 120),Z6159,(R (R (R Z2695 u84 84) u114 114) u120 120),(R (R (R Z2695 u84 84) u114 114) u120 120)⟩,⟨Z3505,Z6855,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3758,Z7127,(R u1 Z213 1)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z4894,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2181,Z5698,Z2181,Z2181⟩,⟨(R Z3012 u114 114),(R Z6490 u92 92),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨Z472,(R Z3983 u84 84),Z7450,Z472⟩,⟨Z1499,(R (R Z5033 u76 76) u120 120),Z1499,Z1499⟩,⟨Z2341,Z5864,Z2341,Z2341⟩,⟨Z3188,Z6619,Z3188,Z3188⟩⟩,⟨⟨Z694,Z4328,(R Z7676 u92 92),Z694⟩,⟨Z1791,(R Z5175 u120 120),Z1791,Z1791⟩,⟨(R u49 Z2514 49),Z6063,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3296 127),Z6774,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z940,Z4704,Z7794,Z940⟩,⟨(R u104 Z2065 104),(R Z5303 u84 84),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2753,Z6264,Z2753,Z2753⟩,⟨Z3578,Z6896,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3637,Z6989,(R u65 Z32 65)⟩,⟨(R Z994 u18 18),(R (R Z4748 u76 76) u120 120),Z7849,(R Z994 u18 18)⟩,⟨Z2131,Z5458,Z2131,Z2131⟩,⟨(R u127 Z2847 127),Z6330,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3826,Z7164,(R u15 Z305 15)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z4926 u76 76) u84 84),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2238,(R Z5744 u120 120),Z2238,Z2238⟩,⟨Z3075,Z6531,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z550 79),(R Z4076 u76 76),Z7587,(R u79 Z550 79)⟩,⟨(R u86 Z1540 86),(R Z5053 u76 76),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2375,Z5970,Z2375,Z2375⟩,⟨Z3222,Z6682,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z737 15),Z4488,Z7704,(R u15 Z737 15)⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z5215 u84 84),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u49 Z2597 49),Z6099,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3376,(R Z6824 u92 92),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,Z7065,(R u65 Z117 65)⟩,⟨(R u86 Z1111 86),(R Z4779 u84 84),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2148,Z5587,Z2148,Z2148⟩,⟨(R u113 Z2940 113),Z6416,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3864,(R Z7340 u92 92),(R u24 Z356 24)⟩,⟨Z1393,(R Z4980 u76 76),Z1393,Z1393⟩,⟨Z2255,Z5826,Z2255,Z2255⟩,⟨Z3114,Z6559,Z3114,Z3114⟩⟩,⟨⟨Z591,Z4164,(R Z7633 u92 92),Z591⟩,⟨Z1606,Z5091,Z1606,Z1606⟩,⟨(R u102 Z2391 102),Z6007,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3248 127),Z6705,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4549,Z7737,(R u79 Z757 79)⟩,⟨(R u102 Z1955 102),(R Z5251 u84 84),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2645,Z6135,Z2645,Z2645⟩,⟨Z3452,Z6842,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z162,Z3722,(R Z7114 u92 92),Z162⟩,⟨(R Z1180 u88 88),Z4838,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2169,(R Z5650 u120 120),Z2169,Z2169⟩,⟨(R Z2988 u26 26),(R Z6470 u92 92),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,Z7413,(R u65 Z434 65)⟩,⟨Z1465,(R Z5004 u76 76),Z1465,Z1465⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5847 u120 120),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u127 Z3153 127),Z6592,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4232 u84 84),(R Z7655 u92 92),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5142,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2476 u40 40),Z6038,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3266 63),Z6732,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4664 u120 120),Z7768,(R u79 Z793 79)⟩,⟨Z1990,(R (R Z5289 u84 84) u120 120),Z1990,Z1990⟩,⟨(R u49 Z2701 49),Z6168,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3519,Z6871,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z247,Z3762,Z7133,Z247⟩,⟨(R Z1259 u26 26),(R (R Z4904 u76 76) u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2185,Z5725,Z2185,Z2185⟩,⟨(R u63 Z3024 63),Z6496,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4004,Z7462,(R Z483 u26 26)⟩,⟨Z1510,(R Z5037 u76 76),Z1510,Z1510⟩,⟨Z2345,(R Z5869 u120 120),Z2345,Z2345⟩,⟨Z3196,Z6627,Z3196,Z3196⟩⟩,⟨⟨Z708,Z4352,(R Z7680 u92 92),Z708⟩,⟨(R Z1814 u100 100),Z5179,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2530 113),Z6071,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,Z6782,Z3317,Z3317⟩⟩,⟨⟨Z962,Z4720,Z7809,Z962⟩,⟨Z2084,(R (R Z5307 u84 84) u120 120),Z2084,Z2084⟩,⟨(R (R Z2777 u22 22) u38 38),Z6280,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3593,Z6929,Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34632 ok34632)
