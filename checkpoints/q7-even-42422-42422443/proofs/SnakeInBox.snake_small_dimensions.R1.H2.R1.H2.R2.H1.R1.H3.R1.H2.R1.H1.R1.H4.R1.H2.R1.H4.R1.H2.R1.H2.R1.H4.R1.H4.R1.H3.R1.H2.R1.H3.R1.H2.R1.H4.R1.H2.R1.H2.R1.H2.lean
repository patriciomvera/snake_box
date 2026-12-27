import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s23544 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918828892922937388) (lf 57349) (lf 57349)) (node (lf 125355399856260) (lf 4295393320) (lf 125355399856260) (lf 125355399856260)) (node (lf 16175079569) (lf 945860936114782244) (lf 16175079569) (lf 16175079569)) (node (lf 136905775554745) (lf 6272640672762163413028) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11476787339) (lf 927853686511222860) (lf 11476787339) (lf 11476787339)) (node (lf 15906218149) (lf 9298167914032467279916) (lf 15906218149) (lf 15906218149)) (node (lf 794701) (lf 115455096930372) (lf 794701) (lf 794701)) (node (lf 17249050873) (lf 1062942977796128810) (lf 17249050873) (lf 17249050873))) (node (node (lf 14161240211) (lf 918813493921382416) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 1117024657037197376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 62129454243881) (lf 828752495148040200) (lf 62129454243881) (lf 62129454243881)) (lf 3440961)) (node (node (lf 10537361557) (lf 927825091357048856) (lf 10537361557) (lf 10537361557)) (node (lf 1663171) (lf 1004396184787566604) (lf 1663171) (lf 1663171)) (node (lf 1657395039200723052) (lf 7453313345080875483148) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3441021))) (node (node (node (lf 1597579) (lf 1008913530592428078) (lf 1597579) (lf 1597579)) (node (lf 31338833174565) (lf 131948912050216) (lf 31338833174565) (lf 31338833174565)) (node (lf 958547) (lf 91265841004582) (lf 958547) (lf 958547)) (node (lf 16846315739) (lf 801730898323456036) (lf 16846315739) (lf 16846315739))) (node (node (lf 112710479093899) (lf 1008919579315667022) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174653585) (lf 927853678659469364) (lf 16174653585) (lf 16174653585)) (node (lf 1843423) (lf 129755190755398) (lf 1843423) (lf 1843423)) (node (lf 3227913) (lf 945857082321043512) (lf 3227913) (lf 3227913))) (node (node (lf 85772108734596) (lf 918813493921579024) (lf 85772108734596) (lf 85772108734596)) (node (lf 66524816023605) (lf 8265123242996786741326) (lf 66524816023605) (lf 66524816023605)) (node (lf 16040943819) (lf 101159633616904) (lf 16040943819) (lf 16040943819)) (lf 3162443)) (node (node (lf 86441664369572614215221262) (lf 9298167903037351002136) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99739700883462732043010058) (lf 76972794044428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443662547) (lf 738671707447132180) (lf 16443662547) (lf 16443662547)) (lf 981891930814890000))) (node (node (node (lf 11074183301) (lf 100066497396790) (lf 11074183301) (lf 11074183301)) (node (lf 58827831894059) (lf 1117015860944044072) (lf 58827831894059) (lf 58827831894059)) (node (lf 1108007568553951382) (lf 105014769532970) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056887) (lf 9002956954059747770404) (lf 1056887) (lf 1056887))) (node (node (lf 9731956871) (lf 1135030262339436640) (lf 9731956871) (lf 9731956871)) (node (lf 102816619585683) (lf 1135039055815114804) (lf 102816619585683) (lf 102816619585683)) (node (lf 1876131) (lf 1062972121699680338) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 134148204068932) (lf 3359007) (lf 3359007))) (node (node (lf 10330320810210796666888) (lf 702645109048705048) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11585104751532957843482) (lf 76972189384712) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 110016382146554406048989228) (lf 6051198665889813790732) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3514795)) (node (node (lf 4362346525) (lf 918820090991247388) (lf 4362346525) (lf 4362346525)) (node (lf 5167996941) (lf 105013293121556) (lf 5167996941) (lf 5167996941)) (node (lf 139104933028069) (lf 8707628896098669903892) (lf 139104933028069) (lf 139104933028069)) (lf 774708756574732316))) (node (node (node (lf 22541666230281) (lf 1135014320964337722) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417387) (lf 9150404810258172526636) (lf 1417387) (lf 1417387)) (node (lf 138003407790235) (lf 1098976173398679602) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056383) (lf 945847186716393510) (lf 2056383) (lf 2056383))) (node (node (lf 10805715085) (lf 8043465042451602014224) (lf 10805715085) (lf 10805715085)) (node (lf 11363446580124630417428) (lf 1117004865827602496) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 7315693637) (lf 76970377445384) (lf 7315693637) (lf 7315693637)) (lf 3359023)) (node (node (lf 10537361555) (lf 7527046284777389129752) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 115455096930312) (lf 532543) (lf 532543)) (node (lf 7584211023) (lf 738667311682322444) (lf 7584211023) (lf 7584211023)) (lf 3375473)) (node (node (lf 352291) (lf 8265060165114212745244) (lf 352291) (lf 352291)) (node (lf 1071978770998050958) (lf 1098959680724000788) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130743) (lf 81368558632980) (lf 16712130743) (lf 16712130743)) (lf 100066497314856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080958479508570156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 131948911951912) (lf 56628003282983) (lf 56628003282983)) (node (lf 7718232147) (lf 90166933577764) (lf 7718232147) (lf 7718232147)) (node (lf 16712114361) (lf 747687702794911780) (lf 16712114361) (lf 16712114361))) (node (node (lf 13624500363) (lf 981896882039767116) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 837769590141796404) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510190621) (lf 14966128708) (lf 6510190621) (lf 6510190621)) (node (lf 1157563659344281824) (lf 828760192669122610) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 29139004497941) (lf 774698304234946576) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558581) (lf 8043708269816829296716) (lf 35737953558581) (lf 35737953558581)) (node (lf 13282196222757368004648) (lf 1098968476816801800) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3547567)) (node (node (lf 10805813389) (lf 1116976278525181976) (lf 10805813389) (lf 10805813389)) (node (lf 56630687948871) (lf 828739303625916428) (lf 56630687948871) (lf 56630687948871)) (node (lf 1974509) (lf 909804095509397516) (lf 1974509) (lf 1974509)) (lf 3506559))) (node (node (node (lf 872488965) (lf 100066497314868) (lf 872488965) (lf 872488965)) (node (lf 57728185999399) (lf 963882476215304232) (lf 57728185999399) (lf 57728185999399)) (node (lf 7852417045) (lf 1004418176765280294) (lf 7852417045) (lf 7852417045)) (node (lf 16846119099) (lf 828752495953510436) (lf 16846119099) (lf 16846119099))) (node (node (lf 112711552966797) (lf 1008923977362178134) (lf 112711552966797) (lf 112711552966797)) (node (lf 131953073684624) (lf 1135019264605519924) (lf 131953073684624) (lf 131953073684624)) (node (lf 1843297) (lf 134155384815686) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 1062950674377523256) (lf 3244301) (lf 3244301))) (node (node (lf 5838675991) (lf 1116971880478670864) (lf 5838675991) (lf 5838675991)) (node (lf 35737953443865) (lf 8265123247394833252438) (lf 35737953443865) (lf 35737953443865)) (node (lf 15772246187) (lf 1062950674377408520) (lf 15772246187) (lf 15772246187)) (lf 3457359)) (node (node (lf 1564833) (lf 85766202261532) (lf 1564833) (lf 1564833)) (node (lf 120410282221707) (lf 1062972117002059788) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846315731) (lf 9002749779680795328532) (lf 16846315731) (lf 16846315731)) (lf 1116982327450206224))) (node (node (node (lf 1543577607) (lf 981884785264377910) (lf 1543577607) (lf 1543577607)) (node (lf 129204361715851) (lf 1135043453861691432) (lf 129204361715851) (lf 129204361715851)) (node (lf 1761433) (lf 1098983323848310826) (lf 1761433) (lf 1761433)) (node (lf 1007727) (lf 6567806593440074252326) (lf 1007727) (lf 1007727))) (node (node (lf 13892706439) (lf 1135039058432458864) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376418857106) (lf 1008906378532094006) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1990891) (lf 129755190755432) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 1099008059235991656) (lf 3178789) (lf 3178789))) (node (node (lf 10330428900450345582600) (lf 9150287705672744402968) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12550758555) (lf 90166329114632) (lf 12550758555) (lf 12550758555)) (node (lf 139104396091565) (lf 6789068428839538032652) (lf 139104396091565) (lf 139104396091565)) (lf 3228003)) (node (node (lf 6509830169) (lf 1116978477548339228) (lf 6509830169) (lf 6509830169)) (node (lf 59928551661581) (lf 81370236370964) (lf 59928551661581) (lf 59928551661581)) (node (lf 136355885498596) (lf 801722102230433812) (lf 136355885498596) (lf 136355885498596)) (lf 837759151358033948))) (node (node (node (lf 9740061028098951421958) (lf 113262784528448) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 95119232770189) (lf 1008900880973955116) (lf 95119232770189) (lf 95119232770189)) (node (lf 1126021967331803290) (lf 1004418177973239864) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1958079) (lf 8707773021182350671910) (lf 1958079) (lf 1958079))) (node (node (lf 1204243) (lf 9297843639466133225488) (lf 1204243) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 1080977167783411776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6778560549) (lf 738671705165299720) (lf 6778560549) (lf 6778560549)) (lf 3162419)) (node (node (lf 12550627475) (lf 83567179104280) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 129755190755336) (lf 1564859) (lf 1564859)) (node (lf 16175194343) (lf 6567788564747913576460) (lf 16175194343) (lf 16175194343)) (lf 3506545)) (node (node (lf 1400995) (lf 8265069172313467502620) (lf 1400995) (lf 1400995)) (node (lf 1843407) (lf 860278799299035172) (lf 1843407) (lf 1843407)) (node (lf 16577781943) (lf 1062930883168206868) (lf 16577781943) (lf 16577781943)) (lf 112161125400616)))) (node (node (node (node (lf 1335429) (lf 837765199141748782) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 918834384642424872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605361377491) (lf 1098968476817285156) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615731) (lf 6567806592340562624548) (lf 8389615731) (lf 8389615731))) (node (node (lf 42333143965709) (lf 1080976071694614604) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745419407) (lf 112155286831156) (lf 11745419407) (lf 11745419407)) (node (lf 1024029) (lf 134153237332036) (lf 1024029) (lf 1024029)) (node (lf 3219847) (lf 1098976173398458418) (lf 3219847) (lf 3219847))) (node (node (lf 3556941829) (lf 9150359758868735950864) (lf 3556941829) (lf 3556941829)) (node (lf 35737953558569) (lf 8265123241897275113548) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315742795) (lf 91266444738568) (lf 7315742795) (lf 7315742795)) (lf 3293509)) (node (node (lf 270359) (lf 8265060162915189489688) (lf 270359) (lf 270359)) (node (lf 12027736550504384708614) (lf 122604942295052) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852679219) (lf 8707773006888699510796) (lf 7852679219) (lf 7852679219)) (lf 123158389325859))) (node (node (node (lf 1409392645) (lf 113260637044788) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 1117004865827602472) (lf 57727112224777) (lf 57727112224777)) (node (lf 7852302357) (lf 1062972118746890278) (lf 7852302357) (lf 7852302357)) (node (lf 14020102025499227619436) (lf 909817289648930852) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 7527046286980976582794) (lf 1080983768276009050) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 32439284441139) (lf 1135020364117164084) (lf 32439284441139) (lf 32439284441139)) (node (lf 876645) (lf 1062960575552520266) (lf 876645) (lf 876645)) (node (lf 3440913) (lf 1062950674377801784) (lf 3440913) (lf 3440913))) (node (node (lf 12282175639) (lf 9298077826646756917264) (lf 12282175639) (lf 12282175639)) (node (lf 136901614297241) (lf 9150666047623862812768) (lf 136901614297241) (lf 136901614297241)) (node (lf 62129722712109) (lf 6979878920) (lf 62129722712109) (lf 62129722712109)) (lf 3424599)) (node (node (lf 1564827) (lf 1080949679992406044) (lf 1564827) (lf 1564827)) (node (lf 8634004080183119200394) (lf 1004392886789505044) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727597867123) (lf 747678906567671828) (lf 68727597867123) (lf 68727597867123)) (lf 89620398735384))) (node (node (node (lf 11208351879) (lf 1135007172595253302) (lf 11208351879) (lf 11208351879)) (node (lf 8633913990596238000266) (lf 819749693805723692) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16711950489) (lf 122607492431922) (lf 16711950489) (lf 16711950489)) (node (lf 115457138689183988937637950) (lf 801732000116785190) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9346855575561) (lf 6346364587667236257808) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864371) (lf 9150503894947532996662) (lf 64325255864371) (lf 64325255864371)) (node (lf 1990819) (lf 1099008064269221996) (lf 1990819) (lf 1990819)) (lf 3326245)) (node (node (lf 10805780629) (lf 83567179005976) (lf 10805780629) (lf 10805780629)) (node (lf 16980074669) (lf 105015306240008) (lf 16980074669) (lf 16980074669)) (node (lf 9298240007368016167084) (lf 8707529812508821061644) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3211625)) (node (node (lf 10805813401) (lf 981870486714056732) (lf 10805813401) (lf 10805813401)) (node (lf 15906480269) (lf 945837291984273428) (lf 15906480269) (lf 15906480269)) (node (lf 8121147507) (lf 9002812830075578630164) (lf 8121147507) (lf 8121147507)) (lf 918841536836894748))) (node (node (node (lf 5033271307) (lf 123156241842240) (lf 5033271307) (lf 5033271307)) (node (lf 130303739125901) (lf 8043699245025388494892) (lf 130303739125901) (lf 130303739125901)) (node (lf 8389402715) (lf 1098983324787834936) (lf 8389402715) (lf 8389402715)) (node (lf 8658067553) (lf 1098969576328986662) (lf 8658067553) (lf 8658067553))) (node (node (lf 5570453523) (lf 702640711002193936) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 1080981565829988416) (lf 101717107957911) (lf 101717107957911)) (node (lf 134156258156708) (lf 81368424022024) (lf 134156258156708) (lf 134156258156708)) (lf 3424567)) (node (node (lf 14698373275) (lf 1116976278525083672) (lf 14698373275) (lf 14698373275)) (node (lf 1441222253865320504) (lf 860268902083624972) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16040911055) (lf 6789167508031340363788) (lf 16040911055) (lf 16040911055)) (lf 3424633)) (node (node (lf 29139809902597) (lf 819749693805658152) (lf 29139809902597) (lf 29139809902597)) (node (lf 1974477) (lf 860288694903832612) (lf 1974477) (lf 1974477)) (node (lf 66528440393833) (lf 7748542319452104507412) (lf 66528440393833) (lf 66528440393833)) (lf 123156241842216)))) (node (node (node (node (lf 1335431) (lf 963865988708352046) (lf 1335431) (lf 1335431)) (node (lf 1035927981531652258) (lf 1008908577555300392) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1089988771729391762) (lf 1004400584578973734) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599027) (lf 765702103586127908) (lf 16980599027) (lf 16980599027))) (node (node (lf 81000834017453136398098442) (lf 1135019267223158860) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8781505959233624260750) (lf 123151745286196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 794719) (lf 122609103093830) (lf 794719) (lf 794719)) (node (lf 3318163) (lf 1098976173398753330) (lf 3318163) (lf 3318163))) (node (node (lf 702645114753925252) (lf 1008885487811067920) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524279136297) (lf 9298167931624653324364) (lf 66524279136297) (lf 66524279136297)) (node (lf 16040960235) (lf 93463052107784) (lf 16040960235) (lf 16040960235)) (lf 3227975)) (node (node (lf 221199) (lf 8265069170114444247064) (lf 221199) (lf 221199)) (node (lf 58829174317131) (lf 909832137485139980) (lf 58829174317131) (lf 58829174317131)) (node (lf 8255332403) (lf 6272631656766815633428) (lf 8255332403) (lf 8255332403)) (lf 89619861864464))) (node (node (node (lf 4630683653) (lf 123158389325876) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786378440712) (lf 1008923970718318632) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16577650899) (lf 860288695306485802) (lf 16577650899) (lf 16577650899)) (node (lf 17249050869) (lf 1098968476817063972) (lf 17249050869) (lf 17249050869))) (node (node (lf 1140973575) (lf 1080987066810892384) (lf 1140973575) (lf 1140973575)) (node (lf 32439284424723) (lf 1080987063388209204) (lf 32439284424723) (lf 32439284424723)) (node (lf 1892581) (lf 115455701016658) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 1062960569982206020) (lf 3424537) (lf 3424537))) (node (node (lf 14429905047) (lf 8265123208911926280208) (lf 14429905047) (lf 14429905047)) (node (lf 16644513944) (lf 105014367084580) (lf 16644513944) (lf 16644513944)) (node (lf 68727060930605) (lf 1098993765584617480) (lf 68727060930605) (lf 68727060930605)) (lf 3375457)) (node (node (lf 1826967) (lf 7600833263271384809500) (lf 1826967) (lf 1826967)) (node (lf 5167996997) (lf 1004396185324437524) (lf 5167996997) (lf 5167996997)) (node (lf 68727597867061) (lf 9002758786880050085908) (lf 68727597867061) (lf 68727597867061)) (lf 981891931351760920))) (node (node (node (lf 22541129293831) (lf 981891933633462330) (lf 22541129293831) (lf 22541129293831)) (node (lf 59926403964965) (lf 927836086473228332) (lf 59926403964965) (lf 59926403964965)) (node (lf 6107586635) (lf 105015306682418) (lf 6107586635) (lf 6107586635)) (node (lf 2105567) (lf 7453313359374526644262) (lf 2105567) (lf 2105567))) (node (node (lf 1224996691971784712) (lf 684626312492679184) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339638464533) (lf 963882476215304256) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852597349) (lf 738667307118723080) (lf 7852597349) (lf 7852597349)) (lf 3424553)) (node (node (lf 3959660571) (lf 1116976278524985368) (lf 3959660571) (lf 3959660571)) (node (lf 16912957612) (lf 6375899144) (lf 16912957612) (lf 16912957612)) (node (lf 9298240007367613317292) (lf 6789140486433576091660) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3244397)) (node (node (lf 1008894837687255184) (lf 1134992876326354972) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12322920488879339913230) (lf 122605479460884) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986667575) (lf 7748461254658811691028) (lf 7986667575) (lf 7986667575)) (lf 1135014318951071772))) (node (node (node (lf 9597722763) (lf 136350381572160) (lf 9597722763) (lf 9597722763)) (node (lf 1417357) (lf 8265105209906579554348) (lf 1417357) (lf 1417357)) (node (lf 745501) (lf 111063492804676) (lf 745501) (lf 745501)) (node (lf 8658034753) (lf 828755796904312874) (lf 8658034753) (lf 8658034753))) (node (node (lf 14161191059) (lf 8855139796094808195088) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 1135026961187029056) (lf 135801968418983) (lf 135801968418983)) (node (lf 6912794663) (lf 1098959680723648520) (lf 6912794663) (lf 6912794663)) (lf 3440955)) (node (node (lf 18143888187405) (lf 8264961083723387158552) (lf 18143888187405) (lf 18143888187405)) (node (lf 565315) (lf 1004392886252634124) (lf 565315) (lf 565315)) (node (lf 1974385) (lf 801717704049704972) (lf 1974385) (lf 1974385)) (lf 3187075)) (node (node (lf 88255274414891845003001860) (lf 963864884028997672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16174915729) (lf 122606552907812) (lf 16174915729) (lf 16174915729)) (node (lf 13872496543863466164280) (lf 9002956945263654748180) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 136350381572136))))) (node (node (node (node (node (lf 90117) (lf 981879287706239020) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 112155286732840) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1080987069697327248) (lf 945846088077295652) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16712130745) (lf 6567788577942053109796) (lf 16712130745) (lf 16712130745))) (node (node (lf 13624270987) (lf 963882481382768716) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 819750793317351470) (lf 130303739076749) (lf 130303739076749)) (node (lf 1024097) (lf 122609640030276) (lf 1024097) (lf 1024097)) (node (lf 17249050865) (lf 8707773023381373927466) (lf 17249050865) (lf 17249050865))) (node (node (lf 14161436819) (lf 1008885487810969616) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 1135039055815114816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66528037642341) (lf 90164517175304) (lf 66528037642341) (lf 66528037642341)) (lf 3473729)) (node (node (lf 10537361549) (lf 981868287690801176) (lf 10537361549) (lf 10537361549)) (node (lf 1728707) (lf 860285394758287372) (lf 1728707) (lf 1728707)) (node (lf 1657395039200723048) (lf 828739304229896204) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3359103))) (node (node (node (lf 1335443) (lf 1080959579020197934) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 136347495432232) (lf 22542605918217) (lf 22542605918217)) (node (lf 679957) (lf 122606687125542) (lf 679957) (lf 679957)) (node (lf 16846315707) (lf 801730900605157412) (lf 16846315707) (lf 16846315707))) (node (node (lf 95118293082253) (lf 1080977171206242382) (lf 95118293082253) (lf 95118293082253)) (node (lf 11678351504) (lf 1008918473160097844) (lf 11678351504) (lf 11678351504)) (node (lf 1827035) (lf 129757338239046) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 101162049634360) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 981863889644290064) (lf 1237015) (lf 1237015)) (node (lf 31339638497305) (lf 8855419053356566134862) (lf 31339638497305) (lf 31339638497305)) (node (lf 16040943787) (lf 909828284765110280) (lf 16040943787) (lf 16040943787)) (lf 3244363)) (node (node (lf 1319067) (lf 9150666008041444212760) (lf 1319067) (lf 1319067)) (node (lf 99740291179273090748661770) (lf 122604942589964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443662515) (lf 7748371182666264117268) (lf 16443662515) (lf 16443662515)) (lf 1008895936393117712))) (node (node (node (lf 90169886736517) (lf 918834390481076278) (lf 90169886736517) (lf 90169886736517)) (node (lf 90068884478223274941366282) (lf 1135030259721961512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1843415) (lf 1004418177033715754) (lf 1843415) (lf 1843415)) (node (lf 1056879) (lf 1062939679261524004) (lf 1056879) (lf 1056879))) (node (node (lf 11745239183) (lf 1135030264486920288) (lf 11745239183) (lf 11745239183)) (node (lf 837769598262853778) (lf 1135043453861691444) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1925351) (lf 1098993770618060882) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 1099008059235991620) (lf 3473695) (lf 3473695))) (node (node (lf 10330428900450345598996) (lf 7526974227183351070744) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550824107) (lf 122604941836296) (lf 12550824107) (lf 12550824107)) (node (lf 110016824868412175078228012) (lf 6124985642184786214924) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3539297)) (node (node (lf 6509830173) (lf 981870486713958428) (lf 6509830173) (lf 6509830173)) (node (lf 59928551710733) (lf 81370236354580) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135043461982863588) (lf 9002776801278559600660) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 783715955829489692))) (node (node (node (lf 79790579942186610048679940) (lf 112161125400640) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11611234445) (lf 918828887084367916) (lf 11611234445) (lf 11611234445)) (node (lf 1126021967331868874) (lf 105015709040696) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2023663) (lf 91266444984358) (lf 2023663) (lf 2023663))) (node (node (lf 10805715085) (lf 8264825971336519286800) (lf 10805715085) (lf 10805715085)) (node (lf 11363716797751741530132) (lf 1135019264605519936) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 7315693605) (lf 909804095508938760) (lf 7315693605) (lf 7315693605)) (lf 3408175)) (node (node (lf 10537361547) (lf 8264916047727113371672) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 122609640030216) (lf 516155) (lf 516155)) (node (lf 7584210991) (lf 8707601870102859120652) (lf 7584210991) (lf 7584210991)) (lf 3441009)) (node (node (lf 417827) (lf 8855355975473992138780) (lf 417827) (lf 417827)) (node (lf 1695949) (lf 1098983322371915796) (lf 1695949) (lf 1695949)) (node (lf 16577880279) (lf 909808493555908628) (lf 16577880279) (lf 16577880279)) (lf 10939269160)))) (node (node (node (node (lf 1106053) (lf 1135001675037114412) (lf 1106053) (lf 1106053)) (node (lf 30239724199943) (lf 136347495333928) (lf 30239724199943) (lf 30239724199943)) (node (lf 5839151123) (lf 1062954526426628132) (lf 5839151123) (lf 5839151123)) (node (lf 17249018041) (lf 747687705076613156) (lf 17249018041) (lf 17249018041))) (node (node (lf 1155085) (lf 1008918477656555596) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 100059853537332) (lf 11745452199) (lf 11745452199)) (node (lf 8389402653) (lf 129755190755396) (lf 8389402653) (lf 8389402653)) (node (lf 3162371) (lf 828760194950823986) (lf 3162371) (lf 3162371))) (node (node (lf 1946361877) (lf 774698305040252944) (lf 1946361877) (lf 1946361877)) (node (lf 31339772813353) (lf 8265069198701746569292) (lf 31339772813353) (lf 31339772813353)) (node (lf 13282196226605860028456) (lf 765703198936973320) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3178821)) (node (node (lf 10537312397) (lf 1134990677303099416) (lf 10537312397) (lf 10537312397)) (node (lf 12027736550504854511682) (lf 1004403881369075724) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2105585) (lf 76972793823244) (lf 2105585) (lf 2105585)) (lf 3539327))) (node (node (node (lf 1409359877) (lf 102265520603188) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 981896874993221672) (lf 57727112241161) (lf 57727112241161)) (node (lf 958533) (lf 105014501376038) (lf 958533) (lf 958533)) (node (lf 2072701) (lf 828752498369429540) (lf 2072701) (lf 2072701))) (node (node (lf 6346382602072256233604) (lf 1135024764781297750) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16107552912) (lf 1008919572671742004) (lf 16107552912) (lf 16107552912)) (node (lf 1585337444088922144) (lf 945866978798223434) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293453) (lf 909828286778523704) (lf 3293453) (lf 3293453))) (node (node (lf 5838921751) (lf 1134986279256588304) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023593) (lf 8855446079352376918102) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224444023324234301610) (lf 1098979471933243400) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490127)) (node (node (lf 1826977) (lf 918820090991149084) (lf 1826977) (lf 1826977)) (node (lf 129207314800843) (lf 1098983321835044876) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315699) (lf 6272640663966070390804) (lf 16846315699) (lf 16846315699)) (lf 89620398538776))) (node (node (node (lf 2617319431) (lf 1008906383028650038) (lf 2617319431) (lf 2617319431)) (node (lf 6862972516324592599178) (lf 783720896652492844) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16711868569) (lf 1098971775352168490) (lf 16711868569) (lf 16711868569)) (node (lf 974959) (lf 6789167522324991524902) (lf 974959) (lf 974959))) (node (node (lf 13892968591) (lf 1135043458626453624) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 1080963973643763766) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1925315) (lf 134153237332072) (lf 1925315) (lf 1925315)) (lf 3195173)) (node (node (lf 101715094462613) (lf 774702701744554008) (lf 101715094462613) (lf 101715094462613)) (node (lf 16845856939) (lf 105014500835336) (lf 16845856939) (lf 16845856939)) (node (lf 139104127590605) (lf 666609715228344332) (lf 139104127590605) (lf 139104127590605)) (lf 3309923)) (node (node (lf 4362346513) (lf 819740898383806492) (lf 4362346513) (lf 4362346513)) (node (lf 7315496973) (lf 122605479182356) (lf 7315496973) (lf 7315496973)) (node (lf 138554908754148) (lf 7748434233061047418900) (lf 138554908754148) (lf 138554908754148)) (lf 89620667170844))) (node (node (node (lf 9740061028098951421956) (lf 117658683621440) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 130303739125925) (lf 1080958476085624876) (lf 130303739125925) (lf 130303739125925)) (node (lf 9224371956382669815962) (lf 105015709335608) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445859000902036996286) (lf 9002920926362240368678) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1543675923) (lf 702640709391581200) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 1117005965339246656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443613413) (lf 747678904554258440) (lf 16443613413) (lf 16443613413)) (lf 3277107)) (node (node (lf 14698111123) (lf 918817891967991832) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 129757338238984) (lf 1564855) (lf 1564855)) (node (lf 16175194319) (lf 6789149493632830849036) (lf 16175194319) (lf 16175194319)) (lf 3539313)) (node (node (lf 1466531) (lf 8265105201110486532124) (lf 1466531) (lf 1466531)) (node (lf 1974479) (lf 1004393987374891044) (lf 1974479) (lf 1974479)) (node (lf 16577650871) (lf 1098959680724041748) (lf 16577650871) (lf 16577650871)) (lf 112155286855720)))) (node (node (node (node (lf 1597573) (lf 95668450885678) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 1080963973643681832) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605361344659) (lf 1099000915631702052) (lf 133605361344659) (lf 133605361344659)) (node (lf 8389615675) (lf 6789167521225479897124) (lf 8389615675) (lf 8389615675))) (node (node (lf 42334217707533) (lf 1080976073842098252) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040452263) (lf 113254932676660) (lf 16040452263) (lf 16040452263)) (node (lf 8389238813) (lf 134148203995204) (lf 8389238813) (lf 8389238813)) (node (lf 3260675) (lf 1098976173398474802) (lf 3260675) (lf 3260675))) (node (node (lf 86321931657363) (lf 79169132593168) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558553) (lf 9298140910026889052236) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315742763) (lf 1062940778772611080) (lf 7315742763) (lf 7315742763)) (lf 3342661)) (node (node (lf 270351) (lf 8855355973274968883224) (lf 270351) (lf 270351)) (node (lf 98531217821735768159698950) (lf 105012756267020) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986896979) (lf 1062926485121990668) (lf 7986896979) (lf 7986896979)) (lf 89619861667856))) (node (node (node (lf 2483134469) (lf 117658683621428) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 1135019264605519912) (lf 57728185999369) (lf 57728185999369)) (node (lf 1761367) (lf 1098983323579875366) (lf 1761367) (lf 1761367)) (node (lf 16980599029) (lf 945846087204765732) (lf 16980599029) (lf 16980599029))) (node (node (lf 7527046286980775231620) (lf 1080983770423492698) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 63225610018867) (lf 1008923970718318644) (lf 63225610018867) (lf 63225610018867)) (node (lf 876647) (lf 1062960569982378058) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 1098979471933636664) (lf 3457297) (lf 3457297))) (node (node (lf 14429659287) (lf 7896134284241535614992) (lf 14429659287) (lf 14429659287)) (node (lf 12416630936) (lf 9298240000213807661152) (lf 12416630936) (lf 12416630936)) (node (lf 68727060930661) (lf 129749620391944) (lf 68727060930661) (lf 68727060930661)) (lf 3490135)) (node (node (lf 1826971) (lf 1116978477548240924) (lf 1826971) (lf 1826971)) (node (lf 8634058123378647646346) (lf 860278798225293332) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121131123) (lf 7748380189865518874644) (lf 8121131123) (lf 8121131123)) (lf 107212584779800))) (node (node (node (lf 11208417415) (lf 102265520652346) (lf 11208417415) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 837764092583641132) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 2039961) (lf 105015306403890) (lf 2039961) (lf 2039961)) (node (lf 2105595) (lf 8707664934791293583398) (lf 2105595) (lf 2105595))) (node (node (lf 18143082815497) (lf 684626311687372816) (lf 18143082815497) (lf 18143082815497)) (node (lf 29140480991253) (lf 8265123229802647207990) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929278100447367282850) (lf 1099008059235991647) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)) (node (node (lf 12416393365) (lf 918817891967893528) (lf 12416393365) (lf 12416393365)) (node (lf 16980074653) (lf 105015708942344) (lf 16980074653) (lf 16980074653)) (node (lf 8855504637150434525356) (lf 9002677717688710758412) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3309929)) (node (node (lf 10805813393) (lf 1008892084880932892) (lf 10805813393) (lf 10805813393)) (node (lf 129756131049612) (lf 1004418175557320724) (lf 129756131049612) (lf 129756131049612)) (node (lf 8121147479) (lf 828743699860488212) (lf 8121147479) (lf 8121147479)) (lf 981891931620196380))) (node (node (node (lf 2885804043) (lf 123158389325888) (lf 2885804043) (lf 2885804043)) (node (lf 1417381) (lf 8265060173910305767468) (lf 1417381) (lf 1417381)) (node (lf 6510305309) (lf 12818366532) (lf 6510305309) (lf 6510305309)) (node (lf 8658067521) (lf 9003074048749571244070) (lf 8658067521) (lf 8658067521))) (node (node (lf 10134659219) (lf 7526974222785304559632) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 1008926169741606976) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892455) (lf 945837291111350280) (lf 1892455) (lf 1892455)) (lf 3506487)) (node (node (lf 8043618171440365453450) (lf 1134990677303001112) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705568800) (lf 1004384090159480844) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911023) (lf 765688907030675468) (lf 16040911023) (lf 16040911023)) (lf 3449251)) (node (node (lf 55528894308389) (lf 837764092583575592) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679505) (lf 828752497765449764) (lf 1679505) (lf 1679505)) (node (lf 66528306077753) (lf 8707773011286746021908) (lf 66528306077753) (lf 66528306077753)) (lf 123151745310760)))) (node (node (node (node (lf 1597575) (lf 981880387217866798) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 112155286831144) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1089990970752647314) (lf 860288695038050342) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599019) (lf 9002776810074652622884) (lf 16980599019) (lf 16980599019))) (node (node (lf 81000834017453136196747268) (lf 1135019269370642508) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11745468561) (lf 131948912050228) (lf 11745468561) (lf 11745468561)) (node (lf 778331) (lf 115455096930374) (lf 778331) (lf 778331)) (node (lf 3326211) (lf 9003074055346641010738) (lf 3326211) (lf 3326211))) (node (node (lf 85772108734610) (lf 1080943082922737680) (lf 85772108734610) (lf 85772108734610)) (node (lf 66524279136281) (lf 9298276018015710412876) (lf 66524279136281) (lf 66524279136281)) (node (lf 16846266603) (lf 93465468026888) (lf 16846266603) (lf 16846266603)) (lf 3260743)) (node (node (lf 188431) (lf 9150512885654113337368) (lf 188431) (lf 188431)) (node (lf 43435877294091) (lf 1004413776973873164) (lf 43435877294091) (lf 43435877294091)) (node (lf 7718199347) (lf 6567779561946705330196) (lf 7718199347) (lf 7718199347)) (lf 107212047908880))) (node (node (node (lf 4630814725) (lf 131952334995508) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 1080981565829988392) (lf 1400875) (lf 1400875)) (node (lf 14430134423) (lf 105014769516586) (lf 14430134423) (lf 14430134423)) (node (lf 17249050861) (lf 1062939679261245476) (lf 17249050861) (lf 17249050861))) (node (node (lf 3154255887) (lf 1080987068958376032) (lf 3154255887) (lf 3154255887)) (node (lf 63225610002451) (lf 1117015860944044084) (lf 63225610002451) (lf 63225610002451)) (node (lf 1925349) (lf 122609640210514) (lf 1925349) (lf 1925349)) (node (lf 3473689) (lf 115455700910148) (lf 3473689) (lf 3473689))) (node (node (lf 7896026202252887867526) (lf 702645107438092312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 12818571332) (lf 1531963) (lf 1531963)) (node (lf 62129722466349) (lf 129749620686856) (lf 62129722466349) (lf 62129722466349)) (lf 3440993)) (node (node (lf 8191210140627507527822) (lf 8264916049926136627228) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928551710789) (lf 860285395295158292) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121131061) (lf 6567806583544469602324) (lf 8121131061) (lf 8121131061)) (lf 1008895936929988632))) (node (node (node (lf 22541666164743) (lf 1008908582051905594) (lf 22541666164743) (lf 22541666164743)) (node (lf 59926403964941) (lf 1008900880973856812) (lf 59926403964941) (lf 59926403964941)) (node (lf 138003407855819) (lf 1062954527366152242) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 828753597881057318) (lf 2105535) (lf 2105535))) (node (node (lf 1224996691971768328) (lf 7526956208386795044880) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64325255864357) (lf 981896874993221696) (lf 64325255864357) (lf 64325255864357)) (node (lf 7047258181) (lf 747674506507681800) (lf 7047258181) (lf 7047258181)) (lf 3162411)) (node (node (lf 6107144219) (lf 1134990677302902808) (lf 6107144219) (lf 6107144219)) (node (lf 16912957596) (lf 14965833736) (lf 16912957596) (lf 16912957596)) (node (lf 1957999) (lf 738667309266403340) (lf 1957999) (lf 1957999)) (lf 3309933)) (node (node (lf 1335331) (lf 7600977378459460927516) (lf 1335331) (lf 1335331)) (node (lf 16040714443) (lf 1062954525352886292) (lf 16040714443) (lf 16040714443)) (node (lf 16712130803) (lf 828743702276407316) (lf 16712130803) (lf 16712130803)) (lf 94568939094056))) (node (node (node (lf 10403029131) (lf 138549404860480) (lf 10403029131) (lf 10403029131)) (node (lf 1941677) (lf 8265123224305089069100) (lf 1941677) (lf 1941677)) (node (lf 8389353549) (lf 111057050353732) (lf 8389353549) (lf 8389353549)) (node (lf 8657969249) (lf 8707691958588081111082) (lf 8657969249) (lf 8657969249))) (node (node (lf 12013723795) (lf 9150287701274697891856) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 1080987063388209216) (lf 135801968320663) (lf 135801968320663)) (node (lf 16040911015) (lf 747687700647411720) (lf 16040911015) (lf 16040911015)) (lf 3350935)) (node (node (lf 1946329101) (lf 9150404799263056248856) (lf 1946329101) (lf 1946329101)) (node (lf 581699) (lf 860278797688422412) (lf 581699) (lf 581699)) (node (lf 62129856946281) (lf 9002812825677532119052) (lf 62129856946281) (lf 62129856946281)) (lf 3219847)) (node (node (lf 88255274414894044026257412) (lf 1008900880973791272) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1974497) (lf 105014366879780) (lf 1974497) (lf 1974497)) (node (lf 13872528070710259417144) (lf 1062930883168501780) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 94562496708652))))) (node (node (node (node (node (lf 90119) (lf 981891932693938220) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 117653515960360) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 1004418176631062564) (lf 1728595) (lf 1728595)) (node (lf 17249018101) (lf 6789149506826970382372) (lf 17249018101) (lf 17249018101))) (node (node (lf 11476885643) (lf 963882483530252364) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 1008901980485484590) (lf 1433647) (lf 1433647)) (node (lf 794653) (lf 12818645060) (lf 794653) (lf 794653)) (node (lf 17249050849) (lf 1062942977796407338) (lf 17249050849) (lf 17249050849))) (node (node (lf 1220629) (lf 1080943082922639376) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1135043453861691456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66528037642281) (lf 90166933094408) (lf 66528037642281) (lf 66528037642281)) (lf 3506497)) (node (node (lf 88521223348365) (lf 1008889885857677336) (lf 88521223348365) (lf 88521223348365)) (node (lf 6778626117) (lf 1004400582834143244) (lf 6778626117) (lf 6778626117)) (node (lf 1657395039200706664) (lf 8707691942095406694412) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3383707))) (node (node (node (lf 1597587) (lf 1116988376039227438) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 138546787123240) (lf 57727112241189) (lf 57727112241189)) (node (lf 7852417093) (lf 1004413778718703654) (lf 7852417093) (lf 7852417093)) (node (lf 16846250203) (lf 8707664933691781955620) (lf 16846250203) (lf 16846250203))) (node (node (lf 112710479126669) (lf 1117005968225271886) (lf 112710479126669) (lf 112710479126669)) (node (lf 16107552940) (lf 1080976068271767604) (lf 16107552940) (lf 16107552940)) (node (lf 1827031) (lf 134153237332038) (lf 1827031) (lf 1827031)) (node (lf 3326217) (lf 1062950674377506872) (lf 3326217) (lf 3326217))) (node (node (lf 1677910035) (lf 1008885487811166224) (lf 1677910035) (lf 1677910035)) (node (lf 66524279119913) (lf 9298140911126400680014) (lf 66524279119913) (lf 66524279119913)) (node (lf 16846250187) (lf 945857082320945160) (lf 16846250187) (lf 16846250187)) (lf 3293515)) (node (node (lf 1319063) (lf 774704900767809564) (lf 1319063) (lf 1319063)) (node (lf 99740291233316286277107722) (lf 1062954524816015372) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577880275) (lf 738671709728833556) (lf 16577880275) (lf 16577880275)) (lf 1008913528579162128))) (node (node (node (lf 1105927) (lf 918841538581725238) (lf 1105927) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 1117024657037197352) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16711950551) (lf 105014769811498) (lf 16711950551) (lf 16711950551)) (node (lf 1056863) (lf 1098968476817358884) (lf 1056863) (lf 1056863))) (node (node (lf 11745222795) (lf 1117024659922944112) (lf 11745222795) (lf 11745222795)) (node (lf 1089973376620322978) (lf 7527109351664846848054) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1990887) (lf 1098993765584724050) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 1062960569982451786) (lf 3490079) (lf 3490079))) (node (node (lf 10330428896601853558792) (lf 8264843990133075312664) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550824091) (lf 122605478772744) (lf 12550824091) (lf 12550824091)) (node (lf 139104127639757) (lf 6272559594774731063308) (lf 139104127639757) (lf 139104127639757)) (lf 3162467)) (node (node (lf 2214797329) (lf 1008892084880834588) (lf 2214797329) (lf 2214797329)) (node (lf 7315497029) (lf 122605479165972) (lf 7315497029) (lf 7315497029)) (node (lf 1135043461982863588) (lf 6789203541226405904404) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 89620667072540))) (node (node (node (lf 9740061023700435124228) (lf 112163272884288) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15906218155) (lf 927836086473326636) (lf 15906218155) (lf 15906218155)) (node (lf 999919527894007962) (lf 101161445654584) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2023647) (lf 1098969576328691750) (lf 2023647) (lf 2023647))) (node (node (lf 1187981) (lf 8855121781696298680336) (lf 1187981) (lf 1187981)) (node (lf 1499191) (lf 981897974504865856) (lf 1499191) (lf 1499191)) (node (lf 7852564549) (lf 76972793364488) (lf 7852564549) (lf 7852564549)) (lf 3506479)) (node (node (lf 12550643867) (lf 9150359763266782461976) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 12818645000) (lf 516151) (lf 516151)) (node (lf 7449731119) (lf 9002749775282748817420) (lf 7449731119) (lf 7449731119)) (lf 3457393)) (node (node (lf 1351843) (lf 9150503880653881835548) (lf 1351843) (lf 1351843)) (node (lf 16174932173) (lf 1098959680724262932) (lf 16174932173) (lf 16174932173)) (node (lf 16577880247) (lf 945837291111743508) (lf 16577880247) (lf 16577880247)) (lf 13086752808)))) (node (node (node (node (lf 1138821) (lf 95668450787374) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 138546787024936) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 63228026183699) (lf 1062972118612672548) (lf 63228026183699) (lf 63228026183699)) (node (lf 1153058410315284664) (lf 8707610890496253411364) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15944059559947) (lf 1008918473160097859) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745452175) (lf 1008906378532012084) (lf 11745452175) (lf 11745452175)) (node (lf 1024077) (lf 129749620613188) (lf 1024077) (lf 1024077)) (node (lf 3187075) (lf 9002839868166017318962) (lf 3187075) (lf 3187075))) (node (node (lf 3556974613) (lf 7895981161854204739600) (lf 3556974613) (lf 3556974613)) (node (lf 31339772813337) (lf 8265105227498765598796) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925227) (lf 828753594659684360) (lf 1925227) (lf 1925227)) (lf 3195205)) (node (node (lf 720662262378037388) (lf 7600977376260437671960) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027664488512300269574) (lf 105012756250636) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1990771) (lf 1062926485121695756) (lf 1990771) (lf 1990771)) (lf 10939293748))) (node (node (node (lf 2483101701) (lf 10939269172) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 1008918473160097832) (lf 31338833158153) (lf 31338833158153)) (node (lf 565269) (lf 122606687420454) (lf 565269) (lf 565269)) (node (lf 68727732084845) (lf 8707691955289546227748) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7526974222789667537028) (lf 1008926169741606979) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16107536528) (lf 1080977167783411764) (lf 16107536528) (lf 16107536528)) (node (lf 1843361) (lf 1004418179181199434) (lf 1843361) (lf 1843361)) (node (lf 3326221) (lf 8707773031077955321912) (lf 3326221) (lf 3326221))) (node (node (lf 10268893331) (lf 8265060158517142978576) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023577) (lf 8855446081551400173658) (lf 66524816023577) (lf 66524816023577)) (node (lf 1941613) (lf 111055641018376) (lf 1941613) (lf 1941613)) (lf 3539279)) (node (node (lf 1269911) (lf 927827290380107804) (lf 1269911) (lf 1269911)) (node (lf 8634058124478226456770) (lf 1098955282677751820) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16309182643) (lf 6567788569145960087572) (lf 16309182643) (lf 16309182643)) (lf 783715955561054232))) (node (node (node (lf 4764803079) (lf 1008913531129298998) (lf 4764803079) (lf 4764803079)) (node (lf 8633913991695816810658) (lf 6715398563727063498796) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 2040033) (lf 105015306387506) (lf 2040033) (lf 2040033)) (node (lf 974943) (lf 765703203097755686) (lf 974943) (lf 974943))) (node (node (lf 7600842263877932630150) (lf 5756068777307456864272) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638579237) (lf 1116992771199598646) (lf 31339638579237) (lf 31339638579237)) (node (lf 1925283) (lf 134148204068959) (lf 1925283) (lf 1925283)) (lf 3227941)) (node (node (lf 10268893333) (lf 83566373699608) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 122606686879752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139104127393965) (lf 7453151215494289850380) (lf 139104127393965) (lf 139104127393965)) (lf 3342691)) (node (node (lf 6509830161) (lf 918820090991345692) (lf 6509830161) (lf 6509830161)) (node (lf 15906480331) (lf 1004413777510744084) (lf 15906480331) (lf 15906480331)) (node (lf 138555110105316) (lf 801722104512135188) (lf 138555110105316) (lf 138555110105316)) (lf 107212853215260))) (node (node (node (lf 1812045835) (lf 119859854393408) (lf 1812045835) (lf 1812045835)) (node (lf 11611234445) (lf 1116987273641459756) (lf 11611234445) (lf 11611234445)) (node (lf 794715) (lf 101162049855544) (lf 794715) (lf 794715)) (node (lf 8658067577) (lf 9002956955159259398182) (lf 8658067577) (lf 8658067577))) (node (node (lf 3422724115) (lf 6346382602065745772560) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 1135020364117164096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15906676901) (lf 801722100888010760) (lf 15906676901) (lf 15906676901)) (lf 3424565)) (node (node (lf 12550627467) (lf 1008889885857579032) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 134153237331976) (lf 1564847) (lf 1564847)) (node (lf 16175194287) (lf 747674510937079820) (lf 16175194287) (lf 16175194287)) (lf 3252619)) (node (node (lf 1351717) (lf 8265123215508996046876) (lf 1351717) (lf 1351717)) (node (lf 1695889) (lf 860280998322323492) (lf 1695889) (lf 1695889)) (node (lf 9150697582724241866934) (lf 945837291111759892) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 119859854393384)))) (node (node (node (node (lf 1138823) (lf 918829992434565166) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 1116992771199516712) (lf 127005875364007) (lf 127005875364007)) (node (lf 1089990970954113218) (lf 860280998456541222) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255332411) (lf 765702101170208804) (lf 8255332411) (lf 8255332411))) (node (node (lf 42334217805837) (lf 1117004868713644108) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452239) (lf 117653516058676) (lf 16040452239) (lf 16040452239)) (node (lf 12839492374438240419868) (lf 134155384815684) (lf 12839492374438240419868) (lf 12839492374438240419868)) (node (lf 3285391) (lf 9002920932959310135346) (lf 3285391) (lf 3285391))) (node (node (lf 86321931657349) (lf 918813493921480720) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524816023607) (lf 8855446073854818779212) (lf 66524816023607) (lf 66524816023607)) (node (lf 8255266859) (lf 1098969576328445960) (lf 8255266859) (lf 8255266859)) (lf 3162439)) (node (node (lf 778273) (lf 9150503878454858579992) (lf 778273) (lf 778273)) (node (lf 1663051) (lf 76972189859852) (lf 1663051) (lf 1663051)) (node (lf 7986896947) (lf 9003074034455920082956) (lf 7986896947) (lf 7986896947)) (lf 89619861766160))) (node (node (node (lf 4630618117) (lf 123151745187875) (lf 4630618117) (lf 4630618117)) (node (lf 10920724715757726105608) (lf 1008919572671741992) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12618104422856248672278) (lf 1099000915765919782) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599021) (lf 90166933356580) (lf 16980599021) (lf 16980599021))) (node (node (lf 7527046286980976582788) (lf 1117012567442522202) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 32439150206995) (lf 1117010363385823284) (lf 32439150206995) (lf 32439150206995)) (node (lf 942183) (lf 1098989372571549770) (lf 942183) (lf 942183)) (node (lf 3490065) (lf 9003074058645175894072) (lf 3490065) (lf 3490065))) (node (node (lf 12282159251) (lf 8265069165716397735952) (lf 12282159251) (lf 12282159251)) (node (lf 16644513974) (lf 9298276029010826690656) (lf 16644513974) (lf 16644513974)) (node (lf 62129722662989) (lf 134148203773960) (lf 62129722662989) (lf 62129722662989)) (lf 3277149)) (node (node (lf 1237135) (lf 1134992876326158364) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 1004393986301149204) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727329415221) (lf 747678908983590932) (lf 68727329415221) (lf 68727329415221)) (lf 918823944382414872))) (node (node (node (lf 91269532598407) (lf 918836589504331834) (lf 91269532598407) (lf 91269532598407)) (node (lf 1417261) (lf 94562295382060) (lf 1417261) (lf 1417261)) (node (lf 136354475983000) (lf 122607492448306) (lf 136354475983000) (lf 136354475983000)) (node (lf 2105591) (lf 9002812839971183280166) (lf 2105591) (lf 2105591))) (node (node (lf 1224988445433233416) (lf 6715299469142098378768) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64324987412517) (lf 8265060181606887161914) (lf 64324987412517) (lf 64324987412517)) (node (lf 1876069) (lf 1099008066416705644) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 12416458905) (lf 1008889885857480728) (lf 12416458905) (lf 12416458905)) (node (lf 16979959965) (lf 101161445556232) (lf 16979959965) (lf 16979959965)) (node (lf 9298240007368015970476) (lf 6125057699778824273932) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3342697)) (node (node (lf 15100813469) (lf 1080949679992602652) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 105013293416468) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 828743699994705940) (lf 8121147447) (lf 8121147447)) (lf 1008913529384468508))) (node (node (node (lf 2885902347) (lf 131952334995520) (lf 2885902347) (lf 2885902347)) (node (lf 11611185293) (lf 9150503889449974857772) (lf 11611185293) (lf 11611185293)) (node (lf 745549) (lf 6375915588) (lf 745549) (lf 745549)) (node (lf 8658034801) (lf 9002812842170206535722) (lf 8658034801) (lf 8658034801))) (node (node (lf 10403094675) (lf 7600761199080276983824) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 1080983764853276736) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047274567) (lf 81370839941128) (lf 7047274567) (lf 7047274567)) (lf 3359035)) (node (node (lf 1286173) (lf 819738699360550936) (lf 1286173) (lf 1286173)) (node (lf 1441222253865320480) (lf 860277698176778252) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040714415) (lf 765688907164893196) (lf 16040714415) (lf 16040714415)) (lf 3506553)) (node (node (lf 88253503491431971867082756) (lf 94562295316520) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16175079629) (lf 105014366863396) (lf 16175079629) (lf 16175079629)) (node (lf 113643749955258445950943288) (lf 9002920916466635718676) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 123158389325864)))) (node (node (node (node (lf 1204363) (lf 981891932828155950) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 113254932676648) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8929206034056095482002) (lf 1004403883113906214) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599003) (lf 6789203550022498926628) (lf 16980599003) (lf 16980599003))) (node (node (lf 81000834017453136398098436) (lf 981897981551394894) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16174669997) (lf 136347495432244) (lf 16174669997) (lf 16174669997)) (node (lf 778327) (lf 122609640030278) (lf 778327) (lf 778327)) (node (lf 3178761) (lf 101159767932984) (lf 3178761) (lf 3178761))) (node (node (lf 83572884127876) (lf 1116971880478572560) (lf 83572884127876) (lf 83572884127876)) (node (lf 35737953542185) (lf 8043744299713359953998) (lf 35737953542185) (lf 35737953542185)) (node (lf 15906726091) (lf 1062942977795899400) (lf 15906726091) (lf 15906726091)) (lf 3293511)) (node (node (lf 778263) (lf 8855446045267516456984) (lf 778263) (lf 778263)) (node (lf 58829174300683) (lf 945832893937762316) (lf 58829174300683) (lf 58829174300683)) (node (lf 16577896691) (lf 6789140490831622602772) (lf 16577896691) (lf 16577896691)) (lf 918823943845543952))) (node (node (node (lf 10000375941) (lf 138549404860468) (lf 10000375941) (lf 10000375941)) (node (lf 32438747504683) (lf 1008926169741606952) (lf 32438747504683) (lf 32438747504683)) (node (lf 16577650839) (lf 93464864260138) (lf 16577650839) (lf 16577650839)) (node (lf 16980549869) (lf 1098968476817080356) (lf 16980549869) (lf 16980549869))) (node (node (lf 5301739535) (lf 1117015863829921888) (lf 5301739535) (lf 5301739535)) (node (lf 63225878437907) (lf 1135030259721961524) (lf 63225878437907) (lf 63225878437907)) (node (lf 1990885) (lf 1062964973599031378) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 1098993765584617540) (lf 3490073) (lf 3490073))) (node (node (lf 1253401) (lf 6346382606463792283672) (lf 1253401) (lf 1253401)) (node (lf 11584834533905444192282) (lf 134153237332063) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 68726792233005) (lf 134148204068872) (lf 68726792233005) (lf 68726792233005)) (lf 3473761)) (node (node (lf 2214830105) (lf 8855211860285916020764) (lf 2214830105) (lf 2214830105)) (node (lf 42336231399437) (lf 1004400583371014164) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389566517) (lf 6789167512429386874900) (lf 8389566517) (lf 8389566517)) (lf 1008913529116033048))) (node (node (node (lf 13745036271621) (lf 1008913531397734458) (lf 13745036271621) (lf 13745036271621)) (node (lf 59926403915789) (lf 1135001672419278892) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410684874907) (lf 1062972119552196658) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 8707691956389057855526) (lf 2056439) (lf 2056439))) (node (node (lf 9731956877) (lf 7600743184681767469072) (lf 9731956877) (lf 9731956877)) (node (lf 64325255864341) (lf 1008918473160097856) (lf 64325255864341) (lf 64325255864341)) (node (lf 7047258149) (lf 765688905285599240) (lf 7047258149) (lf 7047258149)) (lf 3309867)) (node (node (lf 3959644179) (lf 774702702281457688) (lf 3959644179) (lf 3959644179)) (node (lf 16912842908) (lf 12818366472) (lf 16912842908) (lf 16912842908)) (node (lf 7584211051) (lf 738667309400621068) (lf 7584211051) (lf 7584211051)) (lf 3342701)) (node (node (lf 303139) (lf 7896125283639350624284) (lf 303139) (lf 303139)) (node (lf 13893197967) (lf 1062930883168428052) (lf 13893197967) (lf 13893197967)) (node (lf 16712130791) (lf 8707691946493453205524) (lf 16712130791) (lf 16712130791)) (lf 95668450738216))) (node (node (node (lf 11476770955) (lf 138551552344128) (lf 11476770955) (lf 11476770955)) (node (lf 15906218125) (lf 8855446056262632734764) (lf 15906218125) (lf 15906218125)) (node (lf 6107537437) (lf 122609103093828) (lf 6107537437) (lf 6107537437)) (node (lf 8657969217) (lf 9002839863767970807850) (lf 8657969217) (lf 8657969217))) (node (node (lf 14161207443) (lf 79168327188496) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 1117015860944044096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577781927) (lf 765702099425329160) (lf 16577781927) (lf 16577781927)) (lf 3375425)) (node (node (lf 10477894764999764770828) (lf 7527109335172172431384) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 614467) (lf 1004393985764278284) (lf 614467) (lf 614467)) (node (lf 70926084186217) (lf 828739301813977100) (lf 70926084186217) (lf 70926084186217)) (lf 3391869)) (node (node (lf 94569074278532) (lf 1116987273641295912) (lf 94569074278532) (lf 94569074278532)) (node (lf 1843345) (lf 122606552924196) (lf 1843345) (lf 1843345)) (node (lf 13872528070710125199416) (lf 1098959680724336660) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 94568939257900))))) (node (node (node (node (node (lf 155655) (lf 1008900885470511148) (lf 155655) (lf 155655)) (node (lf 30239724216359) (lf 123151745187880) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107619411) (lf 105014367158308) (lf 6107619411) (lf 6107619411)) (node (lf 141303956283577) (lf 747687702660694052) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13624369291) (lf 981896879892283468) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 8265060175009817395246) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8389402701) (lf 6980100164) (lf 8389402701) (lf 8389402701)) (node (lf 17249018097) (lf 9003074050948594499626) (lf 17249018097) (lf 17249018097))) (node (node (lf 29139004465171) (lf 1134986279256391696) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 7896134317226884448332) (lf 1515577) (lf 1515577)) (node (lf 13282160193960349040680) (lf 1062939679260966920) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3522881)) (node (node (lf 10805813397) (lf 1080947480969347096) (lf 10805813397) (lf 10805813397)) (node (lf 11953940561512599404548) (lf 860288693293219852) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1974511) (lf 9002839847275296391180) (lf 1974511) (lf 1974511)) (lf 3408255))) (node (node (node (lf 7158066364012550996100) (lf 1135002774548742190) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 927853678659469352) (lf 31338833174537) (lf 31338833174537)) (node (lf 5570600981) (lf 945860936248999974) (lf 5570600981) (lf 5570600981)) (node (lf 16846250171) (lf 9002812838871671652388) (lf 16846250171) (lf 16846250171))) (node (node (lf 112710479093893) (lf 981902379597906006) (lf 112710479093893) (lf 112710479093893)) (node (lf 131953073684624) (lf 1117004865827602484) (lf 131953073684624) (lf 131953073684624)) (node (lf 1827023) (lf 134148203995206) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 1098979471933341752) (lf 3178765) (lf 3178765))) (node (node (lf 3691192343) (lf 1080943082922835984) (lf 3691192343) (lf 3691192343)) (node (lf 66524279119897) (lf 9150593980134220103758) (lf 66524279119897) (lf 66524279119897)) (node (lf 16846250155) (lf 101162049536008) (lf 16846250155) (lf 16846250155)) (lf 3359055)) (node (node (lf 1319055) (lf 85765396955164) (lf 1319055) (lf 1319055)) (node (lf 120410416455883) (lf 1062926485121916940) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577880243) (lf 8707601874500905631764) (lf 16577880243) (lf 16577880243)) (lf 1080953530431176720))) (node (node (node (lf 1006706695) (lf 927841589735833654) (lf 1006706695) (lf 1006706695)) (node (lf 102816082649227) (lf 1135039055815114792) (lf 102816082649227) (lf 102816082649227)) (node (lf 2040023) (lf 1062972119015325738) (lf 2040023) (lf 2040023)) (node (lf 1007735) (lf 9003074047650059616292) (lf 1007735) (lf 1007735))) (node (node (lf 11745222791) (lf 1117024662070427760) (lf 11745222791) (lf 11745222791)) (node (lf 1089971177395601554) (lf 918834384642506806) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1892515) (lf 1099000918718709842) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 1098993765584797778) (lf 3522847) (lf 3522847))) (node (node (lf 10330428900450345598984) (lf 8855139800492854706200) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16845856947) (lf 105014366601224) (lf 16845856947) (lf 16845856947)) (node (lf 139104396091597) (lf 6567707499954620760076) (lf 139104396091597) (lf 139104396091597)) (lf 3195235)) (node (node (lf 4362346521) (lf 1080949679992504348) (lf 4362346521) (lf 4362346521)) (node (lf 5167947789) (lf 105013293137940) (lf 5167947789) (lf 5167947789)) (node (lf 138555110105330) (lf 801722102096216084) (lf 138555110105330) (lf 138555110105330)) (lf 819744752848519196))) (node (node (node (lf 9740061028098481635332) (lf 113260637044800) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11611234469) (lf 963864884029161516) (lf 11611234469) (lf 11611234469)) (node (lf 1126021967331868826) (lf 122607895101496) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2023615) (lf 909818391173873702) (lf 2023615) (lf 2023615))) (node (node (lf 1319057) (lf 9150269686876188377104) (lf 1319057) (lf 1319057)) (node (lf 31339772796967) (lf 1008919572671742016) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852564517) (lf 1062926485121237000) (lf 7852564517) (lf 7852564517)) (lf 3522863)) (node (node (lf 14698127515) (lf 819738698689445912) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 6980100104) (lf 516143) (lf 516143)) (node (lf 16175194347) (lf 6272640659568023879692) (lf 16175194347) (lf 16175194347)) (lf 3482023)) (node (node (lf 1368227) (lf 7896134290838605381660) (lf 1368227) (lf 1368227)) (node (lf 13893214353) (lf 1099000914557960212) (lf 13893214353) (lf 13893214353)) (node (lf 16577781975) (lf 81370840334356) (lf 16577781975) (lf 16577781975)) (lf 112155286634531)))) (node (node (node (node (lf 1204357) (lf 819750800632234030) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 100059853537320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438020456222074355730) (lf 1098983323445657636) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2056315) (lf 9002758795676143108132) (lf 2056315) (lf 2056315))) (node (node (lf 24740957921293) (lf 1008918479804039244) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040452267) (lf 1116992771199516724) (lf 16040452267) (lf 16040452267)) (node (lf 630813) (lf 129757338239044) (lf 630813) (lf 630813)) (node (lf 3195139) (lf 1062947375842623538) (lf 3195139) (lf 3195139))) (node (node (lf 3557007381) (lf 8264916043329066860560) (lf 3557007381) (lf 3557007381)) (node (lf 66524279136309) (lf 9298122895628379537484) (lf 66524279136309) (lf 66524279136309)) (node (lf 8255283307) (lf 91264028819464) (lf 8255283307) (lf 8255283307)) (lf 3227973)) (node (node (lf 270363) (lf 8043699234030272217112) (lf 270363) (lf 270363)) (node (lf 12027736546106338197510) (lf 76972189843468) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852679251) (lf 1062926485121712140) (lf 7852679251) (lf 7852679251)) (lf 112161125400643))) (node (node (node (lf 4630585349) (lf 112161125400628) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 1080976068271767592) (lf 57728185999397) (lf 57728185999397)) (node (lf 958485) (lf 1062954526560845862) (lf 958485) (lf 958485)) (node (lf 8389566573) (lf 9002839860469435924516) (lf 8389566573) (lf 8389566573))) (node (node (lf 7527046280383705464964) (lf 1008926176385433690) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 1117005965339246644) (lf 1466419) (lf 1466419)) (node (lf 843877) (lf 111063493050442) (lf 843877) (lf 843877)) (node (lf 3375377) (lf 9002956965054864048184) (lf 3375377) (lf 3375377))) (node (node (lf 10268893319) (lf 9150503874056812068880) (lf 10268893319) (lf 10268893319)) (node (lf 66524279021593) (lf 9298167939321234718810) (lf 66524279021593) (lf 66524279021593)) (node (lf 68727060930667) (lf 115454224400392) (lf 68727060930667) (lf 68727060930667)) (lf 3195219)) (node (node (lf 1269903) (lf 1008892084880736284) (lf 1269903) (lf 1269903)) (node (lf 8043708269824413548682) (lf 860277698713649172) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007157) (lf 6789149498030877360148) (lf 2007157) (lf 2007157)) (lf 89620398637080))) (node (node (node (lf 4765048839) (lf 1080963977066709046) (lf 4765048839) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 6862972516317008347180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1843353) (lf 97862910771250) (lf 1843353) (lf 1843353)) (node (lf 909407) (lf 9002776811174164250662) (lf 909407) (lf 909407))) (node (node (lf 1187857) (lf 684626310882066448) (lf 1187857) (lf 1187857)) (node (lf 31339638579221) (lf 8265060179407863906358) (lf 31339638579221) (lf 31339638579221)) (node (lf 1990851) (lf 134155384815720) (lf 1990851) (lf 1990851)) (lf 3309861)) (node (node (lf 12416393367) (lf 819738698689347608) (lf 12416393367) (lf 12416393367)) (node (lf 12550774941) (lf 105014769303560) (lf 12550774941) (lf 12550774941)) (node (lf 9298240007368016167116) (lf 666609717644263436) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3178857)) (node (node (lf 6510092321) (lf 927827290380304412) (lf 6510092321) (lf 6510092321)) (node (lf 13758980237) (lf 945860935041040404) (lf 13758980237) (lf 13758980237)) (node (lf 2023543) (lf 8707664924895688933396) (lf 2023543) (lf 2023543)) (lf 918823944650850332))) (node (node (node (lf 2885787659) (lf 123151745286179) (lf 2885787659) (lf 2885787659)) (node (lf 15906218155) (lf 1135001672419377196) (lf 15906218155) (lf 15906218155)) (node (lf 6510305357) (lf 1062954527768805432) (lf 6510305357) (lf 6510305357)) (node (lf 8658067569) (lf 1062940778773151782) (lf 8658067569) (lf 8658067569))) (node (node (lf 5570256915) (lf 702640710196887568) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957927) (lf 1008923970718318656) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443547813) (lf 828743699054886920) (lf 16443547813) (lf 16443547813)) (lf 3359031)) (node (node (lf 14698111115) (lf 1080947480969248792) (lf 14698111115) (lf 14698111115)) (node (lf 1441187619047669792) (lf 134148203995144) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16040943791) (lf 9002758782482003574796) (lf 16040943791) (lf 16040943791)) (lf 3375481)) (node (node (lf 29140078370853) (lf 94561490010152) (lf 29140078370853) (lf 29140078370853)) (node (lf 1843405) (lf 860285396368900132) (lf 1843405) (lf 1843405)) (node (lf 2039929) (lf 1098959680724058132) (lf 2039929) (lf 2039929)) (lf 123151745089571)))) (node (node (node (node (lf 1204359) (lf 918841538044854318) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 918836583665713192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981902380672499858) (lf 860285396503117862) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255135803) (lf 765702101304426532) (lf 8255135803) (lf 8255135803))) (node (node (lf 81000834017446539126980612) (lf 1117004870861127756) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384971431) (lf 119852807749684) (lf 131403384971431) (lf 131403384971431)) (node (lf 1826911) (lf 111063492804678) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 9002956961756329164850) (lf 3293443) (lf 3293443))) (node (node (lf 702645114753925252) (lf 927820693310439440) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 31339772715033) (lf 9150593979034708475980) (lf 31339772715033) (lf 31339772715033)) (node (lf 7181262891) (lf 828755793682972680) (lf 7181262891) (lf 7181262891)) (lf 3211591)) (node (node (lf 221207) (lf 9298077831044803428376) (lf 221207) (lf 221207)) (node (lf 50033081294923) (lf 122604942311436) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255332435) (lf 6125057704176870785044) (lf 8255332435) (lf 8255332435)) (lf 819744752043212816))) (node (node (node (lf 2483200005) (lf 123151745310772) (lf 2483200005) (lf 2483200005)) (node (lf 10920940896786378440740) (lf 1135020364117164072) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12618104422856248573974) (lf 860285396771553322) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304224719085) (lf 1062939679261229092) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1171471) (lf 1135026965952036954) (lf 1171471) (lf 1171471)) (node (lf 63225878454323) (lf 1008926169741606964) (lf 63225878454323) (lf 63225878454323)) (node (lf 106994141370981130044981282) (lf 1098989367538212938) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 111057654333508) (lf 3522833) (lf 3522833))) (node (node (lf 12282159239) (lf 8265105194513416765456) (lf 12282159239) (lf 12282159239)) (node (lf 136351858475160) (lf 122605479125012) (lf 136351858475160) (lf 136351858475160)) (node (lf 68727060930637) (lf 1062960569982205960) (lf 68727060930637) (lf 68727060930637)) (lf 3318163)) (node (node (lf 1564823) (lf 774704902110019612) (lf 1564823) (lf 1564823)) (node (lf 1679437) (lf 860280997248581652) (lf 1679437) (lf 1679437)) (node (lf 8389599349) (lf 8707610881700160389140) (lf 8389599349) (lf 8389599349)) (lf 918841536568459288))) (node (node (node (lf 13745036271623) (lf 918841538850160698) (lf 13745036271623) (lf 13745036271623)) (node (lf 24741897609229) (lf 918828887084269612) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794139) (lf 1004418177570586674) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 828753595465138214) (lf 2105583) (lf 2105583))) (node (node (lf 1224996691971784716) (lf 6862873421732043227152) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 64324987412501) (lf 927853678659469376) (lf 64324987412501) (lf 64324987412501)) (node (lf 7315726437) (lf 666609712007053320) (lf 7315726437) (lf 7315726437)) (lf 3309863)) (node (node (lf 828750302635278484) (lf 1080947480969150488) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12483657884) (lf 12818350088) (lf 12483657884) (lf 12483657884)) (node (lf 9298226494919463764140) (lf 6567779557548658819084) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3178861)) (node (node (lf 10805780625) (lf 1116978477548437532) (lf 10805780625) (lf 10805780625)) (node (lf 12322920488879339945998) (lf 81370840555540) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896983) (lf 7453313349478921994260) (lf 7986896983) (lf 7986896983)) (lf 1080953531236483100))) (node (node (node (lf 5033517067) (lf 131954482479168) (lf 5033517067) (lf 5033517067)) (node (lf 15906218149) (lf 8265069181109560524844) (lf 15906218149) (lf 15906218149)) (node (lf 1024091) (lf 14965850180) (lf 1024091) (lf 1024091)) (node (lf 8658034785) (lf 828755794488393770) (lf 8658034785) (lf 8658034785))) (node (node (lf 12013707411) (lf 8264843985735028801552) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 1117012562409111616) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047274535) (lf 1062930883167813640) (lf 7047274535) (lf 7047274535)) (lf 3391803)) (node (node (lf 15944730714125) (lf 7527091320773662916632) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 738667311078342668) (lf 1597507) (lf 1597507)) (node (lf 8855513644349823500462) (lf 765688909446594572) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539321)) (node (node (lf 88255274378863047984037892) (lf 918828887084204072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15101173905) (lf 90166329376804) (lf 15101173905) (lf 15101173905)) (node (lf 13872528070710259515448) (lf 945837292588253204) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 131952334995496)))) (node (node (node (node (lf 1335435) (lf 1008901984982138926) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 123151745286184) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680005) (lf 105014501081126) (lf 680005) (lf 680005)) (node (lf 16980598971) (lf 801730898189238308) (lf 16980598971) (lf 16980598971))) (node (node (lf 95118293049483) (lf 1008919577168183374) (lf 95118293049483) (lf 95118293049483)) (node (lf 16174669969) (lf 138546787123252) (lf 16174669969) (lf 16174669969)) (node (lf 778319) (lf 6980100166) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 909828284765208632) (lf 3211529) (lf 3211529))) (node (node (lf 85771907383428) (lf 1134986279256490000) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953542169) (lf 8265105228598277226574) (lf 35737953542169) (lf 35737953542169)) (node (lf 15906726059) (lf 1098976173398310920) (lf 15906726059) (lf 15906726059)) (lf 3342663)) (node (node (lf 778255) (lf 9150593950447406153752) (lf 778255) (lf 778255)) (node (lf 99740291233317385855918146) (lf 105012756545548) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846332147) (lf 738671707312914452) (lf 16846332147) (lf 16846332147)) (lf 927831143100301328))) (node (node (node (lf 11074117765) (lf 837769597188259894) (lf 11074117765) (lf 11074117765)) (node (lf 32438747488267) (lf 1080987063388209192) (lf 32438747488267) (lf 32438747488267)) (node (lf 135804116164759) (lf 122606955561002) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153060609606975724) (lf 8707773020082839044132) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5301985295) (lf 1117015865977405536) (lf 5301985295) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 1117024657037197364) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1876163) (lf 1062964968028889170) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 129749620686916) (lf 3490077) (lf 3490077))) (node (node (lf 31337759285257) (lf 702645108243398680) (lf 31337759285257) (lf 31337759285257)) (node (lf 11585104751532957909018) (lf 105012755791880) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 110016824881924623630630988) (lf 1099008059235991560) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3490145)) (node (node (lf 2214830097) (lf 85766202359836) (lf 2214830097) (lf 2214830097)) (node (lf 7315497035) (lf 860288693830090772) (lf 7315497035) (lf 7315497035)) (node (lf 139104933028083) (lf 765693305077186580) (lf 139104933028083) (lf 139104933028083)) (lf 1080953530968047640))) (node (node (node (lf 22541129293829) (lf 1080966176089964602) (lf 22541129293829) (lf 22541129293829)) (node (lf 11611234469) (lf 6863008545114027376684) (lf 11611234469) (lf 11611234469)) (node (lf 138003407855771) (lf 1098976173398417458) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056431) (lf 9002839861568947552294) (lf 2056431) (lf 2056431))) (node (node (lf 1187983) (lf 7895891089861657165840) (lf 1187983) (lf 1187983)) (node (lf 64324987297813) (lf 1080976068271767616) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852630117) (lf 828739301008310280) (lf 7852630117) (lf 7852630117)) (lf 3326251)) (node (node (lf 6107389979) (lf 774702703086764056) (lf 6107389979) (lf 6107389979)) (node (lf 1564735) (lf 111063492804616) (lf 1564735) (lf 1564735)) (node (lf 7584211047) (lf 7453223273088327909388) (lf 7584211047) (lf 7584211047)) (lf 3285391)) (node (node (lf 319523) (lf 8043699236229295472668) (lf 319523) (lf 319523)) (node (lf 16040714383) (lf 1062972117538930708) (lf 16040714383) (lf 16040714383)) (node (lf 16712130775) (lf 9002839851673342902292) (lf 16712130775) (lf 16712130775)) (lf 13086654504))) (node (node (node (lf 13624254603) (lf 927853684363739212) (lf 13624254603) (lf 13624254603)) (node (lf 11611185293) (lf 9150593961442522431532) (lf 11611185293) (lf 11611185293)) (node (lf 8389353501) (lf 115461539381316) (lf 8389353501) (lf 8389353501)) (node (lf 8657838145) (lf 1062942977796112426) (lf 8657838145) (lf 8657838145))) (node (node (lf 12013756563) (lf 79169132494864) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 1135030259721961536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135255904018598) (lf 801730896981164040) (lf 135255904018598) (lf 135255904018598)) (lf 3408193)) (node (node (lf 86322065875085) (lf 918817891968090136) (lf 86322065875085) (lf 86322065875085)) (node (lf 680003) (lf 860280996711710732) (lf 680003) (lf 680003)) (node (lf 1657386792662171752) (lf 828739301948194828) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3416479)) (node (node (lf 125355869642914) (lf 100059182432296) (lf 125355869642914) (lf 125355869642914)) (node (lf 1974417) (lf 909832139095752740) (lf 1974417) (lf 1974417)) (node (lf 16712130805) (lf 9003074038853966594068) (lf 16712130805) (lf 16712130805)) (lf 107213926957100))))))
set_option maxRecDepth 524288 in
private def p23544 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e1434d47278f0a1c9a37ac7850de91bbe3c286ee8e6b1d7c39a47238eda1c8a354c76d0d511d163bc87448d171de434546518f1619423a6c7870ca11d2e3c486508e931e0c32844b78e9212da3a3c747096d1d163a284b68d8f1d3425b46c58e9612da0d0c6c503411b0e36181a08d831b1c0d0469b8d820682004c69b00111a5e34b80088d271a4c004468f8d1e0022345c68b00110cf61b1833c867f0d8c19f434186c60d0221ac49d086910de24e843687b3127c1ec43a186fa0e821d2c37d07490e7e1be839e9f33128c7cc4121894604827c2c3831f0907f60f281fc9d9719fc7654f678a2e3d9a7a6c3811e993d3e1c08f4e9eab16b47aa4f4587023d12785c4e31e153cee1b18f3a9e930e047a44f2b86f63caa7d1c0411dc50a661b6829883ff07940ff43e1894e0f82125c1e90495093e0f4824e849b07a412644638946118a1dac38107690ebe1c083ae875b0e041d642ff86d60bfa181c36b06050c161b58304882b0e0c20a434d86d20d3210ec1e7043908660f38218843f079c10f425183d20942161c1eb05850b1e0f582c6883b0e0c20e44178706105a10bc1e7042d1106252844086030dac18042cb83d60b2a162c1eb05890b260f582c884a707a412943b187020ec21d9c3810765106e1c1841a88d7128c23544678946119a232c4a308c911a62518468850713b41414f8187063e027b8c1e91ee1080627782009e6707ac7994f0386d63c0a7d0c73b0d731dcc35c4f9f85460ffc1524f8b830206ea36cc7730db11bce37987338e821cca378c7730de136ce6d98f8a9f3b0144063821a9f3713f43064f9982de0482063c0c7018a009a730c013097e080a20cc383083136ce7cc8db3086239827ccc429084a36c27cbc43108523aea7cac1d702ad3de67bc8e330846367a255c49909553e4e2b4856709a50bf61b5813105f93e4639d87718ee61dc27c7cf8f1f22254418a894e9f230cb418d8a0e9f1f0cbc18c832b12e93e3632a865d0c7d10662d684189f1736e473684271cc93e265f38cc7084e325220cc10308310a0e01f828304053e1e01e82631df1068e0d181ad02ad1b7e37d86de835706ac0dc81569f0b03e420d4f83894a128422a4f818946129420a4f7f89fa13ec33542bf83c60afa7bec1d102ad3dee1c180f908313de6216841f1b453cde3418f369eef0e0c20c4f7589ea013428480670e431d4c351c7370d451b8639086e09ee702ec1444f718a5202241284f6f89b614222b7c5730ade134a7b6c1e100de09126c4cd891eda0ee46c64f6d877e36227b5c3db076936266c883c51b113da677786a6951f25ec7b48f6b15160cb45474f6b86260c6c54e4f6992f625c44b3831512d13d9e0f0807704891c4639b871083fb00fc0fe4f658c12054c19c4f6389d618f42e24f61878a0f1c67343758ce20d840e783749d9f19cc1b9409f8152028c04f8ecf00a2009a7afceef0d9102d605a86810cd53d7614c808301960ec27adc07704851ba63bc86e89eb33d6429c853b16313d665398537150108060f2804104013d5e7ab84e709c63b0a7abce3709be38e27aac10308390bae1b282ea9ea71a7c3864ecb86c23b2a7a8c02f070d3d3e03f83ae9e9b059c0b183ae9e971bf430cc7850dc102d630d861909a502c6058800d0169086e0f3821a9e9301fc1d84f478ac6160a7a2c07f07653d0e382873f8e821cfa7a0c2751e7f00fc1014f3d86ca0c447654f3b8c2e057c19f4f3986d2189c79bc5670cd53cd625183690c5219aa799c5ad02060b1a798c59d09a617742e44f0d896e3c342a14f2f86520c5c5634f2d89ba07e2795c4f9009e0e42794c2231e4f07dc792c0650ef71b2c34fc77b0d3d3c8e07b8f21807a062c08f4f1f81ca02ba78ec61f0cd53c6e51783fb14593c66341863e9e2f1d643664f15846207da789c62f0796150a788c68d0e153c3e25b8f0d8eae1de43a24f0b83ba00cc12e81fa9e13144c12d85409e0f0e1c2a18f058e1e1d663b687589e0315e415346db9e021b6a781c5eb02720c02780c7790e153bfe27382df03f53bf609485d3028e17ec77dc6bd0e821dd2090c61d08cd046e090800f02353be603e80aa9deb0e0477a4ef78a220efc2a14ef58a5202241d840f580fa0a2c12740f381ea03cc0dd4ef18a121b4e77886d29dab129c2ba83e09d9f05fc0c2809f037603cc0f380ad004e05fc0c28ece8ec307ac76a471d8e6e1c72390c7850ec11c563bc87208d1b1a3438a4ef38e2a3bc63bc874e9ddf1de436d4eed803a047a3a8c13303751bae27a838e8d231a443a846958d2a1baa38bc6910e2d3bae34c86dc9dd31c843bc87569dcf07941004ee58cde160a36ac77b0da93b8e0f281fc8e4b03dc08f46998d321c92770c153022d3b7e3bc86d2840707941014edd89ee142276dc0f9023d1ace39e85598ece1aca2aac5590976155276cc137026a009a097c12f025a009a76bc61d02ce119a566c0bb01b117361b083748b8f173425e85c6942b2b341908309063a2852566ced7159a0c2c5114ed7861e0c94507497b92f63b5c193830f12e93b5e4bd8acd061a26224bdc32106120c7c4bd4ed581ee168c1634ed39da63ab41e48e9e9da70f0c1de8ea49da310ac20f8eae83ef07740fb4ecf80a606ea766cecd1d9e00a40168d409d9f3b34674803319ad3b360158031006e3362765c1cf06e5) (q (ReplayFast.packedGroup 6 0x8fe1b5865b06da2a0c1b48a8920a62fa4502825504f209ec1308b7b185e30540198f0b048208fc36786cd0d561d6482e83c9183d41761b48543013618ac0ba835aa0a7414c82dc4ef20b309cc0ff5053983e30cc82984311765415625e800f1dcd414e619836906d640548298c1705a2306c825d0510669281661584db183d1bce31e83588a171b3c36586a30d2201ac2858695819e1a5232dc36b20b20ccc09e83070cb62fa482a85ef2096054c2258bb318562d2c01b84dd04623dd450285d902560bb43798436a0b3306c825905920ad3e162d08f84a0b3114c82a5057a0ae0c4418b8968a0af25341898a008cb7415482581b70352196c1008bb31696182482b8c1a8cb741541b5865b0ccf114c199465ba0aa196c333860ca0af055c09f894d062225a282ad04b06d6247419a8c1b062a0c64500505398660dac6159051123a0cd42f98c1aa0a3196c1b5866720a61832825d04b182e0dac8288be9059a0b5460d904f186541468258c1706d6414461982d705a22ecc60d905382a60cca828d04b182e0dac1008bb3059e306c827c6090669412e1b4836b209541361188c2aa0970b141619015097a168c0078bb31dce30cc16f8be8a0930d8c3098748a08f19f47dfc1cb1f7d41167e681f6a087219423a886c8b4f16ac2d34fe7817e3f9a394c1cd017a1ca4255504180ce1dec0fc503f8392050c35c873b095540f60b8862908cd3eb67d68372a07707347fa5039839a12aa176c5d902560bb281bc1290ba610d281ac3d10aa91d3637b874c9eb315842c04b3396663d6453e4b339eb22ccc29e8b149ee714147b9503382721102818c1c9028d40be2e985f681fb040407e81ba9f4307247d0502d838e19cc18f8372a0570da40b281baa04f0d0481385cca0530d04813c6f70dfd409628f824e9f57073c7d546c38d86035a811c1cd0d66036280cd01902d60b0a810c04b0421407e1378554a0333ccc80c82c4a03b149c128501b8cba17942f58f7b08cd40662d584668e530f5c394873ca02f0ac479d501581ee0b0a809c383070211921d4c3a902de11a2396c6c10e5940460b581baa01f054c08d500d807a02aa3a3c6910e8d1a661ec83d709ea1a641d2500b82ba0cfa804c0970d5a1c4a803c6970db94016348870ca0071ae43808372a00312ec26485c89fff13bc0ff4aa7849e092c2948aa69ffb3b8c0ff800d0976093a7fdc561017a1c9e39383d69ff3071403080d89fef1afc3824ff5817a035a34ac57905551a4e34a86929fe705840b180269fe316847bd46c38ab21b0a7f7c0610252051c7e780d89fdb150c7f5c6ad0eb93fa63398fbe9fcf15941eb45a78b4e19aa7f2c565050d3f8e02082029fc314247efc6910d953f76382873f09551a6634c86c49fb7149c12947278e4e035a7ecc66305313f5e28f824c8ea312943a84fd58ebe1bfa7e9c1150226009a561c61d02ce2b0a7e8cf9d0b013e862558fa1028d3f3e35c86b09f9b1b4438946b38d6612aa7e5c6190d5d3f260da81569f8f02fc1ec4fc58c5211aa7e1c13106013ea62b08fa89f8300f40564fbf8b9a3eb406b4fbb8ed61602553c17108d1247648e83f1154d2aee0af861706812a9e7dd8abb09022a9a7dec13106053eee1fd891c9f7304a40a34fb78ce617327dac35505593ece27681fe9f63059c2344aaf8ac20f5a4e4c27b0aa9247648e8aaf13920d5454ec3f3055927264e48a9d090a2aea7d7c0bd0ac20364118858295870e9c2344abf89c609747858ab59e2e150a557c91d15860fbc2418aba953b0fbc48e458582e218a4234457f8b0a190c2bf49718382282a48ecaa7123a120455d491d954e2afc4b8891d13920d541fe82ac923b0ff448e81bf01222abc2ac8703153a282e33e85cc92e3282c2278971156a2a727d6c6b50e093eae33f85cc9f5302f41eb4fa78eca160a7d2c61d08d12abe1f48aaf01ad1dae383876a9f3b3dac25546bd8d7a1c127b9c5610b053dae39f87688e4f1c9c3574f5d8aca0a227adc27f03f91ade06c86b70b053d4635980d89e6f02940c64aaf817a2aba55acac30ce6071c19483730e021ae42218ab50252051c0308f369e7b0e1c38886c48d8f1b7c3634f3787fa2472796c6970d893ca60cd80d89e2706843a54f0781ae160435bc6b70ed53bfe05e80d89d9f040c2d682c8959b002c00b811e813f00f404f478b87023daa3c4c3791e0d1e1e1c08f5c8f0b00b4794478383ce3e723bfc4df1e251df630d8f368ef30d9c7b9477386c23b3a3b6c3791ea11d9e28b8f5a8dd70dec3754741806e3bfa39bc1dd1e591cae33f8f3c81eb07a407a41f583ba07d2143c367050d09160f0824484870784121470983962b321c5c37b07150e461bd839085db0d94176421183be0842106c1df0419083e0ef820e85130d9c14443a386fa0e8a174c36505d107e60ee81f883f707740fd437386c20dca1b8c36106e10dbe1b0836e870f0de41c3438d86f60e321c7c37b071d0e4e1bd8392881f0dfc20743d7893e0f5a360c7090d811c1e38487068dcf1c2437346b78e121ada0d0c74103411afe3a086be8df71d0439546b58e821ad235ec7410d79002637d80088da31bec36846ad8df61ab2352c6fb0d491a5e39b86968d571cdc35547658ece1d92394c7670e511bb63b986ec8e631dcc398475f8efe1df237bc77f0ded1d263c287488d37) (ReplayFast.packedGroup 6 0x18242e34c798e0e1dda600c6790bee1ddc3838372949f19e41b949f3949e081c4f94baf97ea2dd420f8c01085a2ebc01e818b1db531ce0e58fe898b7144c2a04c53802a02ba620c00f003a02b2279c2df09e530de1b4836b202930ce1b4836b202a30dc619836906d631045e7842518a5316602284f7036e06a41b581571f1e3dba629cc1b17c5310661b8431188131261318b4a988330cc1b4836b058a168c2138cc2986f30cc63f82af06d20dac80a84f308522f02607d05d19152ffe12e81f68eff144c3bf4bfb88b20e925f7cf170a812fb604d847f1ded2fa603287210a0d2f1e5c6825718752e662898511188a2fa46574b7f96fe00bc0148b8c96ff2d5c01a8b3e96bf13d42834045808a0fc41b683f305552d7636e86ab182d2cee2d08f76958b2b140fc423f80de01c461d8be918f1011611f8b3b00892d4638e86c4967709cc59d4b4f846600bc389870d0d4a1a44033831b1edd2cf636d838696770dac1b6906306d60db410b800b040501160228b399672137426d8bf4967332142748c06808b08fc022836d04f616241524a83825240bc3a9cefb02851bae82b89fe8d2b013403345c589921712165c13d15050b0e00580170239087e31e85ca83c70dac8254045808a078c10f82cb0586301c16a8c588587087c2d7836b05862fbc16882d717e2412c5d742c3843e0dac1b682d50586314a165cbf505aa31320f1c36d03c631cc6428bf509ea2d5c0268231005a07e436786cb0d461a4403286950a0d078e215804586d20dac1b6804503c61bac3a980170596131410c475386d60db410b4737809a04fc03346eb86d60db46268c5317de0b0e62d82170586130c01d836906da00541298b51186e08c4393825903ed0b0e1b5836d0431087e1b4836b06da0b1416184c5002e087a279c36906d6324460d8c4c83c70da41b58ccb18363162022c36906d60db40f18045190a301c664837916ca14ac5cf83c90eda1c2c38986d11e161d4c10b8219002a130c27982530e8a144c6224669823e19861aa85ca8a570db41afc0e504f20a8a15dc06f012d011615d835f16ae2da4295803b008a1a3438583c5070d01161b5836d042e0864022801509862d745af83b107aa1baa295c03b06f219840f18395077614442958b390ea63cf2330c4f516b914ae33083690cd20dac1b682550e6e130c295821f002a092a59cc3bb007607ec562c6cf0e220e1a3a9c36906d60adc1598ac48e6f0da41b6825504b209345a7435f968e0aee1b4836b06da0d7c118821704322fd45fd8c0b008a005426184f3005e094c5f682bb17fe0ec41ea86eb0d1a1c2c5bf42bb8a260de40f1836906d60eec03b83870e161d1434582bd05762b121afc369167a0d7c6398bfb194200ec3a98c9707760e1c38986d10e6e07dc169825504ba2f1c60f8b928ea700ec5f48c4104b207dc5cc86ce86bf0d7c59d8bf51672302c607875317fd303e01784f5009a0dec0f183bb0a220e1c38587130e1a1a343a286a520c91d4e0178b3909ea01341bd81e306be2fa45f6851317321d4c36285070a12166c2cc85950cea15ec3a58733078a0e1c38587130d1a1a941c8903700cd2e663888b7f878a1db2393c02f0d9e1c443b683c907761c9a59dc4f5009a0dec0f1866106be06c40168b7f1676322c5cc90670d9230ec3468be9072231e421985110e8a16342cd8c7f08d210525ccc3690e6e07dc169825517820d5c12e818b17192dfe5cc8b7f0ed92e6601684f5009a0db4389870d0d4a1b44348806503ee141c06782551e012dfe016804d06d22e6460783c907761c9c39b81f705a6095412c8bb7183e2dfa393c4f5009a1b2436786cb0d1a1a8c34886eb00ce019428381c5017a15ec3934c0f89ea0134607868d072210cc216841f17b63fc465e4c0f805a13d4026836b0d3a1b243a780670e6e142409e83270bde0cdc6374b9989ea0dec0f1836906d60db45cc8be919620ef45d28b4b00fa095412981f70a1a130c26486c9043e1a343a280170722166c2198f7719792fa61b4836d0a5202241294b9987920eec5f4807d01122e625f4c36906da094c125852904c62e6259ec36906be0db46488ca5167a303c66883790076013427a9067189241a43b683c907762eac65a807f17d141a61b587130e1a1a94368869100ce1cdc284813d064e17bc19b8c70a0cf13d402681e30a2609640fb86c90d9e1b2c34687450d46419634886eb0722166c2cc859500ce141c2848561206e19d4399874aa0c712e410c47478e8e1422830c5130e893f8626e8fe10e6d1dee3bd81f6a0bf127c05f81a08d2f1a5c367505d86da162413e80e505510e2e27a838aa0a701dc28b83a4a09b01c404d4fd787920e1a2e1c5a10b8530ce1b4836b020616b41654c2f8a3a153a373c6e70ca130ae277820296970da41b68b4a984f0da41b68fd6983f062c1ab4c1b8b460b1260bc06f0135305631585ca97d314a41294bb386d6054c304833696f718f42e34b4b80fa092a541c5ef066d281627a865b809a0e42285c4f51edd090607c811c847f0da41b5823f182e0b1479990150b46309c5d98429186508fe8298be9140a0dac1b6823f059a306c1998335027a17bc5a58c2b005a413412081f704aa3e7a120c36d0a1508fe11f836b06da196c54183691512414c5f48a51047a3054126824b0a3e01f4617825d16f5))) (q (ReplayFast.packedGroup 6 0x78426b8c8317f60dfc1e5862f0b1e3c3237cc5b517be30346478f3d198208042128cd48b6b09ac5ec907920fa16d45ef88ad0df23cf466048ad89ea328a37cc8ad20d6311c01984dd03ba128c25386f90a1a0eb41db8b6b1e2a1b3c388876d191d22b68358c4700661b2478a8b6a8eb7007408b46f986fe3bbc3a28f6d0b36163c19d8c5d20ce33522dad07d04d641e45ec85b50df21d6a3c2c23116891d6e8358c470eb51d7602587848eb72f4c1bf90630a2613740ee875d0e8a1d6c2cd8bbc8ebb0f2c289803309ba1a9c3ab907f182d1d6e1bf90630a2601bc01984dd03ba128c2538eef0e8a3214121858d06760a1416480e9003a005c34583b509862f2c027821b17691be62da907d04d62f641c084a509463d548388bbd076e2f14831803309ba0de41c3851303ba1c2c3898eef0e8a1b4464282b71e1516d683e851304d641ac83c8c4700662f6426e84a10946129c2da9071075e0eb400a84c30eb61d745ff8f15044a1be45ad85410af2100c1c380cf0e261ab415d475d8a26128425386cf0d9a1aac3ac82bb17da15023adc3c9006613740ee8c7717f6320c1bd875b0d923c545ad475b8a263bbc3a28c850b36163c19d8c5120ce325237cc06f0eae3bbc121828504362d322dac3b720fa09ac8359079188e00cc5ec84dd0b6a305c35686ab0e261b3c84045b584d641e483e83b70a2641ac623803317b213740ee84a109461d6c2a085430b6a1b243678eef0e22321419d838717f61dfc23f848b192a22b48338745156e0adc62845b58a2600cc26e81dd17fe3c2c78a822f0a022d6c1bc83870e163bbc3a28c850c220adc2da8159067e0b8c37686f88eb700cc26e875b0eba1c4436890819e2a0e1c5ad507f8922150a83ec26b20d62ee48358c43987e107c79e8c42988f097412b8c46a0f33c74135421f89d6087a107c4f7009608ac1074f1589ba3c5283ac4dd03ed41ce28f825097fb13d45fe4cad87e20ab2206c68b081a1d12135c26b195a41be5f3842b1789418e27a8bcaa097054c7c14c9989ea3262656c26b195a3cf4825842b198d412e135841f19591cb639683d6a047136c1188508997702f48114cad9e7a32542108c8297f713d463b4bed819e15e4201426b97b209ac83144598e2a1c2c1c3426b995a09ac22c841f1ec600d426d83c100e2128425183870e261c3c3568bed198241d483e809b090a2c4222cc3c11ec612842518c8308b22c4424184851626277c31e8355191e29c4825825d17f109ae65683c100e2022c1e9907d20f2107c5fd906f16b600a420f8bfb078201c4135809a97f713ac12a904b17f2095c8398c3e84d7107c27586a70d561c543678bfb0962143428b8c3f04d62fe483f81f704aa32ea83fc23116b541e67b18c8320ea136c01a906f20f141f61e080711ec6116423c8c8320ea136c83dc03520f3026c83bc6ad0e260e1a83ac4eb04aa412c6028257188641ce31e85890a3e1542656cf63195a107c63e4bed8e461aa45f6506f8942128c242849114f6153459750639ec62f4c20f8bc497db1d645f6505d81ee0b225f6c0710a222fec1d28bed04aa09748258c0497db01c45f6426b84d6412a65dc63d0b1215425c9c4e91725322625184a720dd2f666448bd91ec6107c65d421f8b46087a5eccbd919113bf67c885fa999f0cbc77e4caf8b4603dc657427f84fe41725eccccf086210948318bd88eff096c3bf5071894a128c25383af075a0074264841ca0df0f3c7a7506d86760d6a835c4a3094e41a604485290769419e07b90658b460b2278ec3cd1e39418e79e8cbaa0bb13bc79f505784e63e8a827c0f702393f9605f8fe4a097010461550338d521a82812c67d0ac2072c7f8cfa706e53fa67b585829fc719f41b84fa79f4e1c0a5d1c77b00d52e6e5cd8ba29e7b12942518f3c9ec716847c04f3d81f2105a780c3831ea92e6e5cd828116f208c45a1428185023eca5cdcb9b1e7a136c1c3870d0d223c042f787130d4a12842528455027a2d0c34a8b969e7b00ec01c8b7916e63cee14084ed1fc52e6e1db8b9b1e3b128c2538f178a3a0eb2780c50b172d2e6e1dc83c717353bee16b8f3a9def1a0c78e4edba00a141a68ec04f041d2fee03883c117f533fe12b8d1c99a3334416a82d719d1334667682df19fd332e19d8c84998718742314cbd8a3e154a65ac28b204903be28e83b080db0dfc077806d0d1532c60aa814f037532be1a182c897b701c42888bda994b13d4026838e990b144c12d8f6c98c713dc8104c5989ea14225edc3c307452efe17782c6976f17ac8194bb3802a0ec25c9c03b03f52dc6019802d19c12d5e022822504462d9236acb830daa0b345d98b868dab13a401d804517662e1c5c982e7044213e402781f904221b5436546f386d21bca25acbaf18662dc46268bc1006e0b4c0768bb7177e12d43648b3903f112d60228edf0dd20afc25a821100962d5a5eac01d015d2f3e15f86e90d912efe022822519092ede6198c4d008a0b9c6318bb7085e32425dbc36b209d2dc65d78c33176e10b45b84bbb9f6e1a6c37e4bb7976e10b45dd4bb7976e2efc2168bd4977f10b4022822509d200ec215841f17c62f3c2d08bdb177e0b340fc86cb0d2231625edc4e9007618242e38f630c562f6c12c8513078a1e22624c0e501612ede624842d176d328627585ca992f0eec288854298ff) (q (ReplayFast.packedGroup 6 0x30b66cb8c2985ae380a38ec6d70e3a3caa612c2f50439308e1e183d69827073c6094c1d8e021bc41764c198692094260ac1c7182719fc7ee8eca981b1c8403240ab803a02aa04ecefd095502661e283bf1c61000e04e800301313016017806517ff3d4c3b64bfd9f2212aa5fdc7710ec52fe63888b90852f0a5c2bb4bed97da38c41e18d5a97db0f241dd8d5e8d8b00bc025820f0d8a01925f5cedb070d2f9e076820c97bf1dbc2fb409f83ce027a54ec02d15391e2e290878a8f1313843c44b6383962d8a36acc330da92f4e01a8fd68f0f0db43c344af89ba12ba5e6c03317fd2f2e13982ac978b0da477b4bbd89c2325a5dcc36720bd2e6e2748b9a9717096c5c54bb5805a3c525d8c22b18c52dc601d8b70975307047db476783c21d9a3a0c1dd0e81128e2518ed6837306e46164b9b80760e1a5cbc35906ba05941a64b9189b61db25c5c06f170b144c1214b8181e6047a5bec5d505d51046310841096f306b40d2818c8823059c208846696e714841da4b6386de3d2c3bc4b5b823a06325a2cb4505aa0b4c6f74b459b920b7c7494b4396863a6416f8dcc96870b541698dfc966f0114112822118d52a76111877b00c51b5636a8b8c915b169c164474d838e050a39bc1c10396071c46647278e4e043c08589688e4f250408689be8ccb0ac417145978a7219bc2c044a7817a15841ec44a580fa094224bc6570cbe18fa1cec4a3202109ae33b902e841b164415f40e981d2107208bc497022e323c1ce820c822f125c82d8bf9153a0e7426e81dd1ec6320c13580f51722322463e8b5b005a039408b8f1504b230fc0c58f86822f0134288837b022e1b24346874508120e42250c4530b91125e25384970b2e12842528a9d09b600bc1ce826b01ea08345bc8ba90e4e07e40fb82cd04b22e146578b80894b12945a14597a0b6129c1178497094a2de2253c497094e12945c544b789d6147c3a644a1873a12da24bca9d083e0e7426d84b701ea083479e849719823014634803b094208bc0fc872716c5129e24b84a683732a741bd8117037219941ce826b096e03d45be8beb1e7a077426e8c29115a2cdc24b8c1d060608bc3b08c190b36308c39b820d03f230c436485970e892cde61a8425184522b601e88ad186a0b5416d8c19183a03dc0c58ee0915b06e43328497183a0c0c16688ac8e6f00e401d84b717d5129e1ce80f4894b09ac1cec737166e00dc54e8117094a128c253842d192a0b7c2148c83082e3e04074801d0b1a13241da8c7d16b613740ee837b009a12bc364868d0d161d141ce8ca4966f108c39b8b3717f210c46094b37820a12942518b4508622cdc7c44b45894a128c6418b37882e41547c0473788463d8c2168c82805700ac39b45978a1a14442cb8c24953b2a7407a8f3d193a107c63b4a9d953a32742138c76953b3d8c654843118ed1e1617783348e9b18f413d85508cb3062c80641ab8316046a08bc1ab09ea19643a68ca90f0a09ac25b80f5172e2ff40a9803d05aa315407b81168f0b13d43a68ca908622fea3a6c4f50cb2125c3a690628cb313d463386590f0922b63b08c188cb313d463384f50cb21d346544785835613d413584b701ea2e5c5fe82cd1e46315232cc1ab05b60b7432c44af846207e20d5cbfb09ea06ac2188427095e32a20d5c4f5035603d479e8497193a10946544659896e2ff2257cf63193906ae2579063035619643328f830c1a13d43a6cf63193a109c5fd44af89ea319c08284b717fa08bc1358b97041a22b4257803b17f512be25781f90d9e1c445fd84af0946129c1c383b707763d3c64c46c59dbe1a722c9c03d0239163e03e824e89433cf424b8c69059a3c8c62b44978c12412a08bc18b022d0e8e352871e841b09ac1d1820d17210e8e135820d17350df6025904081eb09ac5b980f517be08361e8820c85670bbc162420d8942129c2c48bca81eb09ac5b98497096e2ec40ee859301ea2f9c2c78bd920c613741be86c50e222f1401d83bb070d03d62c98bd9096e2ec426e81dd20c609ac5b983a309762f141bc803b0b2e2f341dd83870e161c4c76f87450da21d345dc826301ea2ed411281f900fa0944127828506862ef4159820c8e9b096478a8b448b2f128c253807f0769164e2888513179a41ac5dc43a397da12dc5d8826b16e62f645e283a3092f32245e643a380760dfc26e81dd20c62cdc24b83bb070e1c2c389870f1dde1c543a286d10eb216342cb85930b362ef45e98a9d0f0a2ee403b82591ece1d9c1d183a50a82057c19f85650afa1d323c2c4dd00fa30343c281f6981b095478f4bd3801e0b245a28f1504b20d0c5dc4a9d83ba1374831837f00760eec1c3870b0e8a16345e984dd20c600ec1dd83870e1a1a443c285070af22a725e9c4dd00760eec12a8c150f112f2e07284028b1f1294251858f0b222f4c7808bbc969b078426b9060896f415c25b46f9863e16d68018142896f12dc13581fd16e512de135827516e509ae1358f1d169a41bc5ec86f9169a09ac8358bb90b6a2ec45e284ef0796144c12d906309ae00d45e584b697db3d8c5e94bcb8f12163460a4b4d8b6a2d345fc8f3d083e30125a6c6f9169a09aa5b5d0051edd2d368358c4317b23cf45a68b6b040232525b5cbd91e7a2d34100841f198d12de1e4803506f2144c12d81e1096e3c343548491182d2d36215851304b6) (ReplayFast.packedGroup 6 0x409a0c7c6e30c321bdc37e8341031e282a372c6fb0dc9045e08b8bd88d2f19f47dd837083eb1a5c0fa50ab84f20ab284ec3db1de92f4e33d867116052746242846d13a1148e2708bd2852f148c14b508589d242aa830c52d21393f1e0e290849e0319d483046418bd6190270ac4ed1e0134ee2b28fc6895f00b42574bcd89c62f32668c61d1f6110362f58cd086ff0dfc206472d893e1cb2568cd3b15a238545704ad186220cac5684e1586322b1a6eccdd92182385457050c186560cbc4bf50bf84ba384a70ac329132935ce6b9825d04b638526b9cd7304b2356a721c521075933fe7218cff1b2542f60a386bd06dd05ce043845d02e52b16274803b1589381e76384271bf9368e6d18e071b51368e21284311b45080e2768202933f0cac4cf50bb9a22341a6b3c67515051b1e1cb84071be1145e28b86c70ecd0a5e27d82969a2333746b38d111c99336e672822919b539be4a98a1b0626284269dca3114360c545084d139cde34ec1148d129cdf08cc1138e6e9cf738b46c282571cf5359e12e8d669a23096c8564cdd9a2233726b3c2231acd344612d825d19f9341e6838e6f1c86088c69d4d079a22341c1128d129a2308c468850b5a16a282a85cd0b506dd42de4fa8c1313f542d63b59094a1673e640774d398856107c69c50b19ac2088c6b650af99b6089467250ad9ac208ac6aa4f95825e3e52704c4e51c8937664a98a31065a286a688ce0d0456390a686c04b009a3822682cdd31bbe10946ec4b9397263f345cd4cfb9c1608846828cfb04523402110cd0d045e08846884d0d9a1a349a705d0ad0466089c1168e0aa15b396c702822b1c55396e11882231cb542ae27084db1c8542a626e84e309d23afa853c4fb043534361128d0c9fc313dc1128fe08d8b08ac3624eafa14e10c42138eaea14f3a9c2148ea0a14b397412c8e4aa1472f9c72750a1a14233c4679842519f142868508431084e34e2850cd35085234ba703c4271c81346e71a8e070456340a685cd1b044a342a84fce331b3e10a471c4e858a0a17e254ec04b15393936726822b04623802726ce190446393266eccdd04b233626b3c2591acd33fe12b8e8498d3339c67f8d06956b1db40178c688b5b097455a41038b5a040a7f6c51304b601bc7f68096a13b13847ab50459a2e09646804945928a41127d3c67d1f4e25c27b6c31b1ed93f4633d8fd0a0bf071c1969070a08b417c82245f98cf217e41b9509b81fa105a7e8c53b1fa1426611e8fe4a12f073c0e387ba994713a465150958cfa1602849c67b1fa142460e7908f8cfe12ac5fecf431f55251682f81c703822512135c67717fa09aa846c52107b60eb25becb7d2117065c19f4d899b123ae61e083cb078e3ae22fccc790bf142267678bb6809f013c10850878ba63c4a817cc79205d42160e381bd11e1420e0e784aa813b19dc2e9809c8207040c20d5081a102420c494832711b1420e18f832111cd420648e8913065a234a1c9c04f07251dee3bd8066a0ff004400f80aca0fb144c3c450799d62360c1e48ea2a0e319f41b9506f8b9218fa835c3bd1bd138966d382d71c49418e2d182c6a0c319dc33c8afa9b9f0b546e740c181820152793c02d1e4d417e0e781c30392250282ac47915e5412e00e82c8826f030409b8054a08312e48205045930a06f44e945b5825216d2820c4bb0aed3fde249847f16213e060e08f811fee05f2808c521076101ee03d807903753cb6291824e870b0e147965005928a043c4b64fdd82b60682126c52304993ede09485d31f130c9c7954f87840e0bb27c1c6fb0e093e060e083729edf131426485769edb049c2ea87529ecf0c7c48e430186020bfc09b821a9ec714642a84f558a32154a792c02d1e4a2ed27a9c66d0b6e17da320c1390c822eda059c013004202ca7a5c31f0b6b071c2da4f2b821a16ec3a946418b5a0c122dac1090b6917f601e81188bf317f432085f89e47059c0c64f1f838623c2235cf7708d53c7658d85bb15513c562de891c8c8f1dc43af8646982b0cb460a46478b72191a786cf0d065a0c844ae4f0d92be0c9c52a4f0189de3b0a3a9c7530bed3bf633b84aa9def007400b80cc9dc304e41824edb825610d276bc10b021a271a769c10b0b6e2a0a762c3ef0aa9330616a8d46991f07240e2890296872d0c6478cc11c89388e0268a0507470e8c0324c638292318a323c6310c8e17da660c2d705be388a5adc71d19811a7e00e816316b51a3e34f868e9c7b11a4231816b1eed38c635e874c9c4319ec2554da188ea2bca647cb431b492d165a28c8e9b0301346068b5e974700b45d14d5f9da636146be83bb1b0118b63168748872713e41c94d1d82e205a420d4cd5805a2ed40268f2499a304e41814ca38076328a660c4f91a3932be7628d93077a3afa654cdad05aa36e262ec0ff18b9328e8228b9a829307b46688cf905a6347a0a2c1490322051264ec32f130d3266029821c992f0b5c6cc4c8f9c7a368416b8e20991338dc6b183bd1c7d31f60b8834c8133026471f83b91c6d31de304833898d33d4c0354c2580a63092633c04b18091b4e27b820f0da6141a631ccd11a1131761a282c898af07242ea81270cee12ac39d86b90de21dc45be814305ae17da62ac53b012a3542628cde7085637f2623c66d0b7217da621c60909e130fe33b8c35839212aa618c31f13e9)))) (q (q (ReplayFast.packedGroup 6 0x1ade33a80bd0ac2141435b501585ee0872809c3ef1135400e85682312161333e4268bb7115121165db8844918f333c45f867b118d333e33a867711751ece33a8505199d11c62b09092847f11c4432823f0042004c3d9829d015d1ece1c085891b111e6e7ee886c88e30fc411fc3e110d21e6c801887d0f6611c443983ef10ee21f43378381047e219429b8d331a6e3d641de87690d6a03523d9c7b3089e400c43e900988e221ca801c3810706400c661886ca007115c801887307de410a801cfe908da21b27f4c3810706330a1f0c57507c111c6238848b10da3f743e643e18702032c1f047b38f361ecc03087e488530cb42144fdd82ce404a7e5c48d08ea22da76ac0cb1da932268328ecf01fe04822d4c5a908292fb65f68c889e4707447914f8b865e0cac4c54f6b9c723a9c16c8dea9b8f19ac22d841a949733241e48b9e941f371c525451b863e0c3450745198a32146c3354f47890628ca76bc3271401251e76b8947021e25ba522ca4512ad38de85490851c6e135c71a4f1d8b7e17042694a45948a0c9c5044efd8bc20c12774c4db09ee2faa258c2690b1d025e01a806f012e1a9c3568eef0e26090c25883869dc33c445cd4eaf8a3e09c42524e7f86322a2a704cf6b1e8d36360e68efc993304c464c40078b220b440034d738bd63b825b5cb6b1721292e5258e3896bb2d746424c3b9d6a30ec6c34d5784be3e8a682c2850555150e1428b8a8837433420d43d781060f741d7408d817a07041b0849f20e240943828fdd01190e962f090c2811b1c0c3b287050df61ad433e81cb1eb2158405e84d707ae035c288808f011a150c77483a499ab422478141938462335206dc0f3023a047c0a68f8a81ab03540c980da8d8319d438087030ee21d946ab85fa86cb0d9409386c0993b02f48234c9192e205648144c8b87e202c2626c4b9098a172a61dc25b1cf9309e2c48554983f064406b4c0f86563b2a5facfcb01b12f1e33d8fe91fd92f067578d04971b16dc5064b759e2a3c72081c103176d2d5e4328863004d1ede3db87b5004d08e6282823896972d2c7b3899496970c84196896a9513101c81b4a5f838e400a529c0f121a929360e384288dab1b545ba4557899a13042ab4a4b83da371c74882d31bd527ce27084db09ca3b224d1c4db1c111fee83b800289e70cac64e42b993460ca4580423f899612fc2a7420b83d2409a0facd731cfe38dc12b8d8c83bf077c12a8feb17ea0da40fa8b8d16ae098413d8c3b1916138c5e686cf0d9a1aac3ac820b06b618ac1e582be8417077c13d8c8b04c230ec7f58bf5006609540ba83cb182d07d613c81df9fd62fd427989f314a608fc01981f51782077c6198c4c83bf01141b582d31496077c52841f59fd62fd45298033047e27cc279804506d20dac80a8c4d1496077c5ab89f083bf077c15c82b1040e082c3fd81f494970dac1b68a4b05622932529cfeb06d22e3460f84b493e73fac5fa8bc7171a2d2c61d8259181d13ce7f589f3096a2f1c5e08bf506d2294c16984f293e7297c022836906da27cc1b48bc7183e2e3252fcfeb06d20dac52f8bc7186612d45448c4c978f3fac5fa808b04ba2f1c6138c8a95130dac1b48a5f1fd62fd4544835705aa062c6488b8d0de609746454feb84e63f7e1b68f9e9e87138c5f78bcc9d2f071c0e588e2857f144c2a1400789ee0b9c11485090e9e3b7c3748211000e0afa623cfeb182d1a2e0f0806f0d151dce804876c8c8f19cc19087730e02191c37f4b7d96fa37442128dca96fb10c42138e968edf13741188bb51fbe3162377c30f0562175430986ef0ede311a377c6ef0dea2df278dcfed1e8641c263cca1b0cfa19fc78d416f82de43922facc790be943960b580269f8b05c47e246218c42189426950e3888e2c9a3adc00d0eb52d6e1428b5a88b300d422c83a0a1c3334458850df84f202c21d0c49f09360e8286ec49f093614441cf438b893e12741c543a180e20e8286dc68d14094366026838ca1af1b445da415d9dde01d4122815d0d1543562cd82be874b14441d25021805201925a7c4f700961c2c5a78edf20411b9605f86e48a2f078428b50d386d617843354ccf838a0184667501d8bbe18325eac00f17a9387e008801f015d371e70f82df05aa371a1a5c34b2039387e6cf82d71c3d43462d382c4a19f37a41dc8df29e2b16dc78a50cd8b52169433545e38bc619ac2d484409c671084719459d8b3e1674335502f839619e48178372a19713bc2e550c98c3e0d327aec0bf1eb9431e2ee85db09a53eb60e58faca18b174c2fd50c386623ef2860c1cb00c23eb67d680d8885304a42e9867906e61c0435c87310ee21d3481b84290bed1af635e90709fdb19ec81c4e118d0218fa6abc64b0b05325e6a082d71aad01ae64b8e1080d3138c7f6400180d60004034506f89761324837508b8b76422a763c41f08563b1a7e9c11502260db406381bb02c63f4a837c61b20dd422e48e85bd1491409e0f382989fcf072c85a4fd99fb20c12373c1cb0b991b962b28fe70dca0a221b3c49f06ce159437382889f773eb406b4e078262055a2fcc1cb0bf1171627585c50aa12fee7038ec097b3158485a46f78ac21a5a371c4b9098615421a0cbfb0b050bae29283ac850f146c2a8423d8e021bf437886f521160baa0ccc3391e05063e11e867d0ac6063c14381930332) (q (ReplayFast.packedGroup 6 0x1ce4170833f07ea205228ac109028b01840a2433f867a123c3e1433d85c20cf41fd881e867b0d54241882685c31bfc17083550f850b86406810f102620340e088230cfa1d7c1b987030eca1bf437a87010dda1bfc1a8881102b218ac12a854d1f020cfc17082e3067a183c324851509ce01bc3c88243103e3bbc2448757057e42522a6c813101a208c33e81eb03ce0ac4407854d103e1e4432e8305024604c47a587ac8a9b07ac0f38d731032204c0e088230cfa1d7c1b987010d721bfc36384891b2220543d6854d02623e3418247918dfe1b1c342827b0c7d1bfe41386ff0f8611fc40d82b506b51bfe37f880d0ebf204c0f3831f06420c243d68825074a203a37fc7910dfe1d7c413834f1022208c3d0880d0c26204c33e85bd0c6214dc1f788148f43120c40f479190263f8c41146c78d7a208c1aa87c30d8e1ce6242881e8943134426084a08d8f203440981c10fba16bc409831d1d0a113441242b582e20ad235ec4c109a2172a347c6791f59132e28284ca85830b041a644cf8aea4042265c1cf097f158400d43e185160a921cdc5ff0c0a19aa1ccc07f1f810e262ee84fe870b19fc7d6438384c20d321c0c22b1b650dde0e181c1037e249215ac1eb03d218a41a6423f8e6e0dba00dc67d1fe1004e11f90910026006c22688388167071c35e874c804b19ec81f40138036113434780b30036132c22988a90f7a04a408680130f4a0f840e281430d7615647fc87f48027006c0098453004a04743de810d0e72132c4548791099e0ddc1c0838307da0fcc450888f0d8e22bc7e282c910ba0e641cd83891b9637dc6798ded1bca0adc15a84f5009a0e121c4c73907360e643c880b300360ddc2058409097e18246778dd51ba601341c48384897f1024205838307021b1c4578fc5099e00941648791097e0ddc00990a11bc201341c483851dce283a1c2c02f07091ce6059801b07020e0c6f88de31bae10943048df48d8f0e041c186c68d1f424411f465184da0d2a27cd0451a5102ce00d844d047e02cc229801a816702cc84887bc8997111c00d442984e633ea0c8ccdd18d102ce059823e82b70d840ad8bba81670ca418f87de814b1784181401b83223fa4052801b016621742368858816702cc0c88fe9014a10a423684850fa510a63ea8479115d0d9601787e481670d4c0c840a58322029400d83ef10ae02cc1a987d0816711e4059419183220d9446180a520250d960c8801b07020e0c23b888108ee0fbc05941918906006c1c0838310c23f141b240b3814a006c1c0838310ae3f1444440a5814a0fec05940a5917e3fa405240b3816602961db80a5091a10a2059c3b7097e132c0c884f9076e0e046c4827906a602ca27ccfe9003611d442c419184f6154a00dc191091a006a0c8c01b03223f7427c8477111113e61f784f8832313e40c883ef0fa113e627c81910036120c3ea45d596fa3a4227cc01b1fba13e423b88ae89f3120c00d44298fb23f747e5401b803606443ec8fdd003622dc21488c308ea404a214c01b06cb11b445b4191803605d483640a5891e124444d401b9fd2006a010c68f00cd006e21481910c2e02941b183ef112e0fec24d802500360084009889306ca113c22187330f6e2a24442442988ea0642203c1c720e10d9633a8383102e1d2c2e985d5108a22120c8c0a5047e225c227844307fa1ee445387a1038a10a2052c89703220d944578677014a201415087a1039a12ac3a18707047e303c3f640a58cee120444483e5113a02941fc87a0814b40e439c87430c321c1c37380a5213220721b2c46d06ca11d4447436587e2064645988b5118e064445784f9047d06464638363112e0e0c24d861702be11b45fe88210e921d2c37e873306ca21345db88a9080e10d40c8823f20e20c8441c43658936231c410889717fa1d2c3998651117622a41f987a507c211243de81c506c922ee2038eda916722ec23688b2916b22d445fc475090222ba45ac88f08da222244bc8cb116a225c23688be9197225c45f8fe90906232a6f0cdef084a378244bc3ef112e11d445a8fe9112e12344654e3f816e035a6ddcd991b760b546e14d9182521d32667c323065e24725ffc1cd1ea12ff61c185d30baa333a1f0c0bd01760f825abc30b1f0d2cf63398fac910322bc7e2885c90fb19f42c148218ac2158c1f0c8a107c2208243bce2f1cfa095c6c341b3836619aa439c58905590bfe2f082fe881f127424d840e90db13d45b54869967a2e2a432c4e903ed205e2b18561102e0f8444047ff89c2096c2a08f050ed91f965ff806689f32ff4841404f89f2013a3cdc25505590e5e2b18fd0847f1e6c012801b0042004c1cb823f10fa1f947f4886c8fcb1f9423788728fcb0ff43cdc0a50556006c009802500421e6c3f28589204d1f961db8021002602b4057823f06aa21f23e6c1cd01ad1e6e1f88b56847f08fc804439787e62d5a11fc3ef10ca08fc1cb87cc847f08fc2458872847f0fbc2498864814b08fc1fe80a50f9a21cc3cd848910c91e6e1f9823e814b08fc14d823f014a21f41f98865072f11ec3cd40a5847e0e04668886d0ffe0f84434829f10ee1f947309029014a39a4432828b0a760e5c71f8e8301ca095c6c85029897e132c1f985529cd30e04668886d014a219429d83971cd238fc1118d36814b0e0405283d2a04f0e041e98d8910c9) (ReplayFast.packedGroup 6 0xe146aa8e0d060e0e961f583f107960e921c2c2a304f607940f3854d070a341a2a6c2a304f215321c2c2a500320a141558307013a007c26681e7070a0fc41d883a507861b9473388670f3e08c42ca8708874b00643ce886310fe15945b1438580320a141f582aa82bf079c151827904f607942a68d0707fa0fb415182a1013a0064780838502be1bf430c83f307963d7443f4385813a006443a88671eba1b847b9434187d60ec214fc3c91cad081e35386ab1dde1b3c64282b11e15027604e820700320a141fd82aa840f0ff404ec1e703d6081c6b982a5060e0a8c00c838510d621c404e82a110ea19ec1a087b1053e04a47d084ab045638221a0c2a5070a21c4151809d054221d433d80190ac6079c0f58207060e04c41d2830510f2173c28283410bf50276152838510e2079c0f582071ae621ac18380190f3202ec0e6868f074a21e433b809d095608ac7a8468f90e21e640e68019017621ac1838fef0f610e1615280190d82079c10383070f6e0e943dd87a301760e1434788bc8f77081c0f381eb054a1b043db8131060a173c1d2830704561e8c0e5836f0e021dc484888bd0cf217ea3dbc307053e0dbc38286b50f6e42443dd47b780321e8c03087088f4742443d146c1840e0a9418382a300320a843608339053e1e4c1b781230e061d9484887bb11721e84115878e8f5b04841ad46c185460a840f38207054a0c1c1d29091117222f47f183f58a0a1b02103c2a5060e0a8c3d68019040e21041fa82a1109e3f8c38187650032158c84a854d07960fcc42143f5854a0064103833506660a8c14282ab0f6e0d5442883f51086121c227884a87eb0fd43dcc48310951ede3e3848508a2212a3cbc0190f2e02ec1aa8841167a21421fccd0500310a960f381e519f50a8e3d28019050a0a9415183f906ae1f0415a847910051eb600c828506bd1eae7268d0b19f91e9612a8019050a0a8c072801904aa0a1415281e503ce07a468885891a0d1e860e390bc8f37429470241b3808a301c1148bf0836306c40d9479383d6079c77e479183960dca265c32b09951e3e2b1887c88b30ef422c475f844e2d3a110c1cf1e35032606482208b3319e42cc42c182d20b0239cc03b10c91bfe27489a28d5f073c74b465184ca32d2321c67f17a516d603e8650818f004c1428019018d166619685b48aaf08c479240c9845a396a02ac0c900a910061938c5687f3039420082550b3207940f381e907f2155c85d44018b320a8440584830802201a2e6c4e10a7d16661aa8019050a0ffc151459583961abc2ac86190e061de432183728a03024c29d8f0685c321443e3883f08fe0ad4424429fa12e21c40e487b082bf07ac0f385cd06e23eac0e383070fe21d7c3dd412b806a305a00cc01902be21c4280825505c204ac14f86ff0b2a00640af81e70fe214040f281e91a21165600c815f03ce04ac3f8858903ca341a095c50100320b84095815f113e07ac0f388b90ac2165407287f10b32071c3dd87390d2e0c1c3afc31105fa212a39cc15f003222e429d83f31115166600c82e10256057c44f85610a0207940f381e91a2242d22cac79b0a030d8400c82e10256057c44f849f100e0a6c3d180bd03960a7445c867d14161c1437e87030d6a1bec3b285010fe1082e14e840282bf166417085950186082c2ad80e505360a7c0af88090ffa073c85a854d07960fcc400415fa1221664170859505360a7c1f988750982133443185530a76057a2ccc2e10b2a030c105855b05360a7c3fb87db0fc6073c85a853b07e61fa22cac5950f26073484787e28b2b0b8409581eb03ca079c2ca8cfb060e304c3cc88670f6207340308eff0d621ae40a38127025221046b9886a8b2b114c0f581e70b2a1f8c3fc8c13182a0c1c18a87ab05fa1f822cac2e1025607940f38cfb060e304c3cc886710f219dc6c6873d0ab21d9481d8f7310ea0fc414e886301261ff228bc5050b05140606c81eb03ca079c0f48561094e3d645578faf0b060dec26b85010456393470185170b2a16643a446ff87e2387a363c35d21920d5a32fc0bd1f5900661f78018867f072c83842b78656141400d401985c200641fd833f04f60ada2a6c1e503ce0d8e80190af19b10ade19f82790256133415b434d83962f6219fc3fd0256133426085531c3e0ade00f83b11b11057e0f281e71a0d00661fe879d05c2006483f815f056e19f443142b78f9e0cfc44c802303ca004415b8801011e20bc08f87e903de043c6a042b785c204ac43f8561037e02f43c781eb03ca079c0f4825506a2218c3f4885512e21c1438190b51f4e1ad437d876509ae140477f8aaf1f5e393411585171c060adc417433f85c204ac43f80bd10c61fa45d487050d6a3fe422787b4803304ac00c433d8652430200cc01902bf0fec448412b819615d410540198f3a07ac0118019003e13340f381e900220ec443f849f0ac202f40958d7311060cf41058fd90cbe048c0d681311f620d343db844d110e21540e2889506c6185c0af8675210d0cf60f581e71ae6220c0118019003e07a400881af036a0c142e7865d0bc2113c7d8834d112a1edc44388550cea04a40e283630c2e057c789412b90861e740118019003e0044221844d089e220c44a87b70bb204ac33a831b038a3cac41742e185c20a9419e881507f6120440f433d87e20a94170c33d0f86))) (q (ReplayFast.packedGroup 6 0x1b9607a902a81fb03d407e46e181ea1df2360c0f51efd027e07a809e816b03d405a46bd81ea3ce2079c0f501e519ae07a866a837703d40dd46938d961a445af437d805a088c1be468f898a1722334c34304c20d5a332c25d0bb30f24651400b8016086a18dc31b06321a521c1c30d1591045e1c1835a81eb045c07a42b18ebe2e4207ac5d905623cf407a45d98842107c64a42b1998e10ac64140f581ea10bc2168c94847b176418482b1047a0dca330c48308da2c4a32bc129207d18be239848b16251886242846d13bd165626484bd0aa516460058c5283672cdc0d9456f9c4a0b7c6e7454f9aa20b7c6b1454b9c8e365412b8e868a8b15142a581b88a9b09b40c48ef889a70b7c6e244d18c3a18fa266c25b1c8d13065da802d0d921b3c3658edf0d460fe63488bb102b30b940ac42b59ae60cda00fc3f907d6007a11fc5372171007e00c801f0af234120acc5090596019a027c3510551007e00f90910981007e00f80110fe1007e00f83fb009e23243eb835b056a11fc458404f87f6006414282a907f6228c00f87d706a2217c41d887502b2113c3d387d7037e00642b287bf063e08fc5b187050d6a1bec5dc87091a7604a40938061009d007e1fd801e898300443f1401f899a007c268835507de0ec400c84c10f4e22442a788c910ea02ec75c8c7289a3006414283fb05510b860b382e0883b19bc2dc83210c623f547f143a5811e3efa1c2c1db031902260448529049d0ba61f282ac85c3074c79b42a58336051a151cb51071d0a8633186570c1908d6086831f025238c41b7420d8b2e036406b804d005201c403390330135013e38e804e8027004c78e4207802618820b7c01302dd076e0098ff28373004c863415f80263f4a097c0131f29047e009856e8223004c3c140ed80263e4a04fc013013d02d600980b4813b004c798406980263b6202dc013025d009e00980268063004c2694023992e3592008c1e70f4a0274151827b04f20a94183803105ca016c19a86010c0e06e403486bd008a006426881eb0046079426081e703d2004431583510c6619a43358db71b2e36b46a18dab0ab60f2c289820700662afc15d82b116c6214a034c06901da1af41a8810f105503b635e835106aa1f22034c1e70372181c3008307008a00640f581e503d203b408f86bd0c560d5431987c50cd60ac4088855b1ad2394c70183cb1c922d8c034411f85421f2a076c33b008a05d41ad86330cd6156c076810f105903b600c81c106de2d8c38086fd0de218647ae828903360ba4158879507da20c202dc03105ca0a9419a803105ca0a94183809d00b603b41068333105a1f140e0836f0e021bc41768449106503b602d82a304f209ec04e80ed004607940f381e90022047c6db8db91b2e350c6d58f0b0d9a1d643bf40ed8046004408f81da80b700c415282a3013a0d54076820d00b503b61728333060e20b441e867306e21c0437882ed089620ca02dc2a500620b94151833306aa0d3c13d809d03d607940f3844f02be03b402d8e0d1ca60b5473940ed83d6079c43d80ed10a5057e0f581e710b62304076c2b10b7a395202dc2a500620b94151833306aa05d400c872b0e021bb43788b5700b618bc22588aa80b700c41528307054609e404e87a503ca079c0f48e0f1ade199472781f107962d72018c2a505460274011801102be00c4198882900b608340ed811f06aa214422787b880b7057c1528031066220a4151809d03ca079c02d80ed1b2e0b8435e40ed82be0a94018833110520a8c04e81eb03ce08d41698e51046203b4170c355021e1f1a11ac05b02be0a940188331054602740f38db5046203b41aa87c7089e121442540ed82be0a94018833110820c1c151809d0032214433983710dfa18647ae884701da0fb43cb40ed86b60cec170405b8546134401184c1002219a2018c15f054609ec04e87a503d607940f380311c1a394c0768db705a6016c2ca403183ce02741518279004600440188235023a350a11ac09d03ce07ac15182791ad207946aa815f0f4a0414169805b0a9900c60af82a50062182411a42a189a213043304235813a008c008820d023a076a106c1eb03ca079c1068e0f05a63952106c1eb03ca079c16f8c2883b707ac0f281e71952365a076c02300220472018c15f0046004402d811d0061016e30482a480631e9404e82a502be006441683070f5e071c1b786fd0c323d7441887010db21ae40f381eb066635cc3c68793024600c478586c90dd21c545ed805b14a603b45f3874c81db134401181e71cda39ac20e83a7079620ba02dcf0b0d9e1aac019801903d6079c0f483cb1c92164415d856316c500c61528307013a07ac0f281db03ce07a47008e031b2e383c11a806f006203b402d86930419057e0af8385054202740f381eb054609e46b481e51aaa1344260891d05aa17246b7438582be027415181e703d609ec26881e509823834729891d05aa172473942a185460a94183815f10f20e147f1836f118a072c15087a8870b0a94183809d00320a1437e86191eba22941f683a50555057e0af83848a9b07ac0f281e71aaa35a46a1854d1add16560f581e503ce38347298db71ce61536076854d0e8116460f581e703d2138c78586c90d9a1ba43ac8c5b1c92428c6d5454d8b222f3a1c2c2a500320a1415581e7054609e413d809d03ca) (q (ReplayFast.packedGroup 6 0x202a184c94f06122542035c06b1c351fe66ed8e2b05a63a2a28dc3230a351fde3fb87f907860f246f14389842a0e223f8c7f110a1231629083ac88bf117c44248c394aa257419489ee90a325ac1948a9081ff418c2d180ff01f6214416248c18a420eca45fc323063a257a45ec323063a0c2c4ba48258d021832312cc510c4a20923f8c323063a25fa2cecf6f0b39148629087f08f7b1ef45b9872a9177148429287da917330c44a5483390aa20cc45c832d1ecd22e676b8a229027204c19948b78e56203a44ac72b066500de01d80368c4b10b462841b98d0206e2279d01107620ebc31286068573291427982b890af00d442b4037806600dc6a5488b94ea25845318c1514e521f644a8e6e8a173bcc2854825885e3b023ffc50511151f864f1850513c918de27586370a32154a3e7c7671dd6414a029c0530f9d056e0e0815a8c5f0f243ff415f83a2057a136c26d104916ae244862e896316ac43e426984d212c23d4c36d0f5109be13787e0916b0d0c25e82670976412c12846c1840a1b023b9c02f0ee5056e24d815a8fff144c3ff415d83c2057237cc1c70df122ce33a8f72916309747a146d384561b4a457ca731826298a2ccc953143628c451489ab0b32280a44acf2f112922b6454898515320c8c50f48ab863a0c8c4c548a991520c7c18e8954915325b41948a06914f2bfc2468adc913b2b8c24589cc908f211c44e48a5914a229c19088751461229e50d832515c1229650188751521202e211880b1d79228e1d683af0986228600a821a913f0cac194899a908f211c194832f15f9227650f8a41065a255244dc67716090e0e58b8aa306422b72189c383062625b4184897886270c4c18f8a8c913328b46098a1a912f03fc0dd489592fe0c444bb4893878a0f1c5d2489198de077c1e48b86911f34841e48d2891172c5c6098ae09113120c5714887839225fa129c25319c60eec673425387920ef469b4085810a094a442c0fd0835220e243848913b1220678689651ece29b243fc32510ea29b243ec347058921ee04383ae8dcb0d74372835890f30c1c6094875863a0cac48e48718652304a435cc1312c5219e539909114c5219681e8419103d1b0602286c08f831f041ac48599e9a362211ac1c704691b5672b822b1a4112d6243885886cf1b5425a40ef803a03ba05fc0bf06cd218e1638b9690c3121424189b490bf1884588847913c11886240862090bb121424089aa90b70cb45264859892626ba42bc0391a8121566678855063a0c944c4485590aa24722f3c5e709fd2156197832b12d1104e209812090a739dc6be82571c5121461b481ba862b285418a484d807613dc426484f84b209746bb484d844a1f223e3c22b0f8d002e0ff8ee30972002a425c4e90446319a424cea51afa096c73b4847933e2612422ccdf1a0209746944843846608b467f88419ac2096c70c483f94864244512483d83fe3b8c41dc4bb001a0ec241cca9121222a8a419c94d12a20c844ac4831923a28045038c15129920be516909114350c5618a891d065639fa416ce7b105a096c85f482d9ab209646b8482b92a628b45188c15143520a610980268277177c09d475b8eb619622f4c5e91f85209e0428c18904b0d0c16284c909491af635e85c6904717a418246bd8c721af20d4c1a9036e055a410c08504a117ee33a85fa89cb139427490611c8d1af62ce85c88c471af431145518c7a13ac28c8550903f18a463e47ed802a1fb240ec7411eed17b62ce85c9097217b240dc051042d20660e9818c85d718741758d88902f19741a38304902b0e6c6c442d79c5e387416b8d9c90271a043954811936a290c2448a32901f1b0410e480d85ee19aa405c42d0f250e0e54c83831309188e311803090133a3c1698de8900f11dc579480588da120c57c480383922362009c0130541189e313803090031d043fec0fd1eed1fe68358df28fef352c6a883bb1a991fd6216842f1d4d17a62f485e500611fc6292866a8c0f1804303866a8fdb007409d47e99c5210b46ce47e386920d5a3f0c349010a41ca3efc6350c7619aa3eec77f066e1f6e301860b0cd512c625884bb1e7d1f6601784db1b0106e60dc860c8faf05340a881ba800f17cc26c800689fb13f480a47d5811e27323e9c6a500011f4632e86530c191f3e21e84fd05f604ec22985ec8b4f03dc2d347cb89ea1f2626d8bea8f8f012c27b8be883b7076c0dd47c581c203740dd47c38f86234c08788cc8f87042c08688ee8f83074c0b2c1650319153e2a78d948b4f169c16347bf88c21ef23dcc7b90f7e363c12b8e808f7f096412e8d748f7b14941da445f88be06c2234c20708d11eee130835c8f73357471d825b1c2d1ede0b68169004d1ec60d38fc88f5f0dac09881ba8dcb074c37247a983ae030c0dd47a786863b3a3d2c0c705311e8e12f879f85160222028c05300a206ea3cec4d91db91e6617e840d08311e5e00e811c8f2b1c740bf81ba8f271e4c6fc842b1bc91e4e20f84211bd5119e04281ba87370ec41d7852508cd0c5650a89ff123a0c5450040f581ea0e6a3c6c0f521a1146607a85188f0703d46e3441b81ea106a06dc0f501b51dfe07a8cb08efb03d484d45e381ea178a3afc0f51159057e07a815e80f703d403d474181ea43322cec0f50b391cae07a90d28e3b03d45c046e981ea2f122d3c0f50b4d) (ReplayFast.packedGroup 6 0xd5467d85790b8e05fc8458b8d123905fe75a8ea71d66397c71783c5109901e62c48013044e01e4096c115022604b203cc227002607440d1818d0026089c0e88e07062a07f41ff801f0026089c7be8863035207440d187b10ea2381c03c8cfb06a605fc66884f918f2286c51489011456280c50b8a110396185c11e417f9ee20e6a096c18108ce031c7cf40798b120f941138013025a044c0e883fb08920fc41f5807903020d641b483151f7a04c432a866320360c646c48661070501e60968227002604541f883ff02fe01e405743e5844e004c0968115027a0ffc1f883e510222c4c27c43e58b8e2dd42f18eb51d4e3acc72f8d2b09ae00bc02587e4825b004c1138f7d03a2068c09681a90f621d442e3858b0b0e20743c942278b1212d41f5801307e2089c4f783e506a20c5445282fd1f7a17943cc8c5d0592007440a43e580260fc411389ef062a22941ab82fd0f3236241a1903d07ae0e6a113c227096a27bc1f2854907e22a021f2c3f10b6a16244084227896a27bc2bc82270a922912113c9ef096a0f9411383ff07f6162436a88af0eb6304c3ea43e5844e268c01a8cfb0d0618ac2bc83b70a8e2a2c522899b1f3e0e1c14283e50e161c3c7778759171614fc4bb85110f36416c36b45b587fe15e42da4a51892226ba25ac3fb14a20fc455f84b5107d2a061fd8a88948b33ec36a82271516268c12f8a4494a310a41ae49f1921e02444dd475b925a023c4f045b593ee1d6c2da49ef84f227c203cc07908cf3f7c3eb439b9f3e161c14c431983762074041839a861f27d44fe832113dd016e02d8f7c8103020423340ab801e02aa185c30f0616247418c8a5090c7029c050805a80f7053403d900c8f0703dc3af460d86d240f4462453d89862eca206c66d1da5004e1fd8012814b10e43c140138026103434380a480270c24009443d802e033407d40a585fe02942f081350c1a41941a385870e55004e009905b04e63e8c2068687203a07fc25e8ee3001e3ddc5e040138b1233ec206843d002609e44088a8080271a1c0098fdf0a7a189e7c6860c8a7b18cc07a443d951e218c5478e3719f615e47cf843d050a189c29e8e5d1a521b4c7584a8f99f60fc42b3cf471459004e1ff801f0ace15a400947d58faa2482544c81111312a061f8889887330f3c1cc4a6f94de304c540475b8eb626ac047890094c70f3c2908f4494a7144c52940b187a202c247fc8ff1826240a3fac7f51ba610ac6ef488f911e337a2dac5b51b05242e4858c13121d1b5e2689068881b103413986d6948b25dc27080351e12262678283868daf162420688330dae218e13c88108daf33ec1f8882a8b6b337c6be802f1ad613dc6c187c91af910f65218c13144910362c48833081a16d421e85790b16161c36b481194c60f1c1e28d848daf291436a8d5f076e3e7c85b828505321e1c41686d7035e069c290905b1f4614f47c6818d102110362da843d081a0edc6af85cd87d63bd22dac3f11bb217341f88867087a15e42da48318c3e0d5a2e6c3f11bb210f42bc83eb07e23bd444c8cfb1516089c4d1905b006a266c1c3870f0eb2178c3cd85110b9a18ac5ba479b9d5639641158d228bc73acc72f822b1a5516d641688491f46266c4c483870e1a1a443cd88310bc6096c2da48319516096c4bb479b844e360c5af8d7e881b2a3c206845489f313e41e28a888b6b39e473b85b51c95178e7588ea51cba16d64c48ee889f33a941dc8eac887b162c22a840d151e10347ef83ff0af23e7c142856d07e2179c0588bd5031610f414c81b5018e178c01f8cfb1c6e16d41a988310f1a1fe427c862793ea42444fd44f989f21b4c3cd45b587fe007c1ac85c710c613c4313443d8b6a0a34335843d112d2c4e03f80ae95f33a8c69082311c512b2662085fc957f28b424289aa951734a472e822b1d612a261df8e9e815b01ec0564a639d4a0f2c6be4a6185fe0c22529c4e317de07ea375c89f13010c2618883090dd529365208a1f0642281a522c1df170e30e4637862f16a528562c4851a8daf36147528eb11cba1b5c694443f887e1ff24bac3ff12e917b62e386330bda19aa4f8c3ff19150c3e4fe89f1061e27ba4ffc9ff19bd21fe43a887f14a90926124829893ff360c1188d5886170c941858a608dab41e411386d5111e0f241158e5c88bf117c0dd49df831602c24ecccbd1eaa0a623adc095012623aa36bc20f0d8a1b5c0498bf88aeb15d40658298844f1d6c66d8233044e35b2421c843105926d6030892c93471b54751499f879e02ba266cd65099a386a4cdc4db09c23ac24c4c02f007233ba4bccddd1b7a096c6a449779cf2345c1158e4a8eb7360c66f822b1ad504661e88c4881c300f43ad811901bb037407080f2917b0ab445e8f9e92cf18f42e246b780c2071435b48bd81be0a6228dc0e505590c2628d8308862f0a3c7964311917a0c5c4b4831112cd0c5e19483171515210e421819092eb0fcc2aa4965830201421bac70706e9230e5039091140122fe07d82c89173230c45f88b892bb0ff41fd82ac92b341c41b98f01166101ae6dd806b05a60b7c73a48c98bc2047c464494f96f20c124a6c261103d252e6d1909e919710643c948c9871202d2463c10f021a250a44bc189030606ea081c10308a921461648f6f0ebd03ee07d88968c6f18dc2aa480b81e604723c9c793085e))))) (q (q (q (ReplayFast.packedGroup 6 0x9e00080270296075c06f81810375009e07282290086094c06f800103ae3e7c19a828502621ebc00c816302c20304013425381be000422481d7066a1ebc0b3877d0f260d5434b422984e6037c0eb84491ffe07fc25e87fd0f2505c627185ad179904de1b583348023318c5a18231045630b423340018022113c00083f3026e03940ef827304f606cc449882e826f00441b584530669040612983c280230fcc0008279026e00040eb829b02021124229844f04c209ec0b8801119f6130c43282291c0e06a43cd422990361e5c0d1417182e2204442e8a4c82e3229444c413784e60002080c0df0efe0394000829b07da0fcc1ff815308a6113c13980430202171c31c86330b3a0cd425090410cd60bdc09b816f0985040606f877f01ca0fcc0a9844903ae1e4c3be817107fe000413d8153060e1124229844f020236243128899045212143f042679f2217ea114cb17161a278456e8aa30ba616ec0e08c00836308bc1168d3082d30f6c043846103610006072800082af15bc74d8e4705a637fa097c4e51ead01e631d8228800304bc82d812f1f4600040b481d702ae04cc133828b025e037c09e80cf1fbe07fc33484bd0ffa01e2133c12f04ce0002097cfdf0002037c0b48f9f025e1f8c3eb412f83d2010c097824706ad000622780008617021c1d84229840a011428c8576800308a41ff800105cf259c7ef86050bfe1542000c22920b63f7c11480df08920fcc22981690002152c71b845307da075c09e80cf108606440fa8ab50e3a362400683b1202212ec35e40018b5e075c09e80cf1c0e055c091800105ce33ec2ea8c9885cf27ec4d289fd13f2070c185826a80033b3471b8843032207d442087b90d1e0b9c0008379156a1f6402685d30d3a14ec3468ca50ac216043b18731086a109c2058d510d163702173c84305cd08a61f683f302d20e04229844906ba0d141ff85951ef60ffc2ca84150452130a1a2cfa3027a033c1a2854b90ce0c3c408434590860d140c8802f03e90d162da882d032207d442083450f72360455a85f30a76152a230c461076515de31d86350fbe0a4c2bb468f90861f4a1c0c16908a6075c703831502ae04cc0d186c708322f0203cc38100f10d164168841032208cc1a245d589721a3a173c84103223dd43dc42298c3a38f203ccdb31782428403c80010d3a1a9476f87550dae08a417385d4868b21040c887b9113e0d1462c47d3908206443dc87d314091ea6149880c82d3053c7cf87a906ae05a482c905b097a34740a9879282d3114c0a9814f1f3e1ea4142801901be0cd40218168905341544e944df93e620a476084df1d7d20a626b84d91d850d1639080008183084c060416d82da362c1e28d9282db0f2c1e38ebe82d30d5c1a4816902da0d144148fd88f5b40f43d6454f84ae09642a7489f89ba136426b8e468fa71f4c38f484f962e22cc58546f7946a1bdc51f484199fe21044278cfe8c5b15ec31648038d5e200a1d6c6af075a071449243ad8d5e200c4c2424986d623141d783ad05ee092244eccf70792335a1e1cd331a5a0f0c67044b5896a229a401c1cd100522261fd8ec4870342841c08078910709ec4394861903e0bcc79a47378e6e250242cc499093a127c58f47b190c22944521479d8ada429a34bc4530b8d179e3d88a9889ff19ac27f82068b571a5c48e45738ae62af42468aa28ae712042418aa889831374260447d876e2162175c3b705d508a6114879c882716ac23e426784ce3ff21c4c573071105ae0b584128ae315c42f3411984fa0462124c0c504911efe04387be898308ac2604815876e2052151c37b054521660c1885885d718d41754795807a1e5243fc55d0abe1d120a2c32f028921ae0378c171ed2090a2a4c57505510c5e18b866a8a8f3b447534425884a151c2a4486390d6257a42fc36d055121360478a56900f024c47747e5852a0aa208ec03d17aa04723cec5f30f39027e1028045013d1f567178ca31d4d1ec60e689128f372b3410d8cfa8dff073478f4697937e0cb449f447d9fee11f2324c6490d2d188614883048b6b16d437f8e3909b238d222fc43b0872117a2fec2f3068e19aa23ecb1908fa2cba2c0c6750b0117de33b85f681bb17f406e8ac88b3b16742e444c38c42130a3ccc8831139199e3338334856b0ad422a4797840a085c022896515991dae69e82231ce11d4611882251a291bae1128cea8aef15dc3354415a1663c5a077c4151eee03bc71e46d7a14201e45d88db28dab00343cb4617838a359a2bbc6c10aed17a668782251a6115062a0848108da2b6a2f1c61d0b5116d637f84e709ba3b02212c4250b69151e11885468a933b1c2a445b59c6638e22a4cebb08423b022a3cd391a5e108469a4383870641c211ac235161915066d08adc8a7f14142bf44c390be11d424789ec896b12044444471943a0724238446582ce11920b9c80715fd0406080817288cf3424722822b1c1d1096215841f1c810f9604880d487071dac2bf436999b208cc6b0415f8426057a187c87f061d057e098815f1ef90bf62928f48847b227c575832f0dd5089e4c48540835312e426184c520ba17a20bfcf611a660f2c670407997f63e5c6fb84251bcd004e03c8453002501e6009822703a201e40bf831506d60bf47de8e070caa198c089834f0ebd05fe2c4817f04e601e20bfc079044e) (q (ReplayFast.packedGroup 6 0x370c6f584e1007215e412c87390d961a446fe8b5f1bdd03a66f580390b1237fc67c85791bfa09a46d482110cca354c6f7826301d21a4a134cdeb19f237f42c48dff09c200bc01c857904be08a46dc86d31dd20a141e482691aa500e66fe85891bfe33e42bc82310456135c6d48db906f600e46f5437b8b1237fc67c8579045237ac6e1862f1eb6354a18dc30704220c6c12a80e8863708c4026802d049e07dc793876f0d26071436486751506436a074c25901c2370a03bc5571be900e612a825f04ea370c6a980390a260f2411340099bbe0de40178b9105621c2c3898db90d1a1c541148dc303c2414c03b84571bde13d4026839106fe002421980e91bf108466dc83f9045613dc025802d20ea1b2476f82110d9e1a8c3468def06f61dbc349839103260c6c30b43f98a3636e426e802d0456012c27b8deb17220ac438587130e1a0fe46ef451b84aa36e428d85c51aa628546ff83c51bd5171626e802d01261f1a28dc2550af2146c6a983c71bd5069e0d781a70319009e2d080268aaf01fc4cf45478a8e3b442108ea08a931c2c389870d07f33b7c35283f88a1f2e64664439b87360ab2273c22b1de22ec2259c4a30b5a2bca238ca9f06aa26fa15ec615057a402a1bdccf90f1a37ba15dc263051a3e7a143cc4d1f3509c60228bf116a62ce43ae424380020ce2107c00107fe05c484888470ded05c600083ff02e22542019c03304ae0aea0ebc5131e1e316a0b8ca2108e2287a040c7ed0101056632e86550d82075a070c28b1f3d034e03980e081130a2c13180888163007400682470f4902b60008151029a02b2057c4e7005a0b6c11681f880f713ac1438f630c0e1712036c06d1caa083c713807b0446347a03dc20f1c4e034c36787111d22056406986cf0d4602bc06780e51a3e35ec03d8e92815f083c7138e9101623a6c05786651af502be74880af007a10b46e840af9d22083c71380b11d36034c3678711015e3a541dd8b9a815f01fc13c80ae8163162403681711af6039413e83d1023202c481a41719d22034c3678711041e389c1e38b9a82b30edc5cd40d381a63a62058c0b10b5a152420140d381a6095474881711af6347c0ac83c506f505c674883c71a3e05661078e27007613741c3870d0d221c4c352870b1dbe01b472a84f700960ac45d881591d19034e1078e270e723a42058c2711d5e02c41a9903480f70134810407581ca42aa036c06d1d3101ce0a8807a80db083c7138d1f04621374069828b1cea0a146308c5f00da09545da827b0d923a6c777868d0a261c74121800500ea01cc1278557038a1b0c0948a051d2501b6069828b1cea083c713806d1af605c412c837b942a3a6a0b8c06d041e389c68f80d3051639d41428bb50d923bbc34687671d261a4c0c9878d194a07147fd406d841e389c68f823109ba034c1458e75050a318462f872104ae094c36486cb1dde1a4412184b300da141a069cd1f0f2e3e7c12a8e99041e389c6308c5f0f3601b67498bb50d921a34118802d09ba07741bd84f5009a064c3b7878d194a281406980d10cea15842e9812900da1da43a58f590a1e0f2c3a2861102e101b639981a100da10d23cdc20f1c4e3a647cf8255176a1b24346802d18c2317c6bd827d04c63a6c73a85131d260dec02681930f1a3294502815d038a02f409486c28f2f3e7c12a8e99041e389c68f8e930d271374118869317691e3626e8231009a093a3bdc5e1104901ee000807a8e3b0a14145871c8e4301c40378e950f3e39d238ecb8b1ce9083e1408e991d363d6c6bd83cb1a3e135c1398e911f3e1db4142870b1dde3b7c5c5820f1cea08a472a4039807200d46a946e39182007420d409d8cd603d4800809c8daf004c15546bd8efa074422a420b9daa082a354c0d70f9a0eb2350c04b0446093a347c3551f3d0e1600f800f002e2f541c2463b9226043446c45d5894a17522f9d0cf078a0efc6f145d5904e06322dac027037516b61aa895c8a33158428c443f887e06ea2ceca6915ba02544e9458180020cca2a5cf33207a4062293c6b715c904ee395813a81b7036c4dd854b0a4e24f42bc80010559149e29389bb136e21c44d24577838e174c1968c008a4f0fec4de83fd11da0fa44dc80bd136e19f4293454b87f626f2293c33d134908fe2b0823e8a3302f40e2832d20be139685c87050d6a1bec61180d689b319ec7ce88b2862f0d2c18b44a18fe2286c4a9831f14050916289824488d3298441944619a8a354412c8d40806f00dc42b4415864640c2205c40b15ba071c4c8440b839e221a1e1cab9063e26721c0cadd13220c7c55143458cd60bcc3c64253806607da127c02d0ef508a61458ffc83c7162442f41d785ee08620dbc10104622fb206ec18b01b9068e032872118b1052e293824e826f274441440dba12226da060ca5b14ae121c52e40a396163f9454340639f4a1b8c234402788761ff2001cc0d0a110006013800106da036c0138fdf04f600040608255000608040ba80cf03be2dfc59c836711261fea001c0010182009c022836b03c6414418a8b5318d631c426c822b0006028c7ef4003804e01145a9804b000203040ba813d019e2e1c7ef802904aa018c54e86a117e21aa479d88910005036e0518f9e8183114c0008027036e04dc7be402788a6009c06f8001022a075c06d4027804e039400081a31031) (ReplayFast.packedGroup 6 0x3940b6823302fd0a8615080e507fe0f841f982ff00020ffc18388551172178442185550a2e209217fc0e507da0fcc00087f11dc607fc140883b020208cc11442a187e60a84183842885430ffc1838f9f01be0a844ec84ed19f50a8600083ff060e344c67d82a10572376429d888085430bfc82d82a103fe22d445e4229845232ba330ce29079238b232bcd21194634021c2c1d10002044c1c24651867e3e0c253463783963eea317c3e70c3a147a311c05109cd0e8e652804d0745185e31983e685530a4c1544615906218fa269c46104b609746cc42d785ae134c004860785a601b2269c2d509a512c65da8e1284d30bbc2584003800609a206ec00301b9009e00180268bfb000c40540ad800602b2069c00301a510fe001843e8bdb000c2f6409d800602722e2c0030d7901ee001807a8b6b000c371431780060c5a1a2c0030689169e00187a88b1b000c2fe44ff800613fa22fc00308bd029600180a48af7000c3c1456f8006298a18cc0030631154e001881c8aa3000c45f454f8006230207dc00301f5151600188ba8a63000c3fe452b8006225a290c0030a41147e00188c489e7000c279451d800622da28dc0030aa1145e00186368a2b000c442450f80061f5a283c0030fb9139e001880e89cb000c3ed44cd8006206a028c00300a1131e00187c481eb000c07a441b8006106a260c0030efd10f6001877c87f3000c3af439d80060e7207ec00301f90fde00186e0816b000c05a40f3800603ca1f3c0030cd506ee00181ba875b000c400438f800616d21bfc42d03bd0df67bb80031ede1d021bdc2cd05b237320b5c01d200217240b583b486db0b6c004436b8006214400e843c86cf0034776431b85263e7a165c1cb0ac202f4272833e8563197431142a792fe018450d4289a0e23b2c58a41db800607440ed427182ea042c463896a84a710045634225821a195a0f1c9b51459077e215800883671d6c539408189ee139a022ca5f0e99001e0408fc70e6d000e0018b650006077c0038b6904f61bcc2158b6c800f01140018feb168e089418d80030a562cfa001cfeb03be00bc022836b1672000c6198367175e14ac5cf8bab17060b54003837d1fc20b2c5c340039fbe094c00080cf03be2ce40d9825503c6000a129c1df167206cc129836d06f6078c1534253808a08ac27b802f0af20a243e385070792024c3aa86d1176a162460541e3808a08ac27b804b06d609ec0f18c0b07922dac165836483c7095402284f7009613020d9c045180e088c0d980cf03c60954130827b04a6311466486cf0d9a1aac3ac82b083c7022c42f81e30af2292c664850f116106ce02283c71095000e02281b303be0dac0018f8f04e10dee022820506da1b5a001c04b005e136c27b800286cf14ac1b3431b8cca077a158c3c90256124415f42978a26064a145c28b20ae37a2145c27303fe10bc70a428984563ba2137c51d0b120f342a941a3809a068a134c2f5103509962408660834301ac2a784cd0046096c2b741798ac60a22075c6750a2d034603784e106f2144c0bc817700521e240c9876d0ee619bc38580d11dde2e2c2b185830ed2068407580490d15097e07290de84530efc1e28eb6844f14ac3ca4211986e169a039c52b00e5052e0a58aa684071a1426841e9875a12a4401407787fe01da0dec1cf0952251400086fe83733b2c4ac41a986d62322052c0a51039064e270822682e70c8c28a4171900a05ca074c4c7035102fe13d8888810306f40df81c111b101de1fe8077032614b41f6820e80ef064c03b80e9051e0db405f823b03d214b4340808107ee1514335860f0c3e0f9c0b89091135e28fc6488a18810306e403b80e904ca030c1b680bf096e165404083ed0d02407477a80e707fa130c3fe8fc4810312dc03b81b904ca1dec340901d01d20db4000907301ce02020dcc07701d20a3c1b686350fb5064e03b80e905160a3c1b684b7037218d40c941b984ca03a40dc9073001a080c145824319f506e625b80e906da0a3c14580770c3e064c000833901d20a2c1408cfa8327147c0f487db19f613b40dc40e984ca3e7a05fc00100ee0d540e9851f06a641cc36a85d480ef0fcc80f4065839a1acc354403985be3b02004cdeb007237fc1e28008807f00fc07282750aad014e025802f09c22e4411584f70e163ba4602836516d63b7c2be81c51eda2ec2004c0531b5233e46f580391bfe13841bc876d1bfa37bc385870f09ea0134777868d0eb20e441c78009045636e47ad8d5302ba370c3178b4d171615f42eb80bf04b6184415f4009807237fc6f584e10eda1c3c3ac87130d4a1c2c017837917ca2f843e48b6b00ca0d942be857b0ba6033c05e81c502522a0c18382b11b72002403b8511177a03a46e1815d84be08a2074cb4d02ba18447894077807237fc6f5837917c237d439687a31b86144c0ae4009807237fc6f584e106f2095429882291b86096c5a68d530b1a00fc004807680a733e46f580391bfe13845cd8dfd1bde1c3411884f5063601343488ac52046377c193836480730a0413d803911060fcc2ca855507da03946a98cf901ce037c0678da917c637f410880e904ae370c1378651052e1f7c0dd801d00a503a66fe81931bdd00e60748dc3007236a41bd8d5304ea09a21bdc5891bfe33e46f585790c5d09a601c81fd1b5100e62c48dff01d2))) (q (ReplayFast.packedGroup 6 0x38e00584d509de038c057868d0e162e6c3b68b4881c70edc00584eb0976168404f83c5077232cc03f8f451e9211741ee842d071e2f7407181851f8102fe20f80bf08462f0a05fc41f080a02fc078872f0e2e109c5ac40bf820a002c24d849d0932313c3b080f720ce2edc05f903d089e2ca205fc09f0b262f0a04fc0bf085a04cc05f809f078e2f245eb80bf09b6027c01a838d070d067e4f88a7282f70e840054133833e04ca08bc11706b904ce005817b05fe04cc1c98cd10b423dec224811a8727002c0bd85a11ef6111c2e3417b85fe05ec09983930932330c2328b19092227821c9c13305fe002c661846307a6167c65042ff893612640bd849f16420f8c0cf8b1082f7113c1f781330016127c24d849d07d2067c5838b090236334422285c6826704cc0bd800b026616b40d5c44d0b8d05ee227811a826704cc0cf8393035504ce0cf81ab02f6002c24d849907b60f7409982ff1f0a2edc56942ff8356041400585af0c9a06540ce864509320e9c5678bb71e06116c22e80f50a1e0c1c58b8753132104ce1ee83db033e002c0998f8508b611741d38105001616bc0ca8645093203d42878b171eda2642099c19f0356041400585af032a191424c82ff074e04cc22085df162e3db422489908267067c24c81050356002c2d781950c8a04cc4c88f6d088e2c5a17fc19f093612641f18b108357126c24e849910b22c341d38b2882f7002c3b09067035600340bd85a31ef60bfc1c9c64d093e06540ce86450932111c2248443164e26647c48aaa85ff002c3b085a320ce06ac006817b1ef604140ce864509320f8c1f48449088e211c0cf8991008a0bfa0cfc0bf078e027a0bdc49b093a126481e817b07d2067a0d5d0670e4a413c1a98696833f2edc594417b8016127c24d849d09320ed45908b1d088a400209fc187037502fe1d180bf18ea0fb404f81ab02f605d4223800b09361264057871b0e6a220c64685c7079618ac24a40bf817e027c0d583a302f62f0c00585af0c9a127c24d8195033e191424c8b21072624d4791899915ce1b9c38286b501b204fc60090e28727027c0d5817b0936126405f849f1642059c40c40bf813e06ac0bd849f09360fa41f783fb0b5a02fc64683bd16462c2429b8b2482f72f0c24f83c107d20fbc1fe817b0732276a0bdc49f02f60e4c47a43c1893e12641e089e90733043c1cc43c189320f8c1e0817b13c10f061f6849902f623dc1c9c0930726036a1d1c09f093a12641d183c113d621641f183ed161a024449b43c1893e12741f783fd07d2279c583809112650e8e0d583a3093e12741f783fb07d216b40ea89c9160e11f40c643bd82ce07540c643a390b20f8c1d143bb831a0fa47a643a3813e193c24e8499161a21641e583eb07da2cac49b8fe715dd0e862c4839f8c7a27220d5c1ab013d0e6624f849915560ff41f789171542024c52c839384f60f2c64641ab98ea002c643838b0e3e1b441c98c8d03562d621c9cc8707160e641c98c7a87331c6439183c107410e4e2c483cd001613ac31e8c2e835711641008bf6815f0e2c1d1409f971e02bc04f83c5174d03c62cd80f1081d02be5a08ba117221c2c34684271729027e005863d001613ac5d0841f173a16842e190cb0bde18245ca8b77171208bc1cf406384f6309a005c00b0776018c26e84ed077a2e3c646842f08422f0c6408f5b17ee027c36480af0356319204fc68d0e2a027c63d83bf21b9027e07c803d0aae0e6404f8c75072630820d5c153035513b61de8b5889bb002c1de80e5171d0e4e24f849d072510a613080e080170eec00583bd1919002e0058c87006a10a464f870b0d1a0e8e2138b6680170ef45ac83a3001611645fb43a38d921a341c58c74801709cc1dd83bd191a31d426f8c8716b20e2c38f86df0da211645fb83a3045630840ae800b0a8630f21d1c38b0e3e1b4422c8bf70d1a1d3c014849f07462d7c06785791795116612e8bb4877b10ac03143bb80c610ac13d849f0932321c5ac888307fa0fb47d98a3504622fda1cfc50b07150e36788838a85070a0c5a4823318110a0e117822d16cd09de045852d023240d40d9c64f093606540cf8645093216b46688b2d1e0e24e2031cb6f194e33340318c11046200b426e81b3071a193c0ca819f0c8a12741c58e230e3e1a3435286d10e9e1a542578bb518b22d7c193850121720bfa0f2c077110506ce0318c11071a334c1e883cd175a324c65b84e908b1018e1c68cd309da126413b8589050609bc5d6806307d20fb41f189c903ca33440d9838d19a613b413b826f196e0a0c5d683bd19250796327849b032a067c3228499162229ec49c85011659018e1c68cd304ee1624276826f05062eb403183fd1795018e24f849b09322c8453b80631616155404a8cd113d1018e24f849914ee126c59084ed03ca0fcc031893502ce023c4f4438d994e2dbc1cf8c11093e1274026838d0e321c8c28b8bad19260eec01f8cb68a2f127c24e804d071a1a343858029192610a62708fd6873f2dbc649839f175a0f246538ee1084d0e7e5b7839f0d921a346538427893e127486c43bb877643721cfcccd19262dbc2578bb504aa096462580e500fa196400482d3084e01b43d38cc48623127c24d851107760e7c38a870b17350bfe24f8ad709320fa456e42a18542000418842a187e600043f882a104f6) (q (ReplayFast.packedGroup 6 0x46c0e985fc859318541ae42c78ada15a42b588a120210b16224844706710ace12c874485530ac4154858904aa0acc173887685670ac42158852856309547d982a9905a0aa482d8c3a85532124416825508623e8c4bc4283814e010a13fc4c5097a086c41140938122024c06d427d8242201c06d427782361c9c007426f837a0ddc4e9426d8236003a131c6850c12185212cc5d10c2216c433680f117bd04fe0c0813e84af20447a784f884172de47be41fd89a611846d382571b8107e6305868883d70f9c1a383f883cb0bd445e41df8ace06ce240848d148504d612c8a5281c3204c19c402b988e316a007cdd3001e416c0ef400f805637746778d9d001e35240f28ddb1ba636f411883c704ae328a015ccef001e36746a48dd30cca08c46ed400f9ba603846ee83c51eb636745cd87130da233bc6ed82310056003a070c27d0b1240d431e87f4805716bc6e9802b1b7a09840708daf002612dc6ee83c500a500ae82d8d9d0056377403ec27b16f618142ff85890a3500ae017807d1f9a00aa007cd9d1ba61ce45628259001e36f203ec4e1070e0f146e9400f85ae09841a184a500fa09b426481b3059231742a8800f026a131c2a6411f8c0203b42df85c1023d00ee01a802f007633620d4cf8b12b60cb4512419d8cfe19c444d419190660c1c0ca877b061105ae7e78fb88243273409089e1033a304a090c3fb13c60674090819113ba174c2f789ab0fc217ec3bb8707139a067419f840702d623ca0cec12113560c944e041918242110c4f089cd089230544a1416b8002250a090c12121222732090c9e107f627944f08451128627344d5832907fa23cc03083e911e6278c33e865f13b5047633c80bd0c6d03ee08d8792816b09842ba409f94fa4244535403f9a0e09643d5402d84f200fc229858707fe07f42c48c430c061a1c00f84e5005a02d415880fa807f0ffc1f8859100261e742c48687013e17fc04483ff07e207f4229811d06b23cd42b7844d1e6a048441787f1007d048627c82651159027e1ff83f10b221a1c04f801281ff19e431b40fb84f20d62055c58707cd02766ad8d4b05a635e2027c2d906d900de02780370b46317407f80e701be41940dd835302722cec09083fd07e6130a027c16b04e618f42d183510592013c64480ab043a00dc31c8633013a064407d83d71b12067439580ed068a17ac17c8cfb0b3106762c383df052a0daa04ec16b0c7a168c1a882c9009e005c00e8c890c7218cc0f5809d033a0aac227820a833b161c14e83450496004a0c8c4ad03b105ae0b58037033a161c156416b98ee00dc10e85a318ba18e41ab816b032206760fc80ec8323198c2c382a91f7905ae2c684c10b0e1f9201bc5a3058e00dc07fc0e701be03ea01bc5a3058e306c1a8801d06a6152c7998c5d0c7a02ac027816b102a00dc06d847914e100de2d18c5d0c7a02ac163801d1e66003c60d83511856013c0b5881506861d8431981f5006e03fc07a819081ff168c1638017003a06742c380ff095a100a0c8c63d1082172426a86390bda10cc3dc84f5070e1c2c346865b032105ae2d182c7003a306c1a8854b03d618e4319809d1daa3e7a04ec3b3211a12ec04e404f8156168c1e9804f097605ac60d82c70a960d4400e82e9076905ae1f180ab07a605ac1a88cac82d718e42d182c9191205aa027c0ab07a6168c31c863303d6013c163854b003a1e2c04e404f81560fc41f183d30b4617242d18c5d0c7207ac22381a9083204840b5804f20c909364a48941064224fa055c0ab06a20ab410e80ab06a2322a055c5a3043a0b2413c80aa84971b0410d416b803a0ed43de84bb02d508761aa85a306a60b241628017003a18e4319821d05660bcc1a283170736067614a819d0fc908762d18353058a0b2409a8355043a03b418d8302843b0d541a985a3058a07e617c8013055906ce146824a833b15ac06641958c6616fc2e080f50d1e00661428019023d0616006869e82f70a3c12640d18666085445e400b80160342099c00b0c590466005904881ef002c34d40f180161d22076c6390c2d012e02584f70a910146028821c81c722e4229830e817f0c1c18a8e0710a902be09881da813f1f4428e40898c6617041ff801f0b7e03b407a403f95f210b43f48ddb046233ba016cf9f07120cca005c00b18ea002c016842d179100b601680f91e42027a016c00b083e326a015c2591769002e05f802b1902027c005802d195600fc188827f180500fe04f80e5011632fc1e881190b1206cc4e4402d817e00ac5b080bf0056320404f803f180600ec27483cf01ca109c38f86a50da200b434a81f703f204f412a810d17aa164c5e8402d846232e2015c09f00562d64213871f0e321b44391802d015e32341df8c7b007e2fdc0448c3d04b22ed46434089813e1274044852904c630842c7822316b502be057817a805b027c00580e5005a13ac13e858904de09da016c02b16b2109c38c87230d1a1d3c38f86d10d4a027c3268195033a191464690dd18f600fc5fb802d09c6321c25782310d2a3e2462c40af813e0edc1e883cf191a437463d402b81e2038c00585a1013e17243048c6d015e2d9c38f802f0d4a03dc34a802b027a2f5c01e824081ef027c7a0828281e3038c00585a109b613d41c5868d0e9e172407885ef0c1214241418bf320462d52078cf41013d) (ReplayFast.packedGroup 6 0x3ffc16840818b0202041ff83b707fa1204599807700fe0a2c17a8d068517037c37240819ffe01dc1ff83b707fa1204599828b1f4603940408d3f08622272040cee3001a07fc25d83ff076e0ff42408b3300ee3ffc26f824300020ccc172828b1f4603942f7836906963b240408e7286d3000419980df05ea1b921a5c3b700ee0fb41d884310fed0d1e1db83fd07fe027c1a280c114de0d1c2438a7e868f0d1c2438a68868f192420e434587fe027c1fe83438a6e29ba193c0e5055e3dc4154431b81ca0b6a18bcb1518262b7a188c5230eda337a187c3f301610c361f9800109420fcc012c10501be0ff409f812300490bfe4d09091131506de0db822885130aa41f68ef4804b00041ff80b10816050c35c870105122b740128ade81a7062c13c80d283f7138c0fd42e380de401c5c542dd93a6042454c429f9ad60a7c72e42db902209ec43980771021082e10589fe810b021414e882085af0c7c18689ca849b16ac126832705fd0b463308d58859f18741d442c1847a2872158d005021604344e242af81ca357a0e7c2af0396073c48742af86de1c1435a80d71222243c135890c8383072c0e088f884fb158413e4065817a019213ec6750b050846076835a841f16341084127938a11b44e140fb8b0a3ec41ab40ef9f320ec2028c2910f5e0142061ca2101f6030c4ab80ef1426049c504810d0ce61be2077c0fb141216f40618957021a03bc48281c5144219cc816831f0e021bb417182af041e047c19c8fb71e0628ea107c44d01f6120c51f40fb948e03ec4d88485147e01fc10740fb81de3ed2061c0fb1362113c51f80ef1f6a030a07dc44f01f5083e1f78a2e81f7121451f40ef87e628bc1fe8481147d030e2418a4680f7158433d872880f3220c03bc3f300ee0ffc1cf407784f60ffc2aa807700f21a043e8901d0b2a0fb4077807b000206442a3407b87fe155403c868100ee40743e8859507da03bc00080fa80f30fb47d983ff0aaa01dc1fe800108aa01ec67d8079106610e42a3407b8a5a083a03bc0c30002046c13e863504f601dc19c833306ae0b042238865082e01ec3c940c384fa01ec13d8fb300020ffc2d681d307e616547cf80c30672111c2988425050301fc417427d84f625d203dc63d07fe09ec03d427185f6188a116c4490831082e1b4822f045a33920f7c2ad013f0ff404f41b38ab20f920d4c27d03de09c2036c2d700da0b6c14041818ed6119a052c32b0a0a0adc1b9864b0be901fe0b881810b5a120423a8a1f147a18740b384a300fe0ffc000835503a628fc4aa89fb1f3e14ec0e380c303760ac4052868107ce03e62ad90b4814b255450f811f10b610ec51c407f876e01fc1aa85ad12aa064466884a30c3a0ab47cf86830ada281c070810d001e03e4052407f99a2128c0638f2300fe0d5434784cf055a0e1422486830aa506060c081b3091a241c22783fb148e1134512811f035207861f482cb146d06061db83fd03bd05c62478171135e113c49d89a707d20ff41fd89ad11d626a44d8831f059505c61db885c822b113c0b8811500020ab41f88bd50b16161c22485530a82128c25a417184f2045608a8161818e082a096c0c703a2381a08ac44f018e04547918170822b0d4c1aa80c703a200040c681af022a18e431e8633032a41bc2ea868f066a169c1cd411583a2031c0c681611e4600041aa868f055a1a0c2b6841b0f25044e39986b5086a066c60f411186ae07841ae40c783a20454089812d0302054c063814d027d031e0d780c7022203a426641818302054c00941818002044c08a82ab0302031c287412d869e04b2029c3c900a507867c686e8835b09e44ef4003835a000a0ebc1e103ad04ee09d83e68493390c12441338afa04ca164c30708d1079e340862682d314840b441b588be0eb20afc1e702bd009e0da8026815b00f405642b18b4a10fa140c2d105ba366a036c00900da0b3c16b4271909a24520f7c1ef04f9098e0498911012a23ea0f7c093012a242208fc1ef1482047c131848d1491098e0f78a410b5a123c4d94251851e094430d83e683df4244511411f87de28c2058c0b1132e047c2418990823f07bc188811f132507be188899312fe254c1fe88db03960adc2268994832f081405a40b1816207ba0bec42f084205f40cb843483df25fc8488990816302c44b0897f0622264c2d6812112e21c0c3b2867d07d20ff44c6830f11b502c60588dd906720d540d0c121023609c208fc56107d22632058c44d023e0d54058411f932203462428120816325fc25080b11eb60a04771800d01a20ce460989910b5a098a068d05b12a60c444c9867d06e2258415883f5069638444ca40b186220ab407284a11f3e25ac4b0895303de1ed418d833906661a0408f80b10c6a169c68d842b08cd02c64b5896112a607bc250831b01621ed47cf8339023e0c4424b833906661a047cf82ad018622f40688c2505de0b240d081d3030206ea058c339066617843408311132625fc33e84a106e21bf437a8f9f04760f84147831701c202c430e897d1576263a18dc311055a254c4b0831b105a0f8467d431b92c201dc31e8853085638ba188c4a112fe0fec6098990861f158405e8597074a265c2d6812084e309c4007430385ba0b6c6d342ff92920c7c4eb42e98c6618e427385a7049500ee01d8b711a0600a46ad42e78002)))) (q (q (ReplayFast.packedGroup 6 0x30629782b2801701bc1e484e1001641ea040cb19207224c203bcd4f04ba37ea022c0911fe901060638f22804f06bc08b40258556000601383ff07fa02040fc80250536039c06f800101fa0fb4162837c80030fb4000808118ee039403b80411b121e4c186811a80830fcc1fe80450102180c000802707fe07e407380e50a8a0104306818506b50206000808107fa22b41f98481094102061f9802707fa000418d80b103420c34007810d0ae5011607280770002090c419881107da0094000883304860fcc072825500ee0ff41ff80cf10560c5c3ff8d831d46349c4cd877300e201bc7558ef51cf101061f683f3076100be16e8984804f00bc12180270c1200be000802f106600941aa831b00020fcc0d0402f804e16fc2e080410032198c012800106aa0ff401780370612198c18084fb059101060138681004a00041aa807707fa03942ff83e70c3a00bc1f683f30a3e3624250402f844a304c01740278002009c4198027060e1dec0008309004f0fb41f9802506aa009c03b8001092e3e34317865301c2010400081a0804f009c012804506aa0342022c07701ca00941aa8273036e05c2013c3fd00020114017808100020ff412183f3088e009a040c04507fa000401782430d020ac408d8077048616042f08009076e009407280df01ce09cc3fb8521013e06ec09182f10102055c50783c91982008a040c3fd00020ffc54c896d01662ae2022c3550049009e0588add046a2a8a012c00107e603040228081048606841f980c1008a0ff407983ff004e0004205808103721bf437a888b048600941a980e515aa0aa411d8f7115764382079c0c102710206060802718260094340800107e6030402280b10102009c03b83fd07fe2a8c58a8a73080e1bf437a84971c2218541a9860f0c3a074c56a818f1622039406f8a87202e2aec567823b036a0aa414c879305ea04fa060c081004a01dc000819101e61a0430a404580ee039409d83fd0002120407d82b1008a01dc01283f301ce037c072868106a60c9c2c085e1018206ec0b181670a9e3622060c00107fa120406080fb056203945bc40fb80ee009404080c101ca003c12183ed01f30bac708409f82d20c2a022c00107fa120401383ff013e296c4b189fb0cfa101c08683f5008a29fc094844714f1030603b8081004a000408d80df027e062c1ff8497102236241a98f7103ca1602040c0fb0902020407d8001004a050c0ca811b07e601dc1fe82b1005e00dc300835701da17cc0a5908c810303ec00083fd004a050c0ca8945004e05ec18980c10102178429d80f901d905ee24080fb804a050c0ca83f307fa000409080fb090a0e0207dc3f3004a050c0ca812107fa00040d08485006e180423c8b110c660d5c07680fb0297427440f414387e6009c1fe800107fe03cc1f68143081606e438187650296304c4278a2c829703cc1f983fd07fe0c5a0a1c0f300ee039409dc243102104e6609802681e70fcc013802507fa00040c8884702762d2a020c0e5102100be08d82b1001d009e1f9802501e6037c07281d3005e0ff41ff8afb14d201dc56e853b02720b9c02083531b123dc423a81f5085612cc1e38d95004e04fa09cc3ff07fa2bec56e853b01ca000454c8985021a01dc6f483c71aa103ce1fe802f153200044c2810d07fe2bec534807702360fcc56e859d0a7603946a8402f800200bc240830e805f01dc00083ff005e2a6c52a80f3137e046c39380e507e6315454840f3804a037c000819103a60ffc0178a9b0cf6072461a873b0d7211b42408a971522059c17081bb020a03ca017c077005e009409c819501be00040c881d302f60724708861d036a388439d86b90f26041409f80f38246050a017c139004a1a0403b86150b7e170407985e101da00642ad803706ae05ec01781c907fa3f442428121026e0b3c0a5881e82f70ffc0bd846d15e906d60ca84970d0214520bdc02502721a0403b861d02f6065431f417b87fe093209cc0f3004a0ffc0bd8b01187e1cec39881b515ea04e4126c48513a904e61ff81d30946059c06f8405037640dc09c8af0836b05ec1ff83f308de2b7a0bdc3f3039200bc01283fd000205ec1f681b515c22b5c26c882a836b000419c81b482f706446ec813b89120932079c02f039200041ff80f3066e25ec0bd81b507e604ea0dace210e7a1d9403b80cf0a760e5c6948ea50afe1b1407282af053e1e7c154417b96021004565413b84a62b82079c001066600bc012800101e6064424282d681e700943408077000209dc0e9819506a6039406f82a902f606d45e081950d020d4c0bd80f3027e1b541618f8d027609447ed4225904a065413b402f81c60ffc04f802f0cf6111c1128a66805f0ffc04f81c914da0fb453284d913e900961fe8001004a00bc456848305422892017c02f004a0c7c1fe83f30ae500be000802f061d068e84888ac8183296c18f896281030ff400083ff078500961ae80e50f820fcc012802f80ee0ff41db8081005e068c14480c0834700bc00081a3153e25cc1948a0c805f0a2c0178081076e01dc144c0e505120aba145c001034622ac145831f12b50a2e00088ab1449068e1fe8001090e22b2017c0e3010201dc1fe802f068a3ad42de8a6e805f0ffc04f83fd06860d1c2f7808100ee033c6948ea501ca00bc4cd90790516068c754428b8462) (q (ReplayFast.packedGroup 6 0x32601590b70512018443140b98b9a162401680b9108203242bc88430f7200ec0fa807f0f95032612a85cd005a3e7c2c5858707d6032419a83390492218402083568193173412a8f9f0b16161c1f58453066602ee124872b10c218741ac40b984aa07fc77184bb001a0d0205bcb17065628b203ec0b901b101961db8080807f42440f1402d805a0fc4040402d805a09e400983f107f60fac2c589ef1f3e0a4405b815f007e01f47a4852105f614aa01fc1e9007e022c1268847033a12ac0328743058208f41ba8a36816f09e41f8828b07d6004c2c584e705fa0c5403ec3f107f60fac045807d00ce304c58b8185023a2c2a03ec58909f101ce60981e280df261408a89d2807b0b7c007402b80563482019c429019100ae05b802b00fa34a2015c03d00de00ac6ab8032805700f4680802b19be340467d866480df01bc007403d84f23484216841f001e349401e8073048102de2158d2a80df10b469040339a4210b4019403597161b7438883108067003c0198d2b1a2e337c12d852d111e0804680802b0192195a019c42b1a4100ae296888f19be00ac1028d21006a13841c3870b0e263bbc356806f04ba2e2c019812b017605e40df8bf4805714b44478cdf01ce211469080e71a0200ac037c4291a2d00ae01a84e100de3c2401581350eae05d40878eef001e2e2c122811b159a0a1419d80b7042d039e690803502ba345c12d8296814f08c473140a1a0f21e341188e9d1afe19947544089811202c422780668113029c07380a115ae02f450d8061038a022456c816b1ff1029e09e8067089a3762050c3e900cd022622180678112229402d8add15c2019c07381cd0b7609ac2248ad88113114c033c2510162039c56e81cd00ce2b5c77f85590e7a30fc57080e715ba0734710848315be2b8c044825f0c3a1502033cadd01ce02c41f58adf04a2073471081830e76066c35c84a1028d0086289806f0052019c010869d1dde1d1415e824480b7016c4df80a1090a2a62050c3ef00b626fc2478a9080b7029c02d827f153d016e0f280a7153604dc02d896914021adc48e80a1152a120c2228a988143028450080a71536079402d89690f660586226891c8143016c4b481e5014e2a6c09b80bd153219ec61a873d0ab2028209bca9307d20f8c0538a91017e04dc2388487153104de09b83e3152104de2448a9881f32f1c710864b04cd016e227805a814f029c1f58a92814f0fc454883fb1532029c2438a9e814f0fec07c80a712d2079409b8061140104de1fd8a99014e25a448e8c3f0e7a15640f281c51dfd029e1fd8a990952016c4df83f109122a42050cff91401016e54c82a903ca114c48e867709561cf42ac805b029e0284020846d152d02860458e3f0a55016e0b081370142029c02d413795321204548409381260a7c0cf41278032079a07cc0f900f2006434084d1026e049c8488479156d083e00c8e1081f301e400c8355017e00fc1f583f101f220e200cc633011216fc2e08018808b06fc022409f8a42027a0d2c20f0af5000e0d28002815b031c0564073818e01ca12fc5891e31012e115804a8057096c0154257876e095a046c2cb0119007e264801e84a30a9c073405b818e016a0e1c3ad055e154a055c58b015506f629b8986836b070c0df81b481fb09c40de80fd04dd060e5ff8fec811f098c0908a75011e060a04ac095053d03d67058168803303d400c802483170a4c01240fd839603f2040c08100ea00b42c5835f0ada00fc13c825104be062c22485c70aa61e4a040c075005a0ce2000c0010101070600081c080cb0004032427f80023ed2131c00104c5007e00f827e84df000413742af80023bda0d4c0010351078e00081e2843b000410e40af803e02ba0cfc001033d076e00f81da80b7007c02d40078002001a156c01f0f6d0aae000863a83d300040f442a98002179a150c01f09fd0a7e000875a8537000447f428b80021642144c001121509de00087c284e300041bb425380021aba103c01f040d05be00f816e84a300045ea424d80024202121c001191d08ee0008bca80d3007c03440cd800203320ecc00103b108d600088e4844b000448f41e58002244a0e9c0011231073e00088d28393000448041b9800223f20dbc00111d506d6000890e835b000446841958002235a018c01f0061064600088dc831f000447441898002249a0c2c0011259060e000892e82f7000448b41718002246a0b4c0011205059e00088ce82c7000448a414b8002238a0a1c00111bd04ee00088d4827300044734131800223c208bc001119903f600088f681f7000446c40f380022492076c001125103a6000840281cf000449040e5800224aa070c00111c1037e0008922803f000400f40d19c5e08c475940bf80020ab205bcacd01d2086a04cc68307d60fc4317406d863a0c8408f403f87e20ffc86f83ff07e201b47ad830701161a0c2c48353005a16b41aa868f031606240c18bd50ada0cd419c83f90f5e04c405b80cb05760a441828d730cba17947c68b3b063211ac2d780bf013201fc2c483ff007e073c2a040bf90ce226401f8f7880db0fc434183ff0b1209e40d690df1eb62f541a9802d0b5a1a3c0c481830ada004c1fc82910a56037c78c806d01a20bf441c88c3017e13e206fc63304e203b2068c3f10b123c6430d861d1e8a3b52067c2610fc5) (ReplayFast.packedGroup 6 0xcfc229891d07ea281a093c44f039d01ee03c807b089e113419c407b889e04d434281270032111403d41279066049a09ac5ad0235049e1f785ad03420fa409385ad026a080c12b4135a002068427c8f4905b504b607683871c521e3474e412b854610da076c7130e1e1b443ac80ed057e3ac45da8e2c81db12c473c407b8c7e178c3c9406780ce2c14095848315f9019e0958afd01da023c033812d13ae2b0c6688aeb072a01ea096c12b090a2bf2033c12b15fa019c06d848913ad04ae1f7812b15c216b424789d682572b842468b04823b032c00e411597161b6c29140398072379a088c0a9003d043e12a801e8203071c1b987010d720a947d640ff889e2c6c04480b10886216c58740ef889e20ca074ca1f147240bc0b440018002062a073c0010381038e00081f88187000406140db800209fa06cc00103dd0326000894680eb000403a40c58002190a05fc0011e0102ee000823a8173000411a40b78002271a055c0011559028e0008ae8814300044ce409f8002062204cc00102e1025600089d4812700044b7408f80022c02043c001157102160008afa8107000457a407780022b02039c001130d01460008af0805b0004552402580022c0a00fc001017d002e12d800a803b00040124017800203a200ac001037a262a009c2b900030fc4000400d809e0c0c723400388ce1d440c04001805a16240018d89001a114c0098089060e0fec0008c13030900060098307001a02241fd80150892000200acc13162d0006009808903960fec1838679149e1c1439f800120722c32000c0130112072c1838a4f0e0a1cfc33c83fb002a40bc00b8001003e048400e810f1545007e1fd801500260224183800319a20d4c60986fd0dea2c4456a8efb1545005e0098089060e16dc81740158112005433f867907f62c5a00ac3fb002a0a7412a8013001a02241b08307005a15e400b83eb003e0614516888d162e2a1c58581cb0f22159438286fd0e7e18640518f5d04122a8c1aa80010b72191c12c85f909ae075a00fc04106aa099200bc017003a2c5c551801f0b76002200fc01302a6003200ec01310f2022200bc0150242000c00e81af002e000c1ad8fa509850076009800d029e05540908003002e0d6c31984c308c60e742248b3a802f0d442c28412802b004c0068089060e00b42c48f9f002a0fec00e80fd06e61c0438287310d7e007c00b8fff06ae07f41a4828d0981007e0a98012802f003400a801d024203f400b80090892121458b829f161a17c40be401d802a003406381d1005a16240c68165034e010422485c50f26171c7ff868320de02140fe4017802a004c006802d0b12005c00e80c700ee36947ff8624803b004c04483070242304c04a401782a6353a00ac013060e0fec457400d87f602c40098307011201cc04481e90162004c183800c80270fec00a80890026114c058801700e600aa00bc013002a114c04483fb21220e02009c01501120fec00980b721220222009c0150112304c0158017002a02241f583fb00260814585818503c62c5c05e81cb0162293c07f812d0dfa024c30c829d1eba2a1a00bc01501120fec0098205002e00ac609818503c62b3c0e580b108a6112458b8b0d183a293a00bc01515a2114c43e4015800600b42c48d5f002a005c119807e802f000c0168589045100560018589005a0402001c3eb000500361b787050d6a304c3d08f290309000e00680031dea162400982c7003a0a7400b858b01b2228c32e82f90e56092c40f801506b641bc1d8401d803a02e4071401d87f6000c05c8017003a178400980d908a60a74064401d81ce02e4001800d002e173c00e829d0cba19541fd8013049600541d8850d050200b401d85891c6e00ac57c801f05a208c483c401f8b1215e41c381930e2638b486b8eb0803b0fec01680db036a0074105819f0352023c33b84ab0e761dc42dd85f6803b00b416d89f6802f00342c580ab0a3e027c22d87ac801b000c00980b90006161c1fd8017001a038c1fd90b6802f02e40738003005a162410583fb002e038c457802b0512198403080a0802f0fec0018587001b162c14e8355069e036466a812d08aa03643958525050e22841d84003801a15b477a80030f0e149414e80ab0caa007c14c80c5075e06bc00e8017066a0bcc363401f912a0ce200ec02d00810036016800d003a3d3406381d103190076006801d075e21ec04184c0803b00340aa8017066a007430e80ab0bd61a0c2c381c304be4004077401d9f3e005c19a835b129a18a417980aa802f114c006c33906661a1c2f0852107621b5419c86870666178429083b1003a147c01680030b0e18bc79a81eb129e0d6a001c003058e3bd47cf800d06720ccc34380ba801b000c1638589003e0cd400680871e9a13cc088400d803e0cd40018f9f1dea01442ee84fd0bb6003400b8bbf0d8d0146001801f066a1a1c163851f0c5e3cd41ac401f80063e7c77a82f705de085400680ab0f7e1b1a006cf4d03a20142001cef5005a0a74451815901b20bbc40f80030a420fdc343835b00820ce2001c29d11463bd406c82ef103e056416383b1001a00540418003015e02641ad4003853a0ec400a821b0972000c06c82ef003e020c18581bb11463bd440f8159058e0ce4343862f0d820d6c22d81870b961e4a073c2731079036610c853d042d))) (q (ReplayFast.packedGroup 6 0xd9c0a680ad044e0a441f180cc807700ec16d8040809b34341b240419c6e00ac020812d0eda3a8a020c0ed005500be0158d871d6a3a9c71780d10bb100960d88af88033007c02683ef00f601d4226844f021e09cc00c8dd901fe0ce478a802b01a21f5200cc33910660b6a006c0c3000e304c14d84a71469001e00680db000e006424281308033003406d80070032115c4e84019801a01440038079010e009422980190106260c030818280330064017402580a200340038079010e114c0cd8019004a00be30e8e10804b020c4c1867b00c2016c7d0400d801a2014003400d800e120c006808701ca0184033898a801b001c06280631976003401280a307c600ba006c087000e0034031806f018a32ec7f681830e761cf40cd86b90ab20354045807701120f8c0208073130101de240800680e7105400d406f818a32ec4e783e30f31018e0728483000d016e191801a805f121c044400d800e003424580e4801b001c0628cbb0912022400683e315d900362458007800e018c0798051010e00bc57380bd04e203cc2298447130a2bbc030800d1ff100be0338007115a03cc043898500c200ac0318175005e043c5348279201e335c048805a80cf114c0284063800e03cc043806f00c204f44e9810f14d2014400d88ad00560ccc031801d04e6032c05a82f505de04fc3048c6280c703cc0e28ae71dfe1ac435c84471f722bba028c00700ce03cc02881bf038a01ba028c00700ce2bf4079808700a201bc09e8061065e018a028c067000e01440438afd10de03cc0398aef0ba602341ea808501d614fc2ae855f00ee1dd439986b500b20f8c04485350122044c06b8409033604aa03bc00700ce021c0288afd00e62bbc05f850500ed021605f85050109023605f850515ce22cc042c7630ee201de03b90c480e7019c003807308922612039c00700ce2bf4079808700a204f4030810b00e605141f186bb03660222033c08500ce11b457b4085810a120c24280e501b604c2042c08700a214140e680f900ee021a039c0f3130a1adc573405180a2025408780d906aa001c0428483004901460438007010a023c00d809f1b1a1cec35c81cd064a16ec0b9826b00e6112402840138ac23b92003c08d07d2113c2268087000e027c039801300c2018e19c802a800f113c226800700f6021c049809900c6262a04cc007013211ec06f409980f6001c2268093089e021c23d85271305024e582847b15ed018e01280e50d6e2bb200ac16d046205fa006c6b10d7204a40858140800f1134033808700f600342278443000e14141db806300ea05b2003c007002601cc04a8025081a0142006c44d00ce007c227807b076e018c04385ef012603bc015801b0b8e02641de800f04ea0aac0068061002902661db80dd05b5024e2278338810f021c50f807f011b0fbc0444087811a036c043408d890a26a2043c483144901f62dd85bd166901de192801a80b70f8c044400d801a38b401e8eb4809b01ec0d5402d80f611442e3402980520384016811708e611fc0a5807b031d00a6014804d016100a6014818f005a045c03d848902950136014818f0c3a03ec05c807b00f2083c09c814b07c606442658166805300b408b8493009a00a40a5404d805a122c08b402d81b6063c016807b031e013423b80e0809b01ec0c7804d088a04e40268045032a184c00d86ef027601dc02d848d0161016e20880a900b501de07d80b9035a14e420e405b877a41740cc404d809a02e429b8028809b050c2268045032a184c05c866f027216dc31887810ee209340264045869e007a016c4830295006e02d801b01322472014c3ef0161006e014807d003601ec0438077016e0fa45d480ab0e0a1ad4022802c810f01f40e5801b00f6021c1f48ab10ac20adc50640878cf200a403e81cb092216dc05289a6809b174c7a9402980360fa400d844f00f600a44b98093156100a60148087091a2a82014c099123a19cc0ba807d03960d8405e808d0ac20d3464e86e7056e14e429b87050dfa1c0c35a86fb0eca3bfc55784a704fa00a4026820d209a13d4353868d0722174c0998576805b0fbc0164099889a006a049c09307de2aa2049c01b00f601dc03e851902c10236339807d017a006c2278093067a030a043c3ef0035015e05e85610cfa072c1b087050dfa1c0c35a86fb0eca3bfc1ec8f5900ae13d4299852f0e8e1424308874f01e21a342eb839080fb006c1f7801b00b601f404c81b90652071c03d822502c60fa411f817a80fb049c00dc01b2122016a02cc05900f9017e00c84d08037016c00d8a071152114c43a4021867e1c1437d8fa90a2200a4812865109ea013426b80bd0dfa1bd4171886b0f9e0084092815b0119006e08781d3010e281c02d867d003625b403081008037074c0438a0700b60cfc38286b50dfa18643818765028e2a1438086f10db219f452d801b0cbe2aac05a8205026a08e448e401b83a6021c503805b067e1c1435a86fd0c321c0c3b28147150a1c0437881cb14b6017c0ac84bf15560f8c5518197010e016c0e981cb140e0e0c29a801b067e1c0437886d90cfa20d441b823703f61b2443f8135123a16cc0524135826e04d20acc135010e1414115891d026f0cc422581371519051e2b187090f1e08ac3bc413785da2aca09ac02b03a604d44b68061140d04d60e9808700b6) (q (ReplayFast.packedGroup 6 0x24009800301b631fc141800f025e0edc09e8015045a252a00ac00518c600440268a0e8027053c00480030086003c227801700aa04740ed400f803a199c1488213015d00360228ece801700145f6800b021a02c2004c0750011002e0028e371d9a33a46cb8da71b4a35046cf804b0a45002600680030176002400a800b060e004c0074015800a33a46cb8da71b4a35046cf842b00a5004e001807b088631fc465400b8012114c2278449003619a405d800d000a007401d82850015003e15882770192088439340098176006c001800d0086002400782610f76033c7cf801906ae0a34147824703b2187c0dd80690a0d003e0018ecd021e003c304801300f60ad2009c0031d9a31fc007c0050046283c0ab806b001e148c315870b06b63bbc665400f800a004c0114009800a114c2278449029e006c00180bb1d9a043c006801d003e199c13080090c5600ec68383631a36003c3d54013941e055c035800f879241f2006c0bb00060b1400f8001003a199c148801904260bdc17a800f08a6076400681ba801f199c17b801d04260a44000801f058a000c19c81550982003613c8043055a05bc108843d0f25002e6838d1b06c604543d5400580f2002c006813d00360014001802f001e00f4087878d0071002e0158005803e006c001800480130d6c7ec8817004d0016002800b18ee00140058261003a0a1403a800503e207cc3048335002a008434b821305d1001600681530036007c12a8009000a00340168280800b007c13c800504aa0edc009803700ae2e4c012403788a60032009c005002600ae015802f8036000c01f401384c2001412a83b7194600741428007003601b40278d7d179a3d7c0204005802600143048046804307b43d580371a0e21a41b140138672012401080030025008606d86968027006c00283b700920fbc19a8261003a0a14003830704aa004c07e87050d6a00bc1098020805f07c40f681dd0f5600dc6838363005e144c435809706f2041c02c82e280930014023c01b0006002e00581ed168608c40a44005801a114c006813d003a001c061811f0cea0c1c1b886fd04c22dc41b0828504aa0edc651801b03da38dc0fb86c90d9e3bbc3558051049e2e8c00280470092072c07b800316e2002c0f68809013a2e1404d81771b7d015e01581f304c22dc40f6802504160e1c003801d0e160c741428eef00ae3ac2015c22f046200aa02bcb8b1cf1013e0058ea5059a3a3a004c079001607b4507800900ca328a01fc00b007d010673b8b8b1d4900f6007800b00560b64676400f859a0b4c00740398016372416c8e888013002c02081ed02ae002450782d50cca351a017c1ed005d00de2f48223014d00be01782310dd500ce1d581028017000c01c803718fe01d401e8039003600dc10f81ed0d2e00341058033000e0d8418e802b001e08c4758800b1cf100f601c8025006e1a5c006403986fe00f401c801b009e07b403c812f021e016c02b86a1027a003201cc01b009e08c401c405b80021e1413484e480af399416f8db0809f33c416f8d34807b0dfc00d81ed009e00f47b5405199c234cc5c58d18804b07b4012404185be181a01fc1ed06f61fe2010c2e90b8d004e1b78fe301cd003603080c3000e071c0068013004200fc03f8a0b0e061d942f780c307de1f9c3f583e90082289a01fc00d0042001c01f806100a228cc03181e10185004e0098021801a0fbc03f81c88027030c0068061000e047c02b83ef003e00fc1f4801d050a0d3c0098a330a3228da009c0070186417c38187650e0a1bec35a86fd065a071c03f86f50186001c33e810f0fd61f9c5138a17017a15847d48eff00263d6464e811900e2144428180210ba22aec34c405780c200fc003800d023e01440618057146614641f48a3680af0184003800d023e014424880c3024214641f489ac80a30fbc006c03f0f6201840ba805f076e00fc033883f07c60a6c06180070cfa040402e90910fde1fcc0e38a0b0e061d9438286fb06c2043c0068a3500a20d3464e80130ac24134299805709ea016a028c0c300a205a2033c061000e018e18f801a80bf077c01fc0db00c2006c003831f018619f403d824320e21c1439f803f067230d4340807b00f2017c4d78479147900fe030801b000e0c7c03d80db00c626bc084803e80c7018400d8007063e036c0618063021208840db406381b6018400d8007063e09b2030c00700c242444aa406187de01fc058405b81821a9a020c057002500fe001800e805f36946da822319e900a610e82b4800700bc08d80291eca010405d802f0036041400e801906720ccc07186030712000c09f803f052a069201fc621027d000e003830703d20dbc38086b90246309401f874d000616f417f403f8186304c0598954805300bc05d811b003e006401481a3000d00a600e8019000e094c069827b020a00ac16d836f0e021c1435c86fb007e0f8c1e983951826016c148813f02461d3401480a11f52266202dccfb01ea030c028cfa9146900fe01f80b0808300bc06d811a805f007c139802f08a611242278153003633ec01dc11f000e01b460985bb01d100be028801f008209840a9827308a6113c13d813d04aa006c003806d212200bc03e862b0075014600f804104c2054c139845304f604f412a801b0d2e18ac01d806d000d01060a880c7159a) (ReplayFast.packedGroup 3 0x7c13d80bb003e006c13c82610006001471b8001000e007401b828504160c7457c86611c5a00d4709400384c209e400d80011c6e0014003801d00da0a147168e131ab20b4401a8e288003000400481110101000605d8005001e006c00180090002002c1db83ef01b631fc00685ef088e004420c894a80232d0c6318011141e21b45a2400d866e0ad422a800d176d002e001800b0026005c1ed80150c1200a463f4015800613c400a860b0c060a842da8792802b0cdc15a8455006619042b88030802707541dd4001800a000c00082c5003a199c63b833909ca0e2427882070b52252a007c0050036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23544 : (runProg 6 (evenMask 217) (s23544,get4 s23544 0) p23544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 47] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h46 h84 h88 h90 h94 h96 h100 h104 h106 h108
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23544 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4278,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5224 u84 84) u90 90) u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z2076 104),Z6210,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3101,Z7173,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z232 65),Z4592,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 Z1120 94),Z5414,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u46 (R u42 Z2359 42) 46),(R Z6547 u98 98),(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,⟨(R u127 Z3291 127),(R Z7459 u99 99),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4775 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1390,(R Z5750 u96 96),Z1390,Z1390⟩,⟨Z2654,(R Z6752 u68 68),Z2654,Z2654⟩,Z3616⟩,⟨⟨(R u94 Z703 94),(R Z5004 u96 96),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6044,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6974,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4356,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z972,(R (R Z5265 u84 84) u96 96),Z972,Z972⟩,⟨(R u46 (R u42 Z2142 42) 46),(R Z6255 u98 98),(R u46 (R u42 Z2142 42) 46),(R u46 (R u42 Z2142 42) 46)⟩,⟨(R u127 Z3162 127),(R Z7218 u99 99),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z282,Z4636,Z282,Z282⟩,⟨(R u88 Z1224 88),(R Z5551 u90 90),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6594 u99 99),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3353,(R Z7646 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4850 u96 96),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1407,Z5828,Z1407,Z1407⟩,⟨(R u113 Z2738 113),(R (R Z6819 u68 68) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3661⟩,⟨⟨(R u15 Z741 15),Z5053,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1893,(R Z6091 u116 116),Z1893,Z1893⟩,⟨(R u113 Z2946 113),(R Z7044 u99 99),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4426 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,(R Z5308 u84 84),Z1038,Z1038⟩,⟨(R Z2241 u99 99),(R Z6314 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u63 Z3233 63),Z7282,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4718,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1273,(R Z5585 u90 90),Z1273,Z1273⟩,⟨(R u113 Z2529 113),Z6668,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,(R (R Z7767 u98 98) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R Z587 u44 44),(R Z4910 u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1471 u30 30),(R Z5955 u68 68),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2776,Z6884,Z2776,Z2776⟩,Z3763⟩,⟨⟨(R u15 Z761 15),(R Z5106 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u46 Z1933 46),(R Z6130 u98 98),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z3002,Z7080,Z3002,Z3002⟩,Z4126⟩⟩,⟨⟨⟨Z158,Z4512,Z158,Z158⟩,⟨(R u94 (R u88 Z1104 88) 94),Z5350,(R u94 (R u88 Z1104 88) 94),(R u94 (R u88 Z1104 88) 94)⟩,⟨Z2341,Z6447,Z2341,Z2341⟩,⟨(R u127 Z3256 127),(R Z7356 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4746,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1309 u30 30),(R Z5723 u96 96),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u49 Z2547 49),(R (R Z6721 u68 68) u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3536⟩,⟨⟨(R u79 Z645 79),Z4943,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6007 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2814 63),(R Z6914 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3826⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5161,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2029 u99 99),Z6165,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u127 Z3051 127),(R (R Z7128 u98 98) u99 99),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4202 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4302,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,(R (R Z5232 u84 84) u90 90),Z924,Z924⟩,⟨(R u42 Z2086 42),(R Z6223 u116 116),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u108 Z3113 108),(R Z7179 u99 99),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z239 65),Z4604,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),(R Z5509 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u46 Z2363 46),(R (R Z6560 u98 98) u116 116),(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R Z3316 u96 96),(R Z7569 u99 99),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z471,(R Z4785 u90 90),Z471,Z471⟩,⟨Z1395,Z5791,Z1395,Z1395⟩,⟨(R Z2671 u36 36),(R Z6763 u68 68),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3620⟩,⟨⟨(R u94 Z711 94),(R Z5010 u96 96),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1782,Z6055,Z1782,Z1782⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6993 u98 98),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4370 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z979,(R Z5279 u84 84),Z979,Z979⟩,⟨(R u42 Z2146 42),Z6272,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3166 127),(R Z7228 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z293,Z4680,Z293,Z293⟩,⟨(R (R u88 Z1232 88) u96 96),(R Z5558 u90 90),(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2454,(R Z6600 u99 99),Z2454,Z2454⟩,⟨Z3375,(R Z7658 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z519 15),(R Z4857 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1411,Z5853,Z1411,Z1411⟩,⟨(R u113 Z2745 113),(R Z6827 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3684⟩,⟨⟨(R u79 Z745 79),(R (R Z5062 u84 84) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1906,Z6096,Z1906,Z1906⟩,⟨(R u113 Z2955 113),Z7052,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4450,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1065,(R Z5312 u84 84),Z1065,Z1065⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6346,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3238 63),Z7294,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4726,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1286 u90 90),(R Z5604 u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2534 113),(R Z6702 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,(R Z7852 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R Z591 u44 44),Z4919,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u94 Z1481 94),(R Z5963 u68 68),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2794,Z6889,Z2794,Z2794⟩,Z3769⟩,⟨⟨(R u15 Z765 15),(R Z5113 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1943,(R Z6135 u99 99),Z1943,Z1943⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7098 u99 99),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z4142⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4524 u96 96),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1108,(R Z5369 u96 96),Z1108,Z1108⟩,⟨(R Z2345 u110 110),Z6472,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3261 127),Z7375,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z406,Z4750,Z406,Z406⟩,⟨Z1362,(R Z5729 u96 96),Z1362,Z1362⟩,⟨(R u49 Z2551 49),(R Z6731 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3553⟩,⟨⟨(R u79 Z656 79),(R (R Z4968 u90 90) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6022 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2837 127),Z6919,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3831⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5168,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6170,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u127 Z3062 127),(R Z7135 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4218 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4322,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,(R Z5238 u84 84),Z941,Z941⟩,⟨Z2121,Z6231,Z2121,Z2121⟩,⟨(R u63 Z3125 63),Z7189,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z262,Z4610,Z262,Z262⟩,⟨(R u88 Z1161 88),(R (R Z5533 u90 90) u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u46 (R u42 Z2367 42) 46),(R Z6566 u98 98),(R u46 (R u42 Z2367 42) 46),(R u46 (R u42 Z2367 42) 46)⟩,⟨Z3320,(R Z7596 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u42 Z479 42),Z4797,(R u42 Z479 42),(R u42 Z479 42)⟩,⟨Z1399,Z5807,Z1399,Z1399⟩,⟨(R u49 Z2706 49),(R (R Z6776 u68 68) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3639⟩,⟨⟨(R u15 Z727 15),Z5025,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1789 u36 36),(R Z6064 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2921 49),Z7014,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3958⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4390 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,(R Z5283 u84 84),Z986,Z986⟩,⟨(R u42 Z2156 42),Z6288,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3199 u30 30),(R Z7249 u98 98),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z297,Z4698,Z297,Z297⟩,⟨Z1236,(R Z5565 u90 90),Z1236,Z1236⟩,⟨(R u49 Z2510 49),Z6622,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3394,(R Z7685 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z544 79),Z4875,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1430,Z5869,Z1430,Z1430⟩,⟨Z2757,(R (R (R Z6845 u68 68) u98 98) u116 116),Z2757,Z2757⟩,Z3719⟩,⟨⟨(R u79 Z749 79),(R Z5070 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1920,Z6104,Z1920,Z1920⟩,⟨Z2966,(R Z7058 u98 98),Z2966,Z2966⟩,(R Z4078 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4466,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1074,(R Z5327 u90 90),Z1074,Z1074⟩,⟨(R u108 Z2287 108),(R Z6412 u98 98),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3247 63),(R Z7329 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z354,Z4735,Z354,Z354⟩,⟨Z1292,Z5623,Z1292,Z1292⟩,⟨(R u113 Z2538 113),Z6710,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3496⟩,⟨⟨(R u108 Z604 108),(R (R Z4926 u84 84) u96 96),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u94 Z1535 94),(R Z5978 u68 68),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2801,Z6899,Z2801,Z2801⟩,Z3794⟩,⟨⟨(R u79 Z785 79),(R Z5143 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z1966 104),Z6147,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u63 Z3019 63),Z7106,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4156⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4538 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1112,Z5385,Z1112,Z1112⟩,⟨(R u46 Z2351 46),Z6490,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u63 Z3267 63),(R Z7396 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4757 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,(R Z5740 u96 96),Z1370,Z1370⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z6738 u68 68) u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3575⟩,⟨⟨(R u79 Z660 79),(R Z4977 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1628 u24 24) u30 30),Z6030,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u127 Z2849 127),Z6934,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3860⟩,⟨⟨Z878,(R Z5195 u84 84),Z878,Z878⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6186,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z3073,Z7146,Z3073,Z3073⟩,(R Z4238 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4346,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z965 u84 84),(R Z5254 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2133 u106 106),Z6244,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3151 127),(R Z7199 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z271,Z4618,Z271,Z271⟩,⟨Z1181,(R (R Z5538 u90 90) u96 96),Z1181,Z1181⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6572 u99 99),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3326,(R Z7631 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z507 u106 106),(R Z4822 u90 90),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1403,Z5813,Z1403,Z1403⟩,⟨(R u113 Z2727 113),(R (R Z6783 u68 68) u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3645⟩,⟨⟨(R u15 Z732 15),Z5032,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1874,Z6070,Z1874,Z1874⟩,⟨(R u49 Z2930 49),Z7038,(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4408 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z995 u24 24),(R Z5299 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u108 Z2218 108),Z6302,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u94 Z3216 94),(R Z7256 u98 98),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z305 15),Z4710,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1247,(R Z5581 u90 90),Z1247,Z1247⟩,⟨(R u113 Z2525 113),(R Z6663 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3434,(R Z7746 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z557 79),Z4894,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5887,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2768,(R Z6873 u68 68),Z2768,Z2768⟩,Z3758⟩,⟨⟨(R u79 Z753 79),Z5080,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u46 Z1929 46),Z6112,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2978,Z7067,Z2978,Z2978⟩,Z4104⟩⟩,⟨⟨⟨Z147,Z4496,Z147,Z147⟩,⟨Z1083,(R Z5332 u90 90),Z1083,Z1083⟩,⟨(R u46 Z2300 46),(R Z6438 u116 116),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u127 Z3251 127),Z7335,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4740 u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1302,(R Z5719 u96 96),Z1302,Z1302⟩,⟨(R u49 Z2543 49),(R Z6714 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3510⟩,⟨⟨(R u15 Z621 15),(R Z4935 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u94 (R Z1548 u90 90) 94) u96 96),(R (R Z5991 u68 68) u98 98),(R (R u94 (R Z1548 u90 90) 94) u96 96),(R (R u94 (R Z1548 u90 90) 94) u96 96)⟩,⟨Z2805,Z6905,Z2805,Z2805⟩,Z3813⟩,⟨⟨(R Z810 u96 96),(R Z5147 u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z2002 u40 40),(R Z6160 u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3037 63),Z7112,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4546 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 (R u88 Z1116 88) 94),Z5404,(R u94 (R u88 Z1116 88) 94),(R u94 (R u88 Z1116 88) 94)⟩,⟨(R u46 (R u42 Z2355 42) 46),(R Z6538 u98 98),(R u46 (R u42 Z2355 42) 46),(R u46 (R u42 Z2355 42) 46)⟩,⟨(R u63 Z3271 63),(R Z7431 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4765,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R Z5746 u96 96),Z1382,Z1382⟩,⟨(R u49 Z2610 49),(R Z6747 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3593⟩,⟨⟨Z682,Z4987,Z682,Z682⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6036,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2859,(R Z6961 u98 98),Z2859,Z2859⟩,Z3866⟩,⟨⟨Z888,(R Z5202 u84 84),Z888,Z888⟩,⟨(R u104 Z2072 104),(R Z6196 u98 98),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z3095 u44 44),Z7162,(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4246 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4294,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z915 u90 90),(R (R Z5226 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z2080 104),Z6211,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u108 Z3107 108),Z7175,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z233 65),Z4598,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1121,(R Z5418 u90 90),Z1121,Z1121⟩,⟨(R u46 (R u42 Z2360 42) 46),(R Z6548 u98 98),(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,⟨(R u127 Z3292 127),Z7466,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4780 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1392,(R Z5751 u96 96),Z1392,Z1392⟩,⟨Z2658,(R (R Z6754 u68 68) u98 98),Z2658,Z2658⟩,Z3617⟩,⟨⟨(R u94 Z705 94),(R Z5007 u96 96),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6050,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6979 u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4358,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,(R (R Z5266 u84 84) u96 96),Z973,Z973⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z6256 u98 98),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u127 Z3163 127),(R Z7224 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z287,Z4638,Z287,Z287⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R Z5555 u90 90),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6596 u99 99),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3357,(R (R Z7649 u98 98) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z512,(R Z4854 u96 96),Z512,Z512⟩,⟨Z1408,Z5829,Z1408,Z1408⟩,⟨(R u113 Z2739 113),(R Z6821 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3665⟩,⟨⟨(R u79 Z742 79),Z5054,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1894,(R Z6092 u116 116),Z1894,Z1894⟩,⟨(R u113 Z2947 113),Z7047,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4034⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z4434,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1046,(R Z5309 u84 84),Z1046,Z1046⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6328,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3234 63),(R Z7290 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4720,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1282 u90 90),(R Z5586 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2530 113),Z6670,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3464,(R Z7768 u98 98),Z3464,Z3464⟩⟩,⟨⟨(R Z588 u44 44),Z4912,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 Z1478 94),(R Z5956 u68 68),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2778,Z6885,Z2778,Z2778⟩,Z3764⟩,⟨⟨(R u15 Z762 15),(R Z5110 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1934,(R Z6131 u98 98),Z1934,Z1934⟩,⟨(R Z3012 u106 106),Z7081,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z4130⟩⟩,⟨⟨⟨Z162,(R Z4518 u96 96),Z162,Z162⟩,⟨(R u88 Z1105 88),(R Z5364 u96 96),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z2342 u110 110),(R Z6454 u98 98),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3257 127),(R (R Z7359 u98 98) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4747,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1311 u30 30),(R Z5724 u96 96),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u49 Z2548 49),(R Z6723 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3538⟩,⟨⟨(R u79 Z646 79),Z4948,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6008 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2815 63),Z6915,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3828⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5162,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6166,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u127 Z3056 127),(R Z7129 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4210 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4310,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,(R (R Z5233 u84 84) u90 90),Z934,Z934⟩,⟨(R u42 Z2087 42),Z6226,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u108 Z3116 108),(R Z7185 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z247,Z4606,Z247,Z247⟩,⟨(R u88 Z1156 88),(R (R Z5510 u90 90) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u46 Z2364 46),(R Z6562 u98 98),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3317,(R Z7575 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u42 Z472 42),(R Z4788 u96 96),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1396,Z5792,Z1396,Z1396⟩,⟨(R Z2673 u36 36),(R Z6764 u68 68),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3632⟩,⟨⟨(R u94 Z714 94),(R Z5011 u96 96),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1786 u36 36),Z6056,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6998 u98 98) u116 116),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4374 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,(R Z5280 u84 84),Z980,Z980⟩,⟨(R u46 (R u42 Z2153 42) 46),(R Z6282 u116 116),(R u46 (R u42 Z2153 42) 46),(R u46 (R u42 Z2153 42) 46)⟩,⟨Z3177,(R Z7235 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z294,Z4690,Z294,Z294⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5562 u90 90),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6607,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3378,(R Z7664 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z531 15),(R Z4858 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1412,Z5857,Z1412,Z1412⟩,⟨Z2750,(R Z6828 u68 68),Z2750,Z2750⟩,Z3686⟩,⟨⟨(R u79 Z746 79),(R Z5064 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1911,Z6098,Z1911,Z1911⟩,⟨(R u113 Z2956 113),Z7053,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4054 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4454,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1070,(R Z5313 u90 90),Z1070,Z1070⟩,⟨(R u108 Z2278 108),Z6347,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3241 63),Z7295,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4732,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1287,(R Z5605 u96 96),Z1287,Z1287⟩,⟨(R u113 Z2535 113),(R Z6706 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3489⟩,⟨⟨Z594,(R Z4921 u84 84),Z594,Z594⟩,⟨(R u94 Z1482 94),(R Z5966 u68 68),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2796,(R Z6891 u98 98),Z2796,Z2796⟩,Z3773⟩,⟨⟨(R u15 Z766 15),(R Z5116 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u46 Z1944 46),(R Z6136 u99 99),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7101,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4530 u96 96),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1109,(R Z5370 u96 96),Z1109,Z1109⟩,⟨Z2347,(R Z6482 u116 116),Z2347,Z2347⟩,⟨(R u127 Z3263 127),Z7376,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4751 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1364,(R Z5730 u96 96),Z1364,Z1364⟩,⟨(R u113 Z2572 113),(R Z6732 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3559⟩,⟨⟨(R u79 Z657 79),(R Z4970 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6024 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2840 127),Z6920,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3832⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5179,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6172,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z3063 127),(R Z7136 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4219 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4326 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,(R Z5244 u84 84),Z960,Z960⟩,⟨Z2128,Z6232,Z2128,Z2128⟩,⟨(R u63 Z3128 63),Z7190,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z263,Z4612,Z263,Z263⟩,⟨(R u88 Z1162 88),(R (R Z5534 u90 90) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u46 Z2368 46),(R Z6567 u98 98),(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨Z3323,(R Z7604 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z486,(R (R Z4815 u90 90) u96 96),Z486,Z486⟩,⟨Z1400,Z5810,Z1400,Z1400⟩,⟨(R u49 Z2707 49),(R Z6777 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3641⟩,⟨⟨(R u15 Z728 15),Z5026,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1791,(R Z6066 u99 99),Z1791,Z1791⟩,⟨(R u49 Z2926 49),(R Z7034 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4398 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,(R Z5284 u84 84),Z990,Z990⟩,⟨Z2189,Z6290,Z2189,Z2189⟩,⟨(R u94 Z3210 94),(R Z7251 u98 98),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z298,Z4700,Z298,Z298⟩,⟨Z1239,(R Z5573 u90 90),Z1239,Z1239⟩,⟨(R u49 Z2514 49),Z6623,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,(R Z7686 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z545 79),Z4877,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5870,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2764,(R (R Z6846 u68 68) u98 98),Z2764,Z2764⟩,Z3722⟩,⟨⟨(R u79 Z750 79),(R Z5071 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1922,Z6106,Z1922,Z1922⟩,⟨(R u42 Z2968 42),Z7062,(R u42 Z2968 42),(R u42 Z2968 42)⟩,(R Z4080 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4470 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1075,(R Z5328 u90 90),Z1075,Z1075⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6414 u99 99),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3248 127),Z7330,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z364,(R Z4737 u90 90),Z364,Z364⟩,⟨Z1296,Z5643,Z1296,Z1296⟩,⟨(R u113 Z2540 113),Z6711,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3498⟩,⟨⟨(R u108 Z607 108),(R Z4928 u84 84),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u94 Z1536 94),(R Z5982 u68 68),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2802,Z6900,Z2802,Z2802⟩,Z3799⟩,⟨⟨(R u79 Z786 79),(R Z5144 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1975 u98 98) u110 110),Z6148,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u63 Z3024 63),(R Z7108 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4540 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u94 (R u88 Z1113 88) 94),Z5386,(R u94 (R u88 Z1113 88) 94),(R u94 (R u88 Z1113 88) 94)⟩,⟨(R u46 Z2352 46),(R (R Z6534 u98 98) u99 99),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u63 Z3268 63),Z7397,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4759,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,(R Z5743 u96 96),Z1371,Z1371⟩,⟨Z2594,(R Z6742 u68 68),Z2594,Z2594⟩,Z3578⟩,⟨⟨Z669,(R Z4978 u90 90),Z669,Z669⟩,⟨(R Z1629 u30 30),Z6032,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u127 Z2850 127),(R Z6936 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3861⟩,⟨⟨Z879,(R Z5196 u84 84),Z879,Z879⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6187,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z3086,Z7150,Z3086,Z3086⟩,(R Z4239 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4350,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R (R Z5259 u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2134 u106 106),Z6246,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3152 127),Z7201,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z272,Z4620,Z272,Z272⟩,⟨(R u88 Z1211 88),(R (R Z5539 u90 90) u96 96),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6579 u99 99),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3327,Z7632,Z3327,Z3327⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4823 u90 90),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1404,Z5816,Z1404,Z1404⟩,⟨(R u113 Z2731 113),(R (R Z6790 u68 68) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3647⟩,⟨⟨(R u15 Z735 15),Z5034,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1875,Z6072,Z1875,Z1875⟩,⟨(R u49 Z2932 49),Z7040,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4008 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4410 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R Z5300 u84 84),Z1023,Z1023⟩,⟨(R u108 Z2219 108),(R Z6310 u98 98),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u94 Z3218 94),(R Z7263 u99 99),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z308 15),Z4712,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1251,(R Z5582 u90 90),Z1251,Z1251⟩,⟨(R u113 Z2526 113),(R Z6664 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3436,(R (R Z7756 u98 98) u116 116),Z3436,Z3436⟩⟩,⟨⟨Z562,(R Z4904 u84 84),Z562,Z562⟩,⟨Z1447,(R Z5915 u98 98),Z1447,Z1447⟩,⟨Z2769,(R (R Z6881 u68 68) u116 116),Z2769,Z2769⟩,Z3760⟩,⟨⟨(R u79 Z757 79),Z5084,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1930,Z6118,Z1930,Z1930⟩,⟨(R u42 Z2981 42),Z7069,(R u42 Z2981 42),(R u42 Z2981 42)⟩,Z4106⟩⟩,⟨⟨⟨Z149,Z4498,Z149,Z149⟩,⟨Z1086,(R Z5336 u90 90),Z1086,Z1086⟩,⟨Z2338,Z6442,Z2338,Z2338⟩,⟨(R u127 Z3252 127),(R Z7340 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4742,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1303,(R Z5720 u96 96),Z1303,Z1303⟩,⟨(R u49 Z2544 49),(R Z6715 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3517⟩,⟨⟨(R u15 Z622 15),(R Z4936 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R Z5992 u68 68) u98 98),(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R u94 (R Z1549 u90 90) 94) u96 96)⟩,⟨Z2806,(R Z6907 u98 98),Z2806,Z2806⟩,Z3816⟩,⟨⟨Z811,Z5157,Z811,Z811⟩,⟨(R u104 Z2006 104),Z6162,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3045 127),(R Z7115 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4190 u84 84)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4550 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 (R u88 Z1117 88) 94),Z5408,(R u94 (R u88 Z1117 88) 94),(R u94 (R u88 Z1117 88) 94)⟩,⟨(R u46 Z2356 46),(R Z6539 u98 98),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u63 Z3272 63),Z7432,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4766,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1387,(R Z5747 u96 96),Z1387,Z1387⟩,⟨(R u113 Z2633 113),(R Z6748 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3613⟩,⟨⟨(R u46 Z689 46),Z4989,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6038,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2860,Z6970,Z2860,Z2860⟩,Z3868⟩,⟨⟨Z889,(R Z5204 u84 84),Z889,Z889⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6198 u99 99),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R Z3096 u44 44),(R Z7170 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4259 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4296,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,(R (R Z5229 u84 84) u90 90),Z917,Z917⟩,⟨Z2083,Z6212,Z2083,Z2083⟩,⟨(R u108 Z3109 108),Z7176,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z237 65),Z4600,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1129,(R Z5427 u90 90),Z1129,Z1129⟩,⟨(R u46 (R u42 Z2361 42) 46),(R (R Z6558 u98 98) u116 116),(R u46 (R u42 Z2361 42) 46),(R u46 (R u42 Z2361 42) 46)⟩,⟨(R u127 Z3293 127),(R Z7486 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z459,(R Z4781 u84 84),Z459,Z459⟩,⟨Z1393,(R Z5752 u96 96),Z1393,Z1393⟩,⟨Z2665,(R (R Z6761 u68 68) u116 116),Z2665,Z2665⟩,Z3618⟩,⟨⟨Z708,(R Z5008 u96 96),Z708,Z708⟩,⟨(R u42 Z1729 42),Z6052,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6980,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4362,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z974,(R (R Z5267 u84 84) u96 96),Z974,Z974⟩,⟨(R u42 Z2144 42),Z6264,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3164 127),Z7225,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z288,Z4642,Z288,Z288⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R Z5556 u90 90),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6598 u99 99),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3359,(R Z7650 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z513 15),(R Z4855 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1409,Z5831,Z1409,Z1409⟩,⟨(R u113 Z2743 113),(R Z6823 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3668⟩,⟨⟨(R u79 Z743 79),(R Z5057 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1896,Z6094,Z1896,Z1896⟩,⟨(R u113 Z2952 113),(R Z7050 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4036⟩⟩,⟨⟨⟨Z88,Z4436,Z88,Z88⟩,⟨Z1048,(R Z5310 u84 84),Z1048,Z1048⟩,⟨(R u108 Z2274 108),(R Z6338 u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3235 63),(R Z7291 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4722,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1283 u90 90),Z5589,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2531 113),Z6671,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,(R Z7815 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R Z589 u44 44),Z4917,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u94 Z1479 94),(R Z5960 u68 68),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2787,Z6886,Z2787,Z2787⟩,Z3765⟩,⟨⟨(R u15 Z763 15),(R Z5111 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u46 Z1941 46),(R Z6132 u98 98),(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R Z3013 u90 90),Z7095,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4134 u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4520 u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 Z1106 88),(R Z5365 u96 96),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z2343 u110 110),(R Z6455 u98 98),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3258 127),(R Z7361 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4748,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1341,(R Z5727 u96 96),Z1341,Z1341⟩,⟨(R u49 Z2549 49),(R (R Z6728 u68 68) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3542⟩,⟨⟨(R u79 Z647 79),Z4950,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6018 u68 68) u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2826 63),Z6916,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3829⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5163,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2059 104),Z6167,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u127 Z3057 127),(R Z7131 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4212 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4314 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z939,(R (R Z5234 u84 84) u90 90),Z939,Z939⟩,⟨Z2102,Z6228,Z2102,Z2102⟩,⟨(R Z3119 u116 116),Z7186,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z249,Z4607,Z249,Z249⟩,⟨(R u88 Z1158 88),(R Z5517 u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u46 (R u42 Z2365 42) 46),(R Z6563 u98 98),(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,⟨Z3318,Z7577,Z3318,Z3318⟩⟩,⟨⟨(R u42 Z475 42),Z4793,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1397,Z5803,Z1397,Z1397⟩,⟨Z2700,(R Z6767 u68 68),Z2700,Z2700⟩,Z3633⟩,⟨⟨(R Z719 u110 110),Z5021,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1787 u36 36),(R Z6062 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2912,(R Z6999 u98 98),Z2912,Z2912⟩,(R Z3919 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4378 u90 90) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z984,(R Z5281 u84 84),Z984,Z984⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z6284 u116 116),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3182,Z7236,Z3182,Z3182⟩⟩,⟨⟨Z295,Z4695,Z295,Z295⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R Z5563 u90 90),(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6608,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3380,Z7665,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z539 79),Z4872,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1413,Z5863,Z1413,Z1413⟩,⟨Z2753,(R (R Z6840 u68 68) u98 98),Z2753,Z2753⟩,Z3688⟩,⟨⟨(R u79 Z747 79),(R Z5065 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1918,Z6099,Z1918,Z1918⟩,⟨(R u113 Z2958 113),Z7055,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4456,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1071,Z5314,Z1071,Z1071⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6410 u98 98),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u63 Z3242 63),(R Z7304 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z349,Z4733,Z349,Z349⟩,⟨Z1290,(R Z5606 u96 96),Z1290,Z1290⟩,⟨(R u113 Z2536 113),(R Z6707 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3491⟩,⟨⟨(R u108 Z595 108),(R (R Z4923 u84 84) u90 90),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1499,(R Z5968 u68 68),Z1499,Z1499⟩,⟨Z2799,Z6893,Z2799,Z2799⟩,Z3774⟩,⟨⟨(R u15 Z767 15),(R Z5139 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1953 104),Z6140,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7104 u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R Z4148 u96 96)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4536 u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u94 Z1110 94),(R Z5371 u96 96),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u46 (R u42 Z2349 42) 46),(R Z6483 u116 116),(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,⟨(R u63 Z3265 63),Z7387,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4752,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R Z5731 u96 96),Z1366,Z1366⟩,⟨(R u113 Z2574 113),(R Z6735 u68 68),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3566⟩,⟨⟨(R u79 Z658 79),(R Z4975 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6026 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2841 127),(R Z6929 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3854⟩,⟨⟨Z864,Z5183,Z864,Z864⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6174,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z3068,(R Z7139 u99 99),Z3068,Z3068⟩,(R Z4236 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4334,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R Z5245 u84 84),Z961,Z961⟩,⟨(R Z2130 u106 106),Z6234,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3137 63),(R Z7192 u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z267,Z4614,Z267,Z267⟩,⟨(R u88 Z1165 88),(R (R Z5536 u90 90) u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u46 Z2372 46),(R Z6568 u98 98),(R u46 Z2372 46),(R u46 Z2372 46)⟩,⟨Z3324,Z7611,Z3324,Z3324⟩⟩,⟨⟨Z496,(R Z4817 u90 90),Z496,Z496⟩,⟨Z1401,Z5811,Z1401,Z1401⟩,⟨(R u49 Z2718 49),(R Z6778 u68 68),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3642⟩,⟨⟨(R u15 Z730 15),Z5027,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1871,(R Z6067 u99 99),Z1871,Z1871⟩,⟨(R u49 Z2927 49),Z7036,(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4405 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z991 u24 24),(R Z5288 u84 84),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R Z2212 u44 44),Z6292,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u94 Z3212 94),(R (R Z7254 u98 98) u116 116),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z299,Z4704,Z299,Z299⟩,⟨Z1241,(R Z5575 u90 90),Z1241,Z1241⟩,⟨(R u49 Z2515 49),Z6626,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3397,Z7687,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z550 79),Z4879,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5871,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2765,(R (R Z6847 u68 68) u98 98),Z2765,Z2765⟩,Z3746⟩,⟨⟨(R u79 Z751 79),(R Z5072 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,Z6108,Z1923,Z1923⟩,⟨Z2972,(R Z7065 u116 116),Z2972,Z2972⟩,Z4086⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z4478,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1076,(R (R Z5329 u90 90) u96 96),Z1076,Z1076⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z6416 u99 99),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u127 Z3249 127),Z7331,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4738,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1297,Z5676,Z1297,Z1297⟩,⟨Z2541,Z6712,Z2541,Z2541⟩,Z3500⟩,⟨⟨(R u108 Z610 108),(R Z4933 u84 84),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u94 Z1546 94),(R Z5983 u68 68),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2803,Z6901,Z2803,Z2803⟩,Z3800⟩,⟨⟨(R u79 Z788 79),(R Z5145 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1977,(R Z6158 u116 116),Z1977,Z1977⟩,⟨(R u63 Z3025 63),(R Z7109 u99 99),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4176⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4542 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1114 88),Z5388,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u46 (R u42 Z2353 42) 46),(R (R Z6535 u98 98) u99 99),(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨(R u63 Z3269 63),Z7422,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4760,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,(R Z5744 u96 96),Z1375,Z1375⟩,⟨(R u49 Z2597 49),(R (R Z6745 u68 68) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3589⟩,⟨⟨Z671,(R Z4980 u96 96),Z671,Z671⟩,⟨(R (R Z1630 u24 24) u30 30),Z6034,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u127 Z2852 127),(R Z6937 u99 99),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3863⟩,⟨⟨Z885,(R (R Z5197 u84 84) u96 96),Z885,Z885⟩,⟨(R u104 Z2070 104),(R Z6194 u98 98),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3093,Z7151,Z3093,Z3093⟩,(R Z4240 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4352,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R (R Z5260 u84 84) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2135,Z6248,Z2135,Z2135⟩,⟨(R u127 Z3153 127),Z7215,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z273,Z4632,Z273,Z273⟩,⟨(R u88 Z1212 88),(R (R Z5540 u90 90) u96 96),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6580 u99 99),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3351,(R (R Z7643 u98 98) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4824 u90 90),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1405,Z5823,Z1405,Z1405⟩,⟨(R u113 Z2732 113),(R Z6791 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3649⟩,⟨⟨(R u15 Z737 15),Z5051,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1887,Z6079,Z1887,Z1887⟩,⟨(R u113 Z2940 113),Z7041,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4418 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,(R Z5303 u84 84),Z1025,Z1025⟩,⟨(R u108 Z2225 108),(R Z6311 u98 98),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u94 Z3221 94),(R Z7264 u99 99),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z309 15),Z4714,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1254,(R Z5583 u90 90),Z1254,Z1254⟩,⟨(R u113 Z2527 113),Z6666,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3437,(R Z7758 u98 98),Z3437,Z3437⟩⟩,⟨⟨Z565,Z4905,Z565,Z565⟩,⟨(R Z1468 u30 30),Z5951,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2773,(R (R Z6882 u68 68) u116 116),Z2773,Z2773⟩,Z3761⟩,⟨⟨(R u15 Z759 15),Z5085,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1931,Z6120,Z1931,Z1931⟩,⟨(R u42 Z2984 42),Z7070,(R u42 Z2984 42),(R u42 Z2984 42)⟩,Z4108⟩⟩,⟨⟨⟨Z152,Z4500,Z152,Z152⟩,⟨Z1095,(R Z5339 u90 90),Z1095,Z1095⟩,⟨Z2339,Z6444,Z2339,Z2339⟩,⟨(R u127 Z3253 127),Z7341,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4743,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1304,(R Z5721 u96 96),Z1304,Z1304⟩,⟨(R u49 Z2545 49),(R Z6716 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3524⟩,⟨⟨(R u15 Z630 15),(R Z4938 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R u94 (R Z1552 u90 90) 94) u96 96),(R (R Z5994 u68 68) u99 99),(R (R u94 (R Z1552 u90 90) 94) u96 96),(R (R u94 (R Z1552 u90 90) 94) u96 96)⟩,⟨(R u63 Z2808 63),(R Z6908 u99 99),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3817⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5159,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2007 104),Z6163,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3049 127),Z7116,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4194 u84 84)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4552 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1118 88),Z5412,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u46 Z2357 46),(R Z6540 u98 98),(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u63 Z3273 63),Z7433,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4770 u84 84) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,(R Z5748 u96 96),Z1388,Z1388⟩,⟨(R u113 Z2635 113),(R Z6749 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3614⟩,⟨⟨(R Z692 u30 30),Z4993,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6040,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2870,(R Z6972 u98 98),Z2870,Z2870⟩,Z3874⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5206 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6200 u99 99),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R Z3097 u44 44),(R Z7171 u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4270 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4298,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,(R (R Z5231 u84 84) u90 90),Z922,Z922⟩,⟨(R u42 Z2084 42),(R Z6222 u116 116),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3110,(R Z7178 u98 98),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z238 65),Z4602,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),Z5477,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u46 Z2362 46),(R (R Z6559 u98 98) u116 116),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u127 Z3295 127),Z7488,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z465,(R Z4783 u84 84),Z465,Z465⟩,⟨Z1394,Z5790,Z1394,Z1394⟩,⟨(R Z2670 u36 36),(R Z6762 u68 68),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3619⟩,⟨⟨(R u94 Z709 94),(R Z5009 u96 96),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1735 u36 36),Z6054,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6981,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4366,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z978,(R Z5277 u84 84),Z978,Z978⟩,⟨(R u42 Z2145 42),Z6270,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3165 127),Z7226,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z291,Z4676,Z291,Z291⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5557 u90 90),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6599 u99 99),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3372,(R Z7651 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z518 15),(R Z4856 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1410,Z5833,Z1410,Z1410⟩,⟨(R u113 Z2744 113),(R (R Z6826 u68 68) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3680⟩,⟨⟨(R u79 Z744 79),(R (R Z5059 u84 84) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1899,Z6095,Z1899,Z1899⟩,⟨(R u113 Z2953 113),Z7051,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4438,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1063,(R Z5311 u84 84),Z1063,Z1063⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6344,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3237 63),Z7292,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4724,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1285 u90 90),(R Z5599 u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2533 113),Z6672,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3467,(R Z7841 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R Z590 u44 44),Z4918,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 Z1480 94),(R Z5962 u68 68),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2793,Z6888,Z2793,Z2793⟩,Z3767⟩,⟨⟨(R u15 Z764 15),(R Z5112 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u46 Z1942 46),(R Z6134 u99 99),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7097 u98 98),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z4138⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4522 u96 96),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u94 Z1107 94),(R Z5367 u96 96),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z2344 u110 110),(R Z6460 u99 99),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3259 127),(R Z7374 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4749,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1343,(R Z5728 u96 96),Z1343,Z1343⟩,⟨(R u49 Z2550 49),(R Z6729 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3543⟩,⟨⟨(R u79 Z648 79),(R Z4966 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6019 u68 68) u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2834 127),Z6917,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3830⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5166,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2060 104),Z6168,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u127 Z3061 127),(R (R Z7134 u98 98) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4217 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4318,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,(R (R Z5236 u84 84) u96 96),Z940,Z940⟩,⟨Z2109,Z6230,Z2109,Z2109⟩,⟨Z3124,Z7187,Z3124,Z3124⟩⟩,⟨⟨Z261,Z4608,Z261,Z261⟩,⟨(R u88 Z1159 88),(R Z5519 u90 90),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u46 (R u42 Z2366 42) 46),(R Z6564 u98 98),(R u46 (R u42 Z2366 42) 46),(R u46 (R u42 Z2366 42) 46)⟩,⟨Z3319,(R Z7595 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u42 Z478 42),Z4795,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1398,Z5806,Z1398,Z1398⟩,⟨(R u49 Z2705 49),(R (R Z6769 u68 68) u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3635⟩,⟨⟨(R u15 Z726 15),Z5024,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1788 u36 36),(R Z6063 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2920 49),(R Z7007 u99 99),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3939⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4386 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z985,(R Z5282 u84 84),Z985,Z985⟩,⟨(R u46 (R u42 Z2155 42) 46),Z6286,(R u46 (R u42 Z2155 42) 46),(R u46 (R u42 Z2155 42) 46)⟩,⟨(R u46 Z3194 46),Z7237,(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨Z296,Z4696,Z296,Z296⟩,⟨Z1235,(R Z5564 u90 90),Z1235,Z1235⟩,⟨(R u49 Z2509 49),(R Z6618 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3392,Z7677,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z543 79),Z4874,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1414,Z5865,Z1414,Z1414⟩,⟨Z2755,(R (R Z6842 u68 68) u98 98),Z2755,Z2755⟩,Z3699⟩,⟨⟨(R u79 Z748 79),(R Z5069 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1919,Z6102,Z1919,Z1919⟩,⟨Z2965,Z7056,Z2965,Z2965⟩,(R Z4066 u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4458,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1072,Z5315,Z1072,Z1072⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6411 u98 98),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u63 Z3244 63),Z7306,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z353,(R Z4734 u84 84),Z353,Z353⟩,⟨Z1291,Z5621,Z1291,Z1291⟩,⟨(R u113 Z2537 113),(R Z6708 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3495⟩,⟨⟨(R u108 Z601 108),(R Z4924 u84 84),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u94 Z1534 94),(R Z5970 u68 68),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2800,(R Z6898 u116 116),Z2800,Z2800⟩,Z3793⟩,⟨⟨(R u15 Z768 15),(R Z5140 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z1954 104),Z6146,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3018,Z7105,Z3018,Z3018⟩,Z4154⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4537 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 Z1111 94),(R Z5372 u96 96),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u46 Z2350 46),Z6486,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u63 Z3266 63),(R Z7395 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4754 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1369,(R Z5739 u96 96),Z1369,Z1369⟩,⟨(R u113 Z2576 113),(R Z6736 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3572⟩,⟨⟨(R u79 Z659 79),(R Z4976 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6027 u68 68),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u127 Z2847 127),Z6931,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3858⟩,⟨⟨Z875,(R (R Z5194 u84 84) u90 90),Z875,Z875⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6182,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z3071,(R Z7144 u99 99),Z3071,Z3071⟩,(R Z4237 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4336,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),(R Z5249 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2131 u106 106),Z6242,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3140 63),(R Z7193 u99 99),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z270,Z4616,Z270,Z270⟩,⟨Z1168,(R (R Z5537 u90 90) u96 96),Z1168,Z1168⟩,⟨Z2401,(R Z6570 u99 99),Z2401,Z2401⟩,⟨Z3325,Z7622,Z3325,Z3325⟩⟩,⟨⟨(R Z506 u90 90),(R Z4818 u90 90),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1402,Z5812,Z1402,Z1402⟩,⟨(R u49 Z2719 49),(R Z6781 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3644⟩,⟨⟨(R u15 Z731 15),Z5028,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1873,(R Z6068 u99 99),Z1873,Z1873⟩,⟨(R u49 Z2929 49),Z7037,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4407 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z992 u24 24),(R Z5291 u84 84),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z2214 u44 44),Z6298,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3214,(R Z7255 u98 98),Z3214,Z3214⟩⟩,⟨⟨Z300,Z4708,Z300,Z300⟩,⟨Z1242,(R Z5577 u90 90),Z1242,Z1242⟩,⟨(R u49 Z2524 49),Z6627,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,(R (R Z7745 u98 98) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z555 79),Z4890,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5882,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2767,(R Z6861 u68 68),Z2767,Z2767⟩,Z3756⟩,⟨⟨(R u79 Z752 79),(R Z5077 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1924,Z6110,Z1924,Z1924⟩,⟨(R u42 Z2977 42),Z7066,(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z4088⟩⟩,⟨⟨⟨Z146,Z4480,Z146,Z146⟩,⟨Z1082,(R Z5331 u90 90),Z1082,Z1082⟩,⟨Z2295,Z6428,Z2295,Z2295⟩,⟨(R u127 Z3250 127),(R Z7333 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4739,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1298,(R Z5717 u96 96),Z1298,Z1298⟩,⟨(R u49 Z2542 49),(R Z6713 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3505⟩,⟨⟨(R Z612 u68 68),(R Z4934 u84 84),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R (R u94 (R Z1547 u90 90) 94) u96 96),(R (R Z5990 u68 68) u98 98),(R (R u94 (R Z1547 u90 90) 94) u96 96),(R (R u94 (R Z1547 u90 90) 94) u96 96)⟩,⟨Z2804,Z6904,Z2804,Z2804⟩,Z3810⟩,⟨⟨(R u79 Z789 79),(R Z5146 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2001 u40 40),(R Z6159 u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3030 63),Z7110,(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z4178⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4544 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1115 88),Z5393,(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R u46 (R u42 Z2354 42) 46),(R (R Z6536 u98 98) u99 99),(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,⟨(R u63 Z3270 63),(R Z7424 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4764,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,(R Z5745 u96 96),Z1376,Z1376⟩,⟨(R u49 Z2598 49),(R Z6746 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3591⟩,⟨⟨Z676,Z4982,Z676,Z676⟩,⟨Z1659,Z6035,Z1659,Z1659⟩,⟨Z2855,(R Z6943 u116 116),Z2855,Z2855⟩,Z3864⟩,⟨⟨Z887,(R Z5199 u84 84),Z887,Z887⟩,⟨(R u104 Z2071 104),(R Z6195 u98 98),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R Z3094 u44 44),(R Z7160 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4242 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4354,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,(R (R Z5264 u84 84) u96 96),Z969,Z969⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z6254 u98 98),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u127 Z3154 127),(R Z7217 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z281,Z4634,Z281,Z281⟩,⟨(R u88 Z1218 88),(R (R Z5541 u90 90) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6591 u99 99) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3352,(R Z7644 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4825 u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1406,Z5824,Z1406,Z1406⟩,⟨(R u113 Z2733 113),(R Z6817 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3651⟩,⟨⟨(R u15 Z739 15),Z5052,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1892,(R Z6090 u116 116),Z1892,Z1892⟩,⟨(R u113 Z2943 113),(R Z7043 u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4422,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1037,(R Z5307 u84 84),Z1037,Z1037⟩,⟨Z2231,(R Z6312 u98 98),Z2231,Z2231⟩,⟨(R Z3224 u110 110),Z7270,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z320 15),Z4716,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1259,(R Z5584 u90 90),Z1259,Z1259⟩,⟨(R u113 Z2528 113),Z6667,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,(R (R Z7766 u98 98) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z579,(R Z4907 u90 90),Z579,Z579⟩,⟨(R Z1470 u30 30),(R Z5954 u68 68),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2774,(R Z6883 u68 68),Z2774,Z2774⟩,Z3762⟩,⟨⟨(R u15 Z760 15),(R (R Z5104 u90 90) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u46 Z1932 46),Z6122,(R u46 Z1932 46),(R u46 Z1932 46)⟩,⟨Z2992,(R Z7072 u98 98),Z2992,Z2992⟩,Z4110⟩⟩,⟨⟨⟨Z153,Z4502,Z153,Z153⟩,⟨(R u88 Z1103 88),Z5340,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2340,Z6445,Z2340,Z2340⟩,⟨(R u127 Z3254 127),Z7342,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4745,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1308,(R Z5722 u96 96),Z1308,Z1308⟩,⟨(R u49 Z2546 49),(R Z6719 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3525⟩,⟨⟨(R u15 Z634 15),(R Z4941 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1553,(R Z5998 u68 68),Z1553,Z1553⟩,⟨(R u63 Z2811 63),Z6909,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5160,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2013 104),Z6164,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3050 127),Z7117,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4200 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4590,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 Z1119 94),Z5413,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u46 Z2358 46),(R Z6546 u98 98),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u63 Z3274 63),(R Z7451 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4773 u84 84) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1389,(R Z5749 u96 96),Z1389,Z1389⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6751 u68 68),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3615⟩,⟨⟨Z702,(R Z5003 u96 96),Z702,Z702⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6042,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6973 u99 99),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3875⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5222 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6202,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u108 Z3100 108),Z7172,(R u108 Z3100 108),(R u108 Z3100 108)⟩,(R Z4272 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23544 ok23544)
