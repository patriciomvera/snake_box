import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s37563 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195229) (lf 7969840191345168711688) (lf 57349)) (node (lf 2214830105) (lf 783705503086870544) (lf 8560235113882099269700) (lf 2214830105)) (node (lf 1614019) (lf 1080956277062533160) (lf 1614019) (lf 1614019)) (node (lf 16175145129) (lf 972882532805312532) (lf 16175145129) (lf 16175145129))) (node (node (lf 2751668233) (lf 1008895936393117712) (lf 8707754992490189996044) (lf 2751668233)) (node (lf 31338833158153) (lf 1080943082922999824) (lf 31338833158153) (lf 31338833158153)) (node (lf 1941725) (lf 8264979110216524578862) (lf 1941725) (lf 1941725)) (node (lf 2023607) (lf 860290894329774122) (lf 2023607) (lf 2023607))) (node (node (lf 1187857) (lf 1080956280485314600) (lf 8707854076080038838292) (lf 1187857)) (node (lf 7583686697) (lf 1080969471201902616) (lf 7583686697) (lf 7583686697)) (node (lf 65426781003847) (lf 963875881695756352) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105585) (lf 1004418178778546244) (lf 2105585) (lf 2105585))) (node (node (lf 1946378251) (lf 927848738104918074) (lf 7453331375972059414570) (lf 1946378251)) (node (lf 12953526441) (lf 7896071240443822080028) (lf 12953526441) (lf 12953526441)) (node (lf 123709890977949) (lf 972852292678778888) (lf 123709890977949) (lf 123709890977949)) (node (lf 3359031) (lf 1044957723861254236) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335431) (lf 3260777) (lf 8707754990291166740488) (lf 1335431)) (node (lf 1008911880453062800) (lf 7084252365015470014480) (lf 8707854103567829532742) (lf 1008911880453062800)) (node (lf 98531217821735768159698950) (lf 1008901985586118702) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772246187) (lf 122607492284452) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 113262784528408) (lf 1044916484390027284) (lf 9597722763)) (node (lf 127555698237576) (lf 1008892084880637976) (lf 127555698237576) (lf 127555698237576)) (node (lf 16040714439) (lf 7084387493895012302902) (lf 16040714439) (lf 16040714439)) (node (lf 17248886969) (lf 882803389875388466) (lf 17248886969) (lf 17248886969))) (node (node (lf 5570453523) (lf 13087637588) (lf 945857082320945188) (lf 5570453523)) (node (lf 12282388627) (lf 117656066375704) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 1008919574550937678) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195149) (lf 945864786217418822) (lf 3195149) (lf 3195149))) (node (node (lf 51129237020685) (lf 981891934036115520) (lf 7231970454783723536440) (lf 51129237020685)) (node (lf 138001260044443) (lf 981870488995971100) (lf 138001260044443) (lf 138001260044443)) (node (lf 106390194929471084095537184) (lf 860285394758287372) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3506497) (lf 8707493781512778776584) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 3375485) (lf 8559955859918876213260) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 837764098355052560) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973254153) (lf 105564659679296) (lf 5973254153) (lf 5973254153)) (node (lf 7449960527) (lf 118760074313764) (lf 7449960527) (lf 7449960527))) (node (node (lf 1206980094371930116) (lf 878301993364799516) (lf 8117396136133673811988) (lf 1206980094371930116)) (node (lf 129204361715851) (lf 102266124582936) (lf 129204361715851) (lf 129204361715851)) (node (lf 50033618231379) (lf 8855401025763917086774) (lf 50033618231379) (lf 50033618231379)) (node (lf 114852675792889672121417788) (lf 891817741928415288) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10182728842672787832836) (lf 927848737299611694) (lf 1044946171204288548) (lf 10182728842672787832836)) (node (lf 65424767508531) (lf 8855193845887406506012) (lf 65424767508531) (lf 65424767508531)) (node (lf 1794139) (lf 1008926171620704346) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 1004418179181199434) (lf 3391773) (lf 3391773))) (node (node (lf 121508719730829) (lf 1008919579315667022) (lf 8707773031077955321912) (lf 121508719730829)) (node (lf 12685107373) (lf 7600842277067709333544) (lf 12685107373) (lf 12685107373)) (node (lf 1925351) (lf 972854491702034444) (lf 1925351) (lf 1925351)) (node (lf 3162443) (lf 972852292208590856) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9597689991) (lf 94568939913232) (lf 7231952416195958210572) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 6863008529720864587792) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772246155) (lf 1080981569856733270) (lf 15772246155) (lf 15772246155)) (node (lf 8657969261) (lf 882796792805621798) (lf 8657969261) (lf 8657969261))) (node (node (lf 6346382602072256233604) (lf 94569275613224) (lf 8560172037099036901396) (lf 6346382602072256233604)) (node (lf 1433647) (lf 95665833492504) (lf 1433647) (lf 1433647)) (node (lf 51133264076883) (lf 8265105217603160948794) (lf 51133264076883) (lf 51133264076883)) (node (lf 2056431) (lf 1004418178241675324) (lf 2056431) (lf 2056431))) (node (node (lf 12282159239) (lf 927841589735833654) (lf 7231970444888118886438) (lf 12282159239)) (node (lf 35737953558569) (lf 783712102706954268) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029609626) (lf 860288693024784392) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211559) (lf 1044950575089516626) (lf 3211559) (lf 3211559))) (node (node (lf 1319067) (lf 1080981571400237142) (lf 8560181066288524214332) (lf 1319067)) (node (lf 1564847) (lf 8264979106917989695528) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 860285395295158292) (lf 16040927463) (lf 16040927463)) (node (lf 3342675) (lf 7231925392399170682888) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 548869) (lf 3318163) (lf 7305793433487435923464) (lf 548869)) (node (lf 2214797329) (lf 927820693310210064) (lf 8707836088069808390212) (lf 2214797329)) (node (lf 1613893) (lf 8265123222106065813544) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 990873288258060308) (lf 7315742763) (lf 7315742763))) (node (node (lf 756683911430455428) (lf 89619862355984) (lf 8707836057283482812428) (lf 756683911430455428)) (node (lf 7046897705) (lf 8265123208911926280208) (lf 7046897705) (lf 7046897705)) (node (lf 14832672909) (lf 7896071250339426730030) (lf 14832672909) (lf 14832672909)) (node (lf 2023657) (lf 891817740988891178) (lf 2023657) (lf 2023657))) (node (node (lf 79724190736521) (lf 107214062059566) (lf 882796790993436708) (lf 79724190736521)) (node (lf 4362412049) (lf 981897974504865816) (lf 4362412049) (lf 4362412049)) (node (lf 103367511432038939215151126) (lf 1008911877969543232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248821441) (lf 990899682979577924) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537361555) (lf 963877535123947578) (lf 8560172049193664806954) (lf 10537361555)) (node (lf 67623924949035) (lf 7896134290838605381660) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826911) (lf 1044940126038065160) (lf 1826911) (lf 1826911)) (node (lf 3178809) (lf 1062977068226936936) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597579) (lf 3309933) (lf 8117513223126915891208) (lf 1597579)) (node (lf 417827) (lf 702640715028725776) (lf 8560262138778398425162) (lf 417827)) (node (lf 1035945575865442498) (lf 864791195556511798) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1639371844329750628) (lf 107764957872164) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 11476787339) (lf 119859854393368) (lf 8560036929110215540756) (lf 11476787339)) (node (lf 10994520702000933650442) (lf 783718697226534936) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1843407) (lf 864791189650931766) (lf 1843407) (lf 1843407)) (node (lf 8389615731) (lf 972882534818578482) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161191059) (lf 119859855065178) (lf 972880879511109668) (lf 14161191059)) (node (lf 1515699) (lf 1080987063388209176) (lf 1515699) (lf 1515699)) (node (lf 5973401685) (lf 117656066375764) (lf 5973401685) (lf 5973401685)) (node (lf 3326221) (lf 972886377539240006) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736280084) (lf 1080971125838446656) (lf 8560136028093227171896) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 783720904437121064) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248821469) (lf 860290892316508172) (lf 17248821469) (lf 17248821469)) (node (lf 3227973) (lf 7231790284410349322248) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 891789696731217932) (lf 10000343173)) (node (lf 100617059377319) (lf 1080958478233501712) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 1080969475228827712) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 120952655151140) (lf 16175194319) (lf 16175194319))) (node (node (lf 95118293049483) (lf 927831143905607708) (lf 7305757411287486660628) (lf 95118293049483)) (node (lf 8633913990596238000266) (lf 117659287601176) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033618214931) (lf 7600923351756606799930) (lf 50033618214931) (lf 50033618214931)) (node (lf 1056863) (lf 990896933730746424) (lf 1056863) (lf 1056863))) (node (node (lf 10182981046451145187332) (lf 981880387217866798) (lf 990910671452045348) (lf 10182981046451145187332)) (node (lf 93696104730989123407757334) (lf 837764099160358940) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 127558314950719) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3408159) (lf 990902975072010314) (lf 3408159) (lf 3408159))) (node (node (lf 8117414157133615939724) (lf 117653516222531) (lf 8560262128882793775160) (lf 8117414157133615939724)) (node (lf 12953559197) (lf 8855220874082240544808) (lf 12953559197) (lf 12953559197)) (node (lf 1925283) (lf 1004423672578670604) (lf 1925283) (lf 1925283)) (node (lf 3293515) (lf 6936723444023752441864) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208351879) (lf 819744752043212816) (lf 8707691942095406694412) (lf 11208351879)) (node (lf 31338833174565) (lf 819734305340571664) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663173) (lf 1080987067414872160) (lf 1663173) (lf 1663173)) (node (lf 16175194349) (lf 1004413778718703654) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301723147) (lf 819747502097350696) (lf 8560181044298291658772) (lf 5301723147)) (node (lf 7449468967) (lf 963870381587218456) (lf 7449468967) (lf 7449468967)) (node (lf 51132995624981) (lf 927847081992372288) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023647) (lf 990896933999181884) (lf 2023647) (lf 2023647))) (node (node (lf 31337759301653) (lf 963877534855512118) (lf 7305793449980110340134) (lf 31337759301653)) (node (lf 1405158271937331240) (lf 6863008536317934354460) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 68725987057755) (lf 882810539452432392) (lf 68725987057755) (lf 68725987057755)) (node (lf 3195179) (lf 1062972121699680338) (lf 3195179) (lf 3195179))) (node (node (lf 1826977) (lf 1008926176385433690) (lf 8560262131081817030716) (lf 1826977)) (node (lf 8657575993) (lf 864783493069537320) (lf 8657575993) (lf 8657575993)) (node (lf 16040911047) (lf 1004406080929234964) (lf 16040911047) (lf 16040911047)) (node (lf 3408215) (lf 7231952413996934955016) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 8117450172732132589576) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 1008885487810838544) (lf 7969903275824812474438) (lf 6509830161)) (node (lf 13222035588) (lf 1080956277868068904) (lf 13222035588) (lf 13222035588)) (node (lf 16040960235) (lf 1044957719029415956) (lf 16040960235) (lf 16040960235))) (node (node (lf 92368641532038) (lf 11544059928) (lf 747678904554389524) (lf 92368641532038)) (node (lf 128105521160359) (lf 94568469200920) (lf 128105521160359) (lf 128105521160359)) (node (lf 1695823) (lf 1008901980485746734) (lf 1695823) (lf 1695823)) (node (lf 16577798329) (lf 990896932791222314) (lf 16577798329) (lf 16577798329))) (node (node (lf 9731940489) (lf 107214867365946) (lf 1062940778772611108) (lf 9731940489)) (node (lf 1369129474180055056) (lf 117653516222488) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 135804250415315) (lf 1008919572671791182) (lf 135804250415315) (lf 135804250415315)) (node (lf 3227907) (lf 1044942872669577284) (lf 3227907) (lf 3227907))) (node (node (lf 12550627475) (lf 1080966176089964602) (lf 7969903260431649685546) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 981870486714220572) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 1062924286098661384) (lf 778319) (lf 778319)) (node (lf 3391803) (lf 630578717038575624) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3441009) (lf 8560280116893024223240) (lf 1089541)) (node (lf 1315073083908046852) (lf 6862945479326081286160) (lf 8560280157574954451026) (lf 1315073083908046852)) (node (lf 8486466157489704943750) (lf 100067101868086) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177963) (lf 108858027065380) (lf 16175177963) (lf 16175177963))) (node (node (lf 7453250302387237781643) (lf 131954482479128) (lf 7453250299084138692628) (lf 7453250302387237781643)) (node (lf 102816082665643) (lf 927833887449874456) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101190289) (lf 927841584434233398) (lf 15101190289) (lf 15101190289)) (node (lf 16846250203) (lf 1044940128856637490) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 131954482970736) (lf 972885277557686308) (lf 14161240211)) (node (lf 12685090965) (lf 6420223628153316507676) (lf 12685090965) (lf 12685090965)) (node (lf 5973401625) (lf 1080987063388209236) (lf 5973401625) (lf 5973401625)) (node (lf 3293461) (lf 1004423676470984774) (lf 3293461) (lf 3293461))) (node (node (lf 86322065875085) (lf 107215269625920) (lf 7969876246530466807864) (lf 86322065875085)) (node (lf 68723839311931) (lf 94569274966056) (lf 68723839311931) (lf 68723839311931)) (node (lf 843877) (lf 891817738975625228) (lf 843877) (lf 843877)) (node (lf 3162439) (lf 8117233999950018412552) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 6789149493632830849036) (lf 13221666949)) (node (lf 127005875314855) (lf 7084333429808762830864) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175328513094792527882) (lf 1008919577772163150) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911055) (lf 129755190755364) (lf 16040911055) (lf 16040911055))) (node (node (lf 95117487743109) (lf 963859940924637212) (lf 8117414150532183326740) (lf 95117487743109)) (node (lf 130303739125901) (lf 819750793317302296) (lf 130303739125901) (lf 130303739125901)) (node (lf 102158438020455122562727954) (lf 8855301948771138011194) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 909407) (lf 1044957721445335096) (lf 909407) (lf 909407))) (node (node (lf 1237015) (lf 1080959579020197934) (lf 1062977062656868388) (lf 1237015)) (node (lf 135801968418983) (lf 963864888726962204) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139035) (lf 860268901815189512) (lf 138003542139035) (lf 138003542139035)) (node (lf 3522847) (lf 1044957722653294666) (lf 3522847) (lf 3522847))) (node (node (lf 270359) (lf 123158389325908) (lf 8707908139066776682552) (lf 270359)) (node (lf 1564735) (lf 7600878305864728363048) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 1062954524816015372) (lf 7047258149) (lf 7047258149)) (node (lf 3440975) (lf 8707610875103090622472) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13356032135) (lf 864780748316999696) (lf 7305793435686459179020) (lf 13356032135)) (node (lf 2751782921) (lf 864770298930003984) (lf 2751782921) (lf 2751782921)) (node (lf 14832722117) (lf 7084369475098456277038) (lf 14832722117) (lf 14832722117)) (node (lf 1153054011731837160) (lf 1004421475300212774) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956871) (lf 878307491728326696) (lf 7969939277134040809492) (lf 9731956871)) (node (lf 131403384971431) (lf 864793387331960856) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972254741) (lf 8855365002464456196160) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445859000902036996286) (lf 891820491177246788) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 48932092846089) (lf 1008913531129298998) (lf 8560199068592405823526) (lf 48932092846089)) (node (lf 12416639145) (lf 819740902410338332) (lf 12416639145) (lf 12416639145)) (node (lf 68725718605853) (lf 891787499385962504) (lf 68725718605853) (lf 68725718605853)) (node (lf 3359023) (lf 1044953873624399960) (lf 3359023) (lf 3359023))) (node (node (lf 1826971) (lf 1080987066810892384) (lf 7969885260326791331908) (lf 1826971)) (node (lf 9445602264933595545760) (lf 864783495753891880) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15503777959) (lf 891817739512496148) (lf 15503777959) (lf 15503777959)) (node (lf 3539287) (lf 7969822176946659196936) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 7748524298456525225992) (lf 1335429)) (node (lf 15100813469) (lf 774704907478597648) (lf 8117540278809540624454) (lf 15100813469)) (node (lf 5302181895) (lf 927837192293302318) (lf 5302181895) (lf 5302181895)) (node (lf 16040943819) (lf 105014500835364) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 107214597963800) (lf 891794094777729044) (lf 2885787659)) (node (lf 127555698237606) (lf 927827290380009496) (lf 127555698237606) (lf 127555698237606)) (node (lf 12322920488879339945998) (lf 8855401021365870575662) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1908953) (lf 1062954526829281322) (lf 1908953) (lf 1908953))) (node (node (lf 1204243) (lf 107215270019136) (lf 972875381952888868) (lf 1204243)) (node (lf 11289920815357227327522) (lf 8322187288) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 135804116164807) (lf 8265123242996786741326) (lf 135804116164807) (lf 135804116164807)) (node (lf 3211529) (lf 1062972120760156228) (lf 3211529) (lf 3211529))) (node (node (lf 14698373275) (lf 927848738507571264) (lf 8560280135584721895466) (lf 14698373275)) (node (lf 103916399583387) (lf 8043744272225569259548) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 76972189581324) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 7305541231908302716936) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 6789068428839538032652) (lf 4630585349)) (node (lf 1315106069256880132) (lf 8855193839290336739344) (lf 8707908156658962727000) (lf 1315106069256880132)) (node (lf 7047159879) (lf 1008908582655885370) (lf 7047159879) (lf 7047159879)) (node (lf 131957302050988) (lf 122609103093796) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 9887580933094851559428) (lf 94568940011548) (lf 7305739396888977145876) (lf 9887580933094851559428)) (node (lf 129205167038635) (lf 1080956277062172696) (lf 129205167038635) (lf 129205167038635)) (node (lf 1974417) (lf 963870381587464246) (lf 1974417) (lf 1974417)) (node (lf 68726792364093) (lf 846777891391242296) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 46730922074131) (lf 878301994572759086) (lf 972886377069330468) (lf 46730922074131)) (node (lf 103366442500244) (lf 7600815248872875294748) (lf 103366442500244) (lf 103366442500244)) (node (lf 6510288921) (lf 981902374833176662) (lf 6510288921) (lf 6510288921)) (node (lf 3473689) (lf 1062958376529264710) (lf 3473689) (lf 3473689))) (node (node (lf 121506840682645) (lf 963883583041880142) (lf 7969885253729721565240) (lf 121506840682645)) (node (lf 1423205656265465914) (lf 94569275293736) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 876647) (lf 909804096918732812) (lf 876647) (lf 876647)) (node (lf 3342663) (lf 828737101985251336) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764803079) (lf 734172510832263184) (lf 7453250294686092181516) (lf 4764803079)) (node (lf 127005875298439) (lf 8043564121643404345360) (lf 127005875298439) (lf 127005875298439)) (node (lf 15772278987) (lf 123156845822036) (lf 15772278987) (lf 15772278987)) (node (lf 1974385) (lf 860285396503117862) (lf 1974385) (lf 1974385))) (node (node (lf 95118293049477) (lf 1008913529384468508) (lf 7453367392674450538516) (lf 95118293049477)) (node (lf 129753983303820) (lf 95663149137944) (lf 129753983303820) (lf 129753983303820)) (node (lf 981902380672499858) (lf 927843786141843514) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2105583) (lf 1004410481660166204) (lf 2105583) (lf 2105583))) (node (node (lf 5838675991) (lf 837769597188259894) (lf 7231952430489609371686) (lf 5838675991)) (node (lf 9076653869361651925142) (lf 94568469987356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407790235) (lf 74773166325768) (lf 138003407790235) (lf 138003407790235)) (node (lf 3260709) (lf 972892981051457618) (lf 3260709) (lf 3260709))) (node (node (lf 221199) (lf 981902377450422358) (lf 8560172059089269456956) (lf 221199)) (node (lf 516143) (lf 8855256902879259574312) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 122605478903828) (lf 1892455) (lf 1892455)) (node (lf 3162451) (lf 7305676339897124077576) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1677795333) (lf 107212048072720) (lf 8560172032700990390284) (lf 1677795333)) (node (lf 57727112241161) (lf 864770301614358544) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906463885) (lf 8855256906177794457646) (lf 15906463885) (lf 15906463885)) (node (lf 2023543) (lf 1044926379995160614) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 981877088682983464) (lf 8117540251321749930004) (lf 13892706443)) (node (lf 1071961176664227982) (lf 102262903357464) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544200349672429617172) (lf 1080969471202066496) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 8658067521) (lf 909834883244310596) (lf 8658067521) (lf 8658067521))) (node (node (lf 84628054252200188107210760) (lf 107214598537270) (lf 7231952432688632627242) (lf 84628054252200188107210760)) (node (lf 12416639145) (lf 8264979100320919928860) (lf 12416639145) (lf 12416639145)) (node (lf 68725718556701) (lf 1004413776705437704) (lf 68725718556701) (lf 68725718556701)) (node (lf 3162419) (lf 1062968266563772504) (lf 3162419) (lf 3162419))) (node (node (lf 1564815) (lf 131954482577520) (lf 7969903274725300846660) (lf 1564815)) (node (lf 565315) (lf 8265069178910537269288) (lf 565315) (lf 565315)) (node (lf 7584161833) (lf 1004413777510744084) (lf 7584161833) (lf 7584161833)) (node (lf 3391835) (lf 7231970428395444469768) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90117) (lf 3277149) (lf 8117414143935113560072) (lf 90117)) (node (lf 2214830097) (lf 819734300642705424) (lf 8707809066472044118084) (lf 2214830097)) (node (lf 1630403) (lf 92367298920488) (lf 1630403) (lf 1630403)) (node (lf 131957033582760) (lf 972858889748545556) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 79790579942186610048679940) (lf 1008913528579162128) (lf 7969939272735994298380) (lf 79790579942186610048679940)) (node (lf 57728185999397) (lf 79173159387152) (lf 57728185999397) (lf 57728185999397)) (node (lf 1810573) (lf 8855274920576303972398) (lf 1810573) (lf 1810573)) (node (lf 16577781975) (lf 882810541734133802) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973581) (lf 1080971124227833896) (lf 8707908119275567382548) (lf 1140973581)) (node (lf 4362461201) (lf 105561438289944) (lf 4362461201) (lf 4362461201)) (node (lf 47834326425623) (lf 8265123235300205346880) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105569) (lf 972885284470063172) (lf 2105569) (lf 2105569))) (node (node (lf 3959660571) (lf 102265520816186) (lf 7305793452179133595690) (lf 3959660571)) (node (lf 1531963) (lf 8265006121918684200988) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 1004421473286946824) (lf 14832853149) (lf 14832853149)) (node (lf 3424567) (lf 1062970471157170268) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3506539) (lf 7969903241739952013320) (lf 1597575)) (node (lf 303139) (lf 702640712344371216) (lf 8707908146763358076998) (lf 303139)) (node (lf 127008023109831) (lf 1080959579624177710) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 105015708942372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 13086916632) (lf 1062930883167944724) (lf 10403029131)) (node (lf 1400875) (lf 1080949679992307736) (lf 1400875) (lf 1400875)) (node (lf 13893165199) (lf 837769591886659638) (lf 13893165199) (lf 13893165199)) (node (lf 15638143161) (lf 891810589130145842) (lf 15638143161) (lf 15638143161))) (node (node (lf 10134659219) (lf 117659288232022) (lf 972878680487821348) (lf 10134659219)) (node (lf 837769598262853778) (lf 1008926169741606936) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798001593970114710) (lf 981902372551442516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244301) (lf 945864779774967878) (lf 3244301) (lf 3244301))) (node (node (lf 51131384569877) (lf 1008911880586788928) (lf 7305757431078695960632) (lf 51131384569877)) (node (lf 7010609527555859234970) (lf 8855446047466539712540) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450695200) (lf 801717705861644300) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522881) (lf 666607514057605128) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3391869) (lf 8707529812508821061644) (lf 4630683653)) (node (lf 88859811120685952419553314) (lf 864785696119324688) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7046995977) (lf 963875884916981824) (lf 7046995977) (lf 7046995977)) (node (lf 7449731119) (lf 118753631862820) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321394720907) (lf 837759151358033948) (lf 8560117993903508357140) (lf 86321394720907)) (node (lf 6862972516324592599178) (lf 105564659515416) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 63228026200147) (lf 8855419040162426601526) (lf 63228026200147) (lf 63228026200147)) (node (lf 14020102025498287898684) (lf 891813887665029176) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 83418980732527781374738436) (lf 95668451049518) (lf 972892974139195428) (lf 83418980732527781374738436)) (node (lf 65424767508519) (lf 756690507627036700) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398278219) (lf 1080983765658763354) (lf 51133398278219) (lf 51133398278219)) (node (lf 3490077) (lf 972888583004946506) (lf 3490077) (lf 3490077))) (node (node (lf 6936696433977169445004) (lf 1080977173353726030) (lf 7969939296925250109496) (lf 6936696433977169445004)) (node (lf 12685107357) (lf 783718699776720936) (lf 12685107357) (lf 12685107357)) (node (lf 1892547) (lf 1004421473555382284) (lf 1892547) (lf 1892547)) (node (lf 3195211) (lf 1044909887320260616) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10134560903) (lf 107213927612432) (lf 7305739392490930634764) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 7084369458605781860368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 1008926174841929818) (lf 129207314800843) (lf 129207314800843)) (node (lf 8657969257) (lf 1004410480183771174) (lf 8657969257) (lf 8657969257))) (node (node (lf 1171471) (lf 107213927809064) (lf 8707745989688981749780) (lf 1171471)) (node (lf 3154468903) (lf 837769590141796376) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369477) (lf 8855446063959214129210) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056415) (lf 972882535489667132) (lf 2056415) (lf 2056415))) (node (node (lf 14429642887) (lf 927848737836482614) (lf 7453331373773036159014) (lf 14429642887)) (node (lf 35737953558553) (lf 8264925057125391384604) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 828737104602660872) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227943) (lf 1044950569250971730) (lf 3227943) (lf 3227943))) (node (node (lf 1319063) (lf 117658683932758) (lf 7969903270327254335548) (lf 1319063)) (node (lf 1581121) (lf 8855274917277769089064) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 860288693830090772) (lf 16577798375) (lf 16577798375)) (node (lf 3391829) (lf 7305712368694143107080) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 90119) (lf 3375457) (lf 7453367386077380771848) (lf 90119)) (node (lf 4362346521) (lf 79170474541072) (lf 8560280149878373056580) (lf 4362346521)) (node (lf 6778691653) (lf 8855419032465845207080) (lf 6778691653) (lf 6778691653)) (node (lf 7449960491) (lf 1004423673115541524) (lf 7449960491) (lf 7449960491))) (node (node (lf 79174032212100) (lf 107212048400400) (lf 8560280119092047478796) (lf 79174032212100)) (node (lf 7046766601) (lf 8855446040869469945872) (lf 7046766601) (lf 7046766601)) (node (lf 15906414733) (lf 8265006131814288850990) (lf 15906414733) (lf 15906414733)) (node (lf 2023641) (lf 891806191083634730) (lf 2023641) (lf 2023641))) (node (node (lf 9731956877) (lf 100067102187574) (lf 909818389160312868) (lf 9731956877)) (node (lf 7583834153) (lf 1008919572671741976) (lf 7583834153) (lf 7583834153)) (node (lf 103367511432038939215052822) (lf 1080969472007602240) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3162371) (lf 990899676537126980) (lf 3162371) (lf 3162371))) (node (node (lf 10537361547) (lf 981886984287633466) (lf 7453376411968333201450) (lf 10537361547)) (node (lf 94902964506261946789871642) (lf 8043708243428550230044) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 794719) (lf 1044909887320743944) (lf 794719) (lf 794719)) (node (lf 3211577) (lf 1062977062656868447) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1335443) (lf 3342701) (lf 8117540244724680163336) (lf 1335443)) (node (lf 1368227) (lf 774711504548462608) (lf 8560280153176907939914) (lf 1368227)) (node (lf 963883583311200390) (lf 100067101540406) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1639378441600868458) (lf 107758515421220) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 11476885643) (lf 123156241842200) (lf 6789167512429386874900) (lf 11476885643)) (node (lf 10994736881380318601250) (lf 819747494782369816) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1974479) (lf 8265006136212335362102) (lf 1974479) (lf 1974479)) (node (lf 8389615707) (lf 1004421476105519154) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 123156846370912) (lf 1044938474622779428) (lf 12013723795)) (node (lf 12685041813) (lf 123153624596504) (lf 12685041813) (lf 12685041813)) (node (lf 48934106603545) (lf 1008926169741606996) (lf 48934106603545) (lf 48934106603545)) (node (lf 3457297) (lf 1004421477447696454) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280076) (lf 105561438289955) (lf 7305793459875714990136) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 819749701456150568) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304993) (lf 882810539720867852) (lf 15101304993) (lf 15101304993)) (node (lf 3260741) (lf 7305577260705321746440) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 972854491231846412) (lf 13221568645)) (node (lf 96218610196615) (lf 94567664680976) (lf 96218610196615) (lf 96218610196615)) (node (lf 58829979607051) (lf 105564660006976) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175194287) (lf 122610311200804) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537246859) (lf 927848736091652124) (lf 7453331363877431509012) (lf 10537246859)) (node (lf 8633913991695749628042) (lf 123156845821976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222141603906) (lf 864793388674187322) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1007727) (lf 990893079467360312) (lf 1007727) (lf 1007727))) (node (node (lf 10537312403) (lf 981891932828155950) (lf 1044953867785797668) (lf 10537312403)) (node (lf 93696104730988573316399126) (lf 864785696924631068) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357895706) (lf 127556167467103) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3440927) (lf 1004423676739420234) (lf 3440927) (lf 3440927))) (node (node (lf 8117414155484147122316) (lf 117660831105108) (lf 8707836081472738623544) (lf 8117414155484147122316)) (node (lf 106115557073053) (lf 783718702461075496) (lf 106115557073053) (lf 106115557073053)) (node (lf 128658297077922) (lf 1044940126306500620) (lf 128658297077922) (lf 128658297077922)) (node (lf 3342667) (lf 7748380183268449107976) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355835527) (lf 878301992559493136) (lf 7231970430594467725324) (lf 13355835527)) (node (lf 22542605918217) (lf 7084387473004291375120) (lf 22542605918217) (lf 22542605918217)) (node (lf 1810635) (lf 123156846051424) (lf 1810635) (lf 1810635)) (node (lf 16175194345) (lf 945860936248999974) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301723143) (lf 878301994170105896) (lf 8707754996888236507156) (lf 5301723143)) (node (lf 61026049810471) (lf 1008906378532012056) (lf 61026049810471) (lf 61026049810471)) (node (lf 46734814781461) (lf 7896134310629814681664) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023615) (lf 990895278490615868) (lf 2023615) (lf 2023615))) (node (node (lf 31337759285257) (lf 981884785264377910) (lf 7969876236634862157862) (lf 31337759285257)) (node (lf 1405154423445192728) (lf 7084369465202851627036) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 53332555816989) (lf 882780300131205128) (lf 53332555816989) (lf 53332555816989)) (node (lf 3244331) (lf 990910678095855704) (lf 3244331) (lf 3244331))) (node (node (lf 1269911) (lf 1080983768276009050) (lf 8560280145480326545468) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 7896071247040891846696) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 882810540257738772) (lf 16040911015) (lf 16040911015)) (node (lf 3424599) (lf 7305739390291907379208) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 8560172030501967134728) (lf 1106053)) (node (lf 6510092321) (lf 1080943082922508304) (lf 8117477228414757322822) (lf 6510092321)) (node (lf 1630279) (lf 819750801236213806) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 1062954525352886292) (lf 16846266603) (lf 16846266603))) (node (node (lf 92368641532036) (lf 13087637528) (lf 828743699055018004) (lf 92368641532036)) (node (lf 128104447402121) (lf 783712100156669976) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197556295) (lf 1080959575597416494) (lf 61028197556295) (lf 61028197556295)) (node (lf 2105577) (lf 990885382885965866) (lf 2105577) (lf 2105577))) (node (node (lf 10805715085) (lf 105564659515427) (lf 846770192460890148) (lf 10805715085)) (node (lf 1369155862459121680) (lf 119852807913496) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 119311441748119) (lf 1080977167783460942) (lf 119311441748119) (lf 119311441748119)) (node (lf 3285391) (lf 1044957722250641476) (lf 3285391) (lf 3285391))) (node (node (lf 14698111123) (lf 1080971125435793466) (lf 8560199070791429079082) (lf 14698111123)) (node (lf 94905178124557991190806554) (lf 1008892084881096732) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843423) (lf 860268902083624972) (lf 1843423) (lf 1843423)) (node (lf 3506491) (lf 6789032397843495747592) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3457393) (lf 8707854069482969071624) (lf 872488965)) (node (lf 1315106069458231330) (lf 7084306408210998558736) (lf 8707854110164899299410) (lf 1315106069458231330)) (node (lf 5973270597) (lf 864793394579767354) (lf 5973270597) (lf 5973270597)) (node (lf 132507057873069) (lf 122608834625572) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1155085) (lf 13087244312) (lf 6936777493816350752788) (lf 1155085)) (node (lf 96218878664843) (lf 92364614205464) (lf 96218878664843) (lf 96218878664843)) (node (lf 16174932113) (lf 8265069186607118663734) (lf 16174932113) (lf 16174932113)) (node (lf 16846250171) (lf 1044932977064927282) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161436819) (lf 11544060028) (lf 990899676335603748) (lf 14161436819)) (node (lf 1548473) (lf 6715371533333206204444) (lf 1548473) (lf 1548473)) (node (lf 6510288981) (lf 123153624596564) (lf 6510288981) (lf 6510288981)) (node (lf 3326229) (lf 1044943978019749958) (lf 3326229) (lf 3326229))) (node (node (lf 121506572230805) (lf 113260637093966) (lf 8560172056890246201400) (lf 121506572230805)) (node (lf 68723570860061) (lf 963864889532268584) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 891789698409218060) (lf 876645) (lf 876645)) (node (lf 3211591) (lf 8559955857719852957704) (lf 3211591) (lf 3211591)))) (node (node (node (lf 882786900221427845) (lf 3506559) (lf 7969741114352389636108) (lf 882786900221427845)) (node (lf 100617059360903) (lf 7600842263873569800208) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519691862294538) (lf 1080977171810222158) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911023) (lf 129749620613156) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293082253) (lf 981874339434151964) (lf 8560136008302017871892) (lf 95118293082253)) (node (lf 130304812884109) (lf 837765192095219736) (lf 130304812884109) (lf 130304812884109)) (node (lf 102158438020456222074355730) (lf 864793391358541882) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 115457138689183988937637950) (lf 1062954527768805432) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1677910035) (lf 1080971124630487086) (lf 6936741474914936373286) (lf 1677910035)) (node (lf 135801968320663) (lf 981879287236476956) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407855819) (lf 666607518017028104) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178789) (lf 1062960575552520266) (lf 3178789) (lf 3178789))) (node (node (lf 270351) (lf 131952334995540) (lf 7305793462074738245692) (lf 270351)) (node (lf 532543) (lf 819747496795750440) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 1062926485121916940) (lf 7315693637) (lf 7315693637)) (node (lf 3457359) (lf 6789167505832317108232) (lf 3457359) (lf 3457359)))) (node (node (node (lf 7305658333200028598407) (lf 878307490117713936) (lf 7453367388276404027404) (lf 7305658333200028598407)) (node (lf 7046766631) (lf 7896071233846752313360) (lf 7046766631) (lf 7046766631)) (node (lf 15906463941) (lf 7600878309163263246382) (lf 15906463941) (lf 15906463941)) (node (lf 7986896979) (lf 990896932522786854) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745239183) (lf 927848736896958504) (lf 8117513229723985657876) (lf 11745239183)) (node (lf 855780147877691534) (lf 963872580610506776) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995510293) (lf 927847084676726848) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105473) (lf 891820484734795844) (lf 2105473) (lf 2105473))) (node (node (lf 84628054144109948558278664) (lf 1080963977066709046) (lf 8560262118987189125158) (lf 84628054144109948558278664)) (node (lf 1515703) (lf 7084387479601361141788) (lf 1515703) (lf 1515703)) (node (lf 68725987057749) (lf 1004411577682149384) (lf 68725987057749) (lf 68725987057749)) (node (lf 3211569) (lf 1044953867785855064) (lf 3211569) (lf 3211569))) (node (node (lf 1237135) (lf 1080987068958376032) (lf 8117459212916736180292) (lf 1237135)) (node (lf 1153027620231151776) (lf 927833887852838952) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9076870068535266164902) (lf 891794096455729172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277145) (lf 8117396129536604045320) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 7969885227341442498568) (lf 1597573)) (node (lf 12953329809) (lf 6420169578360718196752) (lf 8560262136579375169606) (lf 12953329809)) (node (lf 6912925767) (lf 95669055029294) (lf 6912925767) (lf 6912925767)) (node (lf 16040943787) (lf 105014769303588) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 107214866432024) (lf 945837291111481364) (lf 5033271307)) (node (lf 127554691580040) (lf 85767544340504) (lf 127554691580040) (lf 127554691580040)) (node (lf 12322920488879339913230) (lf 8855446057362144362542) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1908921) (lf 860288695843356722) (lf 1908921) (lf 1908921))) (node (node (lf 1543675923) (lf 113261241720910) (lf 846777889042399268) (lf 1543675923)) (node (lf 11289920813158002606098) (lf 981902372551442456) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 118211661586583) (lf 8855419053356566134862) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227913) (lf 909835989198389318) (lf 3227913) (lf 3227913))) (node (node (lf 8043618171440365453450) (lf 107215269298240) (lf 7305793456577180106802) (lf 8043618171440365453450)) (node (lf 138001394393259) (lf 8265105201110486532124) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843297) (lf 860278797688422412) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 7969624018563054534664) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 6936642381429482881036) (lf 1409392645)) (node (lf 1368103) (lf 756683910557270032) (lf 8707908158857985982556) (lf 1368103)) (node (lf 5973270537) (lf 1080966176693944378) (lf 5973270537) (lf 5973270537)) (node (lf 1957999) (lf 115461539381284) (lf 1957999) (lf 1957999))) (node (node (lf 1206973497100812292) (lf 107213927710748) (lf 7453313349478921994260) (lf 1206973497100812292)) (node (lf 129204227498123) (lf 92367298560024) (lf 129204227498123) (lf 129204227498123)) (node (lf 16175079569) (lf 1080963973643927606) (lf 16175079569) (lf 16175079569)) (node (lf 14020102025499227553884) (lf 882810542673657912) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 46731190509587) (lf 837765199141748782) (lf 990900775847247908) (lf 46731190509587)) (node (lf 1499191) (lf 756690504942682140) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438565912) (lf 8855446079352376918102) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3490073) (lf 1062958370959122502) (lf 3490073) (lf 3490073))) (node (node (lf 103914386137229) (lf 981897979403911246) (lf 8117459206319666413624) (lf 103914386137229)) (node (lf 12953559227) (lf 6715398561528040243240) (lf 12953559227) (lf 12953559227)) (node (lf 942183) (lf 945860934504169484) (lf 942183) (lf 942183)) (node (lf 3375433) (lf 846751500763168776) (lf 3375433) (lf 3375433)))) (node (node (node (lf 2617368583) (lf 878287698908119056) (lf 7969759128750899150860) (lf 2617368583)) (node (lf 6715398561535624495238) (lf 8264925050528321617936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13893197963) (lf 131952938975316) (lf 13893197963) (lf 13893197963)) (node (lf 7584211053) (lf 860288695038050342) (lf 7584211053) (lf 7584211053))) (node (node (lf 10537246853) (lf 1080971123422527516) (lf 7748515297854340235284) (lf 10537246853)) (node (lf 1062952877763674252) (lf 963865983540641816) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 117661905731730) (lf 1008908577555513402) (lf 117661905731730) (lf 117661905731730)) (node (lf 2105567) (lf 891816086688284732) (lf 2105567) (lf 2105567))) (node (node (lf 5838921751) (lf 878304194132918326) (lf 7969822193439333613606) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 6715398554930970476572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 860278797419986952) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309861) (lf 1004421478253002834) (lf 3309861) (lf 3309861))) (node (node (lf 778267) (lf 981902379597906006) (lf 7748524327043827548220) (lf 778267)) (node (lf 1581247) (lf 819747499480105000) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 860278798225293332) (lf 7047274567) (lf 7047274567)) (node (lf 3227987) (lf 7453250292487068925960) (lf 3227987) (lf 3227987)))) (node (node (node (lf 22541666230281) (lf 963859940119330832) (lf 7969885229540465754124) (lf 22541666230281)) (node (lf 3825541157) (lf 927820693713305616) (lf 3825541157) (lf 3825541157)) (node (lf 1810629) (lf 819750798014988334) (lf 1810629) (lf 1810629)) (node (lf 7986667575) (lf 1062954526560845862) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222791) (lf 981891932425502760) (lf 8560262109091584475156) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 105558753935384) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 105561438453824) (lf 1761367) (lf 1761367)) (node (lf 8657969249) (lf 1004413780731969604) (lf 8657969249) (lf 8657969249))) (node (node (lf 84628054252200188107194376) (lf 864793393975787578) (lf 7305739408983605051434) (lf 84628054252200188107194376)) (node (lf 12953526441) (lf 8855274910680699322396) (lf 12953526441) (lf 12953526441)) (node (lf 12839366271999406669852) (lf 945860934235734024) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3195187) (lf 1062972122102333528) (lf 3195187) (lf 3195187))) (node (node (lf 1826959) (lf 702640708586242064) (lf 8117477227315245695044) (lf 1826959)) (node (lf 581699) (lf 8855364989270316662824) (lf 581699) (lf 581699)) (node (lf 13282160193960349040680) (lf 945860935041040404) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490139) (lf 7305757404690416893960) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3293533) (lf 8560136001704948105224) (lf 155653)) (node (lf 4362346525) (lf 837748699420622864) (lf 8117540277710028996676) (lf 4362346525)) (node (lf 1663171) (lf 8265105207707556298792) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 1004421474092253204) (lf 1925227) (lf 1925227))) (node (node (lf 92918464454791) (lf 1080953530431176720) (lf 8117540246923703418892) (lf 92918464454791)) (node (lf 57727112224777) (lf 8265105194513416765456) (lf 57727112224777) (lf 57727112224777)) (node (lf 1941645) (lf 7600923345159537033262) (lf 1941645) (lf 1941645)) (node (lf 16577781943) (lf 882798991828877354) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957193) (lf 107213659013160) (lf 828753594659684388) (lf 1140957193)) (node (lf 7583834159) (lf 113255335444504) (lf 7583834159) (lf 7583834159)) (node (lf 65426780905495) (lf 8855419045659984740416) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105537) (lf 972885278027612228) (lf 2105537) (lf 2105537))) (node (node (lf 6107144219) (lf 107214866645050) (lf 7453367404769078444074) (lf 6107144219)) (node (lf 33539064487979) (lf 8855301932278463594524) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101304989) (lf 990866691188293640) (lf 15101304989) (lf 15101304989)) (node (lf 3506487) (lf 1062970465587028060) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1204363) (lf 3178861) (lf 8560199052099731406856) (lf 1204363)) (node (lf 319523) (lf 8264843985735028801552) (lf 7969939306820854759498) (lf 319523)) (node (lf 118211393151111) (lf 95669055356974) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941613) (lf 105015977410596) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 117658683621400) (lf 6789149498030877360148) (lf 11476770955)) (node (lf 32438747488267) (lf 85770228695064) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532717255) (lf 8855274924974350483510) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153056760108089528) (lf 909824987639660594) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10403094675) (lf 117660831809622) (lf 1044936275599491108) (lf 10403094675)) (node (lf 12685090995) (lf 1080983764853276696) (lf 12685090995) (lf 12685090995)) (node (lf 1777753) (lf 1008923970718318676) (lf 1777753) (lf 1777753)) (node (lf 3260685) (lf 1004418178912763974) (lf 3260685) (lf 3260685))) (node (node (lf 51131384569869) (lf 1008913531800387648) (lf 7969840217733447778360) (lf 51131384569869)) (node (lf 9224227824150620029098) (lf 1008892086760243228) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450662432) (lf 860288693293219852) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3547567) (lf 6789068426640514777096) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 747674506507878412) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 94567664353296) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159817) (lf 981890283426496576) (lf 7047159817) (lf 7047159817)) (node (lf 16175194347) (lf 122610042732580) (lf 16175194347) (lf 16175194347))) (node (node (lf 95117487743115) (lf 864780749122306076) (lf 8707691946493453205524) (lf 95117487743115)) (node (lf 8633913991695816810658) (lf 113261241024536) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 63227623530515) (lf 8855446061760190873654) (lf 63227623530515) (lf 63227623530515)) (node (lf 1056891) (lf 972882535221231672) (lf 1056891) (lf 1056891))) (node (node (lf 10182981044251920580612) (lf 107214061338670) (lf 990907372917112868) (lf 10182981044251920580612)) (node (lf 93694038668630720082395158) (lf 783720903631814684) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626206978131) (lf 1080987064193646688) (lf 67626206978131) (lf 67626206978131)) (node (lf 3522845) (lf 972888576562495562) (lf 3522845) (lf 3522845))) (node (node (lf 8117288054694580748428) (lf 113262784905294) (lf 8560235107285029503032) (lf 8117288054694580748428)) (node (lf 103916399599773) (lf 7895990182247599030312) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892515) (lf 990896930777956364) (lf 1892515) (lf 1892515)) (node (lf 3244363) (lf 1062924286098178056) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208302727) (lf 783715955024183312) (lf 7969822179145682452492) (lf 11208302727)) (node (lf 1384489) (lf 819734302656217104) (lf 1384489) (lf 1384489)) (node (lf 120410416439435) (lf 1080983768879988826) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242088) (lf 891817740720455718) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3154255887) (lf 783718705078321192) (lf 7969885233938512265236) (lf 3154255887)) (node (lf 3154468879) (lf 864791188308672536) (lf 3154468879) (lf 3154468879)) (node (lf 48933972369429) (lf 1008908579434659898) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056383) (lf 972880879981101116) (lf 2056383) (lf 2056383))) (node (node (lf 14429905047) (lf 100066497560630) (lf 8117414160427787976742) (lf 14429905047)) (node (lf 31339772715033) (lf 8855220867485170778140) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810525) (lf 860290892048072712) (lf 1810525) (lf 1810525)) (node (lf 3309863) (lf 1044957723190165586) (lf 3309863) (lf 3309863))) (node (node (lf 1319055) (lf 117660831416406) (lf 8560199080687033729084) (lf 1319055)) (node (lf 4362575929) (lf 837761897989619752) (lf 4362575929) (lf 4362575929)) (node (lf 15638257863) (lf 860290892853379092) (lf 15638257863) (lf 15638257863)) (node (lf 3424597) (lf 7969795155348894924808) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155655) (lf 3408225) (lf 7748515291257270468616) (lf 155655)) (node (lf 6509830169) (lf 963849490866044944) (lf 8707854102468317904964) (lf 6509830169)) (node (lf 5704818693) (lf 8855446054063609479208) (lf 5704818693) (lf 5704818693)) (node (lf 7181262891) (lf 1044940126843371540) (lf 7181262891) (lf 7181262891))) (node (node (lf 756683911430455428) (lf 107212852920344) (lf 8707854071681992327180) (lf 756683911430455428)) (node (lf 57728185999369) (lf 1080943083728535568) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906611341) (lf 8855301942174068244526) (lf 15906611341) (lf 15906611341)) (node (lf 2023609) (lf 909832139498405930) (lf 2023609) (lf 2023609))) (node (node (lf 9731956873) (lf 107214598930486) (lf 972868784883023908) (lf 9731956873)) (node (lf 7583637521) (lf 1080977167783411736) (lf 7583637521) (lf 7583637521)) (node (lf 103367511432038389123694614) (lf 963883575726997582) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3187075) (lf 1004423676336767044) (lf 3187075) (lf 3187075))) (node (node (lf 12550643867) (lf 981891933633462330) (lf 8117459198623085019178) (lf 12550643867)) (node (lf 94905178124558541550665770) (lf 8265069172313467502620) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778331) (lf 1044957718224109576) (lf 778331) (lf 778331)) (node (lf 3277113) (lf 1062977070374420584) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597587) (lf 3285391) (lf 8560262102494514708488) (lf 1597587)) (node (lf 1400995) (lf 6420223621556246741008) (lf 8707908148962381332554) (lf 1400995)) (node (lf 1035941177349128326) (lf 1008906383632629814) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1639378441399517284) (lf 122608700391460) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624369291) (lf 123158389325848) (lf 6936741465019331723284) (lf 13624369291)) (node (lf 10994736874783047434250) (lf 837761893560287256) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1695889) (lf 8855301946572114755638) (lf 1695889) (lf 1695889)) (node (lf 8389615675) (lf 990896933328093234) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 123158389948512) (lf 891820483057057828) (lf 14161207443)) (node (lf 1548467) (lf 131949717749784) (lf 1548467) (lf 1548467)) (node (lf 6510288983) (lf 1080983764853276756) (lf 6510288983) (lf 6510288983)) (node (lf 3178773) (lf 990900782491205702) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663780156267462668) (lf 105564056027200) (lf 7453367412465659838520) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 837764099965665320) (lf 1548349) (lf 1548349)) (node (lf 15101272225) (lf 882782499154460684) (lf 15101272225) (lf 15101272225)) (node (lf 3293509) (lf 7748299118475156291592) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 1044912086343516172) (lf 10000375941)) (node (lf 127005338443943) (lf 6715398548333900709904) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175328519692063694914) (lf 113261241073742) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943823) (lf 127556167467044) (lf 16040943823) (lf 16040943823))) (node (node (lf 11610988683) (lf 89620667334684) (lf 7748479269057321205780) (lf 11610988683)) (node (lf 103915460059277) (lf 131952938975256) (lf 103915460059277) (lf 103915460059277)) (node (lf 102157552558725185994768402) (lf 7896071256936496496698) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1007711) (lf 1044940129259290680) (lf 1007711) (lf 1007711))) (node (node (lf 10537312389) (lf 1008901984982138926) (lf 1062968266563715108) (lf 10537312389)) (node (lf 101717107859607) (lf 927836091707932700) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 860264503768612872) (lf 121510733439179) (lf 121510733439179)) (node (lf 3473695) (lf 1044946177043005514) (lf 3473695) (lf 3473695))) (node (node (lf 8117414157133615890572) (lf 119859854393428) (lf 8560280143281303289912) (lf 8117414157133615890572)) (node (lf 12684992669) (lf 6863008542915004121128) (lf 12684992669) (lf 12684992669)) (node (lf 7315726437) (lf 1044912086343999500) (lf 7315726437) (lf 7315726437)) (node (lf 3359055) (lf 7969741112153366380552) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208417415) (lf 837759150552727568) (lf 7969840193544191967244) (lf 11208417415)) (node (lf 57727112241189) (lf 8855274904083629555728) (lf 57727112241189) (lf 57727112241189)) (node (lf 1941707) (lf 131952939073648) (lf 1941707) (lf 1941707)) (node (lf 16175177961) (lf 972882534013272102) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301985295) (lf 878304193193394216) (lf 7969903248337021779988) (lf 5301985295)) (node (lf 91277957943849737030778894) (lf 1080963973643681816) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51133264076869) (lf 8043708263219759530048) (lf 51133264076869) (lf 51133264076869)) (node (lf 1958111) (lf 1044940129527726140) (lf 1958111) (lf 1958111))) (node (node (lf 48929945329673) (lf 981891933365026870) (lf 8560172046994641551398) (lf 48929945329673)) (node (lf 1405158271937216536) (lf 7600878299267658596380) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 68725718605909) (lf 1004410478170505224) (lf 68725718605909) (lf 68725718605909)) (node (lf 3309867) (lf 990910671653404760) (lf 3309867) (lf 3309867))) (node (node (lf 1269903) (lf 1080983770423492698) (lf 8707908141265799938108) (lf 1269903)) (node (lf 869299194305118368) (lf 8265006128515753967656) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577781959) (lf 882786897200971796) (lf 16577781959) (lf 16577781959)) (node (lf 3473751) (lf 7453313342881852227592) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 8707745983091911983112) (lf 1138821)) (node (lf 10805813393) (lf 79173158895632) (lf 7969939304621831503942) (lf 10805813393)) (node (lf 5839118407) (lf 837765199745728558) (lf 5839118407) (lf 5839118407)) (node (lf 15906726091) (lf 1062930883168428052) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 95668450738200) (lf 846758097832935444) (lf 1138699)) (node (lf 128105521160329) (lf 837755296490422296) (lf 128105521160329) (lf 128105521160329)) (node (lf 43435743043599) (lf 95665833803822) (lf 43435743043599) (lf 43435743043599)) (node (lf 2105561) (lf 1004423674591936554) (lf 2105561) (lf 2105561))) (node (node (lf 10805715081) (lf 105564660326464) (lf 909820588183601188) (lf 10805715081)) (node (lf 1466419) (lf 123151745450008) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 8265105228598277226574) (lf 135804250415303) (lf 135804250415303)) (node (lf 3318163) (lf 1062957277017636932) (lf 3318163) (lf 3318163))) (node (node (lf 12550627467) (lf 102265521143866) (lf 8707773023381373927466) (lf 12550627467)) (node (lf 103916399648939) (lf 1080949679992766492) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 666609717040283660) (lf 1827035) (lf 1827035)) (node (lf 3522875) (lf 6936606350433440595976) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 8707908112678497615880) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 756683907872915472) (lf 8560280160873489334360) (lf 10773348921001831055364)) (node (lf 7047012421) (lf 102266124795962) (lf 7047012421) (lf 7047012421)) (node (lf 15906726061) (lf 111063492804644) (lf 15906726061) (lf 15906726061))) (node (node (lf 15944059559947) (lf 756694358065217564) (lf 6936804515414115024916) (lf 15944059559947)) (node (lf 129204361732267) (lf 963862685005709336) (lf 129204361732267) (lf 129204361732267)) (node (lf 1974497) (lf 8855364996966898057270) (lf 1974497) (lf 1974497)) (node (lf 16846119099) (lf 1062954527366152242) (lf 16846119099) (lf 16846119099))) (node (node (lf 1220629) (lf 13087637628) (lf 1044942872669356068) (lf 1220629)) (node (lf 1515669) (lf 6862945485923151052828) (lf 1515669) (lf 1515669)) (node (lf 53332287332377) (lf 131949717749844) (lf 53332287332377) (lf 53332287332377)) (node (lf 3375385) (lf 1044943972181205062) (lf 3375385) (lf 3375385))) (node (node (lf 88521223348365) (lf 113262784577614) (lf 8707746009480191049784) (lf 88521223348365)) (node (lf 68723839311901) (lf 1008900885806055464) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 1004411577950584844) (lf 942181) (lf 942181)) (node (lf 3227975) (lf 8707529810309797806088) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 3539327) (lf 8560036924712169029644) (lf 1105927)) (node (lf 127005875364007) (lf 783705505637187600) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 117659287601236) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 129757338239012) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537279629) (lf 981891931620196380) (lf 8707709960891962720276) (lf 10537279629)) (node (lf 103365704237196) (lf 864786790262095896) (lf 103365704237196) (lf 103365704237196)) (node (lf 120410953375891) (lf 7896134307331279798330) (lf 120410953375891) (lf 120410953375891)) (node (lf 2105595) (lf 882810542942093372) (lf 2105595) (lf 2105595))) (node (node (lf 1677910023) (lf 95668451377198) (lf 7453250308979743342630) (lf 1677910023)) (node (lf 7010591510958326464662) (lf 1008900885000749084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 1004384089891045384) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195173) (lf 1062960569982378058) (lf 3195173) (lf 3195173))) (node (node (lf 778273) (lf 131954482479188) (lf 7969876248729490063420) (lf 778273)) (node (lf 516155) (lf 7896026211044618059816) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 105013292859412) (lf 7315693605) (lf 7315693605)) (node (lf 3490127) (lf 6936741458422261956616) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1122313) (lf 927831143100301328) (lf 7969876222341210996748) (lf 1122313)) (node (lf 31338833174537) (lf 8265006115321614434320) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906611403) (lf 819750795330633774) (lf 15906611403) (lf 15906611403)) (node (lf 7986896947) (lf 1004423674323501094) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892722831) (lf 107213658685480) (lf 8560235087493820203028) (lf 13892722831)) (node (lf 1071961176664260774) (lf 1008908577555300376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762089264516544363790356) (lf 963875879145603136) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8658067569) (lf 1004411581708681284) (lf 8658067569) (lf 8658067569))) (node (node (lf 84628054252200188107210772) (lf 1080963973643788342) (lf 8707908129171172032550) (lf 84628054252200188107210772)) (node (lf 106115288719529) (lf 7600896313666168111132) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555767837) (lf 909832137216704520) (lf 53332555767837) (lf 53332555767837)) (node (lf 3244337) (lf 1044957723592818776) (lf 3244337) (lf 3244337))) (node (node (lf 1564823) (lf 123158389555296) (lf 8560181070686570725444) (lf 1564823)) (node (lf 1153027620231119008) (lf 7896134297435675148328) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908841) (lf 1004411578487455764) (lf 1908841) (lf 1908841)) (node (lf 3293529) (lf 8560117987306438590472) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 8117459179931387346952) (lf 1138823)) (node (lf 15100813457) (lf 6715317483540607893520) (lf 8707836089169320017990) (lf 15100813457)) (node (lf 5839052807) (lf 963865989312331822) (lf 5839052807) (lf 5839052807)) (node (lf 16846250187) (lf 122606955348004) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033385995) (lf 105564055535640) (lf 972858889278357524) (lf 5033385995)) (node (lf 1044936279962468488) (lf 963856087935844376) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13893198023) (lf 1008901982364893230) (lf 13893198023) (lf 13893198023)) (node (lf 1777849) (lf 860290894866645042) (lf 1777849) (lf 1777849))) (node (node (lf 3422724115) (lf 113262785298510) (lf 882806686598234148) (lf 3422724115)) (node (lf 11289920815357025861650) (lf 1008923970718318616) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798002144061571270) (lf 981897976786665550) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293449) (lf 909835982755938374) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 963875884313002048) (lf 7969876243231931924530) (lf 1286173)) (node (lf 102816351084699) (lf 8265123215508996046876) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695256) (lf 1004393985764278284) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3408193) (lf 8117197971152999383048) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 7231790286609372577804) (lf 2483134469)) (node (lf 30239724216359) (lf 783720902826508304) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047012361) (lf 102266125123642) (lf 7047012361) (lf 7047012361)) (node (lf 7584211023) (lf 115455096930340) (lf 7584211023) (lf 7584211023))) (node (node (lf 1206980094371930122) (lf 783715955829489692) (lf 7748461254658811691028) (lf 1206980094371930122)) (node (lf 102816082649227) (lf 95669054717976) (lf 102816082649227) (lf 102816082649227)) (node (lf 131956429406352) (lf 100063880314934) (lf 131956429406352) (lf 131956429406352)) (node (lf 14020102025499227553852) (lf 882806688410271800) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 46731190542357) (lf 864786796906020910) (lf 1044943972181000228) (lf 46731190542357)) (node (lf 31339772796967) (lf 7895963154052764991516) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272279) (lf 1008923972597448790) (lf 15101272279) (lf 15101272279)) (node (lf 3522841) (lf 1062972120894373958) (lf 3522841) (lf 3522841))) (node (node (lf 121506572181645) (lf 981897981551394894) (lf 8560181064089500958776) (lf 121506572181645)) (node (lf 106115557187757) (lf 6862972514117985091624) (lf 106115557187757) (lf 106115557187757)) (node (lf 942187) (lf 945832893937762316) (lf 942187) (lf 942187)) (node (lf 3424585) (lf 882780298319003656) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2617434119) (lf 756694357259911184) (lf 7969795157547918180364) (lf 2617434119)) (node (lf 8486322024707362447522) (lf 8855220860888101011472) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772377291) (lf 11543740500) (lf 15772377291) (lf 15772377291)) (node (lf 7584211049) (lf 860290894061338662) (lf 7584211049) (lf 7584211049))) (node (node (lf 11610988677) (lf 89620667662364) (lf 7969876226739257507860) (lf 11610988677)) (node (lf 1062952877763674252) (lf 1008901980485435416) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119860928987282) (lf 1080966172667183162) (lf 119860928987282) (lf 119860928987282)) (node (lf 2105535) (lf 909832140706365500) (lf 2105535) (lf 2105535))) (node (node (lf 12282159251) (lf 864791194952532022) (lf 8560118003799113007142) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 6862972507520915324956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191345281055680184474) (lf 1004393985495842824) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326245) (lf 990907373118521426) (lf 3326245) (lf 3326245))) (node (node (lf 188431) (lf 1008923977362178134) (lf 7969885255928744820796) (lf 188431)) (node (lf 1564859) (lf 7084387486198430908456) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 860280997248581652) (lf 7047274535) (lf 7047274535)) (node (lf 3277139) (lf 7969759126551875895304) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1677860873) (lf 963877532305375248) (lf 8117459182130410602508) (lf 1677860873)) (node (lf 2751766537) (lf 8043708236831480463376) (lf 2751766537) (lf 2751766537)) (node (lf 1941701) (lf 7084387489496965791790) (lf 1941701) (lf 1941701)) (node (lf 2023655) (lf 860285396771553322) (lf 2023655) (lf 2023655))) (node (node (lf 13892706439) (lf 1008898686447255592) (lf 8707836061681529323540) (lf 13892706439)) (node (lf 4362461225) (lf 963875879145439256) (lf 4362461225) (lf 4362461225)) (node (lf 48934106587207) (lf 8265105220901695832128) (lf 48934106587207) (lf 48934106587207)) (node (lf 8657969217) (lf 945863686705791044) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269787) (lf 878307492936286266) (lf 7453313361573549899818) (lf 1269787)) (node (lf 1581241) (lf 7600923335263932383260) (lf 1581241) (lf 1581241)) (node (lf 12839492374438441861148) (lf 945830694914506760) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3227955) (lf 1044956072647655516) (lf 3227955) (lf 3227955))) (node (node (lf 8191210140627507527822) (lf 756683904919994384) (lf 7969939303522319876164) (lf 8191210140627507527822)) (node (lf 614467) (lf 963862685006069800) (lf 614467) (lf 614467)) (node (lf 16175145191) (lf 945837291984273428) (lf 16175145191) (lf 16175145191)) (node (lf 3539291) (lf 7453331357280361742344) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 286725) (lf 3342685) (lf 8707709954294892953608) (lf 286725)) (node (lf 6509830173) (lf 864770297587499024) (lf 8560262135479863541828) (lf 6509830173)) (node (lf 1728707) (lf 8855401018067335692328) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 990896931314827284) (lf 7315742795) (lf 7315742795))) (node (node (lf 92918464454789) (lf 1080971122617221136) (lf 8560262104693537964044) (lf 92918464454789)) (node (lf 3825541129) (lf 8855401004873196158992) (lf 3825541129) (lf 3825541129)) (node (lf 15906611397) (lf 864786791604420654) (lf 15906611397) (lf 15906611397)) (node (lf 16577650871) (lf 1004410480452206634) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035172900632860393480) (lf 95669055676462) (lf 846767993437601828) (lf 10035172900632860393480)) (node (lf 7583686673) (lf 963883575726948376) (lf 7583686673) (lf 7583686673)) (node (lf 103366625961301253300994070) (lf 8855446067257749012544) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17248952513) (lf 1004421477313478724) (lf 17248952513) (lf 17248952513))) (node (node (lf 6107389979) (lf 963872585778118714) (lf 7969876238833885413418) (lf 6107389979)) (node (lf 33539064422427) (lf 864776898684125212) (lf 33539064422427) (lf 33539064422427)) (node (lf 123160135155868) (lf 1004423672310235144) (lf 123160135155868) (lf 123160135155868)) (node (lf 3522871) (lf 1062972122370768988) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3244397) (lf 7969939270536971042824) (lf 1335435)) (node (lf 352291) (lf 8855139796094808195088) (lf 8117540281008563880010) (lf 352291)) (node (lf 127008023044231) (lf 837769597792239670) (lf 127008023044231) (lf 127008023044231)) (node (lf 68727060930667) (lf 103360468844580) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624254603) (lf 117660831105048) (lf 6936723450620822208532) (lf 13624254603)) (node (lf 58827831894059) (lf 94569274605592) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 837769594571014198) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056315) (lf 1004413779524010034) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 119858311487578) (lf 1062950674377408548) (lf 12013707411)) (node (lf 12416606357) (lf 119855089664024) (lf 12416606357) (lf 12416606357)) (node (lf 53332287348821) (lf 1080981565829988436) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293453) (lf 972886383981690950) (lf 3293453) (lf 3293453))) (node (node (lf 85837127537679366701088780) (lf 1080969474624847936) (lf 8117414170323392626744) (lf 85837127537679366701088780)) (node (lf 9224227824150620029082) (lf 1080949680798302236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305049) (lf 828739303625916428) (lf 15101305049) (lf 15101305049)) (node (lf 3178821) (lf 6936642379230459625480) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3473789) (lf 882782497342259212) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 1008900884195442704) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1477237858288320520) (lf 1008911881190768704) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 16175194343) (lf 120959097602084) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940491) (lf 878307490923020316) (lf 7231970434992514236436) (lf 9731940491)) (node (lf 8633859947400709554314) (lf 11543412760) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 63228026216531) (lf 1080963974449463350) (lf 63228026216531) (lf 63228026216531)) (node (lf 1056887) (lf 1004421476508172344) (lf 1056887) (lf 1056887))) (node (node (lf 10182981046450943836164) (lf 963877534318641198) (lf 1044950569250865188) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 819749700650844188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 50033349713947) (lf 105014501302310) (lf 50033349713947) (lf 50033349713947)) (node (lf 3359007) (lf 1004421477716131914) (lf 3359007) (lf 3359007))) (node (node (lf 8117414157133615939732) (lf 117658683621460) (lf 8117540271112959230008) (lf 8117414157133615939732)) (node (lf 12953559213) (lf 8264925063722461151272) (lf 12953559213) (lf 12953559213)) (node (lf 1925315) (lf 990868890211549196) (lf 1925315) (lf 1925315)) (node (lf 3260747) (lf 6789149491433807593480) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13355786375) (lf 878297594512916496) (lf 8117396131735627300876) (lf 13355786375)) (node (lf 2751782949) (lf 8855256889685120040976) (lf 2751782949) (lf 2751782949)) (node (lf 8634058124478159274122) (lf 119858311168090) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192107241) (lf 909832139229970470) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301739535) (lf 878297596123529256) (lf 8117459186528457113620) (lf 5301739535)) (node (lf 7449468971) (lf 100061195714584) (lf 7449468971) (lf 7449468971)) (node (lf 51132995625029) (lf 1080966173472718906) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023663) (lf 1004421476776607804) (lf 2023663) (lf 2023663))) (node (node (lf 963870385950048390) (lf 107214598209590) (lf 8707709970787567370278) (lf 963870385950048390)) (node (lf 35737953443865) (lf 783712105391308828) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555817045) (lf 846751503112175624) (lf 53332555817045) (lf 53332555817045)) (node (lf 3162411) (lf 1062964968028889170) (lf 3162411) (lf 3162411))) (node (node (lf 1564833) (lf 1008926174237950042) (lf 8560235109484052758588) (lf 1564833)) (node (lf 4362543137) (lf 7600923341861002149928) (lf 4362543137) (lf 4362543137)) (node (lf 15638257831) (lf 846758100181942292) (lf 15638257831) (lf 15638257831)) (node (lf 3359063) (lf 6936804508817045258248) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155659) (lf 3440993) (lf 7969876220142187741192) (lf 155659)) (node (lf 4362346513) (lf 981863889643962384) (lf 8707908145663846449220) (lf 4362346513)) (node (lf 11953940565910645915652) (lf 1008898683830009896) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 109412288176133265261412394) (lf 1044916484390510612) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 92368171745412) (lf 107213658325016) (lf 8707908114877520871436) (lf 92368171745412)) (node (lf 101716168335497) (lf 756690501989793816) (lf 101716168335497) (lf 101716168335497)) (node (lf 1062970471896088716) (lf 864786794288775214) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577798361) (lf 972882534281707562) (lf 16577798361) (lf 16577798361))) (node (node (lf 88520417976457) (lf 102266125443130) (lf 1044926379994693668) (lf 88520417976457)) (node (lf 7583834129) (lf 113258019799064) (lf 7583834129) (lf 7583834129)) (node (lf 119311441748167) (lf 981897974504915022) (lf 119311441748167) (lf 119311441748167)) (node (lf 3219847) (lf 1044942878508122180) (lf 3219847) (lf 3219847))) (node (node (lf 14698127515) (lf 1008913531397734458) (lf 8560181056392919564330) (lf 14698127515)) (node (lf 94905178124558541550665754) (lf 927827293467426844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 1062954524547579912) (lf 778327) (lf 778327)) (node (lf 3359035) (lf 5460866824533992112136) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 8707836055084459556872) (lf 7158066364012550996100)) (node (lf 1466531) (lf 6715371526736136437776) (lf 8707836095766389784658) (lf 1466531)) (node (lf 1035945575395639430) (lf 1080963977670688822) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1639378441600868452) (lf 108864469516324) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 13624500363) (lf 131952334995480) (lf 7231889370199221420052) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 864783491727163416) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16175079631) (lf 864791192335286326) (lf 16175079631) (lf 16175079631)) (node (lf 8255135803) (lf 1004423675128807474) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013756563) (lf 131952939393136) (lf 945863679390810148) (lf 12013756563)) (node (lf 1466517) (lf 774711505353768988) (lf 1466517) (lf 1466517)) (node (lf 53332287348761) (lf 119855089664084) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277077) (lf 990900776048754758) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736230924) (lf 105561438314560) (lf 7748515317645549535288) (lf 85837127663781805736230924)) (node (lf 35738222026781) (lf 864785697729937448) (lf 35738222026781) (lf 35738222026781)) (node (lf 9445746397716005191840) (lf 1004410478438940684) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3342661) (lf 7969660047360073564168) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 1062926485121433612) (lf 13221601413)) (node (lf 100616656707719) (lf 6862972500923845558288) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175256455500754599946) (lf 981897980007891022) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943791) (lf 127550328922148) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720901) (lf 107212853379100) (lf 7969840197942238478356) (lf 86321394720901)) (node (lf 130304812884139) (lf 11543740440) (lf 130304812884139) (lf 130304812884139)) (node (lf 102158438002440724053245970) (lf 8265006138411358617658) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 974959) (lf 1044936275599810616) (lf 974959) (lf 974959))) (node (node (lf 85771907383428) (lf 1008913530592428078) (lf 1044956066809085988) (lf 85771907383428)) (node (lf 100617327796375) (lf 94568469659676) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139091) (lf 630578720997998600) (lf 138003542139091) (lf 138003542139091)) (node (lf 3490079) (lf 1044946171204460618) (lf 3490079) (lf 3490079))) (node (node (lf 270363) (lf 123151745450019) (lf 8707854095871248138296) (lf 270363)) (node (lf 864795044787617948) (lf 7084369471799921393704) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7047258181) (lf 1044957718492545036) (lf 7047258181) (lf 7047258181)) (node (lf 3408207) (lf 8560036922513145774088) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355901063) (lf 878304191582781456) (lf 8560136003903971360780) (lf 13355901063)) (node (lf 3825541159) (lf 837748703850086416) (lf 3825541159) (lf 3825541159)) (node (lf 1663117) (lf 6863008546213539004462) (lf 1663117) (lf 1663117)) (node (lf 17248952553) (lf 972868785353195558) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956875) (lf 864783498371137576) (lf 8560199058696801173524) (lf 9731956875)) (node (lf 96218744414351) (lf 100063880069144) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076821) (lf 8265069192104676802624) (lf 51133264076821) (lf 51133264076821)) (node (lf 1958079) (lf 1062954528037240892) (lf 1958079) (lf 1958079))) (node (node (lf 48932092846101) (lf 1008906383028650038) (lf 7969885243834116915238) (lf 48932092846101)) (node (lf 12953526455) (lf 8855256896282189807644) (lf 12953526455) (lf 12953526455)) (node (lf 51133398294557) (lf 891817738707189768) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326251) (lf 1004423677678944344) (lf 3326251) (lf 3326251))) (node (node (lf 1564827) (lf 119859854671962) (lf 7453376426261984362564) (lf 1564827)) (node (lf 1153027620231151800) (lf 8855301938875533361192) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781927) (lf 1004410478975811604) (lf 16577781927) (lf 16577781927)) (node (lf 3490135) (lf 7748461248061741924360) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 7453376393276635529224) (lf 1204357)) (node (lf 12953329821) (lf 6198808649475800924176) (lf 8117513257211776352326) (lf 12953329821)) (node (lf 6912860231) (lf 864786797510000686) (lf 6912860231) (lf 6912860231)) (node (lf 15906726059) (lf 1062972117538930708) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 107214061027352) (lf 882786895388770324) (lf 1006739467)) (node (lf 101166412513416) (lf 864776894657298456) (lf 101166412513416) (lf 101166412513416)) (node (lf 12322920488879339946054) (lf 8265105211006091182126) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2105529) (lf 1044940128319766570) (lf 2105529) (lf 2105529))) (node (node (lf 720655664502898824) (lf 105564659540032) (lf 1044928579017981988) (lf 720655664502898824)) (node (lf 11289668611578869858322) (lf 131948912214040) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 119311441649815) (lf 963883578277150798) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326211) (lf 1062957271447494724) (lf 3326211) (lf 3326211))) (node (node (lf 14698111115) (lf 107214866972730) (lf 8117513241818613563434) (lf 14698111115)) (node (lf 138001394393267) (lf 85770229153820) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827031) (lf 105012755988492) (lf 1827031) (lf 1827031)) (node (lf 3277117) (lf 7231754255613330292744) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483101701) (lf 3506545) (lf 666609713080860684) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 8264898028930557345808) (lf 8707854113463434182744) (lf 10773348921001831055364)) (node (lf 4765294601) (lf 981886984891613242) (lf 4765294601) (lf 4765294601)) (node (lf 16175177901) (lf 111057050353700) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887580933094851559428) (lf 878294296783290396) (lf 7231952420594004721684) (lf 9887580933094851559428)) (node (lf 102815948431499) (lf 1008898681950502936) (lf 102815948431499) (lf 102815948431499)) (node (lf 1843345) (lf 927841587118587958) (lf 1843345) (lf 1843345)) (node (lf 138004414546106) (lf 860290895269298232) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 15944596496403) (lf 819750800632234030) (lf 1062957271447273508) (lf 15944596496403)) (node (lf 1548437) (lf 7084306414808068325404) (lf 1548437) (lf 1548437)) (node (lf 5973385241) (lf 8265123247394833252438) (lf 5973385241) (lf 5973385241)) (node (lf 3424537) (lf 1044957722384859206) (lf 3424537) (lf 3424537))) (node (node (lf 103914654638229) (lf 963883580894396494) (lf 7748524324844804292664) (lf 103914654638229)) (node (lf 1423172670715281436) (lf 1080958479844114472) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 827459) (lf 909832137485139980) (lf 827459) (lf 827459)) (node (lf 3293511) (lf 747672307484622856) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617319431) (lf 107212047581200) (lf 7231889365801174908940) (lf 2617319431)) (node (lf 127005338427527) (lf 7895990169053459496976) (lf 127005338427527) (lf 127005338427527)) (node (lf 14698537163) (lf 119858310889556) (lf 14698537163) (lf 14698537163)) (node (lf 8855513644349823500462) (lf 860280998456541222) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11611021453) (lf 1008892084880695324) (lf 7305793440084505690132) (lf 11611021453)) (node (lf 129754989961386) (lf 927837185984806936) (lf 129754989961386) (lf 129754989961386)) (node (lf 119861130453186) (lf 8265069188806141919290) (lf 119861130453186) (lf 119861130453186)) (node (lf 2105591) (lf 882808887433527356) (lf 2105591) (lf 2105591))) (node (node (lf 3691192343) (lf 107214061666350) (lf 8117333095634495160358) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 1080958479038808092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855771) (lf 105012487553032) (lf 138003407855771) (lf 138003407855771)) (node (lf 3227941) (lf 1062972121162809418) (lf 3227941) (lf 3227941))) (node (node (lf 221207) (lf 13087244372) (lf 8117450201319434911804) (lf 221207)) (node (lf 516151) (lf 8264961092519480180776) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 81370236092436) (lf 6778560549) (lf 6778560549)) (node (lf 3539279) (lf 7231889363602151653384) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1677795335) (lf 927848735286345744) (lf 8117450174931155845132) (lf 1677795335)) (node (lf 57728185999399) (lf 8855301925681393827856) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832722061) (lf 8264961095818015064110) (lf 14832722061) (lf 14832722061)) (node (lf 7718199347) (lf 1044940128051331110) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 963877533915988008) (lf 8707809040083765051412) (lf 11745222795)) (node (lf 1071961176664260750) (lf 1080966172666970136) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544200349672429731860) (lf 1008911876090396736) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8658067553) (lf 909834889686761540) (lf 8658067553) (lf 8658067553))) (node (node (lf 84628054252196339615170568) (lf 1080971125167358006) (lf 8117369126630537445418) (lf 84628054252196339615170568)) (node (lf 12953526455) (lf 837755298235498524) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057693) (lf 909801897895477256) (lf 68725987057693) (lf 68725987057693)) (node (lf 3309873) (lf 1062968272133914712) (lf 3309873) (lf 3309873))) (node (node (lf 1826967) (lf 131952335093872) (lf 8707755023276515573828) (lf 1826967)) (node (lf 1597507) (lf 8043708250025619996712) (lf 1597507) (lf 1597507)) (node (lf 7584161895) (lf 909808494965243924) (lf 7584161895) (lf 7584161895)) (node (lf 3359067) (lf 8707691939896383438856) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 8560181037701221892104) (lf 1204359)) (node (lf 15101075617) (lf 6862891436130552741904) (lf 8560280150977884684358) (lf 15101075617)) (node (lf 47834057990151) (lf 981880387821846574) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250155) (lf 105015306240036) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 107215269134360) (lf 990873288056274964) (lf 5033517067)) (node (lf 1044936279962468488) (lf 981870486713761816) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16040714443) (lf 1080959576402952238) (lf 16040714443) (lf 16040714443)) (node (lf 17248887001) (lf 882810542271004722) (lf 17248887001) (lf 17248887001))) (node (node (lf 5570207763) (lf 11544059988) (lf 891813885987192868) (lf 5570207763)) (node (lf 12550856883) (lf 1080981565829988376) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571222) (lf 8855446074954330406990) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178765) (lf 1004413780866187334) (lf 3178765) (lf 3178765))) (node (node (lf 33537050976269) (lf 963877535526600768) (lf 7969885250431186681906) (lf 33537050976269)) (node (lf 138001260109995) (lf 8855419025868775440412) (lf 138001260109995) (lf 138001260109995)) (node (lf 12986944728738600517664) (lf 860280996711710732) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440961) (lf 8559919828922833928200) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 7969660049559096819724) (lf 4630618117)) (node (lf 30239724199943) (lf 819749699845537808) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047159877) (lf 927847087897952320) (lf 7047159877) (lf 7047159877)) (node (lf 7584210991) (lf 122609640030244) (lf 7584210991) (lf 7584210991))) (node (node (lf 1206980094170578948) (lf 819744752848519196) (lf 7969822183543728963604) (lf 1206980094170578948)) (node (lf 129205167055019) (lf 100067101294616) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 8265105215404137693238) (lf 1728595) (lf 1728595)) (node (lf 14020102025499227422780) (lf 1004410481391730744) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 46730922074117) (lf 878307492130979886) (lf 972888576092618788) (lf 46730922074117)) (node (lf 31339772796951) (lf 8264898035527627112476) (lf 31339772796951) (lf 31339772796951)) (node (lf 15034163414) (lf 8855446081551400173658) (lf 15034163414) (lf 15034163414)) (node (lf 3375389) (lf 945866978798223434) (lf 3375389) (lf 3375389))) (node (node (lf 121508719730837) (lf 1008919577168183374) (lf 7969903268128231079992) (lf 121508719730837)) (node (lf 106115557187741) (lf 7084333443002902364200) (lf 106115557187741) (lf 106115557187741)) (node (lf 106994141370981130044981282) (lf 972882532268441612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457353) (lf 891787497707962376) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4765048839) (lf 878294295977984016) (lf 6936804511016068513804) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 783705508321542160) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698504331) (lf 1008923975818674262) (lf 14698504331) (lf 14698504331)) (node (lf 7584194665) (lf 882810541465698342) (lf 7584194665) (lf 7584194665))) (node (node (lf 11611119757) (lf 107212853706780) (lf 8117450179329202356244) (lf 11611119757)) (node (lf 129754989961356) (lf 1080959575597105176) (lf 129754989961356) (lf 129754989961356)) (node (lf 981902380672499858) (lf 102262903570490) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056439) (lf 909830485197799484) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 878307492667850806) (lf 8707691956389057855526) (lf 14429642899)) (node (lf 1515577) (lf 7084333436405832597532) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 860285394489851912) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162407) (lf 1004423677276291154) (lf 3162407) (lf 3162407))) (node (node (lf 86441664369572614215221262) (lf 1080981569252753494) (lf 8117459208518689669180) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 837761895305265192) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 1004396185324437524) (lf 6912794663) (lf 6912794663)) (node (lf 3293523) (lf 8560054936911655288840) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2751602697) (lf 981891930814890000) (lf 8560181039900245147660) (lf 2751602697)) (node (lf 7046766629) (lf 1008885487811330064) (lf 7046766629) (lf 7046766629)) (node (lf 1613965) (lf 837765193840148526) (lf 1613965) (lf 1613965)) (node (lf 2023639) (lf 860288695306485802) (lf 2023639) (lf 2023639))) (node (node (lf 13892968591) (lf 1008913530189774888) (lf 8560280123490093989908) (lf 13892968591)) (node (lf 3154452497) (lf 1008911876090232856) (lf 3154452497) (lf 3154452497)) (node (lf 65426915254355) (lf 8855401031261475225664) (lf 65426915254355) (lf 65426915254355)) (node (lf 8657838145) (lf 945863680263340100) (lf 8657838145) (lf 8657838145))) (node (node (lf 1946378259) (lf 927843788759089210) (lf 7969822195638356869162) (lf 1946378259)) (node (lf 1515689) (lf 864776895999770652) (lf 1515689) (lf 1515689)) (node (lf 15101305051) (lf 972882532000006152) (lf 15101305051) (lf 15101305051)) (node (lf 3277107) (lf 1044956066809110620) (lf 3277107) (lf 3277107))) (node (node (lf 1318945) (lf 94567663861776) (lf 8117513256112264724548) (lf 1318945)) (node (lf 680003) (lf 1008898681950863400) (lf 680003) (lf 680003)) (node (lf 15638257833) (lf 1004418175557320724) (lf 15638257833) (lf 15638257833)) (node (lf 3178845) (lf 7748479262460251439112) (lf 3178845) (lf 3178845)))))))
set_option maxRecDepth 524288 in
private def p37563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14262c785088a1b163c28645078b1e141a285c58f0a15125e2c884968937164424d444f87fa113a229c3fd08a511361fe844c89a30ffc26845a18b1616822cec58b0b39167e2c5859ea1e713c4879532384264c8a208c40108210fd610f83f4a60308ac980530b845a4c2a984c40726114cde10892cca5b3183496c53358baa4a22957c3d5255d024e1f08092a4df0f7493742f587c20bd217dc3e105f5129e2cc84a6858708b416142c7845a0b1a162c22d0589156e2ca855a88cf1014233435787be0d5a1adc3df06b50d761ef835c89af101c26b43ab87ba0eaa1d2c3dd07490e8e1ee83a284c308ac130425d84560972131c22b04c50b2611682c889b3101c26c425b8456096a217c403085d148e2cb85228a43165c290451f8b2e147a1aac3df06a90d661ef8358a4b30f7492c4323845e0c8a165c22d059510c62018430885b100c2164429880610a2215c4030855137620384dc8a3b165c28e43ef87b60fba1f8c3db07e10fb61ed83ec8b5f164c2d745638b2a158a2afc5950abd15762ca855c8ac316542b0532988064ca297fc40725fd4bae11692eaa503165c940528d87be4a321a6c22b06991a8618d86a1028d1d062c585a1101a21143a083d5030649fc0d580e30166045a999c1752663203c39bc83b0e6d0bde12d82610bd60bda3a4c74903bd1fbe40a87ee8f0720ec3c1532f8c9619c2996c2b107454cae10b83f2a65301c42f88430a64f03ec07b802ea64b170c011825ea647162c37f85a0a6431bfc29a8575027a4c3c95e931c89b7101c26d531f87c203cc049531d840a0ebc98dc18303514c660cb80ef03f94c5e1039315902e06a43a2c7a50e8944be0c386af0982152284dd09b225e425c27491328b4b162c2d2441180961042989d20721f613cc91a53118c8e19142e5530f8b16081c2ba85a09f3b4c3c7ce81a3034a3e3a7cecfb1033e3e72987cfa71f2a0684801530d831603240e144db8266136a985c4050c42172a1d3c3dd074d1dbe3cc876ea61304a426e40898036008c0445307a5fa4c02982c01f01114c0e98184e709c244c2981d14309da44ba980c06504c14bfe2ca859709ad4bf62f785eb0de14bee15883a4863708a418d514589ca13ac807509f880e04a426d509ba28a426c273909ea28b13cc2759144a5f3101c26d471d90121c7297bc8f311420d9c4cc52f58092023a979c35b02c2023a978c4030bca10b2977c22b0bce09721d4c3dd07514bb60c681c8a5d7188405782c885f30f8417c52e987b6085c1f652e785ea4b96329864f0b954b8e1138099055d486e90d9207087a47c290dc443086e486a81fd03f02e205b481c503fa0ca05ac81f43f58e120fd2970c7dd0e3d4b7e36f86d50d494b7637a86bea4d70ff4306926b25b14b6e01f92d6a5b3089c04f82aea5af174c20747ad90121eb2398c8090e611cce3cc8732a5ab170435b525b8be2496a969c3db0e12087c1f852d18e12087c1f952cf8df20faa966c58b0df6168a965c21b07e54b262ea8609044e026494482ad0fba1d4a350c7790e591a4634886a10de14b1e04f82ac8ef320f43bc52c586020c2c52844df8266137a1a3c3d7068d4b0e201806b01fe10c2960c59724be00bc0c481fc8ee3213c3b852bf8b16168c0d392bd901a4aee422874084bf08ac12f525b8456496a95cc3db0e0a0ddc1fa52b787b60fd295ac1850a954ace3d08813902a204a958c04d24da00ba957c6af030e0e3a956c59507ba1ad437852ab81e6073610d81168397072c0f081cc846f174411b52a98eaa1c6641f8718a54f044404652a588d246c2951c8270ead4a863f3884f0e694a7e22191b0a53b09fc11a529b8cbe18a2119c22304654a261119288a533181c31452978c1218a294ac43523614a4e3d488279072209a948c19d029d4a3e2419064a51b1a1c0b283588473088c11c47c18f8220f43d3528b820a3fc2944c03d04714a1e00e801501154a1600e80152507044404552818d0e059428f527f840e077c2d08747109e202a93ec14724f71d64397c82d0e5d49e63e0883d0e3d49de34486930de149d60d080c0a4e707940f182f90dce0d6a049c64b05f102460498013012118be347869f0de10d362f38291069a01b4130462b8c5e16cc31552718c0e18b2937c6b3074949b6092812303f949961f082f6903f166432a84a68f6f20243db4767a4ca1d9a3d8c83d0f811c3638687b08003001c00085dd04891f7641e87668e271c4c3ee470f8e1e207a3bfc7130efd1ece38787b28fb71f1441c87da8ec31d8441f877aa4d71144934c7150ed9499e3e09265907a20923e4c83f0ec10bce1f082f28e2b1c543e452638ec220fc3b4475f907a1d7a3bec40108211dae3be88390ed51cae40888350e55498610a80cf0389497e0af8163005d49760b0815d005d0fce1ed83f2a4b701c41305259877e085c1f952578f1e213c4205255810a021c0175253a4a6138427691aea4a746c427391c2a4a3419c0828ff2a49f078c0f581c8a49b08ac01185c304c5492e0f281ed0391492621a8443087e406a11ac2230469491e36e86d5031a0e9a922d241135221cc921c307127d490692089530606221a527c305061e293a920c305061e219a91fc06900da07f2879c4e309da43ca7c8cf91247e00cc01b9036a47f3e447d1803d1f1d3e4601a803b00823e4291ec21307d5) (ReplayFast.packedGroup 6 0x1d463ae8750a8bf40d413e9150a8bb15dc601545b86fa513aa2cd459051609f489254599fea09fc7dc54578f0e205aa2ad25d005e0c841ac52b1814a08b495854538ae215bc6995343a6861682a28c37b289f1c1495b544d895a10b2a25d219240a10d491a5449a3ba475421a91e8a88f511c633856b16b1511e2b4857716a54a568e49295237151160b28522a70f08349c354438ad22a92a20c6ab26bd50fe1068178825b04c409681fca87b17e4223543b8096023aa1cc183072150de024814ea86b005400e808ea86715c42295431831a0f0c0e1542f8d5615b496e542d87ba06340fe542b831a0ea2a14c07d278d0d1e0ad8346836f06dc9365427814a509630b82c6a8471abc0c3878f0721508607d825305f1507e02380e0a83b162c2978159258a16929fec65527f9506e17981f306b9506603e8178a82f187c16454158d561b02a09c73b0f094fde9fb81a8a8230124045540f82ba0d52a06c7d31021502e06f83c525d9502600580bea80f037c0e154038ae60834a01540582ca1482a01c53526e74dcc2d0535f8dee4d7aa00d32705f14ffe20384050ab94ff607f82f8868f19ec1a3538fa71e1f423ebc74b0fad4fee1ba92b70dae1b649f453f9a6d606aa9fbc7430f254fd639b8746a7e74dac35f53f1809a03829f7c2b324c94fb61ea878f0e2e0e3c0a8831506b14fae0c28548a7cf092417a82f30dce4f9a9f4c24905f24f9e0f9835aa7cb17c4038842ea7370ef49cd53e385624c6607f9318a7c3195425e53df80924ad401753dda59e16829e0c2070a6a04f49e0930ea7b74aec0d553d9831e16040e4536d858e0b0c310936ca7af1fac40753d5827a069a9e9c7f910194f463a187a0a7374e7c15883f303c207949cd53cf8dc24dba0c5c18903164952960c0cf25814f36151939783064e5a9e5c189031600ba9e4c62505bd4e5e1d99396a78f055c0bc53c5831e07223e7c7f90f9d4f0e2d293c1a66205ea9dfc72910554ef63218498a777085c9dcc70707e54ede3878754a76b1e8440985a4a73b06349ce53b3807e02fa9d8c0df05b54ebe033808aa75b1acc1d453ab8e164ea63a98238a74f1ef422353a584064e8c9bac3b326e94e8e2bb93a18dee168a9cfc2b10daa1b641d481ed26dd4e76158939ba6de4e6637083a8a72f1ab41c853958c2e0b129c9c8230f394e463df8810a71f1fac285538d81c607649a45355831e4d529c5c625091d4e26108807d0a724e1e2d2933102f14b5e37d92d7266d4e1617982f90c9e0b229c1c7cb08a54e063ae87aea67b0fac99e8178a6ff49741ad537d81da126a9bdc6b50ac5034606880c5005d4de620a867b26ef056c28553758d5a15dc37b9373901a208c35f537181e64dbe1589264a6db06642b0536b8e8a212a9b4c1870d5e0e429b3c2cb05b14d9615182d8a6c7019412f5361858e0eaa9afd2d70b454d762f3825ea6b705640bc5359831e15829abc63d09314d5622b8560a6a74cd49a8d2a30c594d3e9a28498a69b066435a8560a69704f40d4534987220a8c932534781e649929a2c449091d4d0e95e81aaa6834acc2d1533f8c7a105424d533d8e761e8299dc415088d4ce60c286ab09821522996c64b24c94c6632a9264a60f189416c52fb8e261eaa979c6ab0a914b9e2d092d78d824b3e411880c87eb0f6c1fa52c781aa0712962c71710154afe10b92b6a56b018403181fca4ff077c40d48158d56205293ac6f70aee1682939c64b05e949ae3ca88168e83081c3a0523d8b1649fa17bc22b05ed44be1ef92f290ab0f84973485384564c1a428c207257d213e01d9274909b0f7499648458b2a4c62421c58d225d20fe04f926a907b0f8497d483b861a4b1241cc3d3259d20d61fc92d69067183496348158b1a4ad2404c1e724e508de11182368ff7011c95343178ba24a72114c229062d08c611182308557089c15542af844e0aba156c227055911561fe84548b47162c2d1434987ae0d22123c225048d090e1128242848b08941224241844a0902228c3fd08a10d2e1eb834a868b0f5c1a2438d87aa0e32176c3d905d90aa611382a8863b08a418e431984520c623d2c3d324790fae1e983ea881f0fe420744cf87fe133a210c3fb0841132e1ff84ca89a70ffc26944cd87fe13322a5c58d0a9512662c884988e971e943a547a38f4a1e8a3cac7a50f291e1e3d287868e7b1e9439e41df902a077a3a1c8150e851f5640a87d48f3320543fd473b902a1cea008c79900211d763cc875c8e531e643944805901220123fac8090fe91c9e40487268fbf20243ef482d906a20ca3e9c8350fa51efe41a87be8fcb20ec3f247eb90761faa3dec83b0f79208e42288428ff321143fc47e3908a1f8a3c8c8450f21206642788188e2f213c38b47f7909e1fda3f3c84f0fcd1f3642787cc8f1f213c3c74781909e1e02401c82d10051fce41687f28f2f20b43cb478d905a1e323e2c8390f891dd641c87748e4720e4391478b907e1e2a3b9c83f0ee516fe41e85be8e1720f438547d9907a1f62369c8550da5207642886d29037214c3694819909a1b4a307c8230c1d16fe40c85be8ea320742df474f903616fa0efc74f03bd1d363a681de8e971d440ef47478e96077a38bc74703bd004638b80108e231c44008470b8e1600421c9c3d507250e2e1ea838a871f0f541c7439187aa0e422a4c58d0a91)) (q (ReplayFast.packedGroup 6 0x98a739c3dd07c239b631080af059539ae01b82369ccf18342284e65806e00d46ea4e5f87be0f8470cc5f100e2098a6edc5c1003a098a6a3c5d504724a8c93842e59a8e376c70c82e49cbb01142eb8e5b881e1ebc3ae82389c330cd419b94ab1cb5366e04d94ac9ab70dfc14c4d479cba52e470c80411ab6351c73984f31cbe1044a47875b0e6205040d0847f1b35395e033842e9a8f39b4a4887530f6239741ee83e108f6397c2758e6b1a8e39dc21a8e650a1e135c97c85410a9a009400f8e67085e17041658e5725c7027c30684529cdb397473684f12981356e72e8e19008204f46ad8e6d09de13c47398e5f292212243ad8d9b08e21c9c7338e59813602fa6adc69d1cba04d472d816b1ab6104472f84f309d639cc7358e59296e0ce272cc32d1cb205bc736816b1ab63974a5c94910ea653143bc8e7725c619dc73584111cbe10d4732850f292f169c29f52e385ca0ccc1968e5b1cb20d8c18d4cdf875e0ed466f4e5d9cba4b8c6ad4e5d9c320104a5c8e5d1ce652443ad8731028a05ac0b68e5b0d3a39b2a48ce190082531c11c4e5da972386402092e31ab6523c3ad8731028e05140d1816b1cb9523e6ad8e1904fa51fa72ece5d0666396a971ce190082104472f85d725c61d6c11c52e39c32175c0208e7b8f5a103a172ce1905ca39dc2e892e3008208e43ad87ad292e397419994a91cf6103ca484e7ba5c6525c72e8333295239ec73984f3292139eea4b8e5d291e07041728e771c320f7437786dd07b60ccc72d83cf05060b4c73d86710532197c5f754af80ce4a0aa47cd9b291e52bc16c94971cba52bc1e692e329920684a5f54c985ca39dc70c827f292e39741ed8b3729870ccc14c54af9c320b9473b85d125c6010411c875b0e4e525c72e948f1cae0f741ed94af2945523ea4b8e5d1c320b9473b85d125c6010411c875b0e4e0f741f083db291e0b0c04a80bf295f06741e7548fa92e397470c82e51cee1744971804104721d5c41382cf1cf6523c94d54979c320b9473b85d125c6010411c875b0e4e04d41ee81e703de0f841ed83ad292e3964a578d9b0386067c5b983851cae530c30b82cb012a02faa61c3db25c604d40f381ef075a52bc0e18d9b033e0b7c5a554afa92e396470c82e51cee1744971804104721d5c41383dd07c252bca6183851cae0b4405282cb1cf6181494d54c3a5c638641728e770ba2010411c87590f2e0f741ed83b7199604f4578549785ca39dc70c83dd07b60ca4a5b8e5b1cd60a0ca4b94c32991525e70c82e51cee0ca472d8283296e39ac1d685d125c6010411c875b0e6252e409a81e703de0f6c6cd81c3033e2cdc0a384eb292e397aa61ce1905ca39dc2e892e3008208e43ad87312972530c0a384eb09d2397c2448e72a9874b8c0d183b31ce6530c27584891cbd532614c8bdca95b1d6c39380bea9530b9473b8e191ab60a141ed8e5b053a52a2172d4ad05c9531e2eb8e5f0baa121c73d54ad9c32175473d85d708fa397a172c2e5295a530e1ed8cfa85cb0b94a56ce1925c6010411c87590f1a1d6c39894b91a8e397c34c8e6d09de530c7398141091252b26a3c4f11a8d53166a394c382da13c4a488d5aa95b366c9718e19027a067c72e83331cb61a6473684f11cbe0db414084111ab50b9670c92e3008208e43ad87ad0e6252e40a28147295a0b946cd819f1cba0ccc72d816f1a8f1a6473642e58aca02cc1008d4707ba0f441ef83e107b631046658c8719520ecc0c181571cba06ac166873f1cae0b9438b54ada5c638640208e730342366c20794aca98311ec72f54b9823e04747358e59296f0f741ef94b382660c8a971cddb066e4b8aa50c0b326c94b8e971832f1cb1523e30494a11cad4b8e19a8e19291e39ec2ea8e5d1cb609ec11987530eae1f7441392e3295e0b5ca50862d0d72120c73952e3a91e39ec72e8e1907ba0f841ed8d9b05be00f49718c171866395ca5c94a1060e52daa47ce5d1c320f741f0948f29660b4430b8d9b059600f404a94c30eb61c9ca6054c39c3208c413d83351cb5530670c803d017e0694a5fc4811ce552f611894bba93e02eaa59ce5d291e386472b838505aa122c72f85d7008a08e43a987dd29651dae0018005055e1dac18e548f87ba0f6c61994a7291d52e670c85d5266a52843ad87570e4e209c06083b30c5952de70c93350eae209ca5ac5d50c5152ce96c84791ccd52c61bf8296a95f0f741ed8c33293a523aa56c47f1cbd52ae1f28e5ca93b0f741f0949ca95305ac55754a787ba0f849ca54a58b9a4a6aa51c099017d52861ee83e10c0a181c16580af1ccd4b8e1c2860925c5527e3918756a93b0294161549b8eaa1c3c3ab88270ba2197c31485b90bf55266020814524f608d2a4bc41105395256287909ea927179421754918822397aa47c3851cad5236028877ca9170f7c1f0948980ca096aa43c3d50d5a2062a03c1e503da501aa42c22d04560bd2a41c7010c0219c2a40c6ad0d814fbe017932727dd51fe0208230a8fb499417c82b5049a172a9dec0ed277951ee36b86e70ce151e606a8215039151de9548234a8eb066435a855ea6e71bdc9b9547381de03c401754718e0651aaa37c1830d5a0e3aa36c6f70ad2168aa35c2190b5d51a61e583f2869319ec0ad8348a8cf086ca28525985f24e1436c9258a8cb15dc0d554638f222072a30c21b28b5) (q (ReplayFast.packedGroup 6 0x8d2172c6731ba20b941db848b1abe0d2c2e8827f046a1d6c393846908f63d4c7c1809b017602fc08081050342363ca708e128ce711f41dbc34b05ca397c1db80751ade533a1dbc48b1abe0d2c2e882390ce6122c6af834b0ba20b9472f875b0eae1eb441383b7081e10d43548f39294a523c74446a985ca397c37281ef08da12042b08f2d09ce13cc79093091be10ede3ab88270eb61c9c1728dab1ad2535403280bb017e04041db84811e120684a088dea8ce7122c6af834b0ba20b9433986a91ad2522c13282350eae209c24283b68d530d2c1728e5f299919ce2458d5f06961744339929d1abe0d2c2e882e51cbe1d5c413843508de3c6c94d467386960b9472f8435090a3ce2245c48b1abe00f4022847d090a36aa245c2e50696357c2e886732916099424582328ce7357c01b803d008a0d2ca728d4c8917357c01e804506961d5c41383b708fe539c6e843b79abe0d2c2e88f152536182430394d28697357c1db834b2506011401e8f0f08fe372a1a5c2e507be0f84a6f806504c617646af83b709163e242ea82231cca397c79983fb2916099411987530b7e1d5c413862d0d5218a432d86610b8252b47668d4b03ea0f741e886eb07b63ac4a5b83230a463d84012867305961b4c196878705ae3bb41f28c431852056c1a55283876e0b94a6f8d5f09163e242ea8e65291609941198757104e18b43ad87ad0e4e1044787840f2506372ca778e7308d63a5c7be8579294553be1db82e507be0f84a6f806504c617646af848b1f1217541118e651cbe3ccc1fd948b04ca08cc3a985bf0eae209c31686772506372c31484110cb6198435483d11a9619d440d87990eb61c9c3d88f4d091e026c229856527d602fa941d4df05ca01946edc0472505122e6ed8d5f076e011401e8f0f0916372a6edc2e529be522c13283b71abe08c46ed84851b95376e1db8ddb1d2e02646af803d0ea61d6c3d887270f5a02fc23e846d090253247878f4d1efa103c306856f08a5376e17283df07c2537c03282630b820edca4582651abe0f746ed82cf05960b4477680951b9600f4118875b0e4e02fca75c1a509023df2a6fc3b71b1253c423f83b729d63e246c483b71ade537aa75c3b71b96357c6c480370baa3994a758f4d013653bc3a9875b0eae1ec4393882708a602fc31685711efa11eca78cd6f1e1d53be99a8d5ea9d70edc6af8dcb0baa362401b8e731d2e53aca76c27d046953ae04c875b0e4e53a608280ba9ccb18243038e971ce63d326afd4e91cca357c6cb803f082238a2a74cd5f1cca355c0198d96a9cf5294304860729c553961728e5f08fe533aa6bd4d7007200cc6d554d79ad200fc6a64e65a9ae357e7328d5ea9c7367c7398db6a9b3197c2fd54d7a9ae0edc37786dd07c20f6c7268d971ca21734a718e1b0c120b64338865f18463124314830329b220a2a71c3b71c9a197c7328e29076e39341728e5f1c5e39cc71a860708f6391c04d85cd0c5220a439380bb017e04040d0843d1baa355ca70c0652821537e23e8f0ea9b31c9ca5454d79cca11f471454cf9ad2533621e8ef09ccb0edc1728e5f1c9a10d47174d75860e0c3c56a4d6f876e0b9472f8443086e3cca1dbc2e507be0f842f3826300260edc3be94d71c51357e23f8e28876f0edc17283df07c2179c131801325de09941498e651ade175c1188d5f0efa37aa6afc2e5076e0f7c1f092ef1ade17542eb85b70526399411185e704c6007c02a80131cbe1d4ca6f8d5f1ad2363c385848b08e6353404d8d749adf0f7c17283e125de0a4c1db8e6504ca35bc11a4e65808239946a84d6f85ca0f7c1f085e704c6004c97782931cbe5334a678d6e9abf0474a6d8d5ea99f53643be8d68a99b1d6c3d6871d076e0b941ef83e10bce098c02a92ef04ca397c73294cd29c2103c21b8df102d613cca6784831e59538617283df07c2179c13180131cbe537e3be94df1de153361ef83e125de179c1318013052253343be8ebaa997181ca654d478d72351a1dbc3df05ca0f842f3826300261df41db54b586c628fa793c3df07c22af43cbc36318250ee61ee83e129a10ede79382e507be0f842f38263003a4bbc132829105260f747148d691d7600dc1978e9f04621d6c3ac87570e4e1e5c41383371daa0f941db94e129a20ee4a5a54e187ba0f6c6ed8c33070a3a0a1dcd4e1077212142418f150d723c22a70c3dd07c20e141d98e8305960b443028f150baa18b2a5ac3dd07c20f6c5a58b7316be035c1c28a211d060c1c16582d10c0a52d478a43b785ca0674a7183b71b560e1406f94e0a9c70414a6a80bc9e37181c78d4f279e4e538c1724f2785ca397c21b84410d323c9aa71c3df07c24bbc1498e5f1ade536621994d8a9c3376c74154df8876537634c8f02a9b70f741ef8322a9b31a646bf54d787be0f8497782931cbe38bc21b8d56a9ab026404d94d39d0639cc77b54d185be0b5430b82caa99f020c21b81051b6153361ef83e125de0a441498d611cbe10dc76054cb8cb218a26edc3dd07be0f841628ddb05855326a6485d10b9e38a2a64cf0f0bae3932a63cba906062ebaa62c3dd07be049c19154c182225042a5fc30f060e321aa5cc1bd029d52b6147948aa92308cc9dbd3b70bf53a26a4886091ce63a22a55c0a5059552a604c80baa923397c21a8f1aa91f181c02282390eae209c94d4e778b82) (ReplayFast.packedGroup 6 0x175c02282e507ba0f6c1e7833305a608e46f18e130ea60cf4134860905c61f743af8d7b0559391e72d82e50bba09b42eb80450666378c19e82350ea61d7c7234e5b85ca09b42eb804509e608d43a9875f1cf6070419982e50bba396c7644e7b85ca09b42eb8045046a1d4c3af83dd07b60f3c17285dd05a639ec19986ef0dba17d433882e504760f847698e8985320b8c32f8bc89cf70b9472dc33d1c8f0b8c1214e2f9bca0b9411d83dd0dde1b741ef83db1bba13cc2788e911d1e07041e783330d320b4c73f8e971d3219c414c833d04d2197c5ec4de5859a527223cc12108f11aa62eb8045047111e633b84d085531a840a282a91daa36a402285d725261d6c3d684791dde20d423c8eef008a175c6f292930eae209c27886a91d023a243028e2f06711aa66f280450bae4a4c3a987dd05ca08947238edd05c620ca23cc0450bae4a4c3a986a91d021f74172822505c620cc23c8edc9c8f13cc23b8ee89c77099c11a42a9828a0aa46d583390d3a1a6c6df843f1b950aae04a82ca85531a840a282a90555375619e836a855737ac0208e9f05ca0ce41558f150baa08e43aa870f04ce1a6c78785dd29b10aae3548e83070a0b941ee83e104ce0b8c1bf8bbc85530ce4154869d0d363aa421f8eb0855301142eb82390eae209c3a987790fba39746ea82a91bba1aa47448e130c0a4a6c34d8e0c85530e1471d82ab055216f4007831c9c770b8c1724dd5808a175c11c87530ef21f74172811d1baa0e1418e85bd05c60aaa6eac4f1008a175c11c8757104e37543548e890c0a38bc34e8f769c5f1a7434d929b1ee1375627984831d2136260228e5a8d4305147148d970d42388c34e8e41088210cc6ab8e2f1947011ca574c3d876a30f23b2c62505ad1a866cb86a10eca328c71d84eb066e3752651c7651c3e0b9419e835f04760f741ef83e107b636246ea84f309e2391c72081c10d320f3c72682cd19453626026877b837635823b2ce1f05ca0cf41af83dd07be0f6c71283390ef638ec09484dd1b121d9470d4d89809a1b940f78e73297215823bdc2e5067a19dc090831b0ef61e2c13783e506d13586094814e994f0f741ef83db1942329c1da8b68997b18243164ca384ee386c14c82e317751d961c283e519411a8670f82e5067a365c3b285b50ba639443548e1b07ba0f6c65183851c4a0b4c1e78337033a375408e80430d41328e1ee83df19451d9670f82e5067a0f741ef83db0eca37546548ca3066e38941d88cbc8ecb387c6cb8efd1b2e0b9419e8d61008e1d946c48f1a8ecb3584172826f008601540338e2f0bbe091c73d87649e370f7c1f083db15ca2b441818a029ac30b94137835f04760f7c6ab82971ac13bf670f82e5067a0d7c11d83df0222355c14b826f1ac305ac5554731848616ec18d4145a96e1cc40a28e291b2e38ec1978329065a37547118e251e7213ac6b08e1b05ca0f841ed82e307ca321a6c4c16b0116355a6b0c04307ba0f6c3548e891ca218141f2840f0f5e1ea43998827028e18b46a8c3b319951e1e3af82448b6f0b941f083db1e35051639894b707ba0f7c7148323065e046471d8dd509d6010c2e785d30b6a16dc172822507ba0f7c1948323003e39346cb8e511c461aa470d81450e5a1f6426784fb08f238d404f870b00be524c7174145828a05bc34c8e408e6352dc17287872992175c77e8329065e3aec6f5826900823ce4a3f875b0e62354427294dc9aa305140b794dc8f0f3c84a6287871ac2354494194b71ec213ac08f804505ca0f741ef832906463b3400b801f04d208d43ad8731028a05ac0458d88a5070114a5b9283081e1ebc3ae804525273e0c11a528389e213ac34c8f589be301146f84f8384ce0b92799c40f252618a26a8ce0d1aa20ca46f14d51865a0b9413480451bca08d43ac878d07ba0f7c1918017003e0f9434c836d1c0205c40458d509bf7022c14b4d7b801609026b0cf21298a1e1c6b08d7b1c1a52dc6fd82e504d2011411a875b0f5a103c2718e658d3238026bdc2e51ac209a40808f21008a1e1ca5b82350eb61c747968f331cca13ac0888d7a9ccb0b940228e649e730464a6d4f3385ca011413482350eb61cc4a5b8dcb1b76047c275814502de1a646df4d619e421e1c6b083291b49358608883291d9a358422086991d893c86a6287871e1e36ac6f58f210202010417283291d7609a411a875b0e3a3cb40888d689e5b015c0b580829e43010417282671e4208d43ab88271e5a3a0c16686a91d123b5478a86051e1318b435c84831e113cb6172826700823c8411a87530fba089415182e310663bdc196847905ad3c86172826707c20f6ca4e8e8305c628f45d48c17061e18046114f1b85c60f9460b4e8987ba0f84a554e6584d237c66af82349b1f0b9411d82968f0f0cbc3c34d4d822202423c3c7871a9a364c6c784431aa1363e0238435295e37c26a6c78705ca17d411d83dd07be363c22183231a9a005c00f83290532023a6c7c04505ca09b411b94b71b1e536c00b801f065239942218d7a9ccb17d4172823b02220a640464d8f8eb61eb46b7c4eb081d357e73d875a8f0f0b9413682331b561d5438784851e2a197c17285dd04da17ea354c3dd07c2185ca5546738136150c229448b804a0c8a1dbc23306974a8c31442e5876e11fc172834b04fe357a172c34b05ca122c6af85d12936)))) (q (q (ReplayFast.packedGroup 6 0x165c2cc8e7126523caa3b7c049051e3a22320c1010175183e5938f30899339d49948f30883f03ac97f876f291a13247af8f0d083e138c4e7441f81d61dbca46841f09923c3401f85cf0136103c3d3860f25fe3d7c1fe864102420cbc757464181d61c2c32084351e61273e27f8f6e8c8301542cb85990855183e1118e4a8993132430784e709c213fc783460fa5fe164c2cb8f0109da14fc7ad44c9883e026c97f84c90a863c042e7803f081e1ebc39480bf033a15c44e445458c2e18e2264c595016607a40f88dd91bd22e4220fd2ff1e823d2c77d85cf007e139c20787a70fb2377c20f84791635107e7a592ff1e82139c01f85cf081e1e9c1ff85930b2e16642a28df91a4a34444e784c7099203a46bc8f1f0bb6107c2df870b0c82026424c87d50c1d35e62cb85990856019c2218d789bf33d2c05981e903e215a42b58b971bd30cdc0e44ddf81664e2a6ecc5930b2a3764697cd2b0aee34ba6ecc5930b2a35062ba85791a811dbe97f80b303d207c47058df9038a37fc2a185930b2a1dbc62b8b530aea318a3b7c5430ede385c2e686070ce61ec4412929a8edf377c0d28de91bb217443b74ddf8b2616545c88d8d973a15cc5d0476f807a0b3c3b78dde9a9317449444d398a8611e258dc32f1d4d03ae58d8f131a922c6c78980eb1a723dd40b684111b1934e658d8f1301d610446c6869d02d63b4258dc5930b2e2c6c69c4b998a862e2c20a8b989c230564106852f0dee4ccc2d04dcf8f8220d2593c5970b32396a58dcb2716353526a468e10829302fc392872f02912c6e2198f369393164c2ca8b971a5e15ac699458999f634d41828c948a0716542cc8495815e188423344938a06140424a849324fd03ae0758f7509ff164c2cb853e81d73b2407589c91b9e1aac2c985951636161c2b28d490dda07ec2cb81e903e216242cc84fd09fe3cdc99484c1162a2c1437b8ed31dfa070c1d686bf1082206432182f915b13bf62418b1a9da71ba429286db066a1a926e7c5930b2a2c8c2938b12964f165c2cc84410856019c6c640eb96362c9c7088efd1f1a11ac241847b1ea2373c789803b0ba63b4c20787a9104e49c2074c0e901d61c2a593c9c90b2a39ec7b28b2709822c6277ec48116353ba69c986bc89bf165c2ca84de9dbb165c2ca8599085210ac2e0801d08cd3ab61ad82510b952a7e54f8ead164615dc5934ead8ad615c45954b1b9f02164c2ca8b1b16462c9c2b98b129637164c58d8b2b0ada2c5258dc5690ace2c624e4c9c91d5a3e042c985970b2a2c6c2b38b1c9d5b27242c9859708f63c4c7698e111cf63d942718d398a7e3dd24e4cead1a722724789847b1a73165c2c98d251f023b7469c49c9939211ac7a849c98b2e272436d81e91dd2349c24084831f1a373c96d803f0f5e1ca46bd830f256e33d2774c6ed0db612043384edd8b2e16542b485731a4534e62cb85951a52159c69c4ed389d63b2697f8f648e2302ec39187109d5b165c56485970dda1b6c7568b1f0c6e19c2756c5971d5a2ad4186830b141a518457e4ead8dda1b6c2cb8ead0ce218dc5644ead8b2e1bb40fd8b1f1d92373c7568d8d051e0be456d830506f62bf2764c5970b262c742ca8b1b1592120c06f8f810ad62a7275ac10109793ab605981fb0b2e07a403a8117020a283274dd3930d7d3a26032808e9cfb0b8c1224e7b8b2e1654732c12909b1137e20384de9b3b36d49948d9c9cb7019c21546c38dee1b0a723cb971c5f15a45c84e138d6a06641d44e07876a0ecc5784de38ba63cca6f0c22b05312a7e54f94431541371638086a49b7704b497c4db780be0912268c5bd09a136c63ae93348edf183404c84530f961dbc394875d055a02ec17f82349b3f067c93e82389b270b6416f83c1059535ee04d80ba8eff19fc29f44518136181c228476b8d0e51123b1c03d006e3e5a2dac121063a35ec11c42af8ec616d411987530fba1de4157476386321dac3bf875904611cc62da82388d43091418987750ec516ee97d840e8a9b1f243aa44778a9a4c22157c319045216f400782ae855301142eb840e83831a840a282e50552070474f8dab1bd63794020811d1d0611dc78185bb0e620b8c1214d7b8ef21d4a398c2e504d209b475d86a31e1d090e3988753046a16d42d8831b0ec2090a398c75f0ef21cc22ddc1451d3e16ec1724ad1968a04f455e45bb867a0ccc75d44779b56051474f8de51d0637ac17283df07c20ccc75d833d02de0b8c56841c185521a840a282e507be01142eb81c11b42364c08e84771b3e0ccc6d2833d04d208d43a9875f0ef20c6c2dd8677048e36ec02a805f1b6235ec6df84f102de2b9a6bdc3dd07c2143c21792f90b820094165447788ee35ec17283df07c20cf41718c7488ef04742eb804509d613cc2788dbb1b8a36fc23b8d7b8666369223bc2e5067a09a411a87530ebe1de43d8831b045216f42dd8243048e0a9402a805f1b62143c21584d7092215042a684551b6d0706172823b07ba1bbc36e83e107b6379472e84771bc239f427984f11d5a3aa40e083cf06660b4c74d86991d6a09a475886711d1111de72e8e2f1c8e11dc27984ed1cca383223bce5d1c5e391c6bd84f108ee3df434c8f6a88ef38bc2eb80451f0608d43a987dd05ca089411d83df07c20ccc171883308ee3b3414c833d177511de278869908ee3d0a6bdce070382) (q (ReplayFast.packedGroup 6 0x48720bdc1ad039e06ba0bbc17b03a205daa8ac1d703514cae1e4932aa9f30fd425e40bd817a2cbaa37d4f9176e292417f8c22a7b351bc5db93d914914b0e99492c305e5500ea8180712805544e0c89254aa230a24137910eaa1f01b4130550daa1a3fd41398fc6aa1b0a2c138915caa172ae45f7836317b13ede143826f1f6d510ea2191d0aa132c7c20a8b0ca67b082c99e55079572300429a8c0caa0b06641d5550380e2097aa80cfb704e63f0aa7fc4b7181953f67e08271221949268169249201d53ee8a5827322194ed610585392769539688e94e51f7153e6a7c8301061a28f2931c539270d09169318244a9f328ac1838ba8a9cf539ca7c8fbd08663efaa7cc43b088244b2a7bc213276953d62508071085953ce4ff8307157953c61968358a74f28ac04089fe8fa34e9c3e854ef95860c1455e54e79f8244c421b91388f77105499d850b0fce1eeaa72c437223d537e01d8f4725c252a2a6ed33b27234e442d254db896e30b2a69c4b7188d533e99985a4a99b105428554c595860c3c4ff54b9a9720c141858ba8a9732ebc1808c16a95f07cc08b52b3a6464acc3d253b58dfe4ed43d254ad84364adaa4dc5a70979523ea478307060a290aa47cc17061e28f2a3ec30f149503063938d7a817b0c3450c40038182000c05e547780ce4bc2a37d46f14860c2c515546f861a0c3c5d75469842a035408b546581e60bca408c811105a1992a29ca49288b0c0c6115443a36a110c7fb544185e2195aa1fcbaf17720ec45d65429968a0c145a5542783c207b408b541d842a070aa02c0670859500e32a8eb4a7eb128475a53ef842a045a953c04700ca4a9a9ecc30918910ede2ea83b68b6b19dc2da4dbba5fe36ea9e1d48527dd4e8e972947ca73b08349e15393841a507277ec5391df94e2e04c84709adf010c6b74f2d84ea3cb26cfc03d1b3d4d5613f949aa69315a4a205339840e519297dc6f728054b6e104942890a7522c4294ed18bc23b4296bc03d04694a760208234a53700fc20752938ba649c2944c56b28a54a0e1e2939ca4fb15bc99c4f8d8e0e4ada735c1611cd51d8e02287629f030ecca374f7d84324f627bdc20727453dd62c193549ee30fe496d4833844e20ca3d2c6ff0f493da616894269ecb3d947b48995075e23727b4c3b1076a230a7b2c97b135a0ecc4624f6185fe23827abc91505fa23826c4c5d709e636227a8d45904f60a247e14f47813218241564f41a70a0b0a6aac5cf008a355279bc6872809178e2f085e30de13cce1118f218e163c7e3a982309bab09a46ea4f1b8aee4b5a78cc21728d1384e1588e129e27168ca06849a9e07012c0454efd81020d94a1f4edd80de10aa769c1eb03c60712768c6110b953b262c184dc9d6b17a42164ea780d607f2735c24f06b539a629985391415395672a8d330a6e2caa72ac5330a722c62723c21501e207f271fc37306fe097271cc5dd048938861938325038d3876172826d04d23b326fcd4770105229e1058174914b229445385ca9beb0814107820b13f537a629a857521f1376632685ca9b3b039c31e849a8e13087c38485ae9abf114430384911bf218a26aec17d03da4d226a1c4e509e24bfc7804b99840e06a2414c207035503a607380e90e3e02ea003c00703d207c42fa84ff1a864bfc6ae88291b863d6c004813508f607142fa80091ede06842cb85950b3211a45cc8f469abb11fc6a1c4ff098e001a4e7c0650115213e7238b9289a3150c2688672905310e400347b78f6e1d6a003c0071a86164c2cb84450a7e273a003cb271c6617d40038101022220a46a4875b0e4e002401d884f1af63cc42358f1e800f164c2cc84bd164e38cc2e886ed0db617d43388485090211f423688291e623bd4003803b1a9213cc6af4d55850608d26a1c5970b3235cc9948d5c96370a1473548298b2e16646ce47a9814a0b1a263c439086a3c1a261cf570a863da220fc41f174d0026003846d001111c60d280be801303ac0048007098611a46f74009898e0024003850301d638742388e4b0f5211a471647a98c1202642e683f9007e39ec71f84e725b61e9c3d787a90fb21ca4413832f017e18b4710857108f111c62388e2d09fe10fc72246d38e8a1b4a263c0eb000e3b7479e843909fe3dea261cde9086a37d220fcd430ad63512004c00708da001c28180b305b21bb436d867101d635243ab88270eb61eb401e85d108d6107c7c3846909fe00247bd84ed081d107e2c985950cbe4a6c3158c6918ca18242b48e9480133c6474386092535001e075841f000e120475380eb0ba200f46a487550e1e09fc32f80091bb217ea004c09b1cd1001e20f8d551052120407586ed0db619c401f8e7b1caa001c23d8f00800f11ec2e6803f0012000c00385971df62c6c303865f253620943d885bf08a6131c2618d269053107c07588291c723a9e27f8f7b087e11ec78c4e398902107a18cc779063120a607586ed0db618943388e390c0e17342c98599253620a43938eb51af539a62c985950eb61c9c05f8e63833a161a70bc1bf0b2616542c34dff8c2e0b226aac41f1aaa11ec6f7843501d535566aa841e9bf3196425e4d5581d637d45938d5508f6110c6f74de9964e110c6aa4ddf802e1df26ecc5970b3217742ed8e6926523c7a6bcc7d709312e469fa81729637165c2cc85dd0bb6398c9948ef4939f) (ReplayFast.packedGroup 6 0x1f2c61f842d277a1dac25f854908a505d640495eb2a6a56a42b98659293e0dfc106817b0df6169440587cd101e1f9439b858b0dde1b8437686d90c761b9c9ce81751c2207740eb81572ba257a4a968e6b2bba578497e95cb0d5a4fb41d88c171232172c3268c3f085a4df4af8876a82f72024af59535285256a4af6835f0a6a1bec987880d2576202c3e6878f101e1cdc2ba813d041a06bc08086e72b9e57dc3a083ad173205ec0eb817f030202cc0b98075022e07cc07a95ef2bd20d8c60b8913122e1c4461f4741901257acad495ed035e1d04af483632bea2024af595a92bda57a41b18c1702ae0f5c2ba85350df603b4af9817d24791d06af6835f0a6a1bec987880b0f1e203c39b8575027a0834af581af10121b8437395d92bde05440f58173074e01d4ae583b30e8157de40495eb2a6a50a4afb95ce8e2300cc31d937d00b21c42afbc8092bd656a429a86fb261e1b9c405878f2bda0d7c0f195ef2bd20d8c0f081af2be657d62568c3eabe72024af595a92bda57a41b18c170a6a1bec987880f0e6e04f4106815702e60f5c40587cd0fca15d4370863b01da4df49de923d0892061462285632be312fc27ac43709e957beaec8358abdb14d437d930f101e1f942ba813d10121964af5949f0dde1b8437686d90dce4ccc0ab81592bd257441bc952d25fa53d43b584bf09ed4cc699885a0abd754740d74c1f983e0c1462255e998260c1461455e78c2218e2af2c6ad25f5578e1828c18abc306341e195df863e0e9aaeec22b045e0d5aaedc61b0f51576618a831f1f02572aaebc2010b42203c406873725765456a8a8174abab521c35683b32ba7210435f481d8b1e49f435587f91039574660e83051885573e6258305184957362bc95c8ab9730cc1828c14ab933e041d9818327ed571e85f85a7218157161828b44ab53306c1828c408ca319446ec54f3860e30520d7c8090db21964a37948f29e656a4a2883812a3e07fc10b83ef2aae0eb437d85352b8a15d409e930f101e203439b92bb173206bc0c181d702e60eec0828a40ab8b2d141838a18ab870c1c52055a998360c1c52248098c96202449795a8ab8315d409e859f2b7f4cc40b955bd958e14a456450f7a1ee138c87153e1a1ba439421b8fae9013202425b93e0ab6b0d8c61854598b4e439a9f0d4591012547c329864f2b694e1687e865f21f520263278653125a193c32988090a7256aa404c8090ca6193cad54809a7c253ec07986fb101251643278653041a49244078737270a055c2e5891906c6498c453892100ea04f4addd46911754e16a7d80f30dce4b94014890d04920de49c2831f06ad56e62038403124a1dac48655b7809a053a3b0c761063956d6ac8830f2b67245448c85caab63147c28e8163085956be20384030a3956b603a829ea7f708bc20385ca90131b64a2c864b0caa0deca5684bc86eb0dd49fd8249101156ae44888930b9524b6495892d0b95566e48f89210b955166325959b27b2516432594fb2b5324c49725459ab36192c9ec94fb28b20c2c48c92e4a66714d4106813d26664c3aad3d1c904fe448aad2c6af030e1522ad1d13d086e44d2acdd4612b3556862ea8234ab3f14dcacec53918b1566eaac93e0ab33039c9c753e18c964f82acbc27d229553ee116822b28c945ce8b994faab2b497c290517384fe099c8b9559387762eb2ac8c86310c2172aa2cc8e111c64b927a8cf51050e5162ab7d56f148d563e20c870aaabb55742cf53158a66081c2ba93148e7b148439e851cab1b55fc27a4efd82ae3bf2ac5d2bb17315626076938f82b64e3aac3c6ab030a561635f936ba6d606a2ac1c7910e915606356838ca7bb4f74a40538f882a19ec9c7557f897e1daaabec1572af714e4abb557984fe099c7e755778dee4e1aabac28b04e209f48875573827a05eaab8cabd06062b0aab7cc4706063082ab6c35f05414c5698a859eaad74ccc2cf54c7a98e55ac52182fd147955ae51594c7a98e0c2417f8c16aad30c7c946556787924eea361d3dd0d8555960ad8508a62f4c5c2d1556382ae05645ea556184920a62aafd2bd0b41557695e8828aab7208c361555986fa0fd2aabca47060e3082aaac6f70ae616829c7d38f0935554e0ab953aa5434a840bc5551896e31a23f8c577076a4aca3f6c20d2a811cf60af84dc83a7055c20a867b0a161fb43f887d30e7a4cfc0e98178aa9f09241b88298aa9b055c9c3485183ae21429a0c1eb06b91e9637f93410f49492637d85a4a437486c92454b9a91e2924a22d4451891527ea4f94b918920bf4611554b888610f4896554995862af41828accaa8f0deca5655458a5e349aaa1d26d02cd550637d88110b4954fe816865f205d54f637c933caa771bfc9315539825e07f2a9bc6fb24c554d66239533860a3082a98c5df084154be1718832832306640c884dcaa5b05941ad552b8c0e0edaa94c53d0d49549e02282348f0f1e1c3a95525803e022aa91c37f054142068478fa1087a4202a90c3810541547e1bd83f48e57056c3dd41078e56041a6dbc5df1b6d547636c951b86fa52b29a7c8130faa16742d2856503a64d3aa8cc2052a2f0ed441c549fa9722eda8fbc3632769408601e9021295143ae01e80032043527c11a41d1a1d610f488141cf830a4fe4a0a41ad835a40bc8108433202906b60d691f7087648220d6c4370882))) (q (ReplayFast.packedGroup 6 0x2a1a545ca8b060e0c0c67f4c999aea0c3caed4a8b99120c3c64c4a87abae2a2a539ca73060a2a1a6bacd070606326a500d5d91aea281c1828a00abb70c1c64555d99602284c1818adeabaf296c1828a74a0b7414c171905aaba34adc0f1835aab9f0f340a581c2ab6703b4176555d83065572ad6c03d2b414f762bb93dcab370f3416f5513832a544aacac6fd07d54e469c88446ab23011402090dcab1f08bc0979254ab1b2e0c66783b31a1133661d78cd8868b055c1a2558b860a324264ec305193920fe1c2883eab0b472c32f91c8aae3016402b916eaad7084c103820d152d557e7359454aa6b4814815843724315476a8e843f088a3fe2a8ed1d908824012a8ad1e923aa110c80054f58c360b2a489c913170553be10a80d3022d52be2f4842882c3078ca57407381e2058403954599a162e141d98cd0a88b2ca457f9429860a2b72a0dd219246a10f48155383ab5e565299ccaff04022e0a987c22d05b1498630d82d896c70e9c165491397460c145b146ed8dde1b8437686d912253d8690f84372415028e05180a103f93766035842c9847186c1634925822e03cca4f4913a5fa098a422c1eb06b12026012814e8c9b04f42bc86f70a6a575a323d25729010e2e29a85752ad50c961bd83ee835f15ac0c2923c830315dcaaf933882eb081c0c1924924d60e2a0a9c325054102f6116822b045e506a03cc0bd16ad01de03b807902ea191c32284bb125901e6404807700f2191c32295ab0c8a1924323837f0b36180437386d90d4a14fc32685251bc2054c2e581af03022464926815706c656b4abb464d8dce39ac94681651d6a4fec291417580ee01e40a98174872701d40b9417580ee191c32283932b65054e30086470c8a0e0436c83ef075a3784a2882172a3e519cacd892d2b5656442e58789117501e603c86d902ea52b440480770c8e19140a9417580ee191c322880906fa054e32695b280f305d403bc077159a244ca8e8c4900f25544617836302ae316c29b820b0dfe53dc0a983ad16ae533c9c38215026a01d4a3481ed0216070a03cc077122654746248809293e01e4aa847418bd253d203cc37918b62b3429b820b126224bc61186d90c761b9c2cd86ff00f2318429f86a50bc21c546ec8c528e2b10543a085a480f30de4498892f0dde1b8437686d90dce54b497e8dd90db21bbc37686e10dce0de4a9692fd04764a340b286ff1cd6316c29b820b126224bc611863b18a63ad432b80ed0ed618142d28133101613743b887cd05da4ef438a884524aa316c1bc8079063e2d5c9908c3a8e2b027c2a0821516ae4c8496c876d0e2a114a48bc5e10c05244e03b8c5b159a202436c946f14925114a28951f0702085c63483ef16ae0eb43c4c575027a14d4104807d0b3e570440681d72b151d06a06937c8e2308ac14b464d8c9a172c7ab89068c9b242417e88e2881b09f47e643938c8e1914404959107260c0c48343938c8e1914404959126220c0c484417b827a082c1da857910721e7c3d087370e8654520bac6450c8e5644404817b02e90e1e75a852282eb191c32288092b2205d498842a7882a141a152c40708061dac49241dd86b20d5c0b0825e835f24344859310830324cc49a85ca82ff55c44ff417b92120bfc47141759ec2241a0aac5792b09054e62d8c2f027f055c9994077901201dcaf594ee82731054a2c90e480ef06bc25b8076813b578c61f4077901257aca9a8539035e12b440495eb2a6a08340bd86fb0b4a56a4ae7817500ee04d40a98573101a208c4058771035e08542c5863b013a57a41eb8363182e30fc076871702fa0604ae586ad290e0d0c17683870d7d027640495eb2a6a083432c949f02f61bec2d295a92b9e05d403b813f027215cc1bf880b0f9a09940d786e10dce39acaf095cb0d5a01e4043809d07624dca04ec6e72bba0cec31d8c171232244c48b8369187e51543c4937d012a563a03cc6e71cd651a40f681f301de02740aa407782a605d440495eb2b9e1964a4f837f2a6a08340bd86fb0b4a203c39b81af042a18ec0b9807500f212b4a3481ed03e603c4077809d02aa57a41b18915123251cc08c814b00ee0604ae541558dde1b8437686d90dce57741ad945525fa171c32b409d829a02720a9c175101257aca9a95a92b9e15cc32c949f06fe08340bd86fb0b4a202c3c7880f0fca162c13286ef0dc21bb436c86e703ba05440eb815702b2054c0aa81692bd2574473595dd2bc20d641ad95cb062a4bf4356839327da089c1f28c171232245c1b482a50b961e24326870b1d6a1034ac64175901257acae795a92a6a05ec37d81af042a18ec0ba8135027204fc0bf95e902ae4e1c03a84ad28d207b40c095cb00ee0ec4a7b4077982e244c48b8077187d060637083c32856576c0e1417f901257acae78175026a54d4ad48659293e0dfc106817b0df616940d786ef0dc21bb436c86e71cd657740bf938700ea12b4a3481ed03e603bc1ad92fd0cae171ca2a809d819e498423d805280ef01dc1ea820d0df6169440587cd0b1603b49be93bd0e2e10f404e81870fda0044313938282ff2024af595350b16202c370817b2bc2572c35686e70cb2527c1bf95dd1cd604fc09c85730fee1f343c7820d0dde1bb436c81dd02a2075c0ac815506b20d6c9f695d1062a4bf41d88393182e24644898917054e0a942e580110c9a) (q (ReplayFast.packedGroup 6 0xfb2231d6d10b96118c2b056df86de4b4ab6ec1990d6a0e9ab6dcf6709d63c5ab6cc3b527e55b5e2f28e56adab586c68353f38af24fcc9a556d38efa00642e556c79e2e10446c853d1880a5b1a0c9c193005d0fae9e883eaa6f706649bd56d18d62172ab67c0190056053a404c01510115b366a48e2aad9701249d756c9ad6e06843e388030af55b1e30a85caad8b143c78e56c385c23862b60c6590bf55afe00f814ead6f16442c696b6ad7b36f46ca8db3292a3702948d291017d5aee2c8858d0c0e1132b5cc28325395ade04d844ead6b06842bd56b38b1a163c08f84ccad63113c3d887fead5f04a401756ad8cee0c6ab55c4e71cb95aa630384529c77175c71d53d78132408417185b305590c6692493d70a150abe134833d04620abc3a985bd06311e9610987a4ab470f7c34086f0a47f18cc2e54fc380e23f0a8c4c5fd0b95460e91f82629faf460c8c4843d1fad552e83a907b086a421a7decfbd2a96568a7e1c5f108593ef67e18fbd086a3efab53c6830a413f961cd94169fc75a9c17a4fe19fca3f8c2198fe0a7ef060c9fb9396a41b007407b82610125438e871920d09d2480ab53c0f705915a962f38260a4af1ab49cb92570d7d5a8e1478090ad431aac2b686ba9d8f052c0a693269d8b3b1c76281fcad3f19f42e5569d8e0a4caab4dc70529595066104941888cb119425356998166070ab4bc0b303815a5628d806f085d5a4e33f8520a8570f0ca155691809e1df206dc14d01b6072ab47d68b179228e41818beeabef52fcafb54af885252bcb46c5ed0de15a2eb45830f060a28b2b45cbbf060e28cab44d3e505f21954a575687a90a00bc993806505f14576133827b22b95a1611582faad071014200848ead03130420a9216acff18e42475201a41613a4900567d948a3104b3dc30f18b559e61918338acef170431c55998c7a5662ae7c1e503da034ca0e95cf029a51cab3ac6130c7159ce1be83eeace3037c0e54007800e03aab37c5d709d6047ca4c52a9820a4aa4041566d8bca180a790c22304d6015c790566b84fa56b2b34c60729492cc65988b41060a2cdab33c3b1166959861e392d0acbb100cb2e562dacc258b2575c36706c22baab32cb7d19920ecc679558d966e2fc41d98bdc974f0ec45d34b7996f25632b1ac2f12c69598e37d86f71a155986b1c830b2cbf2e0c68485711a0558e669f8d450ae22e8ab16cc09181e15c459f5629ac5a58a2796c0351e59457e30d915eac63175cb1c55fd837a58c2a96c2092bf94df6321937c8d0f1a1ca9655038be2540a249c591092503a604b80e89af316446bc54038bd6500a333c667122d59762f485caab7f0834adf565b802e007c04756598046023aaced59d158d595e08882de93db27844f684c113a9595600c8021011d50ee033943aa6274c4c72e9206aa8b55146985653aa6e54ec5f744a58bd21294a02563580ca58d2b28c6fd2679324e17e830b1925593e0798116ac9b083444f564b8bd60972b24c2b12be95516aa28b172c8f149c58f55458a6a5512b22ccab06ca2bfab21ccad06ca2c02b20d1c905163fc2b16d62d05fa0c2c64d5629ac522fb2b1fcab92b7b2abc1828aa8aaf32f3c5dd830517b151062958c0490231bec40885a2a2bf17aca204fd1ab7a14c429b8c5484eb3f4489382751f893f468af827504d23f428afcff704d6457a13ac28104ea4442a8ec1570717081c09e838aaa2b5474a8a5575810205e27cfcbaf29ee2ed27cccf99086a3e7a733c09f1ccd5406aba95792a0158f65e18be9060a3002954d2a9046158ceb19828304d23f3ab19d6331fe958ee142826b22b958e62e985cf22a158de2e885d50bae483ab1ac5eb04bd58ce1368fc6ac6301346b0562f86022b52b16cd072c570c046455629981a0c145e348f191e258a44d48301127d58a618582fd12a523c648188e7060a23c2acfd59f2b79589e29e84da98470bc46115625a13a05ac89154bd813252f2b11c5d7204158461d7898ea673584499c555d840e557299cd56b2671584eb098b56ac43084c10588aaac3f32941b18af6ac3b06142b58b98ac3733141b18b28ac33049c0a75617886e41fa6f4c13d1bd14f5610093d4ac2b05b485a5613875e30ea756c3712bba3ab2062c2b3018a0b62b08d56b041608145504b79ac220ec41da8b78ac2333941d78ba487530ac40c683c507514dae356818326d61b02b07c2b107820b5ab06cf7b24d64e5ab05ca1f14f157ee21b9074abb757ec18795da9aeb35d451356098ae64dcab03c523133d581611682d4848f017c12356038c6e0b62b00d3ed10154d2e2bc934a9aeb57c45104a1f943e28841d98a6a8c8f191c9cb4a679aea299a9acc58126b157fe441894f0606269250fc3b1076a287aafcc307192152fea5f95f919f157f61058201144157eeaed8303193d57e61818c92abef29c4540830514a957d61e083a8abe7084c2d242ed85460bb2545ca8b14f1576641186ba9aeb57641878d74939f0a6402389ce820f041c2d155f1860a286aaf7c13309b95766aec8cacabdb376429155eb878e0c92af4c30716bd578e37086e70782211618f8845074d576e6858307191d54c602f95309933011c0454a6794c6326453355d9860e31c2789c6f71e25575e442830510e135d61818c7899330c145264a8b94be0c145464a73951629cc52b4a879932) (ReplayFast.packedGroup 6 0x550c0fe4deb8bae17448d94dc98a3607f26d5d1b1238613ac85f4d79845a5a126b4c6010e020de43524b6987be0574a9c87758d020d62305c32106a9122e9e581c2862f4c4433840b785ca0f741ef8b35047a2da2000c001016e0c5c16b848b0b6f0cdc0e0448b862e02dc00080b305b10c5e71483171b56122c0828d690eea182c1f083dd1cda3bdc0008f150c0e0b94ad685b70ea6197c3af87b11e1e36dc2288ef1092251da245c77509151f261d682de8eeb0b941338e288c170b941ef83db0c160bfc17e8301047a32b425c8a628c170f841ee8e6d1dee000478a83171b56181c24583070b6e38a22fdc03b033e02fa2dbc5d5069656b2245c3171b560f841ee8e6d1dee000478a8e292b5a00f4060c0c10eb50c9e30395ad007a0edc3ad830701810c5e1728e2904ce379476a80011e2a17541198757104e0f841ee8e6d1dee181c78440b7816e3aec18b8001047e0c9c2db84b9091516de05b8ebb1e4e0c5a245c0b71d760c5c1ef830507a330bc1b18acc864f1bbc1f083db291e520ca29431785ca0f741ef83e107b6305c6148dc9067a0b0c2458e9e847f0f841ed949f0972531a05bc3dd00023c5405b823f064e0bf41828316864f08fc0008f15016e527417281f903ce0f7c1f083db185208f45d783270cbe523c7878295022d0c9e1ed80011e2a02dc172823f07be30a411e83dd062f0f841628605076e38a211fc3dd07c20f6c60b8c15047e017476a423f87c2000478a80b7293a0f7416292eb091e15941ed8c170c0a0d7c17283ad0f4a38a46108267076e12dca4740b780023a0c6e480b71daa0cc478a8e292592070205bc3e107ba30541ed8c1700bb0ec4612400187ba079c0f783e107b600041d6805d294e3a0c6e485b7182e305475d8385075e3a7c5a283272d32051202ec00107ba0f8402e8dc90c2e0b441658dab062e38a401e82e504ce08c43a9875b0e4e0ca474f80b7047e0674404423f9c5200f41f083dd1b9239b472c8ef6816f0f841ee8dc91cda3bdc04d83fd075a0b9411281e707be0f6c6f5930d033e047405b870b060608fc5b5431787ba0f8402e8dc90c2e0b2c01282d11b5600041d683df2cf20b947148267007a08c43ad872707ba0f846e48e6d1dee026c05d83dd07c2372430b82cb003a040408294111ad101761728e2904ce000411d83dd07c20f6c02e8e831cda185c1688ef7059636ac04d801d007a0f4419a8ebb07ca31f45df8231062e0a5c080941087a30eb41ee81e707c20f6c6f5930d033e2d7c5ae83b116cd0c5e3ab87750eb61c9c18883af016d017617283ad07ba0f7c1f082a305aa02cc0a281c11d3e0e14637833d066a3aea000c2e51daa0ab47418dc9000235a402b827100ba0b4c6d594d72dea38a202ec2e5000235a413880571daa0ab46e48e8300ba38a401b83312dea070202ec3df07c23b541568dc918260f6c18b8c1680033b541568dc905ca0f7c1f083db0002017471482671752305c6098295062f3aec1b18abc80bb0ab46e48e8305ca0b4c6d58e291c9600f41338ef710661f7478f400180020b9411d8d5a80030b9478782731daa0ab46e483e1000236ac1698ba880030b9478782731daa0ab46e48e8300ba3bdc41987690fba1f243a98e2900020c5a156c2cf294d0176a6a82e51e1e09cc2ee83dd07a20f841ed84491ce63a0c6e48bbd177e38a4a64803d062e5bd43a9875b0eaa017c02e805b0fba1c9c3878ef1055a182c2fd8101016e127410281831af22f022fdd68b0bf5392e7398e29007a53541728e4b00be382c7784e4b9d060b946e482672de5382e24e94769b930b941718e829b0f361c87e920909d648ba6c3d0f709e2139490146298416083c50844df8c865622113c22701321c2a264ce4b0992137c23f8f0c8c1f165c2cc96e289bf137cb7c8d8689bf137c07584350c1d137e2eb80450992164c2cc846f022212f43368f4b0cb23e1c303862910561d7411a8e3b04ca4a9c73a44c99b92132478684df1cb913262648d871c1609940258e950972023413380651ce93a567058eaf04ca180c2f382671ce9382e7058f0d1d2a11a47a54e959c163c3474a85d508fa3e1a74acdc91c163c3401e82350eb61d5c39388270136164c2cc80bb020211f425e94cb1f0d382e6e4803d0bae08d43ad87ad081e137e97f8f5f09d6138c00486991edd13266e4803d044609f408293291e620fec74a8f4b01365be478680bb09921c7c38584df291a382a74ac5031d2a40842eb85d51e1a11cc7c3532984fa132401e85970b324ca473a93d71e96140c74a82e32de94f5e9eb96f91e194f5e04d83fd0b32165c9948e750806041413e84c9007a088c05d871f0e4e1f74385875b27ae137cb358e9500123e1c30b85e52da513262cb859900ae016426456f98b2e1664221843701d65b8c79844df823e047426f4eaf84fe03aa26fceaf09be3d7ab7bc47d0ce11b0e37b86c2adeb0264b79d6f30b6616c4122c24505595bce11a87870ea616e43ee82ac8f0f1e1c11a56f1aa0603fc7e156ef8aee081c9b956ed8ada210ab75c07d02e54fae2b793ea8ff3078c95b46c58cfe1472284c6c70d8a130428485490fd31fe43f456e987c2194c37856e7842a034c0e45343840e4d0ab72c32d25195b8e2f284288327065c0c94de79dd63b5c2798de6a7a35b449e88560a7f34fe435f56e18436))))) (q (q (q (ReplayFast.packedGroup 6 0x2f9c924940d26f92406b1f835f2ca6055c1b9957891cb2404472830511dd4e9e2bb9517076a556c3ce538b8c22184c3785367a6ce527a9bbc8ef10ba0c0c4725367a7b201dc3b45111a2220c341858a06a6a718d42e54a8d951a0c2468550f7856243da994c30b14e14a8697285cb0c2e499293dc3cd039544a68948ab8a4e32e5467c8d310fe234d2673c6110c2e4d1a5d3d45916f72e9c5bd83b519cd2e9e1d78ba6a2e30b043279346944f289c1818b64a2db19ec0ac92a126ed457609992808ecf4a5c3b38832a2a30ad416b5141a262450c275909ca26f14d469d512994260c24580511193fa2abc1878ab89eb3057c7ac510b8dce1b643525109ac6e58c489b85cd226942a61e592e89def1c1477b509188b2188a7bbca8118020c2467c4f6b861a0c3c5f444318bda19fc2184f699ed209cc13f91109ed3454413391749eb319fc28f4f4389e23d0c7ac828904fe390419a90909eb33d0c88790a9066a38027a1c26f04e6099c72083352141324e6498c87060233e279ccf3905fe0bf45384f39990e0c2452a42c58c2e0b12790cf21221209cc89a4f2184fe099c8b64ee39dc609fc13391709dc74504139910a94ef09cc826483b907629dc7714f1f83ca0be253bc2ff05fa29da771ca5d06123232754c3c925d13a3e8ad82e322fd3906700910504e64492700c27f22b936fe06488089aff44a419b909c95f73c7c57d42c59bfe0b1405482f89a8f49eca3f4ca7a09a06848504b5d8c2e0b4431c47cf851209ec8a5476981e60be2249c3d909264df2306d249101e1ef4a1e45fb80ee19c22dbd3a700fe01f455345b585721acc1d54489856a2152189c7690ee60c4a239c49d1f8511c613092ef00d249921c4c04900ca0a4c0474327893a10b20a1c00d02850bae12482f88357060c1d981aa839f15c40e742af802a011c9b342ad86c64f1a02dc05b14760c3c5f840b7a46a197c91b405b86160c3453c404f809e3aa402d832f1c01016e720804f1d5252dc7ac805b1ed613a405b8ee30346047c17281f503f2079c0f78041028e1cbc3ac83291d8a09a4a3f40b7809e0cb4754405b80b611ec000404f9c82013c15682eb016e016c000848709120b7205bc0b7055e0c9c01e8dbe816f3dac0f3804f1dc60bac7478385062a0f740f783e11c020ce40e381a316ba0dfc05b4327809e3b8c1758e8f070a0ab417281f503f2079c0f783351d8a037c65342af83ce013c77182eb1d1e0e1417281f503f207bc15742eb855a013c771805b00020b941ee83e11cda3d0c175803d1b7e0b447bb85d504ce08cc3ab882709123dac35c927085d70f841ee8e6d1e860c9c1758f76864f0f841ee8e6d1e86013c771805b00020b947b48dbf04ce08c43ad8727064e121c7b54327813611c2175c04f1dc617546a382391ed61d6c39385d500b600042448dbf013617ec9a98e00855b013c771805b00020f741f082ad1d1e529c736949d1eee3d0c6df803d1a8e11ec7b542ad809e3b8c17283dd07c20e141718c14809f0cdc02d8001064e3ddc02783fd0711013e0278dbf1c820c9c7bb82ad1d1e026402d80011c02047402082e51e4235fc02582ea864f0c9c1ee83e108e63a3c161801505d511ce720804f1b7e0b9417192c8864f3904700804100b600041728327055a3a3c13382e304621d4c3ee8833071311cc7a14327809e390470080411eee0b6408e8326809f016c000804f05d7016c3be800080b710249c585b72716390402d8f6b1b120cdc700405b9c8216d47bb938b055a3a3c2eb804504721d6c3d687270ea61ec43ee80991e723aa41fc82e5044a0cdc700811d0e16017c02d93290c1a4a6c96c88331cce35bc22994a307120bac24d87cf27d54e2e2da8f771dc64ea4240938aa753390479c8ea91dc616d47bb804508120b940fa81f903ce07bc1f08dbf03823da47478385055f0abc19a8ec4a7173dac72080450bae1b940f782392d5636243ad8f591c021c9c984938b0ac239cc747532988ea3d0a79cd4b71eb210240a285d7065e380479c84eb065a367c77145b58b6a3aa4a5b832f1c823d6470084eb1cb916d672085b51bcb1f743a986a88b6b39046f28e8f0ba6011411c8757104e4ca40598409038232f419b8ee3070a1ae42da92d91ed63d6423b8f42a65337947478dbf1c8200fc2e982e527521f74953c2e31e8d37966f280451c8137966f28ee307c20f747368f430ba64a9c9948dbf1c824d4e04d8607266a4d4c3a9875b0f621c9c22980bf0a820ecc98485b51eb14ca66f28ee307c20f747368f431c82351c2418f6aa54f379477183e107ba39b47a184091c025a5c2e98dbf0136067c05f87270eb608e47204de5866e380408e8de51b7e00fc193cde51b7e0f841ee8e6d1e860b940fa81f903ce07bc1998e411d8a09a419e83270485329e19e8ca6a45f0dbc13052038166580a8e1c0df2b350c961dd8324a1ef0f0416a4f878aee1ab41d986be9edf1894acd4f5f89ce3d7a709c3c11c253d7e2eb929a9e970124b574f3187ae055c3a54d5785ca09c46ab47e383d60e9a27cc5a109f21f8c406454b8b464f4c2a54f2786fa3c3278fcac71e2b0f1c787c7052ce53c3638383ee9e130dbc1f64ef786ee3bc634086a49dab14e42d24ebb8a9e135a757d5ef0ed53a7e1e696e69d2b0484b564e838ba208ca73ac63d271d392e2ff85ca9c53) (ReplayFast.packedGroup 6 0x1b84246855b1342192c4d48873123238444cc863b0dce039c20080df0752123c4be89b10c4a0f5435781870dea3ec44d282110a013ec6200848d0b52192c202891901be123c3128fb08a031644201840728da15a4789934910160eb43fb8819249e152428096068ffb0ac416d448d90e616a432586e729ae26a448c93bb0b0a231c4d8899b0ffa02cc246951129951ff62bf89a113621614463818513364eeca4087fd24fa267c2d395ae8ffb1ff43a294a6a05319fcad745a98b5221cc2008405096a2694108952f2af2123c059891901be231c4d890290aee203495d94d4a1c7438c88084eb246555e631b8918a0533deca369028aab747cc4d0552f890254bc2419543ab362462a97c5a91232231c25a89a5090626c49b2960d2995505629c889e8b53535c2d48625090212147d8c9b1133626a437a8e1113323ec4463858113421aac2b694630d753ec64d486f51c2226642028407290215e4a3186c1282a3ec2a31c63d10e6008c200801b1092211c3ea882d1b3a199421a843d011640422d4d4d70b2626a448c8e11133218f42c883e10b8e1004202952f091e15fc2c285a91342231c4d881850d56520437a960f05b225f435b82a307aa1bc41c8867928c554bea9789b0aa73479c8f584e723b154be439891901be02cc9dd9517a996231c4d4899b2a230ecc0c186ad0dea15e49fc54d79c2212f2a6ac1ab2997583c4be54a7a696227a7d8c6a71f61520648c83ad076625f415882d48b0316048f9543d8cfe14f4ad7543b876652029ddc209113d4b162c191f29c231954708523592fa1aac9bd89a0a05326848f988c69f63156c4d04e118806101407f84a691cf008c00d808a906f20dc18482fd10cd20de42f830311cd1d3625a874d1f624eec81488371c2148c691884eb21fd384696280230802006c201853f24324814a9a8435011e180491a4837a87640a420184070cfe56bc29181eb03e6493c34e8699287a1924708943d016612e4a29883710e626644d8889f0422039c37b807d020d514e8e684431fe520de1f288368c93100c2028649094d50f6011801b28f2022aa1dd2c5205247cc4f489f52876277420184070ed625c44d285c70b8619fc456852304160d8c0ab81eb03c607cc0e38135114e1cdc3cf88390762263c49692832dce57faa1dc403080e130490b841509562702962c5330a6e22b2814d1f3205227a42b689f4a05347cc2b9856713dd3ec63a6802d0036053c25c888d0046100400d885b011601f481492c5202213ac7d852c589d2139c7d450298802101c7d6902909e640328f9c18f27fd38462008403241640444c2c43d23e520de200840323ae477c21b90028e9b233c96289d1096a4b144e8874d114608243e9c4b710f11d3696289d11c2205f40c6898507aa063c4e6858d28a6072c09a81ed13aa53544ea96830c4a275c37a84a9114612dc4da943d10f2039c03e81df0e9a1d1c41b87d30e6e19946ce843902e54b16708818f139a16340c6898507aa07b40f0817d299621e4108943b294e266c4eb85692772228c4ea943d258a4cdaa6ac403080a18ec31e84a71369529e7089453031e27340c6898513ae084c1d894a6a997514c708818f139a06344c28401080a123c31289d7299651844cd54cb84260ec49a4543b8806101407280e7287550f6201840702ae0564a1e481f81fe207a708ce1128a7037c4904e11a7fe273492781cb039204d410b82150432228c4cd887913a2514c4c289d70ad22484708835f06c6259ca5bc31f0ee9384620184071c22272c29186df07520c0c4a254a788021014a535453839208644e881ff27fe2734200840528a6275ca53c48f28b318949a454538392085c4cd83b113ad50f64b3876b139550ee4da881f12894fae1bb83eea7af0ddc340835903c64ae29e3c5fd062d4ea61e3836f1e194e9e5158baf176a2cbc5dc820f274d35761d886ad1ab94716b789264a28f2d2c1848a18a24347148a382892241471613f827b23894d9e2558fc2a22f0dccab4510f952e58345784eb5a7fa3ad417c50558de2154c26e504584364ae27b4c31f1e870dcc3ba4f21895a3f0a480c9011f8612b404849019202019c9fe8eb505f203cc048490192020242771c1c3031a5342739c4b926cd1f463e8937c9caf0c7ca684e4187625202480c901095a51da480c11528b6240253bc577040e4d7a480ce4114ee12e403a84b7120258a2720ca771b9212e4a81807508265a6cb1f84ad1cb61a1cabc81571c821a9437987032c520834b2993c71da93906b1f957902ae149429e9629041a4ea26e4c5ed0cfe395a1cdc61f07360b2a53bd50300ce38047908a771b923b8a700ce012a2239026e4c4b90222043408a8067164e127472d842d0b82023ca1a846708da11ac7a1965705b20abc73983991b9251d27a1d45b293d3c86018808e94ef540c25c943b1e42044453b809b020202ec38f87290e4e1ec43d7875b208a1aa4033811114ee443c116809b022a4fd459384031c9a3d0c41a929b1ed216cc30b84530d3a1a5c346854122e61bc42e5967725aa12dc24082cf2816453c1f98a9f0a7258b27a1cf4320a9411604d810101761c9c3ad871f208a443e21f90558d3a45ca822c7dd0d52445ca97910e94ef41141338a76a08b415413f9044a78f202c1b187cd177f2efc9be8be6a753594c1b1950b177e)) (q (ReplayFast.packedGroup 6 0x24d415289a50dee162c4be8107127e0f644248841102620642ce86790a97149429395af133d124e249898f07e6231c06a84812a85124e15289a52c9a0a944d283f3118e47cc4d08569131e041c49f863f0dee162c4be83d90806101c966935f10160eb43e687f71032246433c80d32dce493c0be85230a961524256899f092626624c7c1070cb249124c6d68301be24624bec405080e1ab491a4935820e24fc31f8643135212ac4cc4929820e24fc07280ed10e612b44cc43f3854a2694202840713360fcc9bd897d0766101c202937b12fa060c44f813d26290fce4cd82a5134a15dc103819d005a100400d8403080e26842c383f3133e1dac33f895f2b5e227c0a781570a4a04f487390df086e57021f9c577040e1bdc293927d27a61682152c4b513520a9425b8872854b490c083c10707e651844d8893512fa1ab44638929054a12dc06b89a52c1a29dc4c0c2a3260d24d608394611232041c1f99461125226c44638407080a4dec4d082b1078212dc06b89a505b6081ca2c4929820e0fcca3089b1118e0eb41d9897d1232237e15888d581ae0b522d4c5a911aa237a246c53f0efe148a1f9c10728c20a94079928312fa26c435683f313521bd496289a1091a189425b89a50ad250542ce8795abb22032246c107054a034cacd43f38972041a152c10728c22462083c48d054a041c1f98e210aca1e5425a956711be236410886f70b46203c39b874b116e3bf4446474b8e0e192c01485c706f657ac192874b1f191e56710969d11b61e5418688b68f2b1c14af588ba87e7041c24682a51c420fcc1ba836f0f2a24a4b4e88da92530c3475488b68f2b0dbc01485c70c963c349d48f8d07761d2e0f28fb087e75a744604107891a0a947108565020e1d2c1f98794923b19fc2914795a736384420184072cc21e544e2899712f227d407383d503061dac9d489e513f21bec9c947958f2a59841e3891d12e20dd49d488ff061a27ca48ec3b30d5a080c53b8f7b2c1a189440682a325760b6c488c0b303551e569cd895b06ea4ea4476830d13250fce3a581072736388410185651c22008c2e18405080e0cec1eb8157078e59843ca89111302263c2c880e71ef6202c38b817d030a26342b186d50dc257ac1f982611e3d244610185651c2224444e086f7123a4dd42d0491d8a6a26d2488c18302ae0f5c101859101ce1c5c0ef873f0f2606ac9cb80b305460b523cac3c7040627144cb89f50b22039c0c18f31102e4cdc79389f88e973884708874b01ce22823a5ce110f2a041c9cd8e21040615943a588b31132226c35683b303060f1cb3093a906de0fbc45688b10dae580499b474b9c221e549cd874b0306226a3cac59111411d2e3a58817116659847bd88ac8e970f5c19d939b0406008c2e385c30806101c3ca874b02a2056c48882611166226c45293970a460a8c37382f49223171c2e18403080e229429186d72bd5041e71082031c22171c2e1891d126a1644073810706ea2434a8f892d1ef6205c4888f31112524462028407030a060c494937b1221041e71089350aca041c71088e31c2224742e385c3020a0c3449884b5125a1bdc7bd880f0e6e0224ad58fbf04f64f044904fbf88063efc20a8efd2b71041e4718e11123a039c49a82030b8e170c1868931096a24b437b810700f6224a454c8a926f6226a4eec403080e055c0ac89710ed62772710c8631c4259844414e21ad3a216c710888710c6222c9cd886f2c1a0a8c99683c703ca4ee2710d69d10b6081c70888770aca18f437d85a31026218c3828e1110ee16442018407273621bc1ea8e21103619e41e393eb07e621ac0f1867b0a4621f2784c86b0ed621f2710c6ad11150efe0f083f0854b1234152837d077e3c2425a88830c96008c2e18f8d1e1a079410b83ad0126216c13094831c42189453b888a9e131c1c32583e10b8e0ddc34092b927d607840f181e503d24ffc3ba932d0de20e5435b4e21880a101c353855b10fe1aac44543bf910e384443b85c3080612f410f87090a7a514443e808910ae217c3018415010217e480f42a5891a0a9491982170046170c1df826107923c221dfd22f042e00a42e38e21256e0fb436c83bf28c53886917802924b207b410b85c726560f2471086d9248e518e16482f4a467085c1bd83c907d948be10b83cb07da0dec06f8f190db2085c1e583ed0046170c925922e854b1234014801b054a3c54070522fa45e0be246ad23313e90a9646a9683054a22ec45b8637061a236a152d6830c4a2354152890511c64e6c31b88ed12060ecc3568f1b2cc223fa152d68311aa008c2e385c30036518c25a86370cda0234a8082611ea224d449682a5112616dc1af81592af5518eb4185c70c724e6c1e392d1061a27e44c993a513e54eee36a83f2a46715ac4f74fb18592499246ac401080a123c46a80290b8e3ec4383832506f60b247c6910183ca4cb27d8c5c70c71235646a83c70802101424792d1273618dc4f988db132627e44e8d3751ef5235632c85c708021014b3f88cf8e0a57aa2d4c5a90ae215dc4f445a991b215a446a45018a0215e42bb89d08a03233c2b988d8891b38442008405080e26642d486e10c9626a4246855b134214044638fb1091e18944d886f50d5615c4a4094630d813ec624285a90a02231c439864b123226c405982032a2d140620384050b52) (q (ReplayFast.packedGroup 6 0x1ebc3ad8343228644344398d6f048e427419e889e871300e400d8023011e09940458101000a100420184050446175c02282350eb61c9c1fb8435071248a21fbc0050806088c0228101007210042029211071304446bd954a863b023425c8602844744e421a914a813f0014202913f23c6175c022827b046a1d6c3d6840f066e1f8a008c58f0b1a134a002c02d0802006c202840723f247f4898809f04460014260801120ea00f404d831d04721d6c3939290863b00e420085d1240e0cbc19a919d071240a434491b122d60d5c19e89688023088c280802d037900161118501080244c4016841b080244c420e92090446140404f83f7080647c420291f9080e47f40028607005a004404d831c800b181c2ea800f000a131411c86730ea6105c3d88454883b1204280441b807a0c7683a81bd837a56da111c50108020c7424092088023088c20d8419082a004438587e10ea6112a20dc22308aa106c3e587c7083a1d74389844b8e62134a20dc0110f96115218ec401080a47e420391fd2262027cac883f720520c743398677233a0ca419689351b550c76200840323e200e420b841b0bbe176c4dc916b240e3844463409f88021d4418a91310072112c2ea85d12412481c04f838922d60cd434491b106ae0cf44b3409f8802088c01c80230036564486e809f0ea651fc132808e813f101c20091fd024219dc20291f9080647c401485c707ee1de43ec831d099e0e0c20e870b013e026c8c3907505a20b22225c407080247f43a881210cee44c4111840523f2100c8f883f70ede564411c87530fb211e4267841b083a112c2df476f8802101c8fe8751024244c43b791b1066e24d62a591d48edf100420291f9080647c401c802307ee006c3b7808b22d6017c49a811120e924d611189348ea310043a8919c926b00f404d93aa8897112c385475186520cb420091d5236200e4011801b0932022a339c2230baa181c3a882388a03006c01180390a02022a2a1c5d71be1140649a80390802101420381010a0244c489f914326060444825803f013602ec38f87290f621ebc339929a8a0324d42008405080e24fc8fc91fd0a86257c2028407139a4ffc8f9855b13ae078436a85af0a01257e203840123fa13a486e8335066e494c8ea8499adc2126249fc0390036008c0478265020200b420385d7008a08d43ad87ad081e139c27990f1029e067408890eb210524d601c8401080a45249029227008a24d40808111210a026c05d87270eb61aa249ac8e7007124a638292ca92331bdc0d746738b6619cc4399148918f0a4c992489f865e4462439c5d3090245323f1c405080e489427590ec8e9b0c3c183810712111b0601e96f48d7700dc2ea834b046900e6201840124361aec01c84010c0244c41bf91b1052e152c8ea84010072403c01b86bb04ca08c43ac878d0d82041c1b4833b24991b0635d8265080200e4807803704621d6c38e87530ef21f7420191f100b2101c8fe840523f21b0404192a9061e0c0c83a893110660b348c346c182d60d8c86e8e950656467235dc4010072403c35d827d22611aee2008403007247c42e1921b0c0612ac814829083031bdc0c0454b875a0f9415285478e0a0fba24cc3e505490a4647b841511e500e6200840324361a6c200840329ce175c01c8291080e12648138ff104f608d43a987590ef21e3474a8fe106d20f9419690008933100420194e70bae00e4148843704fa46e411a87590f1a0dac1b4816b07ca439419b91dc85230cec20184012436008c2e1840729ce126421b827d242a151c13082630522041c8dc83e506c64774b37833721c91266200840329ce175c01c84990676486c01185c3080e409c7f0854b04c2098c1328291020e3fc41f28363200259bc19b8fae8a97101c81381210cee101481184032036088c2e383f707e63f3411a805f0ea61c2c3af8779013e026c6db831d1fba3e6c170838329551266200840329ce0ca419780450bae126421b8ff104f608d43ad87ad080e409c2008faf228a103a24cc33b0806100490d80230b861014203901b24224854a73827d0932151c301829104c646e408383e506c64774b37832b21c9151e201901b22de09c420292110802486c2e184992962180a24cc6590cda54ac90e4493863e0d5c1aa86df0fc510363408d68807300e40228fc087e753f4133840c8687175c11a42478bbe091a152c9b106860a944d283f3118e15942b4955a8687124c31283f3118e263415289a50dee1aec43982110b46203c39b88171016266c36087cd054a26944398211020e24fc07286f70b160fcc463897d07b2008c2e1801b0806101c49a85831032268425586791332152c24c8715133e1dac131895f113e022c96d8f3100fa0d0c2a38fca8d831aec4398107127e0c1c4d446bb9336124c31282a5134a1bdc2c583f3118e25f4083893f07b2100420184070d7612e44d4863f1252160c4d084ad133250542ce934f101e202c424881b0fca1f3496e8679267e4d5c1d6899f0a46227c0a881eb041a1c5ca0e8547026a13da35dc3f301aa231a249c99b054a26941f988c7123247cc4d08569126a1bdc2c5897d020e24fc1ec84931032210435d4493854a26941f988c7123247cc4d08569092626a437b897d0cf2152c2ce880d10461b041d6874c92330a944d286f712fa159435d899b0aca) (ReplayFast.packedGroup 6 0x192cad188e30a960fa47fd83cd116e1adc482818303be4e4c3c988ff1aba169c9ff42ed84920a5a153c0230036022c17682a68687091c2a6831c85db112c34c8038854f008c00d808b2ad904e63c5875481cb110c8c74029931e0d8c01480e510d60d9c4758139060624e209cc13912ee1c04300932f0c6e243209cc30f10d50396203840526f6263c1b1802912da1634072820b07a60f740168023095a258c09c80f3097225dc15389710b2650f410e816712d207f40ac933f02fa1f5a153c98f06c600a43a8813992720c1425c897680531034072898f06ce0f4c203840526f60d7c20194b7063e05440f581f304460d0c1248139054e140401484a710ee23cc1764029a96e07ac18f80290b8e2512176c44b137a27040d788ca854f12dc44f413986be263c1b380e5081a0d0c203840526f60bb409c84b710fd04e6206835f296e263c1b380e506860bb420184070ed604e43e98363096e0d7c20184070ede216c26084150786152c8ed413982a2101c202937b10e6082c1e98139030a1c5c3a3873f0fd60a9c1da84b7269621e2153c44b13ca275c26082a6827300b400d819d029e101c202937b0706112c20189ef083a27342bc813d02710bb618f82230492100c203876b041610149bd838308961404176894b13d21c5420e42ed863e088c124823b296e07ac0a883d30706112c1c9888b10ce220c2b4864312324c8c42d880b07861dc417683a28727140418f8223049252dc0f58151080e10149bd84030ed621cc10583d3072627d435588f311b216a40c283b50e2e574a479c0290b8e0f0c1d182c701a63a7c240959a87271404a5b815107a6112c0d795f3063e088c12494b703d60544105844b101e1cdc4798005118e1a6409a8393054123ce01485c7058e0e8c1e188ba86870d7c18f94b703d6054420383d3080a4dec1c1844b068623ec42f89050df212dc4c488fe881b100c203876b131e0d9c202937b06be0404206849111e60c7c111824911f623dc04488f5052201f42609018931306bc45b88e307862132479c98f06ce0e0c1af83430202112c011801b000a237e34c808b054110364c7836706be10340148403080a52dc18f81eb03e6088c46f899f094d237e1818940881b384446f40e5931e0d9c1b1835f01ca384420680e712c6237e4798249063e088a206c40d131e0d8c43588df096e25c246fc40d131e0d8c1b380e50ea221aa460c3c111bd1d464c78363097225dc37e820b1daa203495d8751080e10149bd898f06c625b44b3835f12ae230409e854b2c39255e1e1821501aa4bb23a8c4812c1e2432206c98f06c60d9c072835f063e088c124885f0806101c3b5831f04460924225801b1d1200e425b853e81cb0d7c4c4840d01c600a42e38403080a03940738941296e0c7c4d2440d9312100c203876b03b2038c202937b06be255c3a88649133626842cd899901da23cc29f840c9333112c4cc49a1934212ec4a749a181c6192407684bb1381266e43380ed10ed1d464c480e306be00a42e38403080a266c3a88867296e0c7c4d089a583d6129c4a2c6e12bc64d823a8c407080a4dec2258403095a26844a0894f12961d444a284150ada130490a85a7242d268607683051385255e0148957111603b4a5b831f138a07ac4d08222933726241af80292482266c4a994b7063e03b40f582231386268624c899f8dc2578c61183aa93370764203840526f6112c182899992961d442b4932310161fdc97984c11289262649c80e501da21ac25689629233112c44589191311265e340835a8b431bdc2d0498f86be0a941dd854693131014203887f26f621ba20ec405080e10721a1d32511da0c7c1a1495b8806101c4c4876b12b5263672092cf264525f64af87e92dd9257e2609564928f404480e8435206124fe10694ce8933100c2028498926b0854069964e914f056445342eb81e60baa463c3c1063e0ce238ac6430e2922a670884b311e11c1e38392be913f12a443b48738b1e16344ed47e3880a101c45447e187664c6a3b7c403080e3c223a8c403080e24e43b589468e63100c20388f70ed623aa389c0df24f519ce22580048b7f1c0c2d745bb89ca47fa270c4e121b5140637f86f913e9134e4a7830513e5133eb0888d8893303d4253444b893214942e385c32052112c4e544c5861e0c1c0838896893314c429488a288ab18f4408444b8a6e229220ec98926f6276a20dc6ab0df21afa20bc1f10de10e5602285d707290fde19b91a4872b16ec69c438984f609bc886434386be088a18ec5d72a4d088e3408356837b088c898409f831a0e8a002c501013e00140de928f0072100420182950906552a0dec03900365962002c09f000a00e401185c30036100c0de912304460a5418e41bd800a00fc04f80390046006c202808b011e0e240808265052a0d0c06091be813f001428080390046006c201808b011e0404132809f072a44e42eb804506861d6c39387ad037a35ec83d41bd880e100c90a802d081e13ac0de90e4872b0e541fb809f8046006c01c808b06be027c1d68498872b00e4011801b011604440478389052609941af80050052171c82590530bae01141a1805f0bbe1d4c3c3875f05c2416c12382cb067a41741ca854b20d90fde01c801b0046023c1c4829304ca022c08080050a02101c01f809b01761c7c39487270ebe)))) (q (q (ReplayFast.packedGroup 6 0x15bc6a04107845e08b435a83aa807320ecb47402d97fe2cec5f487f1180500a67bb8f6b265228d2011d1112251006e00d8ff9087a476200dc437086a4012002c01b096e041c456844b000a008c014853f0806101c48e40298036170c2e38107004624b406b802d0072277432c84d30dfa00a422581eb02c201d499e83ad2cae0b5424082b128f2133a011c4b7003700b422580050072008c00d830f0616217c1bf88de805b100420282a5005200b4011801b07ce218c1be969d00fa22ec0458921029e04f47d2410780720a4424681071212126415294670602238a24cc291020e24241828038820f123414880390df600a422585c70b86041c079830b00ee238c3b48249121a2484ad5954d02ae01d499995ba891b0a4401c874d10c50a4614884019e2a0a92148c2910b3600e432c8400852300e4148830b08090a461488405a8c20a92148c29109323844202848d1141126601c8305095a2502148c44b007200a4a7b83ad07c6196431e8291091a1014478837f054217d43f680d7279112362cd80390df6112c00280290806101c03a938702a21232202c0f30052112ca778405116e1fc44824405889600141c9c37f0a990a4601c8305112e035c1d682d50562226c1d888b282f31bec49f408f887a46aa01cc03907260dfc24c808f053249340bc8701265d05e60bc8637011f00e40bc88cf054a0a440478401897a3844920408f85220e4c047803906fe1fe401486730046006c2d3808b1fe62754273876e852312644bb802900720dfc1c9808f0ff2519c15082a51162055ca9d8405287a27ca0bcc931005200e41bf8393011e1fe424c85c70b8612e40bc82a5096a224c4869553125905e61c9803906fe126401185c300361d2c131808b053d023e0148403080200e41bf91ab072646cc2ed8265223a37aca484089a6de07b442640398046006c04784990a020a4432480390046170c13085a88073008c2e18261097621ac044801b00460234225803907ae00a4259883710ee49cc04988630b220ac407181ed10de215c0ab820b02f254ec39a88830e2e169c0c3871489771c0401185c304c200a4225931f2a360a9417e89390976253c37f954d0a9502260148107054a219c11e808906fa3f1a324c2910c920c241be82a48c93140400d8023020202342258039005210042018fe91fd610d4257c6991fe90a462808499120623ac3a3885f0052112c44781570412192447f943d095e23dc148916c8c9300a432447478976223c0ab802911fe1926abd89048b03515c1a445018a0212e44588081120512661b984988a0314043a3888e8967384425988368a03020428044998932160448188b10052008c20085c30036100c04786030102216c7f4458189321f5c20184070ed612e43248997264a38442c0474780fe215a324c1f30c92100c203876b0b03022401484030e8e223c42f82910b011d1e0148403061221f442b8877010221ca38ad3ff10fd160603e8fea89331f5c20184070ed61d1c4588931110e101424c8715138512662c089f30fae1a04014844b01ea1264a7786e111b653dc1d783ad108a264a38ac74711621f5c20184070ed6278444384050b0227cc37f820b08961c5417689528b03100c203876b13c200a4225802d0802006c25889d513861dbc20a89ed10f246aa202c9e102b2082c014844b08061014203807502f21cd43f3888b13e612c44e18415299a46dc36389ed267a4dec2c08b7a911700a4a9d48878e8e008c00d888701161d1c4588403080e1dac4f081590fae00a444589f30dfe4e22445c8b10806101c3b58029089600b4200801b13aa1dbc03e89ed1fd221e62c084eb09ce053cae34873882a3faa3a3c02300361d1c153485b9fd610d47fa47f98052100c3f1c437088646f23ebc2a50fae519c20e89310c02239c15047d7854a1c1408393250ff2265a3e9c63705ad1e2e14986028edf00a42008403080e46dc8d784371fdd1d4633d895e8e8f12e404547318b4e123a262c4a709790f9e2e385c32b5500a6014835f0b8e170c1f382a5083a56aa1f3c3e7098a00a4184888e87cf0f9c3a344c587ce00a43988747098a22c23a3c02910ad1cc639887010c024cbc31b87468e6300a444b83e700520c0c42b454b911e0bf444b43e78a9600a41f384bb111e0c2c45843e787c6152c45483e907ce00a422585c70b86100c203888f114222b4144828706c24e4444c84150e61152e2a587478052224a2a5c4b707ce112c01483e90e8e12e445888ad24922034411835f0a96228c459857301ae1d447c3898d1ede22323a8c89b0fc65164b07474787d20f9c014835f0896171c2e18403080e225c18288b1096618044508299249a1dac4528715096a22b2398c76b1149153634c82a0854f18041504029854e12dc014440d83064fca014c44b000a0a9c1af969b054a0d8c0148403080e14fc27d876b12b625c44bc8967076257921c9c44b0d320012153c0230b86006c04582a707264c9420688e306ce0d94152854d0b53180ca80454d86be1c0495b81e3132e2432280c07d10bd10361c982a7081a23c41af841d8e0a1072206c35f0e021034152841d878e0fba206c2a7106e0e4e153844b0046006c045803900520d7c2e384031c22041c1f183d306c6082c1b392f711d623b4398885f0b22039c20a815900fa35cc18789030e02) (q (ReplayFast.packedGroup 6 0x21f60029512831700140c5487b800a557a43cc0052b1d1946002865090ef00147684873800a4f0a437c00528e521ae00293a290cf0014a2a4865800a4ac2431c00525c9217e00293de81a300140684857800a4c4242ac00510a9212e002925c9087001492f4837800a4952017c005005d172e00285ca903b34245c193f7199d205617882d900ed1fee01583c710e11fe6117822b06e6088a3f4c4150fa11f5e861826d21251f4e1728e4d04ee388a20bc1ef082d1ea637c898c8c93081c3244181840e0602323c5350c8d0f161da83c4872b139c1ca47998df239020e7c1cf11c91dbe1068ed48ecb011471d45058a0a58ca3a6c6ff2be51d2e38293ea8e8f3e0c6ab47458ba25ae2314c2130c51182e0ae860a8e2b1bfcb3146cf800a0b8401393268d5f0ecc9b54673840e4c5a324c6f727b9191e10095c08b9315c4ac341d38a62074a2e3c03d2979170e100934a8a9714e43f645098c7a1fb2282c2812c75134e98c92c2899f0f2401544b387922452243c027090e0c0c18389a6890f575c01341cf804e0bf418089a6820f24547ab8305125e18041bf8de0805700ac1bf8106805700ac0e78107004e37843008305125d11d6117822b06f2088a015c02b122a073e11681ce820f00ac013810708ea23bc48a9605090e3d9406982ff10e1121eb02802b11de00841158487220e09f43fd8fc8890f009c11682e304ce444a23ac02705fa00ac01382e111c2134c9bb43a5ac42268c106889c847b063c2c196e6820f08b40838933039f581424282d6820f08bc11683a3031a00ac0138107039e08f423a4383807e528a11ec02b045e08b41d1818d020e073c1da891505aa245401382ff01ae21c20e7c8ef076a22d2083c02b004e0e0c0e7823d020e23821c1c3a5004e257417e88e8839f00ac2598383020f08bc11683a3031a041c47788f9116a1be410281ce870700ac117822d07460634013838308eb0bf446243838456441c11691530706133c8b3850522ca11d4243916322c2379496c45058456441c2bc8e5d08fa4582267c02b045a1d94259cf57004d0e96117822b045a0e941d186df26810e1e0f183f086ab0e042a340bd842e4f1204fc15106a9009e04f822b045a5194013402bad3a08bc1be96cf0671009e04f802b004e02f425e433f8d5a084c1eb858b03063dec2bb880b0f4a1e3c38b833f071d02f6115822d24e500ae07f86551af1009e04f822b045a52149fe82f30dce02f401384b30b0a0084370935903e6038c36c863b005651ac29284dd070e133c06f83cd2495133e282892289675214236846f261e01da013c09f290a08b411582f303ca07b437086d927fa00ac01385c90966119c2bf855f0b5e14f497c44b3813e53eca42822b27fa08b493982f301c6079437380bd03e607b437086d90056008425985af0ac2149426e8387099e21d444288691cea21ea267c09f290a1b64116822b05e60794259802127fa1b840f693f50b5e14942b080e30dce02f411783ab0c76133c2c7854b0406170c4b089b312fe26ec1eb867b02b6060c2b786af0a1249fa2e1c02b09ba4e3c4b589650ade5a022d4c7e91085152e464938f117d141648d938f1215133e04f948504564ff4116927305e6038c0f286e7017a1b6425986e103da00840f985af0056158426e83870a4a08bc1d5863b136e271c46889d90ade133c4688203013e08ac116927313be08bc17981ed290a1b841d58987016654444f144b3813e521411593fd045a0bcc07186e7017a18ec2d384b28a03080ca8844cf899e141445f88c311a6233428088dc8a0b14144c58959130626444ca83d70cf61bd440e45058b92152c31286390a0a25cc4f589f70a02274a282c30f0a0a59844d6450583060f5410185910d5a1bd4a1d884910821f540ef88190a0a36722a5d30f124e24cc485891f0a0319ec4be44cf899e4c3c49144cf93be172431c830f2cc226721c3c6e7070d12ce241802b0b8a12042bf930f09ba56c4485891f1236248c294938e813f241c116809f09661f4a0e7c22d05ae0b5431280b3039d12ce4aa809f0c6e0eb426788bd078224ec0c18501129a15dc98780b3096620a2280c4b5013d12ce3a284b2899f0f3406f96048977037c7be409f897624f44aa84cf076a0ec445e809f1275133e4a88955097624f437e822d099e22f404f83cd1276140435686bd10961e8c2a58839041e219406982d48a9712ec49e822f04560d7c44a8363044624da267c95112aa12ec49e86fd045e08142678949030a15c435583c52b0e4fe4424884b026a00ec05987990f462054a8c809b06be0c3c19c930f0782189449d864701764b8441944cf897624f4102895112aa1bf4083893b03061ab426786bf10921d0c0d48895027a250a267c57912850f162b8841a813f08bc11683c5013d12ee4aa84bb099d14061168625276112ee48383c7097624ec35689070a0208b426982d725a22194312894d1e3618dc4a84501897624ec4aa83b3099d134e11688d4899f5a7445e44bb845e08b41dd83a303c24eec1d244b3840e15dc40b93a0820f0664083449984023e042bb87932b92204c0b785a0877f1b7c36b83bb077e0e9a246c4150f9a1f9c24d86cf2999112e2f382932601101e28793e4880b187c3d444038a5e229a200c68b0d2a1bc21f3c67d0be50236025808c854b001435991888523) (ReplayFast.packedGroup 6 0x1c0db4599800e50b22cbc00710c904b6003812c89ff001c42f44c9800e4ad2263c00725f90fae00388528687001c3484269800e49da0fec0070c5d07ee003926c83ef001c37841f1800e07f20f4c35f1ea1071e10283af07d64c72075caff0a4e2bf2004c00901d62ffc2978bfc81d714d4a20400995662ad42938ab6800f13fc00384090b32165c3078e5b0dc63cac26380eb03f607dc0f481f104d2381419a8ec500120a4c7228e71065e238c1a140098dc607c40fd81f703d209a470283351d8a391413d86db03d2071c26486e304d2381470b85990b2e183c72d8f2b066a0fc40f881fb03ee3b1477392ff1eb6002420a83e517d509a637192ff1eb6001c4658dc303f607dc0f481f109d6047c72285d71b3e3b9c13483331d8909a600386e325fe3d6c275811f1c8a175c4658dc31b3e3b9c38584090b32165c3078e5b1e56131c075835f04d21ba4738470b8a86001a374c60f03ee1ba4a78844a8687001c13483428dc7001c21986e301d610fc00346e3800e183c0e384c90b3251dc38588cb1b6a120479e86e31ee11c2e00384e311c91b8e307859928ee1ebc3ae93351c6516561da87a48b274a8c94c4503a97635221ffd335007a52ea004c5970b2a16645fb8bf309822fd2003c8df0b26165c003853f1e0d001e46f80071b5e071c26485930b2e16542c380df2b3d001e46f800707fe37bc00488df1e0e071c26492ff1e02166430794771dea13f470b8ed90d363afc36d81e9038e132470b869b07e21b8c2cb81f10a0614dc57e832f074e2c841d88af28a071b6c0f481c70992385c1f881f70b2e1ba467a8b11065e0d8c1ac8cb887ff237c0038f0725fe3c0430785970b32350c1ff94771dea13f434d8ebf02de2c421ffc8df1e0e22fc075400791be0ffc34c80090076001a1ffc09b0132140a003d2ff11be3c0408f860f164e3bd434c800700be1a7475f80eb044a0ffc38587530e8a38b2307c8dd0a4a164c2cb853f0c1d239697f8f2491bb2374307cd83038e132430780eb088611ec78348dd838e132447288dd08f635b246ec40908662372472c1c7099210ec23d88dc91c70cf475548cb838e120c264460f91be183c46588dd1e55237e0e3847b0991237645f80eb0c1e35cc2208ef4917f10fc45f48db804a0b22268c7b10fb2134246cc33d1d29235630088d389720242468c47f022d233606a80df29711aee13e86ba9197232c6c184371e0d232e21d84331ad923261bf88c58bce180a461c5c126c522fe26385970b323c1c77a84451cb635b2444c617059e18e2281cefb0a063a1a441c415167922063ae831c90eb173c021840e839b035c0e6487180265afa0e3c1c710ea21c44e448758b26165414888750ace15b45d248758b2a164c1488d8c90e3071c2c9859510e238bc5c948718b2616542bb85711a5521b63d892e2838f071c2c9886d10e221d42b683cd18d521d643881c70b2616541e68c6290e321b40e38595079a130a436c1c70b2a21b41e68c5690db071c43683cd18b921b60e385930ad20f3462c41c78aca07a40f885950392037c0e384c310d331742b48c56898715cc2b38c66838f07c42b281e90392037c0e385930b2e165462f8c63098231620e3c56503d207c40e38e7b0392037c2c98ee110d211bc24284c30d7231aa434c5930b2a318a373c67d0dce220ca4147618b0a51c2285c67b068e121c28586770ec236da3e9ce1d0fa5218637b938890bb381c54a83b1152d216619996e48967218c45144878cf655921dfc3b125650e1e1b783bf108a0d6436a838685ff18c42e5409f85320242010c021004e0bfc04f4021804222240108027060624cc01583c71359008642c8027013e0c0c24380211229121e013809f060612cc01583c70782121c462897b096a4e944d144b380560f34259802a813f027c0158861078e12ac2434021804208ac00c837b1bf52166470802b078e009c17088be8ff708aca5844cfa1f243cc86f409f813e196426788610ff6121a267c09f060e009a04fc09f099e2164015885d078e00ac1e0897a90bb0c0c0134859899e216401383031229216604f802b0776243a267c09f10da21841e0802a813f232426788c3004e00ac04f830310ba21641e389a290bb00ac1e388c490b3232401583c7004e027c18189d11359027e46484cf1186009c43a88810b2203b43fd887105fa2174444887110b2060c103802b075a009c1ec822f04563dec19f880b10d20dc404f87168ff70f8c3fd48c9899e230c430893312564e9445c44cf8056009c26788c906060f3448a48c980560f3443048c3805612d424383c7125d22fe45f937705fa21c245fc02705c20bfc9bb48bd886641fa458c583031e22c2037c06f1d4d22ee0cc86b50782577a45bc893038922ce0578621058d22c610a92c681fb03f401740c1820a00dc060966a86270c4c7a348ad8c8656ca454c5e7045649dc3c5c61f0b951d462f3878a8bd317a4b4642ab8ebe38e438582e1055516a62d48750800b001495048a7800a4d4a452c005278d228e00294008913001424448a1800a3d2a44fc0051c95226e00293d088c700142314899800a5b4218bc005062d064e0028192891700142454897800a5a1a44ac0052581224e00293ca911f0014ae7488d800a5a7a445c0051d8d221e002937e910b00148c44883800a48fa43fc0051d59))) (q (ReplayFast.packedGroup 6 0x38cea7d8020898f08ec2634e2f84024fca716c6f92db11d9e2e987669c530ecc9fb4867abba219a522cc4117620c245224e1da51a09549fd44e59c3a42dc27291ae9c4352cc15c93fa9c3b138c27890bc946b3ce45f48a3506062f0a70bc3592bba212a456d59720591dc63b887cd115a4ef415184490c45221eaee88869c2310ec8d54d5d9aba46ea703c12f03e127e64fc8ab29af735ec9df92989c0b0b546fc94d095cf0d9c1b08ae69bf700ac4374df9873e0ce26f7c3cd111e53ba6f2cdef1bc92bce5798b02931f263c55d4df1945e21f26f7d58d076a0ebc5f24de59686599c59b431385c60c4a43ecc0f156e2ffc5f6817b167d02ae43e80aa9b871be477488389b6b2a842988b9a925724ac8eb906b0342431a6d7caa10a6e2e4a6cfc8430a3d36760438837108604b42914d8d8a662bea055c0ab0595360e09684dc9af32c0c57c94f7075e277a6b9caaf0fe22a3a6b6c6f71ad935be37b86a71adb1e542d14d69862a3e026aec4352399355e08a810d03e1229638088a497ef2fdc5614649876619226a1cd391f7209c48824d418c96592a69cc26704fa09ec7e340c38186033c0174cf5851609fc7e049058712241220bc18f082d32e67f8827d2245325e0ab953c98cf0d9c1b08abe98af56742998537159530f61d98c3297fb0ebc61e4bf7959e0ec456049b382960534017441783de105c0c689b297eb23e43174bd397a62fd4895828120092fd6141828d1f752f4e8d4911b050a3f9a59ecb3d15852e868da8e5d224d2e7e01e850297230124b2d814e96f72ebc553836317552da611d825d098f0b942634b3d827a2d2a593c56d18c52c6601581c9039601244494b13a8ba2cea588c1eb0162212a378c8930de10d761ef884b005e07c4097835c95e72fc41b28cae95d31bdc9734a95991e2d7c645864d15a929969db823694c32c4c58a8569163128be55b8bed06c62f5a4fccbe906c62f4a4fbc1fb029d24b6264892c93eb15d42b98b4293e7010c81b49ef8d0617ca4f6c0371bf1159e2b38ba087570f3c18f83aa815b02b40c9846693d7004c3be49e98e020c5a28bc0070a2e07c24f2c36115d1278e5478b37276a2cfa4f0d14b051a3f024efc85d154925b6943829692d725b44b549dd8c261ada4edc1830ce527660f9932c93af0cac9eb45198a3207da4eac9c9052d27365f086ad181d272e0fd883692e325c41d549c98bce1a424e3cf9b2bf641ea4e2c2bf079d270e0b5966e883f107c2bb8569173d2706359889e937b457494649bb8bca5a9a4dcc1650a7d26de4298638912b030c44a49b58d6a54124d9c8530d6d26c633e8262935b4a349f249a983ce07e408b49a5850e09bc7e649a191c6096a4cfc2150389044e0b68ff68217044c08581f0933b0f8417a926500d226324cdc06904c124ce00e89329317262c7cc84432c2d266603e8a38932b40bc90484432471264e2408708932327f41b18a2e931f0d8c5ed498d898e09824c5d07120f210f47cb4989940a0d8c530498794e2282c1b18a649307184c2e54933802624ca4bfc6830b9522f645e9071087241e245ec43f117925f64be912d087244d24bec43f086644f24bdc0eb12f32bec67a852f19ed03ae07585350a5633f24bbc20d140d25c635985ca928b25147da816f205d25b681f8f8f02de3e6a4b5d03f1f2525a667c8b1706c632ea2f4c5e90859259e4b390e11f6610dc874496792ce110c21a8faa92cf3ea421e90d692cb1a142e549639132064c2b049618c3a07da4afd5bf0edd2576170802712b70afc2e54959a23a449421a911e92ab185c2e54943a63212f249fc94302e224fa4a9cfe7234210dc8d149519fce468422091a4929f20dc43780b0929b24ac8ec843923a524ae219843f23c103967eb892b01ca3f62495c435086e3f7a00dc01b1256474a4a5d4272839252601581ed03ca222c0e1494582e205ac87e49439f4e05bc8004941a396431427791ce927f05ac867493d9fce58548d2493b84760b941a8893990a6172a49bc2611126212c0f84933803e225a498c66d0ea124b60b381f0925747842218ffa8a2f145c2154927a50e5092491c66d297124860338c98923f22346e24127824e00ba48ec91d209e1734826491d8ba2175484748f9913223e248dc8430a45246644c855a921f0aec44f490d8256059a485c3c72dc12426436875287330b641cc82de920f00f46bd4905a246099c8ad490386160c046474227a952089c38f48ff9cda51d424a48fb8a6234f247cc61d08cd155e2ab84168293026c0d0803b029123de44c85608e5b0f7415281f689a3047c0d0803b09a21cb40a348f595fe2adc17e8adc91e714c429c8c97180a0bf467e48f181360ffa477c45f0ab923b601994e891d7400421b91dc91d303e407784bc8c1b0834040860c91cf0f5c0ab8b90870f0c7c1dd8386832b0af40ca939924c92396336966c91c701b403481f091bf500c8e2950291bb06c40f848cb815607c245fc6ad07665bba43dc37110f522a617894f48f171e2c317486590ca22a40b8816d212522a67dc816f1f452196b128fc080df17541194007800e01ba42fc007115117a600385e88803001c2004853800e4e2a385c00720a91bc60038e288dd3001cb7446e3800e2da2051c00701451b6e00394ae8d23001c8c1462f800e568a307c0071c8d178e00385e2836f) (q (ReplayFast.packedGroup 6 0x4c04a4582d92c6a019497a840125aa0a8c1d6959b1202149403a889702a2059c29e869712b2207413f864d005920768d990c31b12473234bc0750aca207443e869719ed225e469868d01d60244a1a965b0ab20b2404482df07824c04a4582d92c6a1a5433e8550859301dca4f889707c24d1c3b480492602170416484011fca37e22acc0892caa0244075868d0d023a9c024855905b2231c4dc88c28ab30244469965507be03ac03b949f268e1da412a8ba10b9515460fb8d5725aa15642a8439d873a0c8a5f3d60d17b9230e4cb8ce711860aba5d0c61f080115462a8848e96f74c64975881e90cf1a04433492d925a2dea075c4110d1a03ac5c8d69b012103ae469868d01d6245c885452b8cbe472a075c8d30a56024425684b70d1a03ac080965b11a6073c480808900ea442474387cf17424be45f3959b05be0b6499c832d1af22e446f889f92a16140c38a85a52282361caa59385101e43ac32f813d0f7a390455a4d798f9e0244080890100ea0cec3408ea700621dd411181512a9606f411c90eb0eb21e341b58ce72c52191cb1e4ce7856a3a525f3cbb3154e2ed45d8954b037a056432390ea97431a3407587cf1d0e02248848091095a12dc080943511a6073c480867f1e6e5a4c28e86a513f228bc5bd950b0a06018c45086f32a9606f416f93850c7a171c87583c1269e04f43c98abb272e2ab2075c8d301d614ae4bc8091286a022429583e1268e217c3b449798b82180a075c091286a234c0e789010d1a022425b80eb0cfe3cdc9c1803112f22f9c4fc4979a21224045f3897d1742397411c9355236503ae075897899270f1c16f4c67865a1dd2496cc6718520d94561468d8d3a1a3243ed2b310fa0c2c7629270903b4ce404880750aca15446ab81510c9a324c185869715fe2e0c09e881c8d2f1c549c38ce68d1b0df41b980890d2e1a3419982df00ee234c9ec949f268e0f840fb861f01e6240408a94352cb60b2495683a10e7a24b2295cd93293d03ae0758009061614acb238b288a5714ac89b4ce7a21e35e2649cec50e2a498ca7b8b0097cf14cc29b8b29156e0c2c57f4979aa8a25e4185800897a3324cb1e49f3807e27ca557c03d008240f2326c87d192e278c557864d17e12b9e03393f4952b2b34630852b18b5255e985848e8a4f3b545c2441d83da49921dcc30505ef2eec1b18aa8811311f467380892cb650d4b2a809111a60bdc1dc82d50c2e149c54a82cb083a245c1348e0507423caa20ed65505aa185c4468527286a024454a82cb0926107446989011c02172c1f3910b096e1494b1e89012cb6024403a96290a7e11b42408957269a2cc457384dd2a16148c0a886472b792a563b4892b8ca6172a293d65b286a024474480491ce20ce217bcce701121074048862511a601d416783cd05ee180c48b85e7268e12dcb148a95065a1a6411189f90a66241477d42f799ce0f341678089083a2404048862511a601d417b94651c022cc424084b72c5258f42998575289614fc3438efa8a072ac45e8836317cd0bde67383cd059e022420e89012caa024446982f7065a21643ba88a7090212dc4dc82552c52149c3e7944b166215d4b1e43eb97962fc2044c90101220404a1a965519ce234c1b9837d0d2e1a74346869b06660ca419a88a708220b5431a808907ce218c16596dd08da120425b873d0a4e3c1a044c2d51202024408086251d1258d4a4483eb00623ce404484b70d4e11b4240892b2a9606f4989850304fe026c6f291e292574ce472a8f1b16f224ac6d74f1b8a7214cc6b68577153535ce1d88be0992f53dc5eb8c0f192e2ada5e5c30517952b9e59896291e361c546b94a95879a2a54b1485390a66324c55949f993f22b9c654836515f539c616a96351ce252249b883229ce30b5418f8e7129a123d6299853711e926e625b89b89e73085420bc41703853cae5c8821509fd2fa65f48f2798060ed459d4f258ba243aa77dcb312c524ce41d683c1152a3bec4fc85750d862f2c1828af29e3f1424b324ed1a14213ac89a41cf9c66073a762cd0717462ca40bd8d44952b3c6cb148715075a0f0454a8b310aea4f049598aae952b3c6cb1487151da24acc54a83011d893c6e649802c8a4f58a40048c930a4e14d407582fd15b53c2604d8b9e972f08b409994b3056e00ba5bbcb77172e0ec45bf4ce791a601dc048811528b6527c3b48f0904aa339a784d6772601339eb2a809100ca097c67385ca9e0f45cc0de954b007a08c43ad8727120e000c8f181a5244d3c067808b2e8f9f1f3cad34f01976a2ee43248bac9df72d046088c0d0c922f8a77ac86305f13ba636f86e10be53b9e43193469da3324c773830106163b445af4ee79d8a3b5417e8579193d3b86a1088729db33b541da8c9f05fa304276acb3105fa2d92768cc93060215e46474ec796620c045af4ec596022e146858cd11d7f080409e8ead8af21aba755c577165939c612a8e7085ef522c032948901e60bda753ce89225d3a5612a85ca9d0f240494a4e7b802e4c126b9d3c11ae62aea738c2ef0009392e19982de9c8f20cc93492e29c8b0ddcae8441f8b36107a396c7010e593906296933a800b38cc002448b8056122a306c5390c1938ee25c95e691475214451488f879a223a435ce3310d5215671988549c73081c93a48ef832e23ba0cac0f703290bfe17f84b90041) (ReplayFast.packedGroup 6 0x6cc0f84a71898e195a28cd3090a9e146484f4a2394e22a0c1da8a229d1302c44214e87972a2dfc1878a2297433e747088ba1088643fc738c19f211539a629e842a9c23400c8eb844323d52c4e5898bfe9ae7303c6b98bec9c0f063c2ae4dff974a15b45ce4df188da131246dc61f073e236c19145639132158a6f1c3db07c2531a6a1cc1726fa30fa542c01d1bfd26d62bc8b3e91973f9c082905e8d6b52cc35a95ee815302a4465485b936a22cc9bd47e38cfe54a2218c42b086254a2319d28b20c9023e04787e310b5024e25a809283bb28b46914093812618dc0ee8d788bd314fc2f485228127077414f86330972350c04981f3132e24b4a868a849a871c042fd8625053e378c6a1828704de0a247e74de3853e54346a14d798e02354625c8021062d34a656795b518952ece5488363168d2c4658889fe95c72ecc56547958dee1e542d04a3b94760d9c1b28ca094772bc41b08ae2946728ec51983b1146126f61cf89bc9767311c1b18c2c962352d45214a85975616dc5538bb52afa2ee24c8c99114650776300866d0d3207724ecc4372371023e8d9808f1fd123d601f8de28ecf07cc588472d8422081c4fd463389720084292872d0ece12e40108c570c6622123b3cc570c66247a396c525052e07760ee947b1b890bde2818bbf26fa0bda0eec4b503b90d2e4dd85ca847317541a582388c8b192c77044fd857257d20eec4b9004205a445284fd04760b94335852b0d1211c416b832d0eea27640ee44fd89fa05a447a89a50972008444286451e2a013c45286890a5609a439686a70ece088c19682d68ecf0b2451789f90dee15cc2ce880d10461afc1d693b11bc913f60b4876704760b94335885f08e22ecc54293e509fa348e8dc8ff1086e46c2542c47f05b113f63b3823b05ca12e401088a502d219ac42f847109fa2ecc00444fd9e2a08ec172802110be09a4238889917664f9426b897b1a5246bc18491ab09fa39a45424bb390b20b5a516cd291c223fa23b3c4b9004222940b48885091223d40278ff12396456c1388767236211fc8328105145a14ac74747678e02196402786890a56231c8bf8e8f0ece46fa47ac4b9004205a444284891e2a34e447a8bff0a722aca475c8eb23a92bce038888693bf037402948a39fd2041483048659e6e35e242ec64b11451a5e42e89df16060ebc57c416990ca05a41fa84b727b10db623d870882730db409c823485932bcc1648696937b187c35b45ed9f8617b2432c4b502d1207622290088a5708b46f84507ad4a34e20b4cd231c0e315c7388bb5154e2edc5d88bb90df608342b99555101e1fac3f2881d27b20404295892d02d210243be969109f201444b5816b027a40b4792886482d3486c2098d5102d605a48a2813d2056409c2838b2f176626f47644d5189ee12fc94093e5095a17b240ecbb917622a9c77b969d17562cbc0ab88bf0c8e2eb46a885b68a57472440e852a9ce3315c69189e09c0f348c703870122164b7c3178e871ce224b2743c4b90b6e3fc2738ce070972348c7548f0d077639142db8ff1051240b2722cbb5165e2ee445f8bac9c0f348c6e2867f2b3d348e6918c57009e361c3368d229a873aa478683bb1e01348e62b8cb91a86348cb4d8baf00ee013c7398bb7060a2ea442f93469a47350c62b946f27b23aa465c8b2f17722ed4691926b1c71350e62b84b90b6e40bc010865919723f044428605076d348e03b93d91d52151ca2d8b2f17720eec0f28bad279a499265cccb91a460a1c65c48d391a607c269ccd431a723eda6a6c96506b517b634384291dba17b41ad49e1ac8227841418d4c9c030eec78644718bce11c26fcc96506ad37c66c185ca9b5f07749774d878d121a4c4db4d838c36187c13442fb83da0bea6bcd50f0a4135461dd96e084eb231413a4d4d850240b2471c8e326b934a622084331fd5348e13d8fc099bf18fc2a545bb9e1a12f22b3c2910ae6159a270c63f1909133e87984cf09de1382267d0f30b76133a598d0dd21e2139c87c4a6194c214bc5984b7799be2ddc6a88cfa99bf337c5bb4cd9acca325e1da8cd897cf317462083b5169d2e865d09077034640f25d0c1a5033e437a5c8c3b904712cc669485691a452bbe044813d17a100b66a6802c955f00ac0dd96ce86bb1a041ae455f9132157a4c6d63f131a2b7c17e8b0092fb04ac7034093a7b2024ca6341bd92fa06f24f1c7031de126e629b85291569263e29884de931b0c2cb1745278a4e4a521e5c3cb0395258632f920891a7155c6c148c78c322582461c1a12811225e03b9347293d21f6158946482ef05dc1069330903b01dca4f8545268d1a36317898c8c9b1c1478c45598e0a1a04722455187be1a0442945278a4e46cc21991bc8a4f10e421f91aa8773011455742c986ce0d8457740eb8772542a044c5271d8e0c2c598402d8d1a2e4420880eb0d32596ca1a9655012203ac346808911a601d42ac810d0592566c16f82d9075a0f04151802d1c02154434b84b7145e3bd4a858b3107722f9a2a8c525096e325c4f18bed17ce2fc2016c8d30d1a03ac04894352cb61564164808905be0f041d682d92b361494a458065260258d497a867d0d2a1004353802d13f212dc2a893390a7e144c3268df12c121a5e4c78af28c9b09ec1448ed1224100b6469868d01d60244a1a965b0ab20b2404482df0782)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1142ef82f2837f123c0df83ce9fcf0d8c1828c7695ef142431f8c7289c314e42a5850909c10f4625c83d0867f12e41b18adf15ee2c3455180ed067d246e33f891a99bf0b6462b489d804e268c44e8cdf134d3f767ee8fdf13a614e44574fdf860a009a7eec9a30a7222727eccf9b1d6a04f47ce4f13a362150c891498f987e305c614898f18852c4e298933a848b177c12246cf8d9e2c4a113c09102d1046e0c1820707aa1bdcb06857707663c4c339923d2686106401d811b044d0c9e2f283268a3319bc33585189faf139c1544fcf859e12ac2a248ad9eca22b4336837f06fa4f62456c8ad06fe02424f7c50f13dd22b6242869d06fe3f3c19a8f6506660d7c312837d0902072c9d38c5711593f3e1bf84b506663d9496893d89f9b108c2904fcb88823f2a511ca23060632541da8b609f9710cc80f4fc9a28e2cba7dfcc6929ee31220e4c61f058d06ce10a81c9029605340d94c8199020c146674fbd988e54cc6344fb1a4723ec48434fb7984a312c1828c6c91e3452484288f1244d3e8e7c08af69f3b3e745a54c9d993a34226fdc4b91bf526f64de81f6987b30f46254eb589725522122c2e300be091259ecfa31a612b4659e830515a137ee03b8c4118b61da41828c1a9b57496c75a41b3837e37ec0d944e589ca36aa7d9c5d526a256b27d8d14b11e248a27d1d58b19ed225e25c88969d5f3abc94649d593aa0a827ced5c516ad3e3e7c785750ae62d627cdd5a918b53e3e635857916a933d6910843d247525c6196897092ff25fc291496192c2481a602d26f0b95155615b832289b301a416c41318262155426c48ad99ea22b25e3d08b229e48ec478922a924b2f1c6028bd709be2fe23c3c4b9124916d60688160874f00ac1d385b50f0d3ce6a238f3892ef034408b46298c5225da53ac6291f1e082453a4f99977215dc5da4f9785720b5a7c7c62912ee2bfa7c6c6f70b4930e65aa8c6b076630e27c3c2bb05b53e0e12493fc9eef01dca5c83e103ed3dbe0ff81c5267116a66218c29188a16a46194977842225da7b5c34928264d6a6fad32d13360bd25a2cc25168a30543248c2087f70fe41fd91ee9a2b37d454b4a7190a629c24dac58b0b1e164468a46cf8d9e26d46074e899d125a4a7b2c47d1eb718dc0344f57898e098a7a5d02b020a421279ec6930d1224e277ac48108da1572575caeb2c8938b63b389969c3b1fe42e544cf8a4a133a433c37310cd27c67198ef48fc71c0c3f144fd8d6613f2452c5c5114912267198488824f08bc0934955845a25524e9c021097227c24d3c0210972269a4b9c021097225ca457c021097222ba497c0210972274a285c021097224ba155c15b0a15089611282aa926f08ac49b494f810e253a3c5c7050f15257e29c895e927708bc49d433f875e0cfa6ffc20b1c59213e70e86868acf213c2b38dfe9e7331ac631857116a93cae03882969e3f312ca3e8c6c9e37037cadb4f19984a292c1838c6c9d1307ac0f98e889e0f3ba40d281a32071224e44981c89de32d141838b569dd342d48d381a120bd3b8e03b82f529713b665238de998d20c3c623472d841a1cb26dac2490d0d367e1838a6a94df4c347714a298f62113a4b2c96510fd0656191819504c5287eb058a1f14de0ebc5144bcb965a2a8c1da8b00951b0c3caf4408d80ca023202dc05b151a30424fac47d00d1253614a802c91a72534a2447879dd2172a289c0172a491446289851111a51d8e8f88db722d50bf617a82f905a236d2179c05f0f0d0b4e15982f282ef20246b08d9e80d301a4072c37f005901a60bb80e500d212dc24086a311920b3ca32837f078e0cc41e680892c520b4c4c64177890a039417e8069284e12dc240947900d224a435188c906be0dfc333876901122634b1487150a72271c47581a5033e48640bb843724090bf61bf966c85a737a45e8429b9fc2467421b919e81cb0df403484b71db20b3c169806902020a6c4c58fbd01ca1d8c5e5848108da52a4810871f0e5209fc13e87dd0f621ebc809903113ea4b8c15488330ada0c0417e8d0a97973ef42eb85d10d3a481c809843b23e90a6e1678ea7053658a425683cd05360d7c4c687150a721dbca068bca9db3121476c478785c61e1a76cc069096e01a40158def06fe509c1af93391de22634b1487150a72169440587cd095a2f2c34e921a979702242098fc32a022efca7b8ed90fe22f2a778c069005637bc1bf86251de212b4783801b1f7a1a5c5bc8de5174e14e413f830b1e3d3c1e079802b1f863bd2780cea71c313bee8fd922b086a484a778d37105624e624fad017204a10d4805406986661a6c03492d11de227d2545d5db15153bdeb4480fb01fe10aa778cef109020cd4b384ef180d20dfc24284a925a20b541588ef11d8a14f400d842b01f65a22778cec52a293b1e24282d480d301a478a89f586fe00e2034c37f06e612f49fe925b097a3b1c23680688d9f27d458942f38d9e0bca378c14d0de13b8658b8a0b061e2bea76ec2190b0a502a76ac5850e253b4679096929d930dcc92d4ec7897a3a56236881e85373a5414d4c9d993a3512762cba71bca016c1868a1e9d4f4c647e188549d2b0dc470c4db583da07940e14bc1888210ec8cd4a9da7024a6a541cdb50a7214b454e4069aa06096cb258069094d29c653881f681fb03e407e41b98c7e18f45e041b38372) (ReplayFast.packedGroup 6 0x514459741bf896e28620d7c35500f105e629c817882370ee44f940e9882203a41ae833f0236044401694670526021c25c84ad28ee06bca328c1718922b0c48a8c3f0df6263c3b7880b0f9a4ef422486991d1106be074835d067e046c08a8111005a519c1498085010e01d425c822d035e31245618c290df6055c4af81350916190c5688c40835f00b42ff8111035e12b44ab846b01d20d7419f811b048a0434a338293074a06fc7a08025012a08b4a3385f5097204044f8889f0646360c17281c118922b0c61484e1067a0ffc70f43a5805a0f7409bc5ff0a5503a61ae833f02360e940d78245022200b42ff807505b24c3cb2b84ad12ae03a415c889e81d30b64151946701d22bc465081572b362dcc3238cca81d315941d683d50b1612e4acd87150b46202c3c780e9170e2df45c28b6b2b021ab431e8341103103a625c87150b46203495d88170b1658340c18829195e2c0c67989ab135e3cc4339803b026e03a21aec02d035e0a4c23a810d010a021c08a835d022216cc25b811b005a519c14982950d0e25ec19f83a500ea17d44cb81510d8e492440787bd095a310c5618b13187d0cfe2fa802d052a0a4c25b81af074a046ca33833f1346190a19fc02d28ce12b46778aff00ea322c1ec80ed067e1a1c6558157188e12b4677859102220b64b2b82a32b360f045c18d09199e060cac19396867f25ec3f48cfc823700b425b829309720cfc08d88ab1652190ca14411b867e046c086802d096e0a4c2fa807509720f4469d84ad0a62347c20a89f10fa2326a1e8c33f005a12dc14983d1060a009c3218c2087a309141b1833f035e04540868111005a12dc1498085010e0b6498783050c8631dc487835c867f046c1d281af022a0434088802d0526021404385f500ea1bfc19f847506ba0f443b7880f0f7a1cac18285b300ee12b43b48c1916263072395c5f500ea1cac25c8c61095a2c4c629472b805a0a4c23a810d010a021c08a835d035e04442d9c90f05b10f4637f807507a20c142d9852d27221054256872a8b672b6c2d98ac88e572b5c56285b3856651921e8c4b91c590cfe08d83a5048a17d403a84b9095a0cfc1e88aed161a2c7c33d852d0e550f4637f8363196a330429c94dc867f17d40168293048a0e9408d84ad035e044403a8305004e0cfc924880f0f7a0f4416c96570546190c2d987bb1c822b6a3ddc363113916ce56b836318e50f4603b876905e62af219fc4b70236567c0168305021a21ac299853915b1046e256867f005a0a4c14a8687035e09140889467096e51dc3dd811b07a20b649879657054616cc19f83052b360f045498ae12c1a2b4a19fc4b915da566c1e0833f16590f46a3388910c863ad208dc02d28ce19fc3dd836302360f4418280271826190e431876882370d8c088802d0972040416c930f2cae0a8c2d9889d060a25d465a959b078214e4076864316de331c08d8ca4913b0f04acd889c8b67045408685b2913b31bc5ad960d18f51eee08a810d022200b43cb87bb06c625bc61682d9060a16cc63b47bb822a0434088802d11562b2c16c830515ba16ce1f082b31b390e960d78111005a519c25b9339074a16cc105959b159516ce0169467096e0e9499c81af0222566c62343a5896e00b4a3381af0222083410993392b362b0a0d7c115022200b4a3384b7010a06bc1d29339031612042368f6f1632062c25c814b1112253a0d7c625005a519c2ff84b7052617d42d981af0f7633fcaa088111fba15942928115022200b42ff84b7010a021c25c84ad08da51dc4b18a9f16322224744853314c11eee312802d28ce021404384b9115e12042368963164a045408884b9165a4d241d68b19179506be44e85b30c4a091408a8111005a519c2ff84b70526021404385f500ea12e457b853912e632b44d383d702ae12b4240846d0f7651dc67889630cfe341465f8c8d01da1c544af81af026a22dc5c24973897200b4042808706c625cc240846d12c6330c1b1862509720f949a48cc6997f0454086802d07c21da4a328d9d056638ea57bc02d05262bdc79e946495ef17d40168293096e519c31285b3095a51dc2368111010e2bdc65f85251fba3f7c4bd4af78bea091431285b3113a12b41b18fe715ee55027f3c5390b653f7e79e8e889c5b2c7c256852d2a124e4267fc63b0c7e18f43b484ad15ad1eee4bd86c72a8232fc31d863f0ed22b52363c4b919fe12b467887bb082a1b1c9c84cbf8fda18ec3b484ad09c116ce2d9889d805a0a4c14a84750222021c2368f3d1c5916ce1228111005a519c2ff84b70526021c256846d28ee1e5c44e8fdd197e3cf4a3285b29e7b00b42ff8954997f14947f3897a913b12dc01694670c4a17fc2fa8699009e32fc44e8f3c997f12dc0169467048a1e5c34c84ad28ee11b431281110bfe021c2fa80750dfa3f7c65f8b0b0c7a199441887bd26763f9c58e4cbf896e00b4a3382450f2e1bf434c84ad28ee11b431281110bfe021c2fa807506c632cc31e866510621ef499d8cbf1fcf2554744479789725b522d9cfe728510bce1e883050f2d0916256802d052a0a4c0888265020251dc34c8245045a0bcc7608d83113d0bce2ff82f3000214aa179c6990866013c29542459fd609148bd9179086645fa122c2f30b66175c8309159235602641224feba23e4474219912285e74084830905120c6)) (q (ReplayFast.packedGroup 6 0x1c0c35289e3136115562bb84f99ef614bcb06880d0c4a0a8c95d891105b1105e4568670874f17d4150436b841a14d42d042d18402080c1028a06856f03a41ff428f9a1615dc5c2423d9e0e3ba4833819f218102ae30b822d11120b44074802d010e15145ae836b051e02ac36f86d50dc225542f892df074e12dc11e8215082e1adc984853f056e22e21d3c2d1111203a401680870a8a0dac14780ab12aa094412692df0be22d7425b853f045a0e9c404872b12350e9e7028339004a15521b5c54505a203a423e89ae8157185c4aa85eb0be20b44016822d049a02ac2f7825111120a3c11d82e50a8a2d74042808708020e9c1b584f9067224346ab44f9865e20245b143a7847a08544478a6f0e7a1bc21b5c22d0d8a05dc5cb833885a30e9c44496e105a2185c116862516ba12dc0b09427135212b424094790a561a4c34c888d2672178c2f085ff0bce0dac4dd86a70ed21c746a689250d9e471c6b682c8874f1a6c168c5451eca0a8444496e105a2509c0b0847d090212dc256947907a21b3c99c82d1111238446f28be905620224b14898d174214cc38a85a3027a3da41978871101613e412d83a70f9a514c20983e5177d26be03483fe9357184432b49a781e621aa4d1c37b1215266e1bd802c92f7027c14f43ed807201a41f64975893a50124b9c265005925be2e887cb0f621d7441282370bf24a624b1c1fd068605a24afc46b103d256e29e96929273312c612830314952456653914e8ad31aac2b48ae8921f07b40f281c48a2b01c42f8842f0a2a397c115869512710d660f98359133522e6421897e883f107cb1c48af90124fc2455d5f91a6122765c28a8d14411d1e132802d0e8d1f4e172823b005a024a11fc337065e2274455823f066a22bc45c87d307ba0f6c06f8de491731f4c17283df07b63adc74e8991067a2aac03e80911ac922be44e8de3047f227406b823e91571a6c45580e90d32227406b8168915722741f083db0d3622ac01c82e50476024a455c02d113b0cd4455889d05ca08ec30088af01d20a5a457c6e50dba1bac1ed8f7691570b9411d83350531227619a8d8f022222462898f1a859739dc165483d8cbe2f1a261c4c3164e31aa414c37f07fd20661e683c7170d05ee29b817a8fd332643e8c06507fd06ce4a5942702c206ca3ddc03d29511e8e9e7883c8d1b4b7c885868c817f4cd43ad87270ea61ec401e86070136114c05f85411cc50bf616782fc8e3b149400489bb0d490dae1e885e71a7109ae24082da8083445402087a3008209ac8aa8055851e00b2020d17d0fa242c402a919301d23f6c0b5828104d64554020810104621d6c3ac871d0f1a020c1b5805906763c048c540558f76461402a84111fb501568be82830ba21f44858826b22aa04040b5843d13da462c02a85f128991f463dd948d23091eee3dd918b086e10d47ed80e923251eee1358f2122a91e5614089c284d709ac088879506661eea3cac26b01d2464c3ca91850eca416408a810d0eb61c9c01680450ba209b40808e8d0056460487580bb033e02544e590b08f7709ac074823b07fd09ae0808fdb0f4645f41359185088246442218699232509ae135875b0e3a3cb4a4690b084d709ac3dd47a38f463f6a3ddc47f20b256b423e91948f471e8c34d91928f47111434e91908f2b03a48c985d10bba09b423e8111232a4164ad6865f276d1d3606b8d928b2717542c987648e5701246b046c7ab5a1754303809b07b21d4c7d987b1286519ce149802c8cbb03a40484643834201e22d9ce73298d15661be8e008a5f1ab41d98a7689f7026c94993bf276513860158dee892b00bc127832288eb12a424a43ff853200b21ecc03d1b364b5a1e8c265005a3d421c6d4a3277e32f21bbd46f1202207a1bac18b005906fe29c874c80f701dca4194b880f32a4403d8b5700f206fc597830b28c22d2a0dfc07928ce06fc1af807b00ee2d2c7ce8bb3064b1a049f441bf80f206fc5aa8b590dee01ec5ab876f102e1e8c106807711720c945a58f9d2b2a1da49a383b1049a256c5a44325a8ce01e20d7c493067e211203cc079037e2d5450c807b16ae2d6437b876f00fa3bc4405878f101e1ef429c858b00ee0c3c5a58375035e1c14a288b47075a07941eb954d24ca0a8c1dd8b490d5a0e341a088190c7a19745a6844708260c9203cc07900f706fc5aa8b590dee12e450c83ff07a22cbc03d85390ede55344058fc9168e1e3c1bb83d887a30ffc1e88b51097228645ac81bf16aa01dc23a8b4702ae218223ad48306f21a1c12882fe87ff0f445a8867f0e0206fc5aa8b590dee083403b85390ede203441183ff169e3e3ca4186250f2a5a843568b53255a2d221ffc1bf16aa2d6437b835f0ede202c3c784b914322cbc184836507fe2d2a1e8c1bf097228645aa8b590dee08340ac852f0b4a202c3c783d1165e01ec184957716960d7c1b283ff968e0f661c38b4900ee1c043178b2f117200b43a5855927ae0eb47a885e7062a22649578b5287a306fc5aa8b590dee083429785a5101e1cdc25c8a1906ba18040df84fb06be0f4433c853f1b890f460ac81bf16aa14bc5ac86f7041a169440787eb07a10c967c18b7b17660c945a543d1895653345a643a58f3e1cdc1aec1590a62506219fc6b304a23872122c02d02d1087e0ac85312ae906fe0df84b516ae0c3c5a5821f061a) (q (ReplayFast.packedGroup 6 0x3e9c48081e700d201ec84a87650eae209c3ad87ad0ea61ec4022806921aa0b5c16f826b0c0a18848659293106a11342b689ca84d700ac2e54243a14e0b849fe8db728ee432211fd3fd1dee14f425e4225939e11040fcc699219d079e48681e7218e01dc84a81f921a603a47d3827d088210dc86790c91e42429c3b48225215a0b8ca588ba8844b000403b806921aa22cc86580c1207610140fe41f9a12a079c86381f580d2435413f93550639079e25c81e708fe12dc23d8c6921a2072c03c857518b5079e03490d50cbe434c074847f1f4e40ec23490cb01824252034c48108fa01a431b806903ce01dc86390d10cda12ac242846d21a640ec0e590cb0b9e10d479c8f8f253643242a0934d0f4e3f0c3d882c525c642b20f3c4b500d342540fa90ad00d2079c86392d121a2121423684b70396432c9ec94b900f2099417085430ade391a0fac54500d3079c86390d100d242d484a827b15ba150c27690cf2c4e0ce20f3c1e7218e4344242846d097a40ec0e590cb0922026c0fa807903f2113c2b5856f148e31a41868543212907e6865809b0f961ca43ae88ed1f4e0ddc132831d212907d686590c70922434403490b5212a026c2eb827b03df0f6418e85430ea615bc51441e7a18e43443128101015642b4242846d095a40ec0e590cb007e52a438f87dd0f6220cc97182e305ce15048538fc32192107c79c8a9f086a0c1403496e10a96597a0d7c681035d070e851865f2141070615883a303da1e8a08ec48304d501762e892d6809f0b44a968d14800300041f083db00ba013c01c802d08fe26a2027c2e50476013c6ad405d809e000437786dd2ded013e02e8747000207d4375877d002612d434c804f095618049788b1880bb000420882e5047607e40f383e107b6234450080392bee0a5c29b86a3009d00060f781c107c20f6c0e18001297201a4725400187c20f7408e8e6d0546017400082e5020202ac11f865f044a365c2c994e2844b017432f83e107ba39b417282730002173c1fc803f1af638d43b28b9f076e1d4c005800f0c0a089211fcdd11ca23c247a9411d823a0d7c0e0411d823a08fc73f411d80ba0b9413985f504760b8c11f8299023a369471189010d82017c760423f8dca1b7437583db038613647bb80e51351070e02e85f50dde1b7425c8416838301742fa82e504760ffc08ec05d0bea0b9411d83e107b60a7c04989a90071017608e80010dca0f7437786dd07be1bac1f083db00ba070c7768e971cda3d340f78dcb007e08fc9ca82c31f1219c401285d303823ddc19181011d6a26a425b8eb11af6055c03a8fbd070654da11fc11d00ba070c74b81ef1b960f841ee8e6d1e9a3bb43a382df1c9a5324a7583d88387070c0f7824305ca08ec1ee81e707c20b7ca68866d07da01a44b641ef81662c7a0e1c3e107b6070c74081ef0972090c11f88cd0906377403c81a31d2107be1f082e507b60004a5c948f1c3619b43b28e990eae164c4138e8d0c5611ac35c8e9083870f84172823b07b616cc1ee9395293a090c03d41c187ba0f7c1ed8c2718520ebc1d884fa828b3d6c16f405d80ba0514151811d05ca0f740f381ef07c20f6c0e080b303860b5403c82e3182a305c1d782e880bb0514151811d047e0b5417283dd07c20f6c1718c15182e017411f83e107b60ba67768eef0486248a0a2c625023a0a8c207823f05b6000417283dd07c21d1c1718c1505d205146d483851b410ba61ee83e105ca0b8c60a83db182e174c01f831b05d238941d8838c881f1894151811d0002079c0f782d7038202cc0e1807905d30b941ee83e107b60b8c9538c17182a1f741d787530eca389208ec11d066e0704059824300020f7c1f083db081e00e441d8a67065a18b414a82e90a861a640278537140118b6172823b06660a5a207c60106661f4a1c1c3db07c23ad417283df067a0bcc614431b8bae00fc11a8757104e1d4c3ee8b0d20410ba61728e1f067a388a121c0e91351047619b811c84534a9c3b687dd0e4e1eb44128383081e15e4316411d85ca08ec1f083db023a530c2d9411d85ca000472687650ea61de47068b27007e0f341728e4d04ce352c11d83df07b60cb41998eb105323b3408e833d0452090c18d8b33179e2f6c174867503420fa4aea4b27963e372a592c513029d2c7e11f81c0963314840044b0da52e0c1c7a34af78bce36ba574c50f25f11f5e3eb90a495bb431c56dd0d1219a139c2a14ad7a06648ec222923695a3509c4cf4abd820a35d2548c1a1206529de25c8ab894eb12447e14a6f8cbe04146bd4a6194c2068c0d0906e94c339c48f54a19acca2e3c1d88b7493e7488421d903290bb00a442e8a3493db12e47ec49cf8886434a4e5c48321a1270e23d90d0937711a486549b186e6265a48fd499001a27b2378c66d123d1a0e3fc86f08c53174c94c4597847e165a0e4c1c926d90dae2b9836a88cb1a0c7e6411b8812046a07cc0f908c90ff653a859b0c510e76097839c87f70ff41fd40ab897202aa070c04d01c223760da823f11b917a63bf85e885570aac1a44195803a06520bbd6cf02ed10c69788430912b085444a478b845a1e2a449c02b112526be2678b30924b08b46734911939e0a82486c0d70e5712e439582de917312e4069959b079a1caa447c371111317b479b472b81560b5238ec18b284d1bc6340887a8b43) (ReplayFast.packedGroup 6 0x217c2358ef890bf1644715885388a236c43e5483b8eba0c74721481d8b1e162c69e47fd8b22163ca9847d38fa6115c26e47d3800e3cbc2c8858d0b1626fc68c8437086a11746c28f7f113e00b2098c09b0b221634b58878a800f143c24e842b136a04c42d680068f7711b4b5b8ef8845b08b40108e851c5604043dd47c19e2210f46b547b784ca0c723ccc2a91b311e2e2c6858b2d691db62c6858b1aee5b246c2470b81365adc93c88ec8d875adc3e0929a851b1b0c6ac828d1c9d1b0e14182811b150fb61f696ba89c311441f6d2670c510266132865c80bf176c2c8858f04da017c11a87b70841010604c809b008107a606a8265005a0d7c0b0942727de0fb407981e926ba34e2214c3cd09c10d8625c964309720d9c1b08aec881f1b0c214840f031a4b52373d21b0dce10fc7e546e78dce10ec21c90128dcf20748fa46c3800e10aa014cbd100520b8424c426f983609bc78a8a3484df074c3c595f70e16009c60d81d30f1657dc37387010eda1b0c1bf8857079a0a8414c81f729c209ba361cc950f16321c0e98b6114460dfc2bb878b004e306c0e995f70dce1db452a8ad90412371429286c30c4a27a23c5cf1518351db660d81d31e2a1d1e51a86012bed1c2e25a8c908dcb227c96f429f8aee0a7a0e9c6e507c6074c25c8bd109331c2c07981d3005a53bc24c86e5097212dc3a3830b07c62c5c1b3876c8e8f12e41858d3089331c2c0e986e51786126425b8bfe893303cc01694ef1e4e2cec55983e301ae058429c94f706be27e43ba8315063e2f7c24c8c028e171b940e98bb109720c2c62d41d38dca009c385874703a603cc1f1841111a2085410e8be70f31074e1bf8077268e0f8c6fd8ac70972316c1248c2b05e21e2c12587d309621c0c3f18431189a3154047807503a51f4e03b934707c637ec25c8c5b04920bc4055878b049a315cac285cb0f47187c20045df8bbe4fba3ccc3e31bf6316462b824929ee1e2e6158363158d1db629c92708e8f269c38540058ca60012385c70b096e3242385cc950e161b941628b611172306a385c6e515b2082c1b18c75037e20344118c1b117206bc5b08c7f0aee1e64375c625053d1b9625b9461188222e45bf8cf719f615dc57d9461190e310467d84b919f21b9467b820d2492203495d8101033a035c37586250dde332c5bb955d2c1a537c3f046ef87821ff2375c52f1182332a372cafb096e14e467b4623898e3d5c2e588630c451b7603b926529711b6e881844521f91b4e847844521110e0e12683828d833ed45488fa0871f060c1c74001800227da0d9c001036502a600080a88d1b0004346451980021462348c00114e119d600089bc8c5b00044ea4511800214422f4c0010bd118ae00088e28a57000429546218002360a307c00112f9178e00089b68bbf000444a45b38002231a2cac0011b3915ae0008d568a2f000428b45678002272227fc001134113ee0008936800f000400344d98002217a200c001080113260008852894b000438541fd800207f2051c0010145103e00086da880b000434843ed8002183a1f5c0010bc506de00081b6825b000409643e1800213fa1efc00109910d0e000834284d3000413441fb800207ea0fbc00103ed07c600081f087bb0f7429b85311a490f7658e852916290f6e0008dba874300040d889b3036a001a085c10b05410b1e11682c7026f09342e5410b800204dc085869902d1042eb488001059a08b42a383db1b061a4ca5583dd0b9622142f1839f07420ce4026814f0246042c01c43dd8002034c166854707b6360c116888500710f6e06f83da85e3000417843db856a0ac4166800107b634e4178c2f110bd0f6e34c822d1bca172c2f281f48747159c94482911a5d06ae2bb82071ef64af40d5438d83e657b21c2cbaf0f4a2ed21c1cfe313e10dde22b881e86770c241858a4b097231b2156c20b05590c8e03c8bfd18790ba632785ca85cf240c1f542e58002258a169c01505a50a7e40692bb10161e3c14f81aa85c7326416a42d3804a0b4a102c20507a61ab4ae68579038e4c741a086d285a30f043d142c58aee1652161c64b25721e2c880429fa9424e5a137c26f054109f61b18dc2835f0dfc1e081ae84e74b3c35e426f92224a1c702426b8002143c6dd424788ae129a121c265005a5402112c0011b0d07e64b883ce83eb23ac0fa843b08663fe20fad1d308823fea0f3c9f1007107260e490c708fe0724863903b03ce10447d341e7a12a09f40e490c713860724863806921aa425436389ba839342540e481f521a507261128fa703920a4c48090c9086607e20e4d0a7044a3e9c03490d50392434c139865f086a432484a8593219610fc25290cf093a25d42358e5b13de2b6a0e4c2251f4e253485382251f4e42d413790950eca1d4c3af824304d643240e4800100d242543b287532192017c2ef8433219e42d4137875f1cfa42b4123833d216617042f0854703ce0b7ca55839f03f907260008069212a1d943a9805f0bbe10cc86790b504de1d7c123833d216639f4856833b03920b7c03b88db03f9072685a826f00be42543b287530ebe177c73e90ad014a091c19e90b30676120c56d81331c42072426e41e783ce01a414f90d484d708947d390a7216a09bc84a87650ea61d7c121826a853f523c4598593219509ae1128fa728ee12442f28547044a)))) (q (q (ReplayFast.packedGroup 6 0x109e00180351dbe3ae47138d672d6e0a0444087ca82bf057c254815f08da0cbc09a8335066e116c7be96dd08ba109c43883270fc5109e236815f066e116c7be8871084d1176366859103b60754364858f1a1a2e2468b805f19a9116e2c8858d08ea0b74627442782be0cd419b92d3065e1644b6e8427251a116c5828ce916ee32c41b18eb888b70cbc19b96dd02be0cd496981350d9a16440ed81d50d92117422d8b7d19e659940aa445d8d9a16440ed81d50d922a64587869702a9116e197833502be0cdc9698427251a5b7400184090b2211745c78cb7096e325c22d445d865e0cd40af833725a6109c94696dd00061024366859103b637fc5ba8b6d096e0ec422dc3632822254a213c6cd0b22076c2c78d0d171233ac5838dff1a2d057e19785910b1a162c136815f1a22346422f845d08b616442c589bf0b1a346409a86cd03b6075436483370b965b742138d2119ae26cc02f8b8c88b7162c0af859108b632cc2c68d1908be34441368477066a1a5434c8b0b08f23b0c0058ece88f316442c5836306ca33bc5fc83372a8e16ea23bc5910b16000c58585910b1626fc29b867f1e524e0c21b80491b01116e136832f066a4a3213ccfc30ed5057e0af84572611057e24e826d0d8a115c24e826d0b1a162c4f384ad0956116c19a8a891a7e0c34604877f0a4607ac0f1815f0d320f84150426d8b1a163c2c589b508ae34da02fc3b302a9002e21a8003806a002c001846908fa017c208948d04da09c66fb8e1510a6375a136c47b04da1db413c8271062739240988e3684f33e140988f5484e316342c5885316363d243ad81a1100a15ea136c77d002e09b47a48e4910a63e12136c4ef09d209b413c92f90506143c138843d2d8e214c6bb42839e8a214c7bc42799e7e214c7b342719e76214c78e426d9ab2390c71e843d25f2143c718405f9e9e3e2c4298e4e8007002c234800b006a017c001847d1ea9000ea468df708f63d240d084111aee041400187270eb659ac71b405f88f65234208847d00be1c2c6c8422d85be01e202fc8531bae392409884ef0d32390a005c00b1e2200d4136822d1cc211b478b82791ad638ac7308271020a11b478b966b0baa1d4c810870d00be3a1213cce0b1de61ff43dc875d1c56099cad6422d84da398401a847900163c4477c96b70e161f2c3e18d6b091e1ca43d9822d0ffa3bcc2f28ae704ef260c134426d806a11e40058f1104da3be43858d6b1262123a136c5e708e609b44628699095612d43448865136909b62398ef3052635ac21d86991e09017e73087fd1de600f62f2930a801711dc77c85531e2e00d40058759007a35ac71589732b5900f621e8ef308e639842ee827910421734a6c400b88ee3be42a98f1704ee11e401a865f001635ac21e810505163bcc24e8473000e398402b85dd06261a8474282e111fd002e40185531e2e11e4785803504da3bcc71585db0b9a16442c7803d1a92017c3a9875b1cc21c34393805508423af400586410bb617342c8858f007a0a0c11b805f0ea61d6c730870d0e4e538421088c31bd909b62a98f170bea11e4785803504da15f223bc4790aa64d12232c4e92d6509de23c8f0b006a3c1421c8ef304ee38ac01e826d1e2e11b477c85190342069446e8dec84db38ac23284731cc209b4ad6875b100a11dc1998ed684ef3c1421c8ef3088a35ac01a85911d7a1e643ff88010f621c3c3dd8f170b9a114477c847312ea39842ec827729b11e6678284451ad610e477985f50aa615f623c8f0b006a3c5c23b8ed70afa11e4247457d9d7a16442c5849d08e6396c2f68e610fc632cc196833d1d41154e01a846d1df25adc3e5875d2d9911e623c885f006911964298ef888c7118c32885c108ca129c4bf855308011466b5b92791cb111e62408f1688ef16342c581a50d7215f201ac0351b2a11dca468dac88ef11dc6cc804508f2238c6e344798f6e1e646d9447788f213b46e384e31b7a1edc6d980351b2a11dc3e5875d066a369c6cc8d55063a373413285e50a32180a3dbc43308f11e6623c84ed087e11046e68d4f118e1eda23bc0351b2a11dc6dc96bb0902374a008c6770242004223ccdc10d32373421a8dc10f32353c23c8dd3006a365434c8dcd0cbe0fb46dc846b1b8e16446d996bd00ce127427394110972344a3cccdc10d32110c6e6447988f200d46ca86991b9a12046e384e71b7a525421a8db288f311e401a8d95213e143c6d98699086a373223cc0351b2a16346de87990f4e1f6423c832f1b4500d63f98923006a36cc47284351b592396208843d1a9d23063da87c52d7500d64608d4f006a110c6d6846908fa36e46cc8dd312de5aea460c7f311d6371c2c7858b082236b427988750f4e1f64b598dbd0a1e396c2548d248fe737043f98dad118237043f98dad008623ac6e384ef11ca1edc2198db291cb37043f98dad0882353a3dbce0b1b72366445982a91ba61ebc472875d0f6d1fce4758dc709de163c2c584111a9e05b42348db908fa374cb5d87c70fe614ea475c8eb08f636b2475c8eb09d613c46de8dc11206248e34c8dcc9207110c21a8d4f1b662b9c2878ebb080123ae23d8dad0086238e2358db9090222cc6e948dd86623b5a46dd6bb1df12346031806111b923361328542918f01146cc48c1887e3732459cdcf2d7522562c8858b1a21214e2c8885290bf) (q (ReplayFast.packedGroup 6 0x1e2a07cc0690afe03e403485910b1a12a468740f981f2062205ec05f000602f46fb418980d216442c684a90b0a2e2a07cc0690d9a16442c681db0d9203e41d684a91a3a38bc58440f980d2169c02f800301f2380c2718dfd0952137421f8433003e383c9788df281f3000c01a819f09e23b92034c0f900d2161c0d4858b0b1a01a407c8b9d0b2234640018189095a2a2463184ab1a7e017c204827d091e379c16782911d263d241838e46835301a42c6858b031203e45ce81a9027a2c8a0d4c06908d6017c07c83a31c1106262c6858b1a5601a601a86cd0b22076c364858b00d21594235848103124dec0d4822d1a2234cc0ea8cdb095a12ac0cf8a7f0d7e21043c7839105464c64455422d831201a4240846b00be000c01a822d1bfa37dc70a84e32d6e181c70187b10d322094a528e0e845b0624034848108d6000c20480352db613ac79f88531c7906a60c4806908d603e401a8003007e162c5c981a90a3213ac79f418980d211ac07c80030b1e162c25f818917362e4c0d484f104590626034848108d6159401a8003007e1b4436686c90b16062444a8d33095a12ac53f8d31061a150c0ea819f0d7e211c4168e3711661b0c2e7866483ab017c01a8003007e37dc4598e14831301a4240846b00be00d413885910b1604f4585800309e2102c034848108d606242a7805f0006102401a8b9105061d4c34c87b12d6e3d3c0058f1d094210020c4c0350006164471b8e431ca6138434c865f1c9d01a6034865901f2017c00180350b2216342c7858b09562e34628863704da06240ea8f7111ea1e9c2de87d9099637f40d08f5c83ab06242c8858b01f201a42558b8d04fa000c36681db03aa1b2469081550af213ac7ae41898006102403485910956162c6288637091e26d444a84d51a4216442c580f9171a09f400186cd03b6075436481550af213c43e98f6c80d301a42c8858b01f212b45c6827d16161b340ed86c91a4238bc44a4069800610242c7858b031212f422b848f00d2317c31c867f0e0a1322034c003081212f422b848f031203e402f8035007e162c1e3806904fa28945d18519061a37dc7a484f300be000c01a854302630c4c6eb406980be000c20480351dbe01a46f381311dd509f602f8035033e069470441898b16062476c426d80be09b401a41898312115c25e426d9c2a06847c2418981f2000c20486cd0d92162c247934d0c4a12f45bc818904fa35141368ce284fb4d342c5827d061e0c2c5438a3701fe21aa13ec6cd0d92162c6678d0904db1af4420878f272e0a8c13e41898b1628945d1830f170503e602f858b01f212b425581890902072c7e7826d031e071410b827da6322a1a136c18900be120407c84ab095a16342c58d3f15120c3c68183cb18c506260ce80030b1a163c2c5818908d6160c69b8d2b035213c4275822d845a1a6401a8003007e14647a78f3f00165b12116c035000600fc28c8f448353017c01a8003007e14646fb418981f2017c00184091da6123c24e826d2d2603e422b826d093a127c02f8ed30352062433f8695094a148a0d4c58d01f212b42c58a89095634fc02f81c5042e0c3c6814191886a3e2a07cc58b0b22163468c805f01f211ac4da80031a22064470484e709da37f470184d515d237cc00581978d32383a0c8c58b0b2234442c68d19136a000c27984f109d63d747b684d515d23cbc34c815f80163dfa07cc58d0b16164468c818f136a017c00184090d9a07546908583091e072c0e28625075a2c2c10b885919de09f465940bd89e23d1202fc33702be000c20480f9091e11d41fc909f00be12b401080bd065e5b740d4822c81f3000c204815f08b611d41fc909f00be12b401080bd0b16120419b8651269a0cd433f80f903da065c2ab84a70e0a10945bc88a1084d03e61fc833508ea057c240934d00be12b40108651066e000c204845b213e02f4094858b1136158421186d5094e03e40f283e107e2154a05ec583031e123c19b889b249e492c211846280bf0fe484f847508b6057c09a800308121b342c881d50b163444690805f03224d342478561065e335c31283370daa0cd49468cb308ba2e3405e8cef161611e41d88dc288bb07543648eac8323162c22d85911a2211d409a86cd03b607543648583171a06a40aa83ad08b9017e2c585911a221b340ed81d50d92063c0c88b8d00be335a1fcc13502be116c23a847726f6162c1fc855b0aba381c36f86d503c207ac092851f0d3a0cdc0a783f10092154e5bc842687f311d40af937b08b600d4001803f0b22162c240858303522e4c46b8b8d174a12ac5d185190006102c0af832f07f23cfc7aa8ea509c6004433b86271e8a1f7c3a786990bee3d3a0d4c56508b604d436681db03aa1b242c5855303521cfc3a1878f10921afc6728391054631ac24082d88aa7116c23a85830b162de42408c93187111de9bd86cd03b60754364858f0b1634946708553103a160c23b4553a6f6162c2c78ce10d9a076c0ea86c91c0e34f423bc05f173511d62c6858b08b6164468c84ad09562a2469f830f18c63c54681445f8fb6004222ec32f2db9116e2c8858d095212dc22d85a70afe16145848a7d1a1e21c403e85372822360222dc337096a12dc25485910b1a116c68d8a7d061e4b44676445b82be12dc2548591269a3df4438833528224b4c2138cd91431) (ReplayFast.packedGroup 6 0x2c0088659097219ac0108269110a18741f68f4480231a640064007800e003400586991e510036003800300220034003801101463cd2008c0690022029405080750b2204c405380bd1efe3b3c7b1828d09ce017c7a7849d08e60a745f9405f81423b3c3ca8e0f072a017a05ec0a30021029e00880a7014101a600880a100d2029e2218e4e80d3002c0508075014a01a44f084070a0901a600880a5014201a42218ece80d30044050800b014e2ba403440a780220284005812902660c743ac84430f1a3dcc7078eb3080e05ac6ea8e788023029405080750b1e003c07c81311e2238ac75e8f0b050a004477f850f15d2101c26d829d1cc2503c750833d17a9004607c8f11014238ac14285d1014a3af405380f91e2202847158b1b0ea61f6400880bc814f05ac08f84e929310296052869d001d0296050800b0d3a01a2051c443014316342c580a1014602946ac8131066a36146a984f305521eac401857b03460ccc6b340a5814a002c003869d1e51028e00380030146358c6518ec2814702840058007014636046b88d59051a04c46c2831d0eb61eb41548fd709e635f4a4a8d528147001c00180a5014637cca6088d110e1028e05180070142029471880030e8a1d6c3d680a709e6065a053c0a110ea028a052cca30005028e00380031e6a328c6c540a1800e000c050841119463bca050c0032d2235aa034c4431ee500d64d68f00801f002c001847f1e09002e005806902be003a005c00b006a01a40508d6302de003c278858f0b1609eca3f875b0fea14ea050c0a100d200d434d8d8a814310fc0074069800611bc03480030016003c2788043087e3d3c45984851f1501a6001804701d24ebc005800f09e2001c72e8e30806b1104007c0070006003400180f9001e328c6b5400f81f238ac2228f1100161a6c75e8281006a51fa005c003001601a40058003001e032c404400f801e5234001804d1ac23bfc1978ea108be0622007c00f000601ae0dd802b0741003e0038003001b11fc779400b8a4a001c001800b001a013484f806b0142003c05180a50a361dec76d400f8006427c0078021009a0284afe8d610b5e0e8436b9382814b000c84f80070b22029c052832f0146146c7518e8b107e3c72050c2191ac101ae001804d00d604640da8d6080d7000c84f800f004204a40268007014203f4017889500d613b40cbc4831e5d0466001804d023206c46b041198006427c0078021009a001c2c581f10a36210cafe8f2f1b7e13b462c400f825201346b08aaf036206d4061886f02c607c2006c003001e00340038df31242000a005c0070006002c6f981191242002c00641198016000c007c111001b11046a9400b801a10fc220800b0006065c08c8d8b0222003a08cc0070006046425c81111ae2179446686028233003c022800308de12146bb88b31b21003e0108003009a4a1400380030b2216342c7846f05521e9c3d887d9099a003c08c844f005e019c78e4197800e3c8c6be8f6301d25b2a006c00d02bf11046ac400d800e000c08896cb1c61002e00184e309da120c7ae40078016001c006815f086a3dca0c8c4851ef1057e219800b800e003407c8f1108723c12003c00d01f2001c78281890f861ecc3fe8e61087619cc6b54007800611bc005800d000e1ed43e284331ef25aec7a240078bea003421b87fd0866001a0a3c87704ed003634c8003001a121407c8190801b000c0cb811102be03e40068ef91182051a01ac7530f620622006c19702be10d42e98f4f2d761f2c3e1875d0f6600d4016800d1c9d065e0cb8435086e362a0cbc0f90f8106460c88f168313000c242846f11b63c5a0afc46f0005051e3fe8e6100063c4421e8d6b2d461fa2098c483000503e623f8002817b000c05e832f08fe3a8205ec00300d311fc6f6405f865e3aca01ac4350ffa00d434c80031c1e39e408894e0806b10dc34c84351b150036132929c8017121400140079b0239bc3398f72800702f4235806900061c2407c8591095212dc25a8ce914f60c3c689400381f202f401a80030b1a162c098800b001a06842bd87ff10061f643d584651ee211b405e8f3b000e3d9a006c05f000637cc0af8d530886065a005c05f0016065c01a8003007e16442c6858f0b1606842bd87ff100e200c38687330f564a6c2d88421001a051a098c0030262057c797843503a9057e03480bd093a019c73441319b0a392402f8e090006175c098869d1d960a0494e413181f200d454e800281f3000c07c813109e613ac7b68f5d03123cbc0af8003026213cc07c86991ed904c607c805f0006382470184e71bfa06246f9800b0262383a0c4c007017904c602f80f90d32380a07cc05f0262000a05ec05f000603e40c480bd026313c42768e08817b00d407c80bd2d6e1ec43d3805f00060aa409840bd8312149407c805f000600d42c6858b1e9237dc05e81a10af6200c3d582a91c6d062607c805f006a000c2c6858b03123d246fb8f45034213cc2bd88030f5621d434c8f4e831303e401a96b70f8e200c0c4819f0d32000c01a86c30b9e017c7bf878b1c1d067e03485ad01f2017c00181a91c12139c6fe86991c1e110c6a98435033e37ca0d4c0f9000613cc2758f5d0352075634c8f7e835301a42d680f90006110c6c284351e5e067e2878e5b094609aa0c4c05f000600d47b68e0309e6))) (q (ReplayFast.packedGroup 6 0xbbc01680110a7e02042ef93c100f108765d78efd042107a65d7805f112e0a8c01681e905120a1c4968079043a09ccb068577186640c47b4848302c1087602f8e730972527c49682550a56225a108c05f09722b0c553830b1599001e09e8575000d076e25b805e801b017c25c949f05c2040401681db0f0e08740b48e73112e0bbc9f78079001a074a0edc47f00be00b40b48e7303b63b2437341db805a1a6c0b4407f882e1bc202fca4527b201fc02f853300fe1bfc109859b0b4a203c39b829103b60a0c1088aa683b700b41b9816927b214fc88b81db00d23912148c07f0dfe084c2d2880f0e6e4f64380801100ee09cc184857305220a6c51f862f13fe0a941b383bf14810a6e77e89fe85231bfc10985a50612203c39b829b050627fc108c5b7055901fe6258baf14860a4462386f7042215cc2d1880f0e6e01fc6148efd158501fe5218baf00fe14cc10886f70ae6168c40587f727b21c0400880770c5e1a9c14d85f50bfa0a949c888991866104c62296ed030e1524abf8c42853701dc9ec8701298e090c33882550aa23872148c4b527b10a0e5d58309147d017e25a805e84e70cec625414d84ca00b40a6837d1ea105360a684ab04ca09cc1418f1528dd091e2f283eb048e4b52141c14d27fa179c295931884e712b40a6c14d0e0a09cc1418f150bf50a0e139837d07ea0a0c78a8265005a05a469c92ef052214fa141c70506fa4adc0f283ef04e605344528265005a0b0c325932d241a3c5414142738e0a0df4050414d86fa09940168705014219b47a840a1a95a53e2034c14d0c6e0a6c1af80a1029a121403484811da609cc128899684e7053424280a1097200841af86690e020a6c33e848103960eb438384b50b8207dc35386f10a4a189403483c307060ff457189391f1a1bdc139429b85fe0532050c35f014201a425c825c851b538414c425d85325384150414d814235e2034c0a1097200844f486370e0212e4010814d10ae09742a884c90c26185ca15806884bb0d7c0a68707097200842e594c704aa24b20a6c02d06be024a0a5c5e712750286300835f0972053414d814b0c0200b41af828d0126179c12e866b05b6094c14e82b3034e028214ec7010d02179c300926506b224ec14e42db8d02180416d8af685371804016835f012612e401081e3053609743ba885705b71a0438085e709720084317893b113219d414ec06f079a0b6a12ec35f0c0200b404985e70972008412e8d4108e20ad42e5429b8c020d7c25c814c85231c042f386010972008442b88850c5e226430f88df1d5d052e300802d06be024c2f3814b1a8214ac238414b8c020d7c25c802d01261a040a5814d8d32089a0a5c14d0296179c30080df0c8a0f3412f8af7003a395a146d48d051a18041af847f08f63b4c4cb927b2d3a24b2146c5fd0e02180401684b900420d7c335847f051a1a043178899291a0a4423d8ed30eea19d446f8eaf096a14fa148d48d08fe05a423d927a851b18044f596a485073f94172428195d628ba13ec315071d09ee9ed80f884ef02ac9a3427184e2451480684f1204d09c67d48faf09c63eb20f7c5d7013607ba136c27b28fd09ae4af84bc845b12b47e183fe83232ab41b18bcc826712e45b78aa306c62e1208ec22d09721b8436c81330d3603a40c885e1023a035c03b411d8c9e186c30886190db252b43fd9427091e09ac08e82d903f1047608e807684d70584a13821503660cb43ba862c845b03a425c86e10db204cc3fd85e10b9506462f080e90972245c3fd85cb09721a6c074891708fa523423d847f284e519c30d864f0efa0a5c116899f0dc20b641d58190845b004c376420589720344b2792610cad010608080410175080600e8af283bf49949ae406f83be01bc0ebc4b90c021a6434d822680df12d4241847f03ae121425c802101be037406688a503be180433586990d36172c295868904d21ac49c182011e2a135c1d186010972196416b8337065a2bdc0498e7b040a1394267838900dd081625c885c840322942448df503e3094c43341df8972008424289e883b750fc7cf41d7895612e47e184850e02008418b869b28ee024a0eac1d5088210fc81a41d5a41e111480a41bb8c0206d604984d911bd038603084a681474a1c051941100c203820d8c19b03e106a67f08bc10535067e9f0819f088210ec86b411382de044a0d3c0d900a5068e29184a30719067e7d484331f5501be84d90e300de0edc3a986090ef245dc8ab88d9232d065e54695f083231cac03b4189a246471c8e590650d8e46fa0afc379052d04ce1f5860282630b84013886282530a6415080651ead000e0018204823f000c473411980063cc2083c003290d03f600193ec81f3000c3a440cb8006077a05ec0030e2d029e001881a814b049c70b40a380c65042050c2ef09f501a65b485ef04c22a144ce405f948e0c245da4011820e009a006c3730019003e5da8c690616311a006c35f06fe002c00689ff09722b341859461158500361af837f001600b40068a47097231a41859461188d003609e8201071615d429a81d702ae167c51f880d09724aec61781a706160c040598c292556304a005caa7176a54745d540078df621441c54003801a000c34c800e8007002c00880030322003400385e50016004402f860304ca000c2378f452d7620ec3e5405f801a) (q (ReplayFast.packedGroup 6 0x11f4b1191b0808b01148e4807503d617fc0b241eb92aa030603a80c102ca077e13281888183472c8d8912320ca01148e48075018210dc8df816523723cac19341bb88e646fa022c1bb2396173422181df236246fc23f804520c906ee31281bb253d077e22192a4831311fc23d8469031106ee23e91ca82cb059423e91cb08d246fc7f881df20ca030489141659fe246c421b844302ca46e48e4866b0375077e7f8847f236201bc0b2c437088646e4b3691c88187030c58b830515f505766ef801f0896009400b822b0d321a2410d938305b6348a061c1d31dc101b6061806d03c607ac0ae834f040905760ae841101860d34130800b00da07cc0f181eb0bce077c202825f02ca1804b4881170d3251443a38a0114e614c409e896b06723fc41e68abc83bf179c0ef86990132180a0aec0c300da078c0f5815d02ca0816b5282910acd05760f1806d02ba5a940f5856703bf0a44061415d82ba077c97c834d03c61b6403692b70ce6057406182610bce08ac34c84e50ca2172c3278611040a1d1a0efc69306a607dc2f3822b0b96187c2d9815d018601b40ef802f019a1d9a0efc0c304c2077c14989de83bf08ac2f3835303ee172c30f806d03e6077a061c69900da030c300809926b9030e339834d03c61a4c95b8261001601b40f981eb0bce08ac14e852b022e3b9c202815d018627b2130c5e700da0a6c9ae82e5013207cc0f1932d0b2e192ca46826102ca0c4c0038637062e179c115866f09562fd218bd497091d0c4e159800685cb231414dc69905260d34a4682e51fe246c414d89d885cb5234149834d053628b216dd49314590b0e2a18fb8854b0ddc25e429d80ee136436e429b80da179ca4996952502086a148c1f310d50a0e098926484f314f43b0427385e6263a133c4db0d0e52ca11ec4b7095a09e429f4237964214b4595421d8666050616f8006816b00ec6a38141016a3cca10dce1905e23c0210bc9b30389080e10a88b680e701cc0f4c15d0b69076e261886918b105d64e081fc82c74f9414b414d808e0b7a065c18301961e4c1c840cf87ae0f4c1ea8ca08133017c32584b9004202641a185fd0c02033c6fa861f1109033e1b9809980be17f4336860109720264340852b265a49cc1ac832d05ae089a04cc05f0bfa1804325852b1be9017e380864b00be4cba03fc27f0ba2299202fc63109720084380807e801f2ac45548ab50012137c555400d8a3e14740b192f08017002c006847b216d0036005800d09024312006c00b001a120c81c400d8c4a0034007805f019e3e9202fc00d0299003e00690c30886003c7d2400d80be00347d2405f80be0eb42e9800b0cba099414990a521261d9423587530eb61d5c85d87b10e4e209c04d83d90b265aa44839293040619842e4405f82ea3e940ed80990c4a02cc0ed81751f4a03a402f909300560c7418d875321561ec40f490bf086642e4b3682118c42227a0f4c00b2936124423584512175017e3008f0d05be017a0edc1751f4a1894067802c82eb00340a6c443218501160198a6e801f240421a90b88017011486090930016430c13f800f216e150c22184ed086a3e9485f90b903b60534247400fa126002c861827f008a40e4860847d218a1b1c0ba400b83d2431423e800b001e3e920f4c00b1f4a424c02290390182003c0bac4692175002e0ba90b9082242dc219800a82eb076c8629093008a40e486089011c16099436390ba829b424c0a684730fae150a0a6c4730299011624281e908fe431484990b7008a1a64861817504fe4a8c11b41e988fe42dc86090bf09da07a48619093001e150c7d282670ce642920f4c47f216e10fc85f41758cbe05d20edc47d005a0994240848508da42ec84990390136430485b85d7063a150c1ec87530eaa13b411e856f0f621c3c85f92e308a61a6485585b921860b3cb60854482eb18a423790ba819f099406790b7007e43148619093046e10d43ab90b9104e0a64239966921750536573806708d612744ba90c1085627bc27390bc819f4314234847b2176430401682650d8e424a007d0b7001b1104005c699217d001e003814d001655645da400b801a001c0a687050016196403b800f1756411495c93d70e9618bca3781e5042e0c541d6839724ca01e45d682a302e9003e003814d154e055c003814d06fa151cac983d5000e05345dc8aa7041a002c37d859b001a5a74a2d8079043638e40c18f99076628ac4059343020602f2006c007005a14941be81688017002c5db84b500162edc553800d1756055c25c8a2b176a2ee4007835f10c1003e0058007176e00b438381690a4a1564722400d8016001c5db800d2ace01e2006c19d000e002c016838706de0fd40b485251c89002e0a680078022017c25c8e73112e527c016823b05de0034292821103b6003c0038c49176e0d9c00594692c2653da005c20d09720af40058079042a4fbc067859918da212c4218f8d185e1604630400b89721fc4636400780be12e4a4f82e103a6001c0f4830b00be12e40ed800f042239cca4f889705de00b49f7816100f24c845d68f69125a002a003c21100be12e40ed800f03d206fc40692bb0166035403c80070aea0f94ab941e980be534c5d78211001a149402f84b9293e01dc10686fb2492203c39b81e9043a30a4a10805f0972527c17084990b3608440068e73112e) (ReplayFast.packedGroup 6 0x25c07c8791272e29e208fc135009206ec0098019002a26cc0a2829b1e2a07f4148804f056e25a45808b85195a14dc03e8365023e542a15bc049028a06ec78a8031061a0adc5e78ae506d232a4150807d0f1a14dc16042b7861a04d402481bb0026006400a89b3028a0a6c78a81fd0522014402682b7057a00642ff81bb0b960cdc0a3915085b71a6482542c18eb208c434c8fc0823f060c08f80e310d50af602796a5004600a459b93fd00fa14dc0c1850301ce047a15bc30d009e0a840118029166e01f429b81570306191c08f828102061f8c77b898a85233c540278191056e332c5358b7319423344578815700fa14dc0b986470e72333c3df82a115e214dc03e85f5088e104c2548cc901ce39d4666829112b50adeb0f830f1311064651d819117b90a6e0dd804d05360a7619b82de828b06ec028804d0662051214dc637037509860f981e6847b141c7a841fd80720a8414b85e704c506ee0df80070092013400982a1052e179c0dd816100aa098c1978774837706ec003804905421804130967d03fa3b642998045052e52e4124804d047a09ac15281db1e962c4211ec00700920a843008261052e52e4124821a83fb12a40248007037609841508297096e1804a5c80510092004c97885e700321d8419782f1066e301419181f4837708f425b823d0092001c15082970bce1804130807700a2013400c8015297206ec0fe93192cea23e4398423d800e0124150860104c208f4a5c8019002a001c30080770376250a11ec049000e0a8414b85e700ee0064009805504c607f444c93090479098613089d70e950986024800704c20a8414b85e700ee004c131945103ca1364932426186f6001a03dc07b000d097e22c84a684731f4478141d78772411c01d90968133075c04c806f1f25026690180b3013219b416f40999fd23ee401f82cf1fee19641e082390c0e3fb47368699013108460fb852b25bd081634083c12bc60c7c249884526e22bdc96f41ef83de14944fc84b70a060a0425c950b2672492440587cd05ee1054102867f0826203c3f280d7005a1b3c4c6808901d605845778bcf0a46055c25f84f50c8d08160078bd506c62faa0f7c4b92a1600b416486f513f207bc16484b7050215cc2ce880b0f9a0bdc20986e708f6506a0fdd64905620bea0f7c35f0a6614dc29482810fc626e44f28afc80e701cc4cb41eb8a4a1d8202fc5250a72017c52381df897201547de405f800e04046f4956f0c02017a0c4c189147d0306a628acc80ab030425b8acf00aa2b2c0038077268e0a8c3b480f328d201e4b068ac1057a0afc16341a582ea0a8202ac0c1096e2b2c56782e1093215cc25c8acd0dea001ca338ac3034a01dc9a382a301e61da471980e900aa315c991880f10161fac3c78115095a08b4562863d26f22b2433f8595057a2fdc56087a5020e0d04ac041bb82ea505c0fe40c1800e01dc3b4824d04964d1c71980c1037626cc16085ca8377001c07980c100ee1da412593471c6620240ef811500ee4d1c3b481bb000d077e0fd8597106e045a060c00700ee1da49a380c103770dfc00380770375030625b82e1093214dc0d28157000e519c03b934705461da4126824b05d612e403a808700aa03040ef8079042a22c424583ad03d63efca9b9651188d07ae10a836315c6312c622836b2862202ca118c3283bf04f4005864715c50306a338e3301aa03042e589c5067106ee26c82a0834b01dc00382eb096e30b43b49467185206941f29347049a2afc170895d093230c4af28c26834b01dc00382eb097230bca338c290dfa2afc9a38769034a0154a6d811500ea14e49c3939d29ee054409a83ad0ad602a443c8338834b01dc00382eb18622afca338c29041606940dd8838837f0dfc00341bb8f42204c0df94da834b01dc00382eb01e60694a348078834b0ed4618418b896e52e20c4cc29061e30ba0a7c0d7078e1caa087c6490aee031e3758e38818308bc08780c70181049688583e682472c940a78125024615aa0b2c02b031651e2070c06701c104262f589aa818320dc084860e808b01147f880c108fa077c01640c1808a3fc40b29123236206243a891c90182472c3e79585086a0c748dc875708e6209c31491be8183023400380451fe2059413281890ea246c4891848520ca11b424091bf0182471a0c4d1b1008a3fc40b28673239210d49b391b882cb01147f882b703d60234003808d053219b4112408d808a3fc4891808d020203a406b91c90f9e41942e8902122fe02ac11681a4811b448c0228ff1011a11f4242818908da12048d88f1320ca46fc8e385d702c90236891808d2362472c0228ff103120c743ab882703de07ac14991c9034a59a40dd41eb83de448c04691b1008a3fc40c4831d0eae209c3a987b11e26472c14c82052372382ca3b91bf0922181c9498451089a41942b681ea840b07bc14c915b224602348d880451fe2062418e87530ebe00846db82111d1d07be022802d1fe1062613287cf120a2354462408d808a3fc40c48265011a24120f5c483238d06960c4852682cb0f6427981a507ee002a060c1ef14ea149a022d123018246c40f591cb008a01d465c831d0eae209c3a987b11e2611bc2418165086e46fc8e382972372181c9498fc30ada124422641eb890a0112060c47f008b0304891906500ea18cc65c804522fe))))) (q (q (q (ReplayFast.packedGroup 6 0x71c5a08317182204fc51c8ab904125b7c5f786f906362f8c356832706560d7c34086bf10821e3c01c8131271a03f40c383188657304435683172dbe2fbc37c813f14722ae41048e9b10710c9e6088c010ada0c6625d8c0a8243071c5a08c11027e0c645f783b117c6048408f803882430c9ca838120864f304418c8bef07622f8c18dc1c71dba2d02090cab917b2055c18c950b18222fbc1d88be3038e2d0418b813f1472506439a803906061e043f381c125060ac41d481210d6a07cc75386df0a46301a18cc1c72d3a2d02188c1c716820c5c1b792e8838f30440e383b51e2a2fba0e3cc01157204fc51c81c706221e2460641c7862e2ae4600813d0392067409f81c717c600e400196190381071e6088ab918022fbc37c819d101221c42bc813d038e542c0018866862f304409f8a391572082460083ad03160f1c1e683c117de2d045f186f9027a15e40c186ad04c21f840e382a30e7e0d7ca85803926321a045fd80e701f90c46b30818a827f04fc5f7818b078e04fc4948bee861b38e440688230aee0ed420d413fa9fe0c342cd8c01181a14fc188835f027d0c461888b4111722eda188c4b7181a0f8c53b932117c655a4608950b05890c3625b8a77181a0c3418883138a720112188cc0d061a300409fc0070dfe29dc1b988b917b204fc5a0430d94ee0d7c003802d0b360f8c6009507008a542c102842917c64c845a04253802600741298886832f065c44e42fb831652e475483bb07ea3c6403c8b452aae14bcae142f79d061aa4a3f90e0832f065c51342f3949e320c1818a6c84e70154b4d8683123609cc1604227844e0aae35886e482f3022c07084bc825724fc49e40eb921612dc25c80ab1d4e03ac5e48bef1572104c60686ff0ede202c3e6937d095a2fea075c0ab1d4e03ac20984b717da1bec155876f01eb202c3e684ad177d03ae20980ab1d4e0aac105802d2a0612e40e7830501d617b434380f509622f14004962902b20c6433c835b04020d5c0f1812b12ed03ae18280ab1d4e0aac01684b901d62eec0ab84b72c5214e40bc94f7026a2bbc06983ad12950aae25c898c834b0f0c249833f2bc1062e15581a518d2001c03b951f06f21a049f4818a8557001c1bf82aa85db1ab435f42ab85560694aa842ab949230bc0d28c69159a055c1fa8c4906c631b437c8c5b05560bcc11d82ed0fc631841a487850e760d72176c1a518d20fd4624800700ee142c03e8537008a4cf40ba82ec85e70a5c00342ab834a31a41fa8c49185e2b341b1820b000e0aac77182f30bfe14aa179c97b000d0aae03a8acd185e08ec22587e318c22a547b541a5800e316c15581a505e6151ca339233075a2924566878900f10bce5668077000e31241798363185e31b462d82ab034a1a049f494b90a6a4c8c40787e507ca4bec17b86a70d5a12fc61d84f72bc227b217bc5352646203441192fb08361ab46328c3b063e216a0d2c35f0702069462442f3834a316c155c57318d906960d28539159906961f193232566001c40783ad05da1cdc0df81a5185e55a418f849318c20924a5c82c1080604d419c41a5834a2b32090c347090e048415541a5a5664c8c4078737037e0114176800700ee142c156807503490bb661d83b118d90bae44686a485cb0a2c13f8fc483af037c0df411f8782047a060c2c1018105fe160817e8237046c0eb41fd8b8a07f216dc03729d9080600982008583015475a426f83a609ba117c22f09290af602a82f2832b00940ca402b8056301215bce3309650a6e28883da85231c0c21841bba82222b4032869907fd06360c690ff21c2139c87a418da40213cc918414593322ae208fc18d063e213207cc5c10b66158a04bc04509e2002a046c8bd2a9501364d68222803312a473440038376013400183370e55000e0a281bb009a0a6c001811f0032023404b85ec80a3013c014829100b5006602680490376004c00a8019028a0a6c00189b300a20cdc07c42918462098459b8b41061e285a130c5791c5108c65188bdd061e2f8a0fec5c104aa37e207cc11f29a20bb40fe868504aa194c07c85f283fb180c78a8ec50035047e1c390f7035e00e207cc8c5132e3c5413040979d4e24949fe408d80060a6c0a281bb0092013400a94d106560f1c94681630071000e14d8145002606ec0248f1503fa047c15a80031dee0a4425e80ff27fa21ac92d4003809a06ec0098049028a0a6c78a81fd21ee000c1188051011a494413585a703b902360268051009205140dd801305363c540fe90f7000608c445180f9003200544d9809709da023419b869911960a846f242318032014402481bb028a0a6c02680131e2a07f487b8003002a26cc118811f056a172c19b85f1143e08fc4a842918032004c38184310846172a118c08f145a1a64046411f809a06ec19b82d481f3099411e40978a865392001c0130092051414d81bb1e2a07f400c80151366013c02681350522025c1f48003061e25a408f836316de03e4663411f954603e4596400387d23c540278987023e280c50989fb142a15e4001865b0d5d047e78a804f06c6287453480f98af21abc4c08e28812f04d402481bb0026006400a89b3028a0a6c78a81fd0522033c170804f009a00c408f898714c6281c510836513220c4415087770ee61c9c3aa8231140e14dc16d818314c6281c0ab80bb2952) (q (ReplayFast.packedGroup 6 0x99404681bd05ee1d6c39380ab08da0102042c10d005a017ca308087022a12e416080771f3600bc240846d015659d425b816508023e3c000822880bf21ac02a402f832600b4042808704ca0444086811501d20404256805f06660cdc6f09109045a0a6408d80ad0a4e02340de82330eb61c9c05d8095005e04b43718273134e0b641e082ca815b12dc3bf853f01d2017c199822d0d2a0454086802d10b204a4370829b0a4605443538de10b2a51842928337075a064c0888075097202b445c82d910d60f0499c82a3015e123c2b280b7167a32744898173027a002c7148c810f2d05ce25c9444816f0f041d684b90e2a16749b9880b0b121e3c05b8af928722a9205bd2630c8e20641b18b70815b12e402a82c11f6e077c97d8f9a80bf12dc0168085010e0444086811500ea12e4494872b00be149429f877f0d2a02b402a82c11f6e01dc0ef8f9b041a0dac14d880f0a461cdc0a88173026a122c4f640ad895a00b4042810d022a10b4056851680bf00b41bf81110e5624a425684b7032603a425c805500be062c1608fb703be3e6c02289610ae60dac05b880b08d6081c46982470399081e3e681110e5624a402a80e902020f946a184351f61064e01680870ef902b620884b7095a171401681110e3a019c04381930b0e170405680e90972123c1038638848f17c401680e91051081e088872b066608b2063c207018d09161798c7d1b3e0bcc668400f8d320514007422998ae01e409e90f8812f1a6c34c8096836b067c0ee816b04e1025e0048045007f05b4005403b8952119a004c03b0d32002401f848103ba00f404b82970e82026626c82d8807b1794301866b0369002634c803b012e00f47fb81450c6e002201ec03b007e189401e403b88f611a47f98fed0d3200ea04bc699012e11ec2348ff300763fb201ec03d091d025e7dc8fe9000e099414b85430bce1a6429581dd012e0cbc01a403f9fd2120c7f9803f013208a47dc82450a8500fe7f4826505863fa434c804509da120c7f9403b808a523423f847d00163e4c7fb84ef0076068404d8e5909a21c7c7f787b12d521df42a0801709b900f62348fe908d63fcc01f8699007a0772114c4ed0d32011201fc46f1f2600fc2e98fd30c12091c1148fc6848f08ac2f385cb0c3a18641344245918a34e211bc0d70979083e34092ee83d707acaac8f1518b107ae0f582039e2a001a0f5d69d0e0a57ac0d28355077630d44e88c5c834b1c14af5807882ff05fc67c8f1518b505fe11b817f0406047a0bfc18b02fe233c67c417f82fe0f8c11b8a81162e25a40f594be82ff05fc58b81a51a4e2e5411b8a811a6a0e94a8c41a59a6a0dfc11b8a81034a34c429e870302fe2e54a8c879d104619fc1f1892f0fc6227c1e28d2d055607dc32794be834b34d40bf82c5172905fe58b8d352d3a33e437c8237150201f4101811f034a34c43b785390606203c1378737055a32ec62d83711b6a05fc29f8044834b08dcb4e8cf90406047c540807d1a6a1be41bf82791a4e14c40ac820f034a33741d8933d02fe062a107c1590a6208dcb4e8cf9150201f469a86f9041e32ec4b4916d267a1054b3d95f70762344c9f18cdc8197060c06594a104f508de0c5810f829e34d41228237021e34b40c580d719f21aac37c8b1704161cac45c83ad172a20e42b88e9a846f043c696818b19f205fc5ca830d046d043e0c58b1719f2082c1848b95048a34d412389691176337425b810f1a61031e0638648848f0c241234245896e0912184c18b031e160c74f4247896e49c4122cd310a722c5a11bc4b71a61080e1848a8082ff0d7c854896902fe0d7c8548cf9162e07ae497835f06ce047caa793e7056a227a0bfc35f215222e4afb40c38972030a02fc05f02fd06de11b853911f5058e1bf816282cb0354042808706ea04340b28203036e253a0e6c8d3280a54520b1c1631159071e23e800e82c712e44fa8006801f058c004c00908da12142408147000e073c31a888d038e003c055802d02c2073429081eb118a1b9a0f5d465131a077447989a4839b59b40f58242801f00e400784bc801311b42428481028e058c00381cf0c6a22340e38009095a00e4007c81f03d64ff2004c007097a00b40b0800901d61b9a004c11f0c4a17d4b368667118a5a4c13b89970012003cb1481b90fd9071e25b87030b7e1a940f288c503cd058e7ad8006828f0df40b18245039a071c25680210c6a18dc301814683d7540c92d93e5109e4a020e6c5c10b8a07ac0e68651048a151c382944f028e0ef40f2824685d719446f841eb83d659dc2558163039b264c1228637048a242c25e41c79326058c23e82450c6e12f4301802d039a37643734163a8a20794b4d80210e0a071c4c981630c2a184431884c91b9213120f5c6352d3600840b141c78e0a4adc0f294ad0e22264c0b186110c62185c2a88df11e020a5a0b1c145028f1c1417541298d2a10040988128828b05142ff8146828b1a6c01080e90e2104feb6b816282430b64771411f83162ae408f8bd902ae04840e38b41182204fc51c820918025a745f7950b10721e84409836b181a07ac6088ab9027e1be40a2933c823f04846088c01062e3034a83857306222fbc959835f1802304418b8c0d0ae6541c0e38b41027e5a743408bef0072047c1298be30f521894acd80d981b2032443343178242) (ReplayFast.packedGroup 6 0xb0425c818b096e077c017865b0cc208342ce880b102e307cae586ad020e19e40c380fd02320af4614408d858212dc0ef802f041a15a49af86ad186d020e38888e080e7035400081b307860eb49f780f101de0584a1388b90972062c7548059042a12dc00882170aca160c62b8385008a14fc3bf81df018201042ff81a3041a4acc92484bf1866311440587f72b49016613288b9000d001634e8059000a010400080830ff201ca041c00500020104a9194610972073c0418769091224aa041d46100020104a918015000a090c02c84290156023a02cc0010082548c00282430852518429280590d3a020c04680ab895a07ba046c7f90d02182c4d882010b69020e20984b9023e12dc99c8015000203aca21866105ce0224b1485a50fe203d202cc005008238cc3b484892cb9001600080412a4600143a0950311be023492d4005a8c212dc0008041085212e402c8163054200140449629131a020c00a800102c6023c00282a1015610a4a3084b7097212142368481284e0584256805f015e0b240f785770102251a057c259012b014c7a1405f91d202c2029c86700be014a041c22b114d0016079800504ed016634e804100b2518400084290542035c3778525002a12dc1e880c50e56205404780b7066e262c029896703e2068414082c9018e064202cc22b008201641bf83731c7e096c2e0801d0e99016600a8001008210a425b805912ce000c6b0853f1012246a02cc4b928c2010400082a1131a10a457740418002548c0034015a91a0052019c36318f5005601980150082001a019c015000212e4019826500b223143518d3880b3005434e83d08067000423d80af08fe00cc234847d096e12e40808059023e020c367883c81071a6400a4059802a010634c80012a45005600a847f08fa0ccc00bc37f02810056b4d8015008a11fc23e84b719be00540228017008214e400a80451b1a005a020c017002a011402084b718ae11ec25b800100b2020ca4680ae810714cc54d4059858a3952020c017002a0c4a00bc015008a12dc25c8017008214dc62b81d3060a043a020c017002a011425b853719ed005e151801508f611fc23484b7000212e457f8acb1652005cb2782b1126a509c0ff8af515420ebc0c195950f361e3c1c893690d4e15845914017896e05ca00ac0150002005c02c877d00260a8402085ff04c5016600a80010542010408e84d9268d005600b803308f611fc234847d095a12dc000816902c2053c14088b9002a03cc37781910efa05a416480131b5627e4b4985330ae632e402c80c71106140a00ac00102d211fc23e8017029e22e425684b901061df400a8d391b2625e40f7408393d6096a00bc4ad000212e42f686812bba020c00b88c500e605a202cd07b242248643639138802f020c2568889096e005c1ee85330a72030a00bc77d002e11f423d86812bba17fc00084ad111200cc23f8469096e016408092f91232076c478408380020a84000816908fe11f402cc16118ce0b7a019c001010611f4019835f00b252344a292df08f611fc23484b7284e15844cf8a9f15ad020e23d847f08d212b425b8001284e058404186d90dc215843be8013002e13742f44083a91a0164019835f00025a6cab6847f08f60004a13899f00b20254019835f08fa12b400380b701063f0c2f6876903dd02de00384b901122cdc547934706c602345994083a1021b0467a81a103a1016634c8083095a02dc000847f02c25a4c23d803306be020c3888469284e17fc47b805908fa12dc05c89f3150606dc54f85770ae214c469b40b988f600cc1af808300021c44234847f284e17fc47b805908fa12dc91b8a9f291a2512041c11d0bea025425684b70972518446284b9023e1da4041409580660d7c23e80010972099413a803308fa000414482872069020e0dc96290a96263202cd48d15a100ce23e8059010602548e88033224d0256a46800109720474a3088c5012e1da44c6403388fa11fc83480011fee00cc080948d001611ec8e781a108d2470404d80b90e4e1d6c6a4405988fe11f4000869b0d3a01643698fa080b31a6c000847d012a1a6c069847f291a00047c8869d08d211f425680590d36523423d847f08fa000408080ba81a71a74a46847b08fe11f400090fd229a422491b902f2472068414280e8810711ec23f846908fa0004132948d01a6020c34e9089246e03a40d090fc81d31a7423e869b247211fc84481011e4a4532041c69b08fa5234132847b08fe00040808083209e410c48e908d1f4205b4277891e810711fca46800108fa1a6c132847b0202020c05dd0351f8a1b0479240838a4a11fca46800108fa3e4434d826508d212b402cc6db0d36016404d84452459016634d810102da016438d872301750166041805700b211148ba8fc32445034ea46826502023fdc8e09069239e002c04d8033034202e439287210e5e1c642a680451282044c0a18082816f3f0c02040af842a53bc06981ed038902b633f873c812b0b94a2f408d924a1da2043c68905e20d641414085a5aa100202fc003024d010607494b0805f12e402a8fb6800300b41bf802d01d23784088810d00be021445c872b07820cb401780e9005a0a6408a8087021a00046f084b9015600d402086950d16120425b84ad0a7e1a44084859513ba0a6c47740418222064c08d80e9005a))) (q (ReplayFast.packedGroup 6 0x56019805900220f1c1e083ad001e015437d8005002a000425c806d151e22d459a84ad01ae2ce40b0876f0c7a4ed4405810706be0d8c04486791666094c7a1835b00a6095445380c480db0eb402a800f00220164000837f00be0a5c041830516b647dc549403380aa001402c800100662d0c1bf829701060c145b34033875a0154008800100da0d7c040805f052e0c14041803315c1020600883c1001e001455d8be52642300a036c005001e016425b94f70f4a1b3c29284b700020dfca918297036e01b47684055800a003c0088059096e12e408f89a32672015404083ad0782017c047808d165a47dc663408f89722a8c09993b4811b12e4162857709f2587a040c90d0021015600784b90022001408f89a300b212dc99c8d0b170a0a3c27c8cd100220f044864005801e004402c800109720014a30808100aa342c5808b851ef6203c40587830f1e02340478cd107820ac40e09465062a0c7c11d83451959023e297960d03561894a50408da8c238cc25c835f06c21a0412981e91e863da418a8f8119a101560478081001e12e400294610e2a016425b93390022000402a85a30f4a202c3c7808c811f0204008800528c2016425b800109722e9c9b886e10caa592411b9426811b518471984b906be0d841b3868104a62a8c59681e91e863da418a8fa280ab020400780590972023c040800528c212e402c8011096e107c7098ba7001e4ed402a40818bf20c2c00784b9000a518438a8011002a00040408b03095a035c67981610ede14e4306880f0a12105439b86251a023bf433f8caf06e6094c04c8f42810302541858011000a035c02c800f28c212dc99c84ad05c2027404686250dde12e438a85a3010202bc0558af0815f016425b94612672004414f800e81570b84055408180b212dc99c85a3101e1cdc0008a971dfa020410f8b6b17020dcc2578888812b0014170800f012a02762b981d2812b004406b84ad0616003c25c800528c21c5402c84b7267238cc2d1880b011a189432d886300220014377878f0002058400784b928c21c541328059002a4d1c15182b30f9202540c8960d020e56041a08b6a812b508404a408d90221154365863b26be4dc4b324005811a0c2c057835f00b251840468265001e004425c830105ce2634044809d06ca3dec638880d104600140178c7c800b1a041e08205063e124c57b8004815f0164a30800f011a099425c830b01121bec1808ad50157074c04093c0813b0b9c2bb8088811f0d9c7558aa2811b02340f1800f0972518438a8059096e4ce4132808f0a4a00142d2880f0e6e23144d8836100aa3bf46638cad058a2dba047c00f28c2099400a80010972023c4c6853907e64bbc1b98cb8811f0994047408d84ca0054000808d000a023e12195030dcd023613280110002023431580d7284d023604680011a7102361b9816304ca004400084b901ae509c08b84ff01de090c4bc8d9280ab12e45518b2d058a2c02007c011029e12b402a84b7011a342437a8aff00b22e0c0078bed000233bc31e808f0c4a058c2fc80810cca20c441787bd0f1e2c4c67e809d050258ac7fa866704ed027688b928d1ad2333a047c4b7001e12e4047962881330314029408f896e023457f8d0900b22e0c00880d70dde2de46678183011e1e4c9b29396811f1d0c2e18cf6811b12dc007808f011a303a047c00f00b212dc0468b3f011e54643cd878f0f3e1e0c3d083b500aa004425c9629060a02640b1960f17c24e5c15180d705b1026600784b7097258a40798743156e016459f801101322f5c04e831505a22f840c185c303a5027655b83451f0208ec43e8be08133003c25b84b92c5223f402c8b3f00220004340825303d23da47a189cd04fa2f82047c00f096e023447e8011002a000425c835f05021a04b14825303d226c47a182550642034402991710b95023618580548107092c041400f8022035c008800106fe0a5ca91811d01320004a9180150972003a041c01100be0004a91837f052e17fc4d3826280bf00041bf82970e22005425b84b900bd01560088015096e000425c89d31a8a341c02a837f052e020cb0d805f8d02093c0f48f4310fe0c84068942700a60aec230805e8107000425b84b91a0e01645d183b506fe0a8408e8b2913a60054a8c87a10e86020c67183c102ea2542041c1830b8605fa02ac4b70972341c02c93390972016425b8ba31a8a2ca408f83672a321e74411879b0f1e1e7c39b8011078a34fc040821f1a76015466288bb06e64a346b48ce280ab0ab429b817e808312b467940118022001a017c3b30d5a4b72008d46100221a640024011895a12dc0ef84b90182015429c8001002202cc0b0805900f2062c017809d0c7a01040418415011a5a4c621408d80aa12e40c58305058a0af44478c1c81073dec40692bb10161f342bb901b1a86126c16283b503b205ac5cc40419ef6202c3e68055097203042098d43058a0af41af85ec802312dc0ef802f00b201e47bd880b0f9a15dc25c8055018200540008539095a00441bf80450082104c2f682bd1a850106a9a8483138d004602c84b703be12e40c58055005e01e40d595cb008201dc008817480b3016445c81be80e718f431f84ad1909016606a800127de03c40779427042a22e402c80730106085c2b281b307860eb407980e31d5212dc2c18c57011a) (q (ReplayFast.packedGroup 6 0x244381951f00ba00c402480470096018c34c85a70d3a1a2c29e92f900aa004401d84c9095201b42f180210d3a015434584c900e60b548af8675067101ce2e583c10bd60212036c46d00423bd470389190ab618e40be804f0bb209343538e05075a57dc5458a01032e063409e909b02aa198c03f403b8002024403180550a7a004428992f90d16169c02e92870096011ca8f87030002008424785b3007651d4036818b026e523a036c04705b20abc033c2ef10d5018e02e804700020244a8f80630c020a4c2ff81450a560482031c06301ca442a031c4b50952017402580470092004c00080912a3e144c3b0806303c607942d5806712b64be402f926505f209344aa895680c700043b0805d00261c0c0488513250e00842df846b0afe120426e806300cf039414840638d8a0dfc04f89e30d4a4b7c2d0862302ce223417782bf036101760728001011601742d583df0122019402a8513250e00841ff81450afe1d84241819b13820e6403b826880bb0004048808b00ca0154208806300ce256ca8f87030a264a1c01085af28d6078402e86010bfe1a2497c855f007601b4000851300420ba4a1b805e80db000494380910c020514247941f00ca17fc02a89330a560b5c19b805fabee065c500813d135d017600080910116019441440558d321a7414c403b8b6600ea020c5c1085e097a01ec001004222346e4825e80370004a084005800a3fe400d847d200d006e01e80330b9a00147fc80551f2a197c7dd8d490eae209c94c84691ff900167dd803d00be102402a8f95007a00cc02e875b0eba1eb42a1801b2a2a0104801848108d6169c80380051ff9010602a8f951ebe13cc020405580aa11fc7fc40559f7600f4019827f090a401c18e8757104e11bcb348ffc80830724a4a8ffe807b3eec01e8ff9008211fc23e8265028100f6204806d1e1e000402a8485007a0b5c0c5948f1d4e1a640fa403d80aa102434c869b03ea042c01e405588123e5403982df0d320152039c007028a3eec0038265063a1d4c3ee80011e1e01b40c5948f05c217fc8038f470a563f52036c00b0c0201bc0a0406980d2179c0434069841e2bda02fc03304fe3eea02ec5d116364b5c7ca404188fe11f423d84691f2a401c020900280ab002c0fa95150bca051430140539ab617c42e540438d660f3a020c6c71ff900ce01980b3008246a40b18016806700cc83740418082476402a81c9008647a42788e5d225500162e987cb10560012021c04320de017402091d900aa07248958d8923d6169c23580bf23c9010e02e8055039201048ec8043090647ac27980531069017602091d900aa072402e91e909e205bc8f6848108da12148f591e5029241ba02ed1ed001601540e4804123b20004240846d090a47ac8378a61039613cc02e84bd00be0d7c2a3405fa3ca47b40058001032e13449fe881f080e479a02ec00106be47b4005848100aa07242428a61039601048ec91eb09e64b4c7434041808211fc23d91eb08220d7c837846923ca44ac5e986c680ab017402a8141006711fc01991d880ab01541af8bd3090a44ac23e91d90bae401483792d70eb61c9c23691e5013623b202ec35f00b3000412e405586be00b4000828c80a71ebc3ae826d2255010623e91ec8067120c8f58033039236248954033800244ac24291ed0ba6120c2048033003622440514033a3d61024019875b0f5a0aa4a9c84ed292a47a2019c2db063a25cc8024011897202443008010804f12e4008c02113d2002e00581630972008431886f08017009c31b800b08fa121425c81bb023619b40b1802d0532120423680110cb212d417f85d9049a249c019913300fe482a019c03321b246b40209072806700cc8239061207a415c034826d1e721d4c2a0886c806700cc4ac9097008301a4321403384ca00cc0ce81a11e7242bc870854112120172019c26500f20f640348dea801719b40b1802d05320bfc12684b9090211b40168485037611f4493803304ca19b40088163096a002c03c8f8f0082150c21a904903424262005c06912b23624005404180f23e3c2a189148067046c336816300220fec1328efb1aba01a403c8033086a422c87f914f2332150c2eb82350b8e04f409d8753016a1ec420c8e668067058c008866d1aba487c89d907d21ce46342e787450a86171c3a9813d0fba20cc1818138804f18dc0b182a7000d00564a38f6108862612008c16309563f0c04984ab005a12e4a3b81631f8625ea007c1030342032a002cd5f0003004406b872b002a016425b8011078e4ce41e08005001e00045f88bdd0aaa2cda000c01500b212dc00883c72672003c000837f2a46017c14b85f50bce047411d808304c60074019802716be15546474027806600441e383c1019e016425b9339001e015437d802716062e1c65781830ede055c40580bd01da0102013c0550c7e00cc02c84b700220f1c99c800f0df6155454b876f0a9612b406b880b0c4a009c5be403380b200441e383c100aa003c5b98cd315e231f47bd80731016152c31284ad01ae3324013cd9305b2187c3b8401580b212dc00883c726720f0402a800f000200cc00a82c50aee0d7c18284f9004e017c14b808315a60d8c63740278022003c01980150aee016425b83c7267213e402a8305004e0b141af83c1000a00045de81910d02094c0f4832d1e85) (ReplayFast.packedGroup 6 0x4a604e80df075a2524061412585f2035a075c0b901d5048e61187a3058d048698c806e80a7115c03740118022014a034c01100d1047e0088172823b0044090411b8022054208ac0110315044e00881488183004406041118022050a086c0110275041e0088132820b004409640a180220282080c011023503ee008810c81ef004446440f58022041a079c011020103be00880f481db004446240d78022035a063c011018d03ae008915e818b004406240c38022030a05fc011017d028e00880a281a3004464640cf80222b7a025c0110095032e0088c82817b004464d40b180222d9204fc01118f1025e0088c9e80df02c4008c70102f21a6434d88d5002205a4037818680230dfc00882a6801300c400482a1001d017e2ff867d0d49016e29b96ea80a73dd40c7858308ae04a42ae840702d901462bb9337101a208c37b82ec80930de4192403982c65582004c69b001100b6024812280531e8c04a4025a9e6026a00ac24902bd002e0f0855c8003000400582250002058c00a800705323f0c00585150a8a051c98c80d6802b0094000800b02c6189406b8547028e14940b24001801e0054000868f0d3e132406940158c6a058c14c80150bd6025200ac163053200040058015289e079428a811c802b00040058625005200b401c8025017e03d42408485023a15cc00a8161121e55ac6b784008073058c14c8515000100b60b182990016031412680d48053058c013c4110541000600081450016071a000c00b038e058c150816302ea0a64032801b01fa043c96f800b016212042368635028e0254029927b049a05bc0f6856109ba0002012c00b1d2a02c2011c67f0179008627e8094801f001c013800f1e2a00e2007c007001e058c8e1800f004a0ccc00780e50046008434d9514804b003c00381632c1e080c01380f280471a740074021801e058c23f821c801f0084016800f000e016c0128f51004500961968859044607f449284d28047009c08f805b0d0204c40038253004a0144200800f13c618bc78a8029004600b49cf812b01e603ac6b980d9039614d44b58481020a54fa02dc051026210040038f15001e0084013925b012e0b4c121885513e207ec3798703054603ec02f83cd0222501a010c05100b61a2c34a84010dd2008204bd10b0d4a267415a80d080b7003c01686e700b6009c3be80130d1a1c0c034c469103e02c202dc00f000e122402d81250129016e028800709121a2c34a86e90129014600780070dc20144244805b07ce025202dc027001e4b7c08a8051801e009c0038f15004600a404b805b05460acc15a80950d6e095c1e8811f00d2014409e809e80d30f34088806880b7001c04b86e10d4e49940f681e501ee03ec014805b0046001c1e8811f02821bd406582d7075a0f34027840d013d032e02d811f0dea00a4312848509023afc09b809e812f0ac41e08ec72c1d01a62c1967080bf03cc02d811f02821b3c92b809e801f003c197800f000e3c54013805f00d20ad4158869905e2025401482672d2200b401185e5036901a600780070d260cb4098885505ae052c238405f800e43dc0078f15004e1a64196813105be0b54462802d05fa03cc0958022801f001c78a802701960ce434c8069075a0f041e6813113e22154244822304d207cc15182cd059e033c016804f00461a9c077805f012e25ac08f814100a2558c076800f0311032e0038f15004e000c065833700d20adc42a81c10446037c151802d0225032e00390f71e2a009c065818c822704d400f823d00a1032e09a8667118a044c01682f51a72032c1518050831b0a74003409f813e06261878b36804f001c0378027030f002c452817f8a560b620bcc00b1aa100ce002828b0065029604a80b904bd00960018873004a029202fc2650d361a6469c816905e20b62000c00100bd008601082e880a700840294175800208e20b9c001048905be000802105d50486000812082db0084155416780420004113416580020bea0b0c001037505460008178829f0004aab414980023b6207cc02101f101ee000807a828700040c44141800208c2028c00100a104ee0008f1e826f008410b413380023b8a096c00104d504a600082a4824f0004457411d800237c208dc0010db9046600082e2822f00840fc404f8002013a08ac001047d044e00081e6822300844d9410f80022442086c001032d016e000805a821700043f4410980020ff2083c0011eed040e01089648203000478c40fd8002144a07ac001151503ce0008ec481e3000439640ef80420d2a076c001132103ae0008a3281d3000458840e3804223da06bc0012971008e000802281ab008445340d38042227a068c0211119032e010888a818f0004b3e4039800200e2062c0012bed030e0008a00817f000454340bd80424e0a05dc02110f502e60108650816f0004a4740b580024a1a058c001097902be00082208157000450540a38002284a04fc001142d027600089fe8137000452040998002281204ac0210b95024e0008a588123000450d408f800228f2046c0011499022e0008a5e8113000452840878002296a042c00114a5020e0008a088103000450a407f800227f2039c00114ad01b60008a1080c70004506405d8002280a02ac00113f5012e0008a5c808f0004503403b8002283a010c001004100c60008513250e)))) (q (q (ReplayFast.packedGroup 6 0x43fc23480388027003c009847f0026013400482a102c6005c009804d0012054a009c00f06fe0084009832d00120a5c1268249065e051404a801f22a259e4a59812f02ba151c34c80090d261a247ac821b1a5203e40fa81ad0d723f441f2802c807700ec0604021801e002419482a0803f025409882bf083a4eb2009c329001e0cbc009832d25d2035c00482a1065a051414b85e70026069c00f8021073a0b5a00fc351069e02ec08180c91f0d004e007832d0a8e002415082970bce02540a2832d007a098c0ca8013003e08bc7cb80d6807b035c004832f007a0a5a010c2630042007cb3c403d869e094418f832d001203544ef803d019a0b7473680a9091e16ac057403d86a202ea01cc6c721dd00260188039001225cc00d806500c201dc01e8933133600ba01ec077024900e60188009003600048e1887080130394004401985be534401c9678801300c40208009003201d400780fd07fe553c090801106aa00f40374011849a045408480c1021a044c0888539249255f440583630f1e012c151824d075a25741e78c3300de00449b48c44807b03fc32a80b51fca1c1401e81f680972574b3c4041803225cc06b802f8a8e000c08a814f01ae03cc1838ea90776026c03c960d0b8e06aa00cc0090216000416c82df078202d400483ff11520194007832d00ce364c16588591e8600640374025a67202fc07780fb09f2047a004c031001100660f980408013000400782950bfe0a4c02686890d321a4c04a86210b6601bc05c909101c205b46ed848f0b0e48cc08e4003803255641378025001200640178c890cfe14f413c800302ed00be004808900962b54104801900a200ba025c0090a6e2b52012c0090112014400c8ad5041214dc012853d191200be0ac805b0e6a00bc073848c804b00240448209001e305c02880d10032323c37a8761009642745af80251d7e0984964850080a3002456a826f026a002460b8019027a3b545af402f8952321200cc019001200bc60b805907820142017c02f07760166007835500be002460b80df0012006402c8051182e003c02f81af18e20dfc0598b5f0aee3dec40692bb15aa02bc0ab826f27aa191c0be805c80bf003c1bf85470002002416f8c1680b300247878c8e803330840078009191600bc1de835480130f8c06b801900b20064004805f00d22d9a02fc019001215d413740098032166c00080630012003c035805f0116024404982c506be06641e084fd05be034c087400980120c3c047406b8032084c00492cd101a208c02f808b078a0242031c0510031017e187800880330024187801880970dfc381805f012a03541e0802105720b740f084830b7d006602580870032002c1058091076a003c04780090dfa09bc09e817b06c602340d780250d5a060c0aa4019811e1d8476e82790b0a037c25483cd04de00940398713010a3df41d884150032024c2b691de80bb01d4316404b80120c3c0454009812e045403180b1079a003c1bf8063016201ac08a800f0012027c3408e6b01b20172004c06b019e012c1b1807d001101ae05e8051022a003c03581af013d01ae06786f90096055c1b1938880c7033c031809f06c654643cf873700964b6c29b826e80c70ed406786f9022a003c13781af004a1ab40c18e2e80a300bc077806b004a01b4031802f004a01c41878b5f07660142038c02f2ad600942aa809080db0164035c59b000200bc03d40698ae609ba017c02f001e233c612402fad3a003c0d280252ab201a40078705005e57ac6104069801e02f41c081152152018e4e880b0804b032c08f8f150049017610c858501b6224a02cc59b0259015631082d680a70b84736404d809a104434d8297001d00fe0b8803e809b1a6402993e51f8603b407b821b009a4a0405c95ef02da09a2029c053022a1a6407b847b08d2179c03b852b00aa01a403780b7094e0794a27405586da16fc0f2810080a711f423f85e702fd013e2f38459014a207c0f681e503e61dd42b3402d8b523102003c699005a001c0df8058808f01e40008115091e014c975806f1e724c64079814f004a1bd44ed402d805a0e4c007402d82c2470c016403b80fa03a200ec03500e217c4026806704c5006629e8703066e006400e8871043201ac7be84a9081d00ce0ea8994801b049c0eb8ea8801704a402a800b0076020c02380ab009e1c0c04083b500ba12fc2608063095219fc29e800d0d4a00c41bf8333006601fa02ec0810106011c051812900ba002c01d8055030a02ac1da92f30fee2104a17404f8106030c060806d000204a4027805d00aa583c04084f90131020e78a809c80bb002c01d812900aa15c4040400b813a002c78a80c2805f3dec40688230aee00ba005c08101e201b42bf8703001e002c29e85af03ca21aa005c0f100da556402383d30e06028c25480830c7a15fc37a80631dee04ac2fa954f00ba19ec00580a70d5a384c04c400b82b619ec20a87ef0faa4de428684970a4a12fc224800b0b5d04ae0948055025615e4055412b81e201b42548083082a15fc90f80ab082a14a434c921881e304a407880551c26155404c412982560204055813304f204a2099c09d025b00048e1412b8c9a0272094c09d0252018c38184a90106105406f858504320f343898f7d1cca00ec20784c123b504a602383b1013a026409492830185) (q (ReplayFast.packedGroup 5 0xe4c010401d80320a4c01680d280230064026801100620a5c01196c30039008e018804d10b204fc00ec699004100461e683c1075a006402680af003a0a5c00880b3059a00cc7808043004205f4011803f008e14940c0401180020b64029848f0aca0042019c0cd01ba1a0a00ec0190bfe14ac00082d91946376c03780610149006600e8025054203f405a80650216006c08c82df067200640008955073e1c0c263401d804a0a840ba80b50216015c00082d9009e000416c80eb0066100401e832d0039015e01882a0804b0a64007401185c20092001c01100050146090800280930124001404f80ce000a00ac0150005012e0988002800b00140e1404785c203ea021c2e10c5901067538002807f0b84077403d800a06f201cc81f000500deaa78002806b00146bf403385c20e6a017c2e101ad00b6244800280573bdc001402385c202fa010c00529cd007e98c8002802f092c0014013849a000a006c005213900267e08005801e007c1bf800905420a5c2f386990042005c009802300560ce4002800d00720254310804f24de01bc3b0832280570dfc0048297054200e41bf800905420a5c2f386990042004c34980950c42013c24180a100de1d842df81e1022d008e1bf800905420a5c2f3803d066e0dfc0048297002600841668035078e037406682a10bce013434c80170d261a2404a80230b66013c241806f0b7e07840f280e310d6135c13880c48043007c1bf8009052e008401c804080430dfc020869900120a5c2f380170026008401683f5066e001416f80950ec218840158322805b0104004837f052e179c009806f009e0252010c04100120dfc34c82970bce004c19c86930d120254310804f05b202840378761008603d200bc017003f0514020401786fe0024150804d052e005c003802106fe002400f804100720a5a00fc01f006600b401b82652b421d4c3af8017026a0dfc00980090352077401782e1007e092401d83f5001a48cc0828355075a0eec023403f8096110421b9571007e45ba025c7630876012a017c03306fe099406b83f5005d012e8b491ab2336015c01fc33d048100ce019837f00120a5c02085e7007b14ac16b4033866e005a00fc007002f0dfc0048297003e005c0168021801200cc01c81ac802f0dfc0048297003e005c010802d0016175401b82650082179c01c809503ba04e4302830f0d75008601f816b0089005e00f8021002e00f2020c37f00120a8201ec37f00120a5c01e80090072067a01ed0fb0882438201cc01327ca4a3410d401784ca013423f847b002d00b61bf8009009a0a82010c37f00120e9a00fc37f0012153200bd041009a) (ReplayFast.packedGroup 3 0x5433f80f50422059c02080ac802b004408a802b188614c4acc8c3f003e4c2c01c40098022000c03b802f0092030401d85ff0026044c29c800905260254310810680271a64001c013002a000c3f1802b004e00f2001c2a100220054037801f0532005c01b807501fa006c001401380ae0a6400a8013009600a40284015805e0046007837f119e006402686990022012c024801d052e086c01040118032004434c85ff009a005404a8023006200b2011c7030aa2015200ac01900221a640268015004600b614b96c30041008e00082df029a11bc08d80b900dd0056000803305bd004600c804d0022007414b80150436))) (q (ReplayFast.packedGroup 2 0x3c01280052a4207ac05a813d0022002c028401d827a00d2005c01b060e002a001c003001d004600881228037004408a40198022315a00bc01100f100560088ac080270044567400980222b2a001c37f0022004c0608003008a14dc0634003802201dc01780490222000c06085ff002603a41b180090e06) (q (ReplayFast.packedGroup 1 0x4c1e48017075a00040f5801900390016001837d00060f2400b83bb00020cdc0f58019001a04f400488bf0029000600d8003000e0f2400b80010d32) (ReplayFast.packedGroup 0 0x4aac80028003000c1be80030a8e000c1be8003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37563 : (runProg 6 (evenMask 217) (s37563,get4 s37563 0) p37563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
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
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h24 h36 h76 h82 h88 h90 h100 h102 h104 h122 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u121 := (R u124 (R u122 (R u90 Z2995 90) 122) 124)
  have u126 := (R u124 (R u122 (R u90 Z3004 90) 122) 124)
  have u114 := (R u124 (R u122 (R u90 Z3006 90) 122) 124)
  have u106 := (R u124 (R u122 (R u90 Z3007 90) 122) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37563 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3743,Z6834,(R u1 Z3 1)⟩,⟨(R u15 Z759 15),(R Z4736 u76 76),Z7756,(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5295 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2691 124),Z6150,(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨(R u36 Z161 36),Z4034,Z7007,(R u36 Z161 36)⟩,⟨Z984,(R Z4886 u106 106),Z984,Z984⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5450,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6306,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z353,Z4242,Z7168,Z353⟩,⟨(R u24 Z1189 24),(R Z5009 u76 76),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2203,(R Z5742 u126 126),Z2203,Z2203⟩,⟨(R u127 (R u124 Z3295 124) 127),Z6548,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4484,Z7436,(R u15 Z620 15)⟩,⟨(R u124 Z1438 124),Z5142,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2378,Z6011,Z2378,Z2378⟩,⟨Z3572,Z6692,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3797,Z6854,(R u65 Z26 65)⟩,⟨(R Z810 u76 76),Z4757,Z7792,(R Z810 u76 76)⟩,⟨Z1791,(R Z5323 u22 22),Z1791,Z1791⟩,⟨(R u113 Z2745 113),(R Z6184 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4092 u76 76),(R Z7050 u82 82),(R u65 Z221 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4917 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u104 Z2009 104),Z5587,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u124 Z3115 124),Z6411,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4288 u22 22) u106 106),(R Z7232 u82 82),(R u1 Z426 1)⟩,⟨(R u90 Z1264 90),(R (R Z5046 u76 76) u126 126),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2240,(R Z5834 u126 126),Z2240,Z2240⟩,⟨Z3373,Z6578,Z3373,Z3373⟩⟩,⟨⟨Z689,Z4536,Z7633,Z689⟩,⟨Z1493,(R Z5186 u126 126),Z1493,Z1493⟩,⟨Z2477,Z6050,Z2477,Z2477⟩,⟨Z3618,Z6729,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,Z6898,(R u1 Z43 1)⟩,⟨Z938,(R Z4787 u22 22),Z938,Z938⟩,⟨(R u36 Z1833 36),(R (R Z5366 u22 22) u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u63 Z2820 63),(R Z6214 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4140,Z7114,(R (R Z273 u22 22) u38 38)⟩,⟨Z1065,(R (R Z4940 u22 22) u76 76),Z1065,Z1065⟩,⟨Z2084,Z5640,Z2084,Z2084⟩,⟨Z3201,Z6458,Z3201,Z3201⟩⟩,⟨⟨(R Z480 u26 26),Z4340,(R Z7269 u82 82),(R Z480 u26 26)⟩,⟨Z1345,Z5070,Z1345,Z1345⟩,⟨Z2295,(R Z5865 u126 126),Z2295,Z2295⟩,⟨Z3452,Z6608,Z3452,Z3452⟩⟩,⟨⟨Z717,Z4636,Z7665,Z717⟩,⟨(R u90 Z1531 90),Z5214,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2530 113),Z6083,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3661,(R Z6759 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3986 u22 22),Z6972,(R u65 Z115 65)⟩,⟨Z967,Z4826,Z967,Z967⟩,⟨(R u102 Z1907 102),(R Z5405 u22 22),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u24 Z2874 24),Z6255,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z294,(R Z4190 u22 22),Z7134,Z294⟩,⟨Z1129,(R (R Z4965 u76 76) u126 126),Z1129,Z1129⟩,⟨Z2137,Z5694,Z2137,Z2137⟩,⟨(R u127 Z3254 127),Z6512,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4438,Z7343,(R u79 Z555 79)⟩,⟨Z1399,(R Z5095 u106 106),Z1399,Z1399⟩,⟨Z2345,Z5982,Z2345,Z2345⟩,⟨Z3500,Z6662,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z742 79),Z4684,Z7702,(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5254,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),Z6118,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3706,Z6808,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3756,Z6839,(R u1 Z7 1)⟩,⟨(R u15 Z763 15),(R Z4743 u76 76),Z7761,(R u15 Z763 15)⟩,⟨Z1712,Z5303,Z1712,Z1712⟩,⟨(R u49 Z2707 49),Z6155,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4046 u126 126),Z7029,(R Z188 u76 76)⟩,⟨(R u24 Z988 24),Z4894,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u102 Z1968 102),Z5458,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u124 (R u122 Z3099 122) 124),Z6314,(R u124 (R u122 Z3099 122) 124),(R u124 (R u122 Z3099 122) 124)⟩⟩,⟨⟨Z380,(R Z4256 u22 22),(R Z7178 u82 82),Z380⟩,⟨(R u24 Z1199 24),(R Z5031 u76 76),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2212,(R Z5749 u126 126),Z2212,Z2212⟩,⟨(R u127 Z3300 127),Z6554,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4492,Z7450,(R u79 Z645 79)⟩,⟨Z1465,Z5166,Z1465,Z1465⟩,⟨Z2401,Z6018,Z2401,Z2401⟩,⟨Z3581,Z6702,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3816,Z6870,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4767 u126 126),Z7809,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5341 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6194 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4104 u76 76),Z7065,(R u65 Z232 65)⟩,⟨(R Z1044 u22 22),(R Z4922 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5601 u106 106),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z3125 63),Z6430,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4296 u22 22),(R Z7243 u82 82),(R u65 Z441 65)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R Z5051 u76 76),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨(R u36 Z2244 36),(R (R Z5842 u106 106) u126 126),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3380,Z6583,Z3380,Z3380⟩⟩,⟨⟨Z694,Z4544,Z7640,Z694⟩,⟨Z1497,(R Z5193 u22 22),Z1497,Z1497⟩,⟨(R u104 Z2494 104),Z6058,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3635,Z6738,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R Z6908 u82 82),(R u65 Z63 65)⟩,⟨Z948,(R Z4796 u22 22),Z948,Z948⟩,⟨Z1871,(R Z5370 u22 22),Z1871,Z1871⟩,⟨(R u127 Z2840 127),(R Z6219 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z281,Z4158,Z7119,Z281⟩,⟨Z1074,(R (R Z4946 u22 22) u76 76),Z1074,Z1074⟩,⟨Z2096,Z5655,Z2096,Z2096⟩,⟨(R u63 Z3235 63),Z6478,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z485 u26 26),Z4350,(R Z7283 u82 82),(R Z485 u26 26)⟩,⟨Z1366,(R Z5076 u22 22),Z1366,Z1366⟩,⟨Z2318,Z5942,Z2318,Z2318⟩,⟨Z3462,Z6615,Z3462,Z3462⟩⟩,⟨⟨Z721,(R Z4651 u106 106),Z7679,Z721⟩,⟨(R u90 Z1538 90),Z5219,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2536 113),Z6088,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3668,Z6768,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3998,Z6980,(R u65 Z126 65)⟩,⟨Z972,(R Z4837 u126 126),Z972,Z972⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5412 u22 22),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u104 Z2888 104),Z6264,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u15 Z315 15),Z4202,Z7142,(R u15 Z315 15)⟩,⟨(R u24 Z1136 24),(R Z4985 u76 76),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2143,(R Z5725 u106 106),Z2143,Z2143⟩,⟨(R u127 Z3258 127),Z6518,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z568,Z4448,Z7353,Z568⟩,⟨(R (R Z1416 u26 26) u60 60),Z5115,(R (R Z1416 u26 26) u60 60),(R (R Z1416 u26 26) u60 60)⟩,⟨Z2351,Z5990,Z2351,Z2351⟩,⟨Z3519,Z6668,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z746 79),Z4696,Z7724,(R u79 Z746 79)⟩,⟨(R u24 Z1624 24),(R Z5261 u106 106),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2632 113),Z6128,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3718,Z6819,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,Z6844,(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R Z4747 u76 76),Z7771,(R u15 Z767 15)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z5311 u126 126),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R u113 Z2727 113),Z6160,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4058 u22 22) u76 76),(R Z7037 u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨Z1005,(R (R Z4905 u22 22) u76 76),Z1005,Z1005⟩,⟨Z1977,(R Z5490 u106 106),Z1977,Z1977⟩,⟨(R u124 Z3106 124),Z6334,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4268 u22 22),(R Z7186 u82 82),(R u104 Z392 104)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R (R Z5036 u76 76) u106 106),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2218,(R Z5819 u106 106),Z2218,Z2218⟩,⟨Z3321,Z6559,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z656 79),Z4502,Z7463,(R u79 Z656 79)⟩,⟨Z1471,(R Z5173 u106 106),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6023,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3591,(R Z6714 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3828,Z6878,Z35⟩,⟨(R (R Z885 u22 22) u26 26),Z4772,Z7837,(R (R Z885 u22 22) u26 26)⟩,⟨Z1817,(R (R Z5351 u22 22) u126 126),Z1817,Z1817⟩,⟨(R u102 Z2782 102),(R Z6199 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z244,(R Z4112 u76 76),Z7074,Z244⟩,⟨Z1051,(R Z4929 u76 76),Z1051,Z1051⟩,⟨(R u104 Z2065 104),(R Z5625 u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3164 127),Z6438,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4304 u22 22),(R Z7252 u82 82),(R u65 Z450 65)⟩,⟨(R u90 Z1326 90),Z5058,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u36 Z2251 36),(R Z5847 u106 106),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3418,Z6588,Z3418,Z3418⟩⟩,⟨⟨Z702,(R Z4552 u126 126),Z7647,Z702⟩,⟨Z1504,(R (R Z5201 u22 22) u106 106),Z1504,Z1504⟩,⟨(R u49 Z2509 49),Z6066,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3642,Z6744,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,Z6920,(R u65 Z70 65)⟩,⟨Z952,Z4802,Z952,Z952⟩,⟨(R Z1894 u38 38),(R Z5393 u22 22),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6226 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z285,Z4166,Z7124,Z285⟩,⟨Z1112,(R Z4953 u76 76),Z1112,Z1112⟩,⟨Z2108,Z5660,Z2108,Z2108⟩,⟨(R u63 Z3244 63),Z6484,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z512,Z4358,(R Z7290 u82 82),Z512⟩,⟨Z1382,(R Z5082 u22 22),Z1382,Z1382⟩,⟨Z2331,Z5958,Z2331,Z2331⟩,⟨Z3467,Z6620,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z727 15),(R Z4660 u106 106),Z7685,(R u15 Z727 15)⟩,⟨Z1553,Z5239,Z1553,Z1553⟩,⟨(R u49 Z2545 49),Z6094,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3683,Z6777,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,Z6992,(R u65 Z130 65)⟩,⟨(R u24 Z976 24),(R Z4852 u106 106),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z1955 102),Z5432,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2907 u88 88),Z6276,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z331 79),Z4212,Z7158,(R u79 Z331 79)⟩,⟨Z1168,(R Z4991 u76 76),Z1168,Z1168⟩,⟨Z2151,Z5729,Z2151,Z2151⟩,⟨(R u127 Z3263 127),Z6534,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z585,Z4456,Z7374,Z585⟩,⟨(R u90 Z1422 90),(R Z5126 u126 126),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2358,Z5995,Z2358,Z2358⟩,⟨Z3536,Z6678,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z750 79),Z4710,Z7736,(R u79 Z750 79)⟩,⟨Z1655,(R Z5267 u126 126),Z1655,Z1655⟩,⟨(R u113 Z2636 113),Z6134,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3724,Z6824,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,Z6850,(R u65 Z22 65)⟩,⟨(R u79 Z788 79),(R Z4752 u22 22),Z7787,(R u79 Z788 79)⟩,⟨(R u36 Z1772 36),(R Z5319 u22 22),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2738 113),(R Z6170 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4072 u76 76),(R Z7044 u82 82),(R u1 Z200 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4913 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2001 u40 40),Z5496,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u124 (R u122 Z3111 122) 124),Z6342,(R u124 (R u122 Z3111 122) 124),(R u124 (R u122 Z3111 122) 124)⟩⟩,⟨⟨Z406,(R Z4272 u22 22),(R Z7222 u82 82),Z406⟩,⟨(R Z1257 u26 26),(R (R (R Z5041 u76 76) u106 106) u126 126),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2229,Z5828,Z2229,Z2229⟩,⟨Z3352,Z6564,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z660 79),Z4524,Z7483,(R u79 Z660 79)⟩,⟨Z1481,Z5178,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6035 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3613,Z6722,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,Z6889,(R u1 Z39 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4781,Z7846,(R (R Z889 u22 22) u26 26)⟩,⟨(R u36 Z1826 36),(R Z5359 u22 22),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R Z2801 u114 114) u126 126),(R Z6204 u82 82),(R (R Z2801 u114 114) u126 126),(R (R Z2801 u114 114) u126 126)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4126 u22 22),Z7109,(R Z269 u38 38)⟩,⟨Z1058,(R Z4934 u76 76),Z1058,Z1058⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5632 u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z3197,Z6451,Z3197,Z3197⟩⟩,⟨⟨Z463,Z4320,(R Z7260 u82 82),Z463⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5065,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u36 Z2260 36),(R Z5856 u126 126),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3436,Z6594,Z3436,Z3436⟩⟩,⟨⟨Z710,Z4628,Z7655,Z710⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5207 u22 22) u126 126),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2514 49),Z6071,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3651,(R Z6752 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3978,Z6938,(R u1 Z92 1)⟩,⟨Z963,Z4808,Z963,Z963⟩,⟨(R u102 Z1900 102),(R (R Z5399 u22 22) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2859,Z6242,Z2859,Z2859⟩⟩,⟨⟨Z290,Z4176,Z7129,Z290⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4959 u76 76) u106 106),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2131 u106 106),(R Z5686 u126 126),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3250 127),Z6496,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4422,Z7333,(R u15 Z519 15)⟩,⟨Z1390,(R (R Z5087 u22 22) u126 126),Z1390,Z1390⟩,⟨Z2341,(R Z5963 u82 82),Z2341,Z2341⟩,⟨Z3493,Z6654,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z732 15),Z4674,Z7694,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5244,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,(R Z6104 u82 82),Z2594,Z2594⟩,⟨Z3697,Z6784,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4024 u106 106),Z6998,(R u36 Z156 36)⟩,⟨Z980,(R Z4858 u126 126),Z980,Z980⟩,⟨(R u102 Z1960 102),Z5440,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3018,Z6283,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),Z4234,Z7163,(R u79 Z341 79)⟩,⟨(R Z1180 u88 88),(R (R Z5001 u76 76) u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2162 u58 58),(R Z5735 u106 106),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u63 Z3268 63),Z6539,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z590,(R Z4468 u126 126),Z7424,Z590⟩,⟨(R u124 Z1429 124),Z5134,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2367,Z6000,Z2367,Z2367⟩,⟨Z3553,Z6683,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z754 79),(R Z4728 u126 126),Z7743,(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5288,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2666 36),Z6140,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3735,Z6829,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3746,Z6835,(R u1 Z4 1)⟩,⟨(R u15 Z760 15),(R Z4738 u76 76),Z7757,(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5297 u106 106) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2696 u100 100) u114 114),Z6151,(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩⟩,⟨⟨Z162,Z4036,Z7022,Z162⟩,⟨Z985,(R (R Z4888 u106 106) u126 126),Z985,Z985⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5451,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z3061 127),Z6310,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u24 Z356 24),Z4244,Z7170,(R u24 Z356 24)⟩,⟨(R u24 Z1190 24),(R (R Z5011 u76 76) u126 126),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2204,Z5743,Z2204,Z2204⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6550,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4486 u106 106),Z7444,(R u15 Z621 15)⟩,⟨Z1447,Z5144,Z1447,Z1447⟩,⟨(R u102 Z2383 102),Z6012,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3575,Z6694,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3808,Z6858,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4761 u106 106),Z7794,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1808,(R Z5324 u22 22),Z1808,Z1808⟩,⟨Z2750,(R Z6186 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4096 u76 76) u106 106),(R Z7051 u82 82),(R u65 Z225 65)⟩,⟨Z1023,(R Z4918 u76 76),Z1023,Z1023⟩,⟨(R u104 Z2010 104),(R Z5591 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u124 Z3117 124),Z6415,(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4290 u22 22),(R Z7233 u82 82),(R u65 Z434 65)⟩,⟨(R Z1287 u121 121),(R Z5047 u76 76),(R Z1287 u121 121),(R Z1287 u121 121)⟩,⟨Z2241,(R Z5838 u106 106),Z2241,Z2241⟩,⟨Z3375,Z6579,Z3375,Z3375⟩⟩,⟨⟨Z690,Z4538,Z7634,Z690⟩,⟨Z1494,Z5187,Z1494,Z1494⟩,⟨(R Z2478 u40 40),Z6051,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3619,(R Z6731 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,Z6899,(R u1 Z44 1)⟩,⟨Z939,(R Z4788 u22 22),Z939,Z939⟩,⟨(R u36 Z1834 36),(R Z5367 u22 22),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2826 63),(R Z6215 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z275,Z4142,Z7115,Z275⟩,⟨Z1070,(R (R Z4941 u22 22) u76 76),Z1070,Z1070⟩,⟨Z2089,Z5644,Z2089,Z2089⟩,⟨(R Z3203 u58 58),Z6459,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z481,(R Z4342 u106 106),(R Z7278 u82 82),Z481⟩,⟨Z1350,(R Z5072 u126 126),Z1350,Z1350⟩,⟨Z2300,(R Z5867 u126 126),Z2300,Z2300⟩,⟨Z3456,Z6610,Z3456,Z3456⟩⟩,⟨⟨Z718,Z4640,Z7673,Z718⟩,⟨(R u90 Z1532 90),(R Z5215 u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2532 113),Z6084,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3663,(R Z6761 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3988 u22 22),Z6973,(R u65 Z116 65)⟩,⟨Z969,Z4827,Z969,Z969⟩,⟨Z1911,(R Z5408 u22 22),Z1911,Z1911⟩,⟨(R u24 Z2877 24),Z6256,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z300,(R Z4192 u22 22),Z7135,Z300⟩,⟨(R u24 Z1130 24),(R Z4979 u76 76),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2138,Z5702,Z2138,Z2138⟩,⟨(R u127 Z3255 127),Z6514,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4440,Z7345,(R u79 Z556 79)⟩,⟨Z1400,Z5098,Z1400,Z1400⟩,⟨Z2347,Z5983,Z2347,Z2347⟩,⟨Z3501,Z6663,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z743 79),(R Z4690 u126 126),Z7707,(R u79 Z743 79)⟩,⟨Z1606,Z5255,Z1606,Z1606⟩,⟨(R u113 Z2622 113),Z6122,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3708,Z6809,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3758,Z6840,(R u1 Z8 1)⟩,⟨(R u15 Z764 15),(R (R Z4744 u76 76) u106 106),Z7763,(R u15 Z764 15)⟩,⟨(R u36 Z1726 36),Z5304,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u49 Z2713 49),Z6156,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4048 u126 126),Z7031,(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z989 24),Z4898,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u102 Z1969 102),Z5460,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u124 (R u122 Z3100 122) 124),Z6315,(R u124 (R u122 Z3100 122) 124),(R u124 (R u122 Z3100 122) 124)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4262 u22 22),(R Z7180 u82 82),(R u104 Z383 104)⟩,⟨(R u24 Z1200 24),(R Z5032 u76 76),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2214,(R Z5751 u126 126),Z2214,Z2214⟩,⟨Z3317,Z6555,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z646 79),Z4494,Z7453,(R u79 Z646 79)⟩,⟨Z1468,Z5167,Z1468,Z1468⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6019,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3582,Z6703,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,Z6874,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4768 u22 22),Z7812,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1813 u100 100),(R (R Z5345 u22 22) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6195 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4106 u76 76),Z7070,(R u65 Z237 65)⟩,⟨(R Z1045 u22 22),(R Z4924 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5604,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z3127 63),Z6432,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4298 u22 22),(R Z7245 u82 82),(R u65 Z446 65)⟩,⟨(R u90 Z1320 90),(R (R Z5053 u76 76) u126 126),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2246,(R Z5843 u106 106),Z2246,Z2246⟩,⟨Z3395,Z6584,Z3395,Z3395⟩⟩,⟨⟨Z695,(R Z4549 u126 126),Z7643,Z695⟩,⟨Z1499,(R Z5195 u22 22),Z1499,Z1499⟩,⟨(R u104 Z2495 104),Z6062,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3637,Z6739,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R Z6912 u82 82),(R u65 Z65 65)⟩,⟨Z949,(R (R Z4798 u22 22) u126 126),Z949,Z949⟩,⟨Z1891,(R (R Z5372 u22 22) u126 126),Z1891,Z1891⟩,⟨(R u127 Z2841 127),(R Z6220 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z282 102),Z4160,Z7120,(R u102 Z282 102)⟩,⟨Z1075,(R (R Z4948 u22 22) u76 76),Z1075,Z1075⟩,⟨Z2104,(R Z5656 u106 106),Z2104,Z2104⟩,⟨(R u63 Z3238 63),Z6479,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4352,(R Z7284 u82 82),(R u90 Z491 90)⟩,⟨Z1367,(R Z5077 u22 22),Z1367,Z1367⟩,⟨Z2319,Z5943,Z2319,Z2319⟩,⟨Z3463,Z6616,Z3463,Z3463⟩⟩,⟨⟨Z722,(R Z4652 u106 106),Z7680,Z722⟩,⟨Z1540,(R Z5221 u126 126),Z1540,Z1540⟩,⟨(R (R (R u113 Z2540 113) u114 114) u121 121),Z6090,(R (R (R u113 Z2540 113) u114 114) u121 121),(R (R (R u113 Z2540 113) u114 114) u121 121)⟩,⟨Z3670,Z6773,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4000,Z6982,(R u65 Z127 65)⟩,⟨Z973,Z4838,Z973,Z973⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5414 u22 22) u126 126),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u104 Z2891 104),Z6270,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z318 15),Z4204,Z7143,(R u15 Z318 15)⟩,⟨Z1142,(R Z4987 u76 76),Z1142,Z1142⟩,⟨Z2145,Z5726,Z2145,Z2145⟩,⟨(R u127 Z3259 127),Z6519,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z579,Z4450,Z7357,Z579⟩,⟨(R (R Z1418 u26 26) u60 60),Z5116,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2352,Z5991,Z2352,Z2352⟩,⟨Z3521,Z6674,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z747 79),Z4698,Z7727,(R u79 Z747 79)⟩,⟨Z1629,Z5262,Z1629,Z1629⟩,⟨(R u113 Z2633 113),Z6130,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3719,Z6820,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,Z6845,(R u65 Z19 65)⟩,⟨(R u15 Z768 15),(R Z4748 u76 76),Z7772,(R u15 Z768 15)⟩,⟨Z1765,(R Z5314 u22 22),Z1765,Z1765⟩,⟨(R u113 Z2731 113),Z6162,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4060 u22 22) u76 76),(R Z7041 u82 82),(R (R Z193 u76 76) u100 100)⟩,⟨Z1006,(R Z4906 u76 76),Z1006,Z1006⟩,⟨Z1989,(R Z5491 u106 106),Z1989,Z1989⟩,⟨(R u124 (R u122 Z3108 122) 124),Z6335,(R u124 (R u122 Z3108 122) 124),(R u124 (R u122 Z3108 122) 124)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4269 u22 22),(R Z7191 u82 82),(R u104 Z394 104)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z5037 u76 76) u106 106),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2219,(R Z5820 u106 106),Z2219,Z2219⟩,⟨Z3324,Z6560,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z657 79),Z4504,Z7465,(R u79 Z657 79)⟩,⟨Z1473,(R Z5174 u106 106),Z1473,Z1473⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6030,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3595,Z6719,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,Z6879,(R u1 Z36 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4773,Z7838,(R (R Z886 u22 22) u26 26)⟩,⟨(R u36 Z1820 36),(R Z5352 u22 22),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2783,(R Z6200 u82 82),Z2783,Z2783⟩⟩,⟨⟨Z247,(R (R Z4120 u76 76) u126 126),Z7096,Z247⟩,⟨Z1052,(R (R Z4930 u76 76) u106 106),Z1052,Z1052⟩,⟨(R u104 Z2066 104),Z5628,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3165 127),Z6439,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4310 u22 22) u126 126),(R Z7253 u82 82),(R u65 Z452 65)⟩,⟨(R u122 (R u90 Z1327 90) 122),Z5060,(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨(R u36 Z2253 36),(R (R Z5849 u106 106) u126 126),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3420,Z6590,Z3420,Z3420⟩⟩,⟨⟨Z704,(R Z4622 u106 106),Z7649,Z704⟩,⟨Z1510,(R Z5202 u22 22),Z1510,Z1510⟩,⟨(R u49 Z2510 49),Z6067,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3644,Z6745,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3885,Z6927,(R Z87 u82 82)⟩,⟨Z960,Z4805,Z960,Z960⟩,⟨(R Z1896 u38 38),(R Z5394 u22 22),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2850 127),(R Z6227 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z287,Z4170,Z7125,Z287⟩,⟨Z1122,(R Z4954 u76 76),Z1122,Z1122⟩,⟨Z2109,(R Z5662 u126 126),Z2109,Z2109⟩,⟨(R u63 Z3247 63),Z6486,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4360,Z7296,(R u15 Z513 15)⟩,⟨Z1387,(R Z5083 u22 22),Z1387,Z1387⟩,⟨Z2338,Z5959,Z2338,Z2338⟩,⟨Z3488,Z6622,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z728 15),(R Z4662 u106 106),Z7688,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5240 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),Z6095,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3684,Z6781,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z139,Z4008,Z6993,Z139⟩,⟨(R u24 Z977 24),Z4853,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u102 Z1956 102),Z5435,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2926 49),Z6278,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4224,Z7159,(R u79 Z334 79)⟩,⟨(R Z1176 u88 88),(R Z4996 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2154,(R Z5731 u126 126),Z2154,Z2154⟩,⟨Z3264,Z6535,Z3264,Z3264⟩⟩,⟨⟨Z587,Z4458,Z7389,Z587⟩,⟨(R u124 (R u90 Z1424 90) 124),Z5127,(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨Z2360,Z5996,Z2360,Z2360⟩,⟨Z3546,Z6679,Z3546,Z3546⟩⟩,⟨⟨(R u79 Z751 79),Z4712,Z7737,(R u79 Z751 79)⟩,⟨(R Z1656 u88 88),(R Z5285 u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2645,Z6135,Z2645,Z2645⟩,⟨Z3729,Z6825,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,Z6851,(R u65 Z23 65)⟩,⟨(R u79 Z792 79),Z4753,Z7788,(R u79 Z792 79)⟩,⟨(R u36 Z1773 36),(R (R Z5320 u22 22) u106 106),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2739 113),(R Z6174 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4076 u76 76),(R Z7047 u82 82),(R u1 Z201 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4914 u76 76) u106 106),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2002 u40 40),Z5503,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u124 (R u122 Z3112 122) 124),Z6402,(R u124 (R u122 Z3112 122) 124),(R u124 (R u122 Z3112 122) 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4282 u22 22),(R Z7227 u82 82),(R u1 Z408 1)⟩,⟨(R Z1259 u26 26),(R Z5042 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2230,Z5829,Z2230,Z2230⟩,⟨Z3353,Z6570,Z3353,Z3353⟩⟩,⟨⟨Z669,(R Z4528 u106 106),Z7588,Z669⟩,⟨Z1482,Z5179,Z1482,Z1482⟩,⟨Z2454,Z6038,Z2454,Z2454⟩,⟨Z3614,Z6726,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,Z6890,(R u1 Z40 1)⟩,⟨Z917,(R Z4783 u126 126),Z7849,Z917⟩,⟨(R u36 Z1827 36),(R Z5360 u22 22),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2806,(R Z6210 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4128 u22 22),Z7110,(R (R Z270 u22 22) u38 38)⟩,⟨Z1059,(R (R Z4936 u76 76) u126 126),Z1059,Z1059⟩,⟨(R u104 Z2076 104),(R Z5635 u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z3198 u58 58),Z6454,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z466,Z4322,(R Z7261 u82 82),Z466⟩,⟨Z1341,(R Z5066 u106 106),Z1341,Z1341⟩,⟨(R Z2265 u60 60),Z5857,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3437,Z6595,Z3437,Z3437⟩⟩,⟨⟨Z714,Z4630,Z7656,Z714⟩,⟨(R u90 Z1527 90),Z5209,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2515 49),Z6078,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3652,(R Z6753 u82 82),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3980,Z6941,(R u1 Z100 1)⟩,⟨Z964,Z4809,Z964,Z964⟩,⟨(R u102 Z1901 102),(R (R Z5400 u22 22) u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u24 Z2863 24),Z6246,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u102 Z291 102),Z4180,Z7131,(R u102 Z291 102)⟩,⟨(R Z1126 u88 88),(R Z4960 u76 76),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R (R Z2133 u106 106) u121 121),(R Z5689 u106 106),(R (R Z2133 u106 106) u121 121),(R (R Z2133 u106 106) u121 121)⟩,⟨(R u127 Z3251 127),Z6499,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4424,Z7338,(R u15 Z531 15)⟩,⟨Z1392,Z5089,Z1392,Z1392⟩,⟨Z2342,Z5966,Z2342,Z2342⟩,⟨Z3495,Z6656,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z734 15),Z4676,Z7699,(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5246 u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),Z6106,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3701,Z6785,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z158,Z4026,Z7004,Z158⟩,⟨(R u24 Z981 24),(R Z4876 u106 106),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5442 u126 126),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z3037 63),Z6286,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4236,Z7164,(R u79 Z343 79)⟩,⟨Z1181,(R (R Z5005 u76 76) u106 106),Z1181,Z1181⟩,⟨Z2189,(R (R Z5737 u106 106) u126 126),Z2189,Z2189⟩,⟨(R u63 Z3272 63),Z6540,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z591,Z4470,Z7425,Z591⟩,⟨(R u90 Z1431 90),Z5135,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2370 u38 38),Z6006,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3555,Z6684,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z755 79),(R Z4733 u76 76),Z7744,(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5289,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2669 u60 60),Z6146,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3739,Z6830,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3747,Z6836,(R u1 Z5 1)⟩,⟨(R u15 Z761 15),(R Z4739 u76 76),Z7759,(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5299,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,Z6152,Z2700,Z2700⟩⟩,⟨⟨Z173,Z4038,Z7027,Z173⟩,⟨Z986,Z4890,Z986,Z986⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5456,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z3062 127),Z6311,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4252 u126 126),(R Z7176 u82 82),(R u24 Z365 24)⟩,⟨(R u24 Z1191 24),(R (R Z5029 u76 76) u106 106),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2209,Z5744,Z2209,Z2209⟩,⟨(R u127 (R u124 Z3297 124) 127),Z6551,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4488 u106 106),Z7445,(R u15 Z622 15)⟩,⟨Z1452,Z5145,Z1452,Z1452⟩,⟨(R u102 Z2389 102),Z6015,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3578,Z6695,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3810,Z6860,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4764,Z7803,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1809,(R (R Z5326 u22 22) u126 126),Z1809,Z1809⟩,⟨Z2753,(R Z6190 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z226 65),(R Z4098 u76 76),Z7056,(R u65 Z226 65)⟩,⟨Z1037,(R (R Z4920 u76 76) u126 126),Z1037,Z1037⟩,⟨Z2015,Z5595,Z2015,Z2015⟩,⟨(R u124 Z3122 124),Z6419,(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4292 u22 22),(R Z7235 u82 82),(R u65 Z437 65)⟩,⟨(R u90 Z1315 90),(R Z5048 u76 76),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2242,(R Z5839 u106 106),Z2242,Z2242⟩,⟨Z3376,Z6580,Z3376,Z3376⟩⟩,⟨⟨Z691,Z4540,Z7638,Z691⟩,⟨Z1495,(R Z5189 u126 126),Z1495,Z1495⟩,⟨(R Z2479 u40 40),Z6054,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3620,Z6736,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R Z6901 u82 82),(R u1 Z45 1)⟩,⟨Z940,(R (R Z4792 u22 22) u106 106),Z940,Z940⟩,⟨(R u36 Z1838 36),(R Z5368 u22 22),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u127 Z2834 127),(R Z6216 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z276,Z4146,Z7116,Z276⟩,⟨Z1071,(R (R Z4944 u22 22) u76 76),Z1071,Z1071⟩,⟨Z2093,Z5647,Z2093,Z2093⟩,⟨(R u63 Z3232 63),Z6474,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4344 u106 106),(R Z7279 u82 82),(R Z483 u26 26)⟩,⟨Z1362,(R Z5073 u22 22),Z1362,Z1362⟩,⟨Z2301,(R Z5870 u126 126),Z2301,Z2301⟩,⟨Z3458,Z6611,Z3458,Z3458⟩⟩,⟨⟨Z719,(R Z4648 u126 126),Z7675,Z719⟩,⟨Z1534,Z5216,Z1534,Z1534⟩,⟨(R u113 Z2533 113),Z6086,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3665,(R Z6762 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3990,Z6977,(R u65 Z117 65)⟩,⟨Z970,(R Z4831 u106 106),Z970,Z970⟩,⟨Z1912,(R Z5409 u22 22),Z1912,Z1912⟩,⟨(R Z2880 u40 40),Z6258,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z4194,Z7140,(R u15 Z308 15)⟩,⟨(R u24 Z1132 24),(R Z4980 u76 76),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2140,(R Z5704 u126 126),Z2140,Z2140⟩,⟨(R u127 Z3256 127),Z6515,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4442 u106 106),Z7349,(R u79 Z557 79)⟩,⟨Z1402,Z5099,Z1402,Z1402⟩,⟨Z2348,Z5986,Z2348,Z2348⟩,⟨Z3505,Z6664,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z744 79),(R Z4692 u126 126),Z7709,(R u79 Z744 79)⟩,⟨(R u24 Z1617 24),(R Z5257 u126 126),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2623 113),Z6126,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3710,Z6813,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3759,Z6842,(R u1 Z9 1)⟩,⟨(R u15 Z765 15),(R Z4745 u76 76),Z7764,(R u15 Z765 15)⟩,⟨(R u36 Z1727 36),Z5307,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u49 Z2719 49),Z6158,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4052 u76 76),Z7032,(R Z190 u100 100)⟩,⟨Z990,(R Z4902 u126 126),Z990,Z990⟩,⟨(R u102 Z1970 102),Z5461,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u124 (R u122 Z3101 122) 124),Z6318,(R u124 (R u122 Z3101 122) 124),(R u124 (R u122 Z3101 122) 124)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4264 u22 22),(R Z7183 u82 82),(R u104 Z386 104)⟩,⟨(R u24 Z1201 24),(R Z5033 u76 76),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2215,(R Z5817 u106 106),Z2215,Z2215⟩,⟨Z3318,Z6556,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z647 79),Z4496,Z7457,(R u79 Z647 79)⟩,⟨Z1469,Z5168,Z1469,Z1469⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6020,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3585,Z6704,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,Z6875,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4769,Z7815,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1814 u100 100),(R Z5348 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6196 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4108 u76 76),Z7071,(R u65 Z238 65)⟩,⟨(R Z1046 u22 22),(R Z4925 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5605,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z3128 63),Z6434,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4300 u22 22),(R Z7248 u82 82),(R u65 Z447 65)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R (R Z5055 u76 76) u126 126),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨(R u36 Z2247 36),(R Z5844 u106 106),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3412,Z6586,Z3412,Z3412⟩⟩,⟨⟨Z696,(R Z4550 u126 126),Z7644,Z696⟩,⟨Z1500,(R Z5196 u22 22),Z1500,Z1500⟩,⟨(R u104 Z2498 104),Z6063,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3639,Z6742,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R Z6914 u82 82),(R u65 Z66 65)⟩,⟨Z950,Z4800,Z950,Z950⟩,⟨(R Z1892 u38 38),(R (R Z5390 u22 22) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2846 127),(R Z6222 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4162 u106 106),Z7122,(R u102 Z283 102)⟩,⟨Z1110,(R (R Z4949 u22 22) u76 76),Z1110,Z1110⟩,⟨Z2105,Z5657,Z2105,Z2105⟩,⟨(R u63 Z3239 63),Z6482,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4354,(R Z7285 u82 82),(R u90 Z502 90)⟩,⟨Z1375,(R Z5080 u22 22),Z1375,Z1375⟩,⟨Z2326,Z5954,Z2326,Z2326⟩,⟨Z3464,Z6618,Z3464,Z3464⟩⟩,⟨⟨Z723,(R Z4656 u106 106),Z7682,Z723⟩,⟨(R u90 Z1543 90),Z5235,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2542 49),Z6091,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3680,Z6774,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4002,Z6987,(R u65 Z128 65)⟩,⟨Z974,Z4846,Z974,Z974⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5416 u22 22) u126 126),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u104 Z2897 104),Z6274,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z320 15),Z4208,Z7147,(R u15 Z320 15)⟩,⟨Z1155,(R Z4988 u76 76),Z1155,Z1155⟩,⟨Z2147,Z5727,Z2147,Z2147⟩,⟨(R u127 Z3260 127),Z6522,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z580,Z4452,Z7359,Z580⟩,⟨(R (R Z1420 u26 26) u60 60),Z5119,(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨Z2354,Z5992,Z2354,Z2354⟩,⟨Z3524,Z6675,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z748 79),Z4700,Z7730,(R u79 Z748 79)⟩,⟨(R Z1653 u88 88),Z5264,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2634 113),Z6131,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3721,Z6821,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,Z6846,(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R (R Z4750 u76 76) u126 126),Z7782,(R u79 Z786 79)⟩,⟨(R u36 Z1770 36),(R Z5315 u22 22),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2732 113),Z6163,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z194,(R Z4062 u76 76),(R Z7042 u82 82),Z194⟩,⟨Z1016,(R Z4909 u76 76),Z1016,Z1016⟩,⟨Z1990,(R (R Z5493 u106 106) u126 126),Z1990,Z1990⟩,⟨(R u124 (R u122 Z3109 122) 124),Z6336,(R u124 (R u122 Z3109 122) 124),(R u124 (R u122 Z3109 122) 124)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4270 u22 22),(R Z7194 u82 82),(R u104 Z397 104)⟩,⟨Z1235,(R (R Z5038 u76 76) u106 106),Z1235,Z1235⟩,⟨Z2223,Z5824,Z2223,Z2223⟩,⟨Z3326,Z6562,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z658 79),(R Z4510 u126 126),Z7466,(R u79 Z658 79)⟩,⟨Z1478,(R Z5175 u106 106),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6031,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3596,Z6720,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,Z6881,(R u1 Z37 1)⟩,⟨(R Z887 u22 22),(R Z4777 u106 106),Z7843,(R Z887 u22 22)⟩,⟨(R u36 Z1821 36),(R (R Z5356 u22 22) u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u102 Z2789 102),(R Z6202 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z249,Z4122,Z7107,Z249⟩,⟨Z1053,(R Z4931 u76 76),Z1053,Z1053⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5629,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z3166 127),Z6442,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z459,(R (R Z4312 u22 22) u126 126),(R Z7254 u82 82),Z459⟩,⟨(R u122 (R u90 Z1330 90) 122),Z5061,(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2255,(R (R Z5851 u106 106) u126 126),Z2255,Z2255⟩,⟨Z3432,Z6591,Z3432,Z3432⟩⟩,⟨⟨Z708,(R Z4624 u106 106),Z7650,Z708⟩,⟨Z1516,(R Z5204 u22 22),Z1516,Z1516⟩,⟨(R u49 Z2511 49),Z6068,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3645,Z6746,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z3886,Z6929,Z88⟩,⟨Z961,(R Z4806 u106 106),Z961,Z961⟩,⟨Z1897,(R (R Z5397 u22 22) u106 106),Z1897,Z1897⟩,⟨(R u127 Z2852 127),(R Z6228 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4172,Z7126,(R u102 Z288 102)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4955 u76 76),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2122,Z5681,Z2122,Z2122⟩,⟨(R u127 Z3248 127),Z6494,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4366 u126 126),Z7299,(R u15 Z517 15)⟩,⟨Z1388,(R Z5084 u22 22),Z1388,Z1388⟩,⟨Z2339,Z5960,Z2339,Z2339⟩,⟨Z3489,Z6623,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z730 15),(R Z4664 u106 106),Z7692,(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5241,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6102 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3686,Z6782,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z141,Z4018,Z6996,Z141⟩,⟨Z978,Z4855,Z978,Z978⟩,⟨(R u102 Z1958 102),(R Z5436 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2927 49),Z6280,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4228 u106 106),Z7160,(R u79 Z335 79)⟩,⟨(R Z1177 u88 88),(R Z4998 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2158,(R Z5732 u106 106),Z2158,Z2158⟩,⟨(R u63 Z3266 63),Z6536,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z588,Z4459,Z7395,Z588⟩,⟨Z1425,Z5130,Z1425,Z1425⟩,⟨Z2361,Z5998,Z2361,Z2361⟩,⟨Z3547,Z6680,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z752 79),(R Z4720 u126 126),Z7738,(R u79 Z752 79)⟩,⟨(R Z1657 u88 88),Z5286,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2647,Z6136,Z2647,Z2647⟩,⟨Z3730,Z6826,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,Z6852,(R u65 Z24 65)⟩,⟨(R u79 Z793 79),Z4755,Z7789,(R u79 Z793 79)⟩,⟨(R u36 Z1774 36),(R Z5321 u22 22),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2743 113),(R Z6176 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4078 u76 76),(R Z7048 u82 82),(R u1 Z212 1)⟩,⟨(R Z1020 u82 82),(R Z4915 u76 76),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u104 Z2004 104),(R Z5505 u126 126),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u124 (R u122 Z3113 122) 124),Z6406,(R u124 (R u122 Z3113 122) 124),(R u124 (R u122 Z3113 122) 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4284 u22 22),(R Z7228 u82 82),(R u1 Z414 1)⟩,⟨(R Z1260 u26 26),(R Z5043 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2236,(R Z5831 u126 126),Z2236,Z2236⟩,⟨Z3357,Z6571,Z3357,Z3357⟩⟩,⟨⟨Z671,Z4530,Z7592,Z671⟩,⟨Z1490,Z5183,Z1490,Z1490⟩,⟨(R Z2475 u40 40),Z6040,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3615,Z6727,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,Z6891,(R u1 Z41 1)⟩,⟨Z922,(R Z4784 u22 22),Z922,Z922⟩,⟨(R u36 Z1828 36),(R (R Z5362 u22 22) u126 126),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z2814 63),(R Z6211 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4130,Z7112,(R (R Z271 u22 22) u38 38)⟩,⟨Z1063,(R (R Z4937 u22 22) u76 76),Z1063,Z1063⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z5637 u106 106) u126 126),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R Z3199 u58 58),Z6455,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z472,Z4326,(R Z7262 u82 82),Z472⟩,⟨Z1343,Z5067,Z1343,Z1343⟩,⟨(R u124 Z2274 124),(R Z5859 u126 126),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3439,Z6596,Z3439,Z3439⟩⟩,⟨⟨Z715,Z4632,Z7657,Z715⟩,⟨Z1528,Z5210,Z1528,Z1528⟩,⟨(R u49 Z2518 49),Z6079,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3654,(R Z6754 u82 82),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3982,Z6966,(R u1 Z102 1)⟩,⟨Z965,Z4810,Z965,Z965⟩,⟨(R u102 Z1905 102),(R (R (R Z5402 u22 22) u106 106) u126 126),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u24 Z2866 24),Z6250,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4186 u126 126),Z7132,(R u102 Z292 102)⟩,⟨(R Z1127 u82 82),(R Z4962 u76 76),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R (R Z2134 u106 106) u121 121),(R Z5690 u106 106),(R (R Z2134 u106 106) u121 121),(R (R Z2134 u106 106) u121 121)⟩,⟨(R u127 Z3252 127),Z6502,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4426,Z7340,(R u79 Z550 79)⟩,⟨Z1393,Z5090,Z1393,Z1393⟩,⟨Z2343,Z5968,Z2343,Z2343⟩,⟨Z3496,Z6659,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z735 15),Z4680,Z7700,(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5247,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z6110,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3703,Z6788,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4028,Z7005,(R u36 Z159 36)⟩,⟨(R u24 Z982 24),Z4878,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5443,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6298,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4238,Z7165,(R u79 Z344 79)⟩,⟨(R u24 Z1187 24),(R Z5006 u76 76),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2191,Z5739,Z2191,Z2191⟩,⟨(R u63 Z3273 63),Z6546,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z618,Z4472,Z7426,Z618⟩,⟨(R u124 (R u90 Z1433 90) 124),Z5140,(R u124 (R u90 Z1433 90) 124),(R u124 (R u90 Z1433 90) 124)⟩,⟨(R Z2372 u38 38),Z6007,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3557,Z6690,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z757 79),(R Z4734 u76 76),Z7754,(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5292 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2678 124),Z6147,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3741,Z6831,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3749,Z6837,(R u1 Z6 1)⟩,⟨(R u15 Z762 15),(R Z4740 u76 76),Z7760,(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5300,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),Z6154,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z179,Z4040,Z7028,Z179⟩,⟨(R u24 Z987 24),Z4891,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z1967 102),(R Z5457 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z3063 127),Z6312,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4254 u22 22),(R Z7177 u82 82),(R Z375 u40 40)⟩,⟨(R u24 Z1192 24),(R Z5030 u76 76),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2211,Z5747,Z2211,Z2211⟩,⟨(R u127 Z3299 127),Z6552,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4490,Z7448,(R u15 Z634 15)⟩,⟨Z1455,(R Z5147 u126 126),Z1455,Z1455⟩,⟨(R (R Z2397 u106 106) u126 126),Z6016,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨Z3579,Z6696,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3813,Z6869,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4765,Z7808,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1811,(R Z5340 u22 22),Z1811,Z1811⟩,⟨Z2755,(R Z6191 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z227 65),(R Z4100 u76 76),Z7057,(R u65 Z227 65)⟩,⟨Z1038,(R (R Z4921 u22 22) u76 76),Z1038,Z1038⟩,⟨Z2029,(R Z5597 u126 126),Z2029,Z2029⟩,⟨Z3124,Z6420,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),(R Z4294 u22 22),(R Z7236 u82 82),(R u65 Z440 65)⟩,⟨(R u90 Z1317 90),(R (R Z5050 u76 76) u126 126),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2243,(R Z5840 u106 106),Z2243,Z2243⟩,⟨Z3378,Z6582,Z3378,Z3378⟩⟩,⟨⟨Z693,Z4542,Z7639,Z693⟩,⟨Z1496,(R Z5191 u126 126),Z1496,Z1496⟩,⟨(R u104 Z2491 104),Z6055,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3632,Z6737,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R Z6907 u82 82),(R u65 Z62 65)⟩,⟨Z941,(R Z4795 u22 22),Z941,Z941⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z5369 u22 22),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u127 Z2837 127),(R Z6218 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z277 102),Z4148,Z7118,(R u102 Z277 102)⟩,⟨Z1072,(R (R (R Z4945 u22 22) u76 76) u106 106),Z1072,Z1072⟩,⟨Z2095,(R Z5651 u126 126),Z2095,Z2095⟩,⟨(R u63 Z3233 63),Z6476,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4348,(R Z7280 u82 82),(R Z484 u26 26)⟩,⟨Z1364,(R Z5075 u22 22),Z1364,Z1364⟩,⟨Z2313,Z5891,Z2313,Z2313⟩,⟨Z3460,Z6612,Z3460,Z3460⟩⟩,⟨⟨Z720,(R Z4650 u106 106),Z7678,Z720⟩,⟨(R u90 Z1537 90),Z5218,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2535 113),Z6087,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3666,Z6767,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3992,Z6978,(R u65 Z118 65)⟩,⟨(R u24 Z971 24),Z4835,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1923,(R (R Z5411 u22 22) u126 126),Z1923,Z1923⟩,⟨Z2886,Z6262,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z309 15),Z4196,Z7141,(R u15 Z309 15)⟩,⟨(R u24 Z1133 24),(R (R Z4984 u76 76) u106 106),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2141,(R Z5706 u126 126),Z2141,Z2141⟩,⟨(R u127 Z3257 127),Z6516,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4444 u106 106),Z7351,(R Z562 u76 76)⟩,⟨Z1411,(R Z5101 u126 126),Z1411,Z1411⟩,⟨Z2349,Z5987,Z2349,Z2349⟩,⟨Z3517,Z6667,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z745 79),Z4694,Z7720,(R u79 Z745 79)⟩,⟨(R u24 Z1623 24),Z5260,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2624 113),Z6127,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3716,Z6818,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,Z6843,(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R Z4746 u76 76),Z7766,(R u15 Z766 15)⟩,⟨(R Z1737 u38 38),(R Z5309 u126 126),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2724,Z6159,Z2724,Z2724⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4056 u76 76),Z7034,(R (R Z191 u76 76) u100 100)⟩,⟨Z1004,(R Z4904 u76 76),Z1004,Z1004⟩,⟨(R u102 Z1975 102),(R Z5463 u126 126),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u124 Z3105 124),Z6330,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z390,(R Z4266 u22 22),(R Z7185 u82 82),Z390⟩,⟨(R u24 Z1202 24),(R (R Z5035 u76 76) u126 126),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2217,(R Z5818 u106 106),Z2217,Z2217⟩,⟨Z3320,Z6558,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z648 79),Z4500,Z7458,(R u79 Z648 79)⟩,⟨Z1470,(R Z5171 u126 126),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6022,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3589,Z6713,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,Z6876,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4771,Z7835,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1815 u100 100),(R Z5349 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6198 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4110 u76 76),Z7072,(R u65 Z239 65)⟩,⟨(R Z1048 u22 22),(R Z4926 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2064 104),(R Z5607 u126 126),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3140 63),Z6436,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4302 u22 22),(R Z7251 u82 82),(R u65 Z449 65)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R Z5057 u22 22),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2249,(R (R Z5846 u106 106) u126 126),Z2249,Z2249⟩,⟨Z3417,Z6587,Z3417,Z3417⟩⟩,⟨⟨Z697,(R Z4551 u126 126),Z7646,Z697⟩,⟨Z1503,(R Z5197 u22 22),Z1503,Z1503⟩,⟨Z2503,Z6064,Z2503,Z2503⟩,⟨Z3641,Z6743,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R Z6915 u82 82),(R u65 Z68 65)⟩,⟨Z951,Z4801,Z951,Z951⟩,⟨(R Z1893 u38 38),(R Z5392 u22 22),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2847 127),(R Z6223 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z284,(R Z4164 u106 106),Z7123,Z284⟩,⟨Z1111,(R (R (R Z4951 u22 22) u76 76) u126 126),Z1111,Z1111⟩,⟨Z2107,Z5659,Z2107,Z2107⟩,⟨(R u63 Z3241 63),Z6483,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4356,(R Z7287 u82 82),(R (R Z507 u76 76) u106 106)⟩,⟨Z1381,(R (R Z5081 u22 22) u106 106),Z1381,Z1381⟩,⟨Z2327,Z5955,Z2327,Z2327⟩,⟨Z3465,Z6619,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z726 15),(R Z4657 u106 106),Z7683,(R u15 Z726 15)⟩,⟨(R Z1550 u126 126),Z5236,(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨(R u49 Z2544 49),Z6092,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3682,Z6776,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4004,Z6989,(R u65 Z129 65)⟩,⟨(R u24 Z975 24),(R Z4848 u126 126),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5431,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u104 Z2902 104),Z6275,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z328 79),Z4210,Z7149,(R u79 Z328 79)⟩,⟨Z1167,(R (R Z4990 u76 76) u126 126),Z1167,Z1167⟩,⟨Z2149,Z5728,Z2149,Z2149⟩,⟨(R u127 Z3261 127),Z6526,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z581,Z4454,Z7365,Z581⟩,⟨(R u90 Z1421 90),Z5124,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2355,Z5994,Z2355,Z2355⟩,⟨Z3525,Z6676,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z749 79),(R Z4708 u126 126),Z7733,(R u79 Z749 79)⟩,⟨(R Z1654 u88 88),Z5265,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2635 113),Z6132,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3722,Z6823,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,Z6848,(R u65 Z21 65)⟩,⟨(R u79 Z787 79),Z4751,Z7783,(R u79 Z787 79)⟩,⟨(R u36 Z1771 36),(R Z5316 u22 22),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2733 113),Z6164,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4064 u76 76),(R Z7043 u82 82),(R u1 Z195 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4910 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z1998 u40 40),Z5495,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u124 (R u122 Z3110 122) 124),Z6338,(R u124 (R u122 Z3110 122) 124),(R u124 (R u122 Z3110 122) 124)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4271 u22 22),(R Z7199 u82 82),(R Z400 u88 88)⟩,⟨(R Z1256 u26 26),(R (R Z5039 u76 76) u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2224,(R Z5827 u126 126),Z2224,Z2224⟩,⟨Z3327,Z6563,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z659 79),(R Z4512 u126 126),Z7475,(R u79 Z659 79)⟩,⟨Z1480,(R (R Z5177 u106 106) u126 126),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6034 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3602,Z6721,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R Z6884 u82 82),(R u1 Z38 1)⟩,⟨(R Z888 u26 26),Z4780,Z7844,(R Z888 u26 26)⟩,⟨(R u36 Z1822 36),(R Z5358 u22 22),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u102 Z2795 102),(R Z6203 u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z268 u22 22),Z4124,Z7108,(R Z268 u22 22)⟩,⟨Z1057,(R Z4933 u76 76),Z1057,Z1057⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5631 u126 126),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R (R Z3175 u121 121) u126 126),Z6450,(R (R Z3175 u121 121) u126 126),(R (R Z3175 u121 121) u126 126)⟩⟩,⟨⟨Z460,Z4318,(R Z7255 u82 82),Z460⟩,⟨(R u122 (R u90 Z1333 90) 122),Z5062,(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨(R u36 Z2257 36),Z5853,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3434,Z6592,Z3434,Z3434⟩⟩,⟨⟨Z709,Z4626,Z7654,Z709⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5205 u22 22),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2512 49),Z6070,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3649,(R Z6748 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3976 u76 76),Z6936,(R u1 Z91 1)⟩,⟨Z962,Z4807,Z962,Z962⟩,⟨(R u102 Z1899 102),(R (R Z5398 u22 22) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2855,Z6234,Z2855,Z2855⟩⟩,⟨⟨(R u102 Z289 102),Z4173,Z7128,(R u102 Z289 102)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4958 u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R (R Z2130 u106 106) u121 121),Z5683,(R (R Z2130 u106 106) u121 121),(R (R Z2130 u106 106) u121 121)⟩,⟨(R u127 Z3249 127),Z6495,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4368 u126 126),Z7303,(R u15 Z518 15)⟩,⟨Z1389,(R Z5085 u22 22),Z1389,Z1389⟩,⟨Z2340,(R Z5962 u82 82),Z2340,Z2340⟩,⟨Z3491,Z6624,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4672 u106 106) u126 126),Z7693,(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5243,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6103 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3688,Z6783,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4020,Z6997,(R u36 Z150 36)⟩,⟨Z979,Z4856,Z979,Z979⟩,⟨(R u102 Z1959 102),Z5439,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2932 49),Z6282,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4232,Z7161,(R u79 Z340 79)⟩,⟨(R Z1179 u88 88),(R Z4999 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2159 u58 58),(R Z5734 u106 106),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u63 Z3267 63),Z6538,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z589,Z4460,Z7419,Z589⟩,⟨(R u124 Z1427 124),(R Z5131 u106 106),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2364,Z5999,Z2364,Z2364⟩,⟨Z3550,Z6682,Z3550,Z3550⟩⟩,⟨⟨(R u79 Z753 79),(R Z4726 u126 126),Z7739,(R u79 Z753 79)⟩,⟨Z1659,Z5287,Z1659,Z1659⟩,⟨(R u36 Z2653 36),Z6139,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3733,Z6827,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,Z6853,(R u65 Z25 65)⟩,⟨(R u79 Z794 79),Z4756,Z7791,(R u79 Z794 79)⟩,⟨Z1783,(R Z5322 u22 22),Z1783,Z1783⟩,⟨(R u113 Z2744 113),(R Z6182 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4080 u76 76),(R Z7049 u82 82),(R u1 Z213 1)⟩,⟨(R Z1021 u88 88),(R Z4916 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u104 Z2006 104),(R Z5507 u126 126),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u124 Z3114 124),Z6410,(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4286 u22 22) u106 106),(R Z7229 u82 82),(R u1 Z415 1)⟩,⟨(R u90 Z1262 90),(R Z5044 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2238,Z5832,Z2238,Z2238⟩,⟨Z3372,Z6572,Z3372,Z3372⟩⟩,⟨⟨Z688,Z4532,Z7600,Z688⟩,⟨Z1491,Z5184,Z1491,Z1491⟩,⟨(R Z2476 u40 40),Z6042,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3616,Z6728,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,Z6896,(R u1 Z42 1)⟩,⟨Z934,(R Z4786 u22 22),Z934,Z934⟩,⟨(R u36 Z1832 36),(R Z5365 u22 22),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u63 Z2815 63),(R Z6212 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4138,Z7113,(R (R Z272 u22 22) u38 38)⟩,⟨Z1064,(R (R Z4939 u22 22) u76 76),Z1064,Z1064⟩,⟨Z2083,Z5639,Z2083,Z2083⟩,⟨(R Z3200 u58 58),Z6456,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z474,Z4328,(R Z7267 u82 82),Z474⟩,⟨Z1344,Z5069,Z1344,Z1344⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z5863,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3451,Z6607,Z3451,Z3451⟩⟩,⟨⟨Z716,Z4634,Z7662,Z716⟩,⟨Z1529,Z5211,Z1529,Z1529⟩,⟨(R u49 Z2524 49),Z6082,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3656,(R Z6755 u82 82),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3984,Z6971,(R u1 Z104 1)⟩,⟨Z966,(R Z4812 u126 126),Z966,Z966⟩,⟨(R u102 Z1906 102),(R Z5404 u22 22),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u24 Z2872 24),Z6254,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4188 u126 126),Z7133,(R u102 Z293 102)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4963 u76 76),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R Z2135 u121 121),(R (R Z5692 u106 106) u126 126),(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨(R u127 Z3253 127),Z6503,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4428,Z7341,(R u79 Z551 79)⟩,⟨Z1394,Z5091,Z1394,Z1394⟩,⟨Z2344,Z5978,Z2344,Z2344⟩,⟨Z3498,Z6660,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z741 15),Z4682,Z7701,(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5251 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z6112,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3704,Z6790,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4032,Z7006,(R u36 Z160 36)⟩,⟨(R u24 Z983 24),(R Z4885 u106 106),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5447 u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6302,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4240,Z7167,(R u79 Z346 79)⟩,⟨(R u24 Z1188 24),(R Z5008 u76 76),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2192,Z5740,Z2192,Z2192⟩,⟨(R u63 Z3274 63),Z6547,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4482,Z7429,(R u15 Z619 15)⟩,⟨(R u124 (R u90 Z1435 90) 124),(R Z5141 u106 106),(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨(R u102 Z2376 102),Z6010,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3559,Z6691,Z3559,Z3559⟩⟩,⟨⟨Z758,(R (R Z4735 u22 22) u76 76),Z7755,Z758⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5294 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2682 124),Z6148,(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3742,Z6833,Z3742,Z3742⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37563 ok37563)
