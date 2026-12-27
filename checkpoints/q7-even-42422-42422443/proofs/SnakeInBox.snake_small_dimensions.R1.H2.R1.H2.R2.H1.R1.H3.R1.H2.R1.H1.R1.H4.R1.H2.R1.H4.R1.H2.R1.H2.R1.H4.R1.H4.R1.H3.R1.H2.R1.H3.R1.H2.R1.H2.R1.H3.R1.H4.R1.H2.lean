import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s35198 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 7231925408891845099558) (lf 57349)) (node (lf 1035927981531652258) (lf 7516880963) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1044953874094915720) (lf 98963563380788) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7852679251) (lf 122610312052804) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476770955) (lf 3309941) (lf 8560118010396182773810) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 981890277923356688) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 963875879816708160) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528440295481) (lf 6567707497755597504520) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10537312403) (lf 107212853329948) (lf 972885277557686332) (lf 10537312403)) (node (lf 101717107859607) (lf 85767544750108) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 1004411577682149384) (lf 778319) (lf 778319)) (node (lf 139105067245805) (lf 9002956938666584981512) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478020865789331144716) (lf 1135006073083625524) (lf 1062977070173093992) (lf 10478020865789331144716)) (node (lf 68723570810909) (lf 810743596075876398) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781927) (lf 1004418176765280294) (lf 16577781927) (lf 16577781927)) (node (lf 3293453) (lf 8560036929110215540756) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3408207) (lf 120957419618342) (lf 1204363)) (node (lf 58827831894059) (lf 138549404860512) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832722117) (lf 864791189650931766) (lf 14832722117) (lf 14832722117)) (node (lf 66528306159701) (lf 1098987168514957382) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10537246859) (lf 3441021) (lf 7969939293626715226162) (lf 10537246859)) (node (lf 102816619602099) (lf 1117010363385823248) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116164759) (lf 7516880974) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775456441) (lf 8560036922513145774088) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429642899) (lf 837764099630121004) (lf 1098997064119550012) (lf 14429642899)) (node (lf 8120639541) (lf 6715425585324827770924) (lf 8120639541) (lf 8120639541)) (node (lf 1892581) (lf 1004393985764278284) (lf 1892581) (lf 1892581)) (node (lf 1007727) (lf 747674507984289804) (lf 1007727) (lf 1007727))) (node (node (lf 270359) (lf 1135007172595253302) (lf 270359) (lf 270359)) (node (lf 11806492703664705601568) (lf 95663149400110) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742763) (lf 1004413779524010034) (lf 7315742763) (lf 7315742763)) (node (lf 3440927) (lf 7453313349478921994260) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3277145) (lf 1044956070969933862) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 1134992876326060048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028197556295) (lf 864793389479493690) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664576181) (lf 1062972121699680338) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 18143082815497) (lf 100066497314832) (lf 120958627577912) (lf 18143082815497)) (node (lf 4094074931) (lf 783712102304301084) (lf 4094074931) (lf 4094074931)) (node (lf 16711885015) (lf 119854284357716) (lf 16711885015) (lf 16711885015)) (node (lf 9445854496202495295672) (lf 7969795155348894924808) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14564139169) (lf 819750800632234030) (lf 990910678431367236) (lf 14564139169)) (node (lf 32439015923739) (lf 837764095133827116) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 120955675074572) (lf 1876069) (lf 1876069)) (node (lf 2023647) (lf 7231952416195958210572) (lf 2023647) (lf 2023647))) (node (node (lf 1269903) (lf 107215269249088) (lf 1269903) (lf 1269903)) (node (lf 1459221260487139394) (lf 1116988373153480750) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 68727060930661) (lf 972882535221231672) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440943) (lf 7453367392674450538516) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 1044928579018129450) (lf 11208417415)) (node (lf 130303739125901) (lf 864790088797028368) (lf 130303739125901) (lf 130303739125901)) (node (lf 102158438002440724053245970) (lf 1135009369001164858) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896951) (lf 1062977070374420584) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013723795) (lf 136352529055760) (lf 990907379091128376) (lf 12013723795)) (node (lf 134702322573461) (lf 819740899725983772) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003542139035) (lf 122606687084582) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315739) (lf 945830694041911304) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 878301994975412276) (lf 1098999268914397258) (lf 10537361547)) (node (lf 35738222026781) (lf 94564443127852) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443547845) (lf 1004421474092253204) (lf 16443547845) (lf 16443547845)) (node (lf 8657838145) (lf 990910674673270796) (lf 8657838145) (lf 8657838145))) (node (node (lf 1581217) (lf 117660831105102) (lf 1581217) (lf 1581217)) (node (lf 1035945575395639430) (lf 864790089736650804) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211023) (lf 14764728380) (lf 7584211023) (lf 7584211023)) (node (lf 3391803) (lf 8707836061681529323540) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155655) (lf 3162439) (lf 8707664934791293583398) (lf 155655)) (node (lf 466983) (lf 981902379597906006) (lf 466983) (lf 466983)) (node (lf 12175328519692063694914) (lf 9298122882434240004148) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255332403) (lf 1062972120760156228) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476885643) (lf 3375481) (lf 945853783786094642) (lf 11476885643)) (node (lf 1425580) (lf 1135012667535654928) (lf 1425580) (lf 1425580)) (node (lf 12544308436063486623764) (lf 981890278326222912) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 70926621024345) (lf 7453151213295266594824) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12147990677) (lf 89620667432988) (lf 909835981346619452) (lf 12147990677)) (node (lf 9076653869361651925142) (lf 981870486714220572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457315872) (lf 972852292678778888) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 139104664527069) (lf 1044956068956667912) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230797) (lf 878304194132918326) (lf 121506572230797) (lf 121506572230797)) (node (lf 532543) (lf 9150395804158429397038) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 1099000915765919782) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440913) (lf 765693304540315668) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597587) (lf 3162451) (lf 7748515307749944885286) (lf 1597587)) (node (lf 10994736881380184383498) (lf 138549404860528) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 15906463885) (lf 100062001217590) (lf 15906463885) (lf 15906463885)) (node (lf 68727597867109) (lf 1004421477716131914) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11610988677) (lf 3383707) (lf 8560262125584258891826) (lf 11610988677)) (node (lf 133603213615283) (lf 6715389547731715719196) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798002144061472918) (lf 117654187327566) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641238745) (lf 6789167505832317108232) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10134659209) (lf 963877534184423468) (lf 1062977062656868412) (lf 10134659209)) (node (lf 136901614297269) (lf 810742496564248620) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876131) (lf 1004403881369075724) (lf 1876131) (lf 1876131)) (node (lf 909407) (lf 8560036924712169029644) (lf 909407) (lf 909407))) (node (node (lf 221199) (lf 107214866595898) (lf 221199) (lf 221199)) (node (lf 17248559265) (lf 1135002771931119662) (lf 17248559265) (lf 17248559265)) (node (lf 16846266603) (lf 122610311905330) (lf 16846266603) (lf 16846266603)) (node (lf 3178789) (lf 8560117993903508357140) (lf 3178789) (lf 3178789)))) (node (node (node (lf 882786900221427845) (lf 3318163) (lf 801734196187250730) (lf 882786900221427845)) (node (lf 4094009387) (lf 963864884028997648) (lf 4094009387) (lf 4094009387)) (node (lf 12322920488879339945998) (lf 102261024473146) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104664461493) (lf 1044953867785855064) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1224996691971784716) (lf 105564055535632) (lf 7453367412465659838520) (lf 1224996691971784716)) (node (lf 64324987412501) (lf 783712104586002460) (lf 64324987412501) (lf 64324987412501)) (node (lf 1794139) (lf 136347495825492) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 828737102253850632) (lf 8389615707) (lf 8389615707))) (node (node (lf 972878685320429716) (lf 95668451049518) (lf 1044956072983199812) (lf 972878685320429716)) (node (lf 94905178124557991190806554) (lf 864785691690139692) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 860261) (lf 1062926485121916940) (lf 860261) (lf 860261)) (node (lf 1827007) (lf 8707691942095406694412) (lf 1827007) (lf 1827007))) (node (node (lf 1564823) (lf 105564055797824) (lf 1564823) (lf 1564823)) (node (lf 11953940565910645915652) (lf 819754093865517108) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788191944845590572) (lf 1044957721445335096) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162419) (lf 8560172037099036901396) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122313) (lf 3309933) (lf 990899681570095146) (lf 1122313)) (node (lf 11142112669538808283150) (lf 98962489376784) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970954113218) (lf 981890277923471424) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130803) (lf 1099008066416705644) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 774704902311346204) (lf 990910677626060856) (lf 14161436819)) (node (lf 1098979476296319124) (lf 837755298235498524) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029675162) (lf 1004384089891045384) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 1062924286098374664) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 864790088998453300) (lf 8707836095766389784658) (lf 14698111123)) (node (lf 68723570860085) (lf 8043744281021662281772) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274567) (lf 1044957719029415956) (lf 7047274567) (lf 7047274567)) (node (lf 141304157634752) (lf 1044956069225103372) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 434221) (lf 13087014990) (lf 434221) (lf 434221)) (node (lf 1908935) (lf 864790090944610356) (lf 1908935) (lf 1908935)) (node (lf 16040943791) (lf 129749620613180) (lf 16040943791) (lf 16040943791)) (node (lf 3178813) (lf 8707908119275567382548) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 7969822193439333613606) (lf 1138821)) (node (lf 7046897703) (lf 1135024766928781398) (lf 7046897703) (lf 7046897703)) (node (lf 99740291233317385788735498) (lf 9298140896832749518900) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662547) (lf 1004413780866187334) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155085) (lf 3506553) (lf 1062947375842558002) (lf 1155085)) (node (lf 1466419) (lf 138546787237904) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 105560633245760) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445950812216) (lf 8559955857719852957704) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237015) (lf 1116999920441557020) (lf 1098989367538040892) (lf 1237015)) (node (lf 35737953558581) (lf 1134992876326518812) (lf 35737953558581) (lf 35737953558581)) (node (lf 843877) (lf 1044909887320743944) (lf 843877) (lf 843877)) (node (lf 1153060609606910172) (lf 9003074032256896827400) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 121506572181645) (lf 963877534855512118) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581247) (lf 837765194645454894) (lf 1581247) (lf 1581247)) (node (lf 8121098345) (lf 1004411579963850794) (lf 8121098345) (lf 8121098345)) (node (lf 3277077) (lf 9002776801278559600660) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3293523) (lf 8707745999584586399782) (lf 4630585349)) (node (lf 102815948431499) (lf 774704900767711248) (lf 102815948431499) (lf 102815948431499)) (node (lf 1941725) (lf 963870382258569270) (lf 1941725) (lf 1941725)) (node (lf 66528305913909) (lf 1062960569982378058) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1140973579) (lf 3539327) (lf 8707908135768241799218) (lf 1140973579)) (node (lf 133603213598867) (lf 774704903452196892) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426882133) (lf 136347495694414) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956185273) (lf 990885385637019656) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14564139159) (lf 94568939651116) (lf 7969885260326791331908) (lf 14564139159)) (node (lf 12953526453) (lf 9297969755648862617644) (lf 12953526453) (lf 12953526453)) (node (lf 1892515) (lf 1004410478438940684) (lf 1892515) (lf 1892515)) (node (lf 2105583) (lf 7969759128750899150860) (lf 2105583) (lf 2105583))) (node (node (lf 778255) (lf 102265520914490) (lf 778255) (lf 778255)) (node (lf 581699) (lf 1116988373153251374) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 1099000916571226162) (lf 16040943787) (lf 16040943787)) (node (lf 3326245) (lf 891794094777925652) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764917767) (lf 3473761) (lf 7231952432688632627242) (lf 4764917767)) (node (lf 59927477723179) (lf 1135001672419213328) (lf 59927477723179) (lf 59927477723179)) (node (lf 63227757764691) (lf 102262098264122) (lf 63227757764691) (lf 63227757764691)) (node (lf 1117027414004498612) (lf 1099000919121363032) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3422724115) (lf 13086916624) (lf 8560172056890246201400) (lf 3422724115)) (node (lf 7852204085) (lf 7084360458003596869660) (lf 7852204085) (lf 7852204085)) (node (lf 12765696389844703002698) (lf 117655261151318) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 8255266907) (lf 7969822176946659196936) (lf 8255266907) (lf 8255266907))) (node (node (lf 1269787) (lf 107214061436974) (lf 9003074065242245660740) (lf 1269787)) (node (lf 138001260044443) (lf 864785693971841068) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852564549) (lf 1004400583371014164) (lf 7852564549) (lf 7852564549)) (node (lf 8658067569) (lf 1044912086343712780) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214830097) (lf 105560633008192) (lf 2214830097) (lf 2214830097)) (node (lf 56630687948871) (lf 9297978767246163886132) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980484325) (lf 122608700391484) (lf 16980484325) (lf 16980484325)) (node (lf 3326259) (lf 7969903248337021779988) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1122437) (lf 3408241) (lf 990910676686536746) (lf 1122437)) (node (lf 11745452199) (lf 100061195714576) (lf 11745452199) (lf 11745452199)) (node (lf 8929206034056095482002) (lf 1135012667535769664) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 6789032397843495747592) (lf 16577880279) (lf 16577880279))) (node (node (lf 46731190509587) (lf 810737553593761820) (lf 1044956072177893432) (lf 46731190509587)) (node (lf 1499191) (lf 9297996768450533867548) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 1004400582565707784) (lf 14832853149) (lf 14832853149)) (node (lf 68727732084797) (lf 990899679288393736) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8043618171440365453450) (lf 981891933230809140) (lf 8707908153360427843666) (lf 8043618171440365453450)) (node (lf 35738221977645) (lf 9298122878036193493036) (lf 35738221977645) (lf 35738221977645)) (node (lf 6912794663) (lf 1099000914557960212) (lf 6912794663) (lf 6912794663)) (node (lf 3219847) (lf 6567788569145960087572) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 136352529055822) (lf 1368103) (lf 1368103)) (node (lf 1908933) (lf 98961684283444) (lf 1908933) (lf 1908933)) (node (lf 70926084186217) (lf 1004411581708681284) (lf 70926084186217) (lf 70926084186217)) (node (lf 3408193) (lf 6789167522324991524902) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 9002839861568947552294) (lf 1138823)) (node (lf 860169) (lf 10939662432) (lf 860169) (lf 860169)) (node (lf 1663173) (lf 1116991671688364084) (lf 1663173) (lf 1663173)) (node (lf 16846315731) (lf 120959567388742) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887580933094851559428) (lf 3244411) (lf 8560172053591711318066) (lf 9887580933094851559428)) (node (lf 63225878470707) (lf 136347495596048) (lf 63225878470707) (lf 63225878470707)) (node (lf 65426780905495) (lf 1135012667536048192) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554793) (lf 747672308961034248) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237127) (lf 810742495423397932) (lf 1098993765584617532) (lf 1237127)) (node (lf 66524816023607) (lf 1116978477548699676) (lf 66524816023607) (lf 66524816023607)) (node (lf 942183) (lf 1098953083654496264) (lf 942183) (lf 942183)) (node (lf 1056887) (lf 7231790286609372577804) (lf 1056887) (lf 1056887))) (node (node (lf 990879889489084556) (lf 100066497790006) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1581121) (lf 7896071250339426730030) (lf 1581121) (lf 1581121)) (node (lf 136355080093924) (lf 122607492366386) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473693) (lf 8560090972305744085012) (lf 3473693) (lf 3473693)))) (node (node (node (lf 172037) (lf 3424599) (lf 9002956955159259398182) (lf 172037)) (node (lf 129205167055019) (lf 864776894657298448) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832672909) (lf 1116992771199991862) (lf 14832672909) (lf 14832672909)) (node (lf 112434676543674628493180980) (lf 120960372695122) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5301985295) (lf 94568939094032) (lf 891813885987225656) (lf 5301985295)) (node (lf 8929061900174174208146) (lf 774704905331245084) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1549291054346977364) (lf 117655261069396) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 9445854497302812360888) (lf 801715504489578504) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416360585) (lf 1116999921515298860) (lf 990907379896434756) (lf 12416360585)) (node (lf 1116998273120780468) (lf 9150404810258172526636) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990851) (lf 945832893937762316) (lf 1990851) (lf 1990851)) (node (lf 2056431) (lf 801717703512834060) (lf 2056431) (lf 2056431))) (node (node (lf 1319055) (lf 1135009371618508858) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 9298122879135705120814) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 1004411580903374904) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309867) (lf 120956211658772) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 8707691958588081111082) (lf 11208302727)) (node (lf 7315234829) (lf 963865983540641808) (lf 7315234829) (lf 7315234829)) (node (lf 63227757748243) (lf 9150566947541339553850) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147495) (lf 129757339156588) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 13087014928) (lf 8707755016679445807160) (lf 10134659219)) (node (lf 7852171285) (lf 810733702350274588) (lf 7852171285) (lf 7852171285)) (node (lf 104576584825607806998102042) (lf 136347495825504) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599027) (lf 9002839845076273135624) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107144219) (lf 1116999921649516590) (lf 9003074066341757288518) (lf 6107144219)) (node (lf 1126004372998013082) (lf 963864884029276204) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443580645) (lf 1004410478975811604) (lf 16443580645) (lf 16443580645)) (node (lf 8658034785) (lf 7969876222341210996748) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830161) (lf 1116999922857476160) (lf 6509830161) (lf 6509830161)) (node (lf 12027736550504384708614) (lf 837768493180338228) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135037413930598572) (lf 122609640030268) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3473719) (lf 8707809040083765051412) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2885804043) (lf 3506545) (lf 828760191998033970) (lf 2885804043)) (node (lf 16040452263) (lf 1135009369000722448) (lf 16040452263) (lf 16040452263)) (node (lf 64327135158341) (lf 105560633147456) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 8559919828922833928200) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981059645553156114) (lf 837759151358033948) (lf 9003056044246666379320) (lf 10182981059645553156114)) (node (lf 93696104730989123407757334) (lf 864776896805077020) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 105012487749640) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 990902977823326216) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85835946946058649289785356) (lf 98963563241524) (lf 1062970472834891864) (lf 85835946946058649289785356)) (node (lf 68723839311917) (lf 1135001672419639340) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638257831) (lf 882796792805621798) (lf 15638257831) (lf 15638257831)) (node (lf 3293443) (lf 7453232284685629177876) (lf 3293443) (lf 3293443))) (node (node (lf 127005875364007) (lf 119859854393428) (lf 127005875364007) (lf 127005875364007)) (node (lf 1908953) (lf 1135006070466002996) (lf 1908953) (lf 1908953)) (node (lf 1657395039200723048) (lf 1004418178778546244) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3522881) (lf 8560054953404329705510) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3260741) (lf 7453286337776762372134) (lf 90117)) (node (lf 1035923583015338118) (lf 13087146068) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 1135006070466052148) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 1044942872669577284) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624254603) (lf 3342709) (lf 8707691962986127622194) (lf 13624254603)) (node (lf 12953444525) (lf 105559559241744) (lf 12953444525) (lf 12953444525)) (node (lf 64327403610133) (lf 963875880890449984) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306077785) (lf 6789068426640514777096) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12147925139) (lf 107212853379100) (lf 120959432949820) (lf 12147925139)) (node (lf 135802102669479) (lf 85768350056476) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 909801897895477256) (lf 1827035) (lf 1827035)) (node (lf 139105067245789) (lf 990910674404835336) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10478020867438799912972) (lf 1135006070465912884) (lf 1099005867192123496) (lf 10478020867438799912972)) (node (lf 68723570745373) (lf 7896017207143898185774) (lf 68723570745373) (lf 68723570745373)) (node (lf 15503777959) (lf 1004421475300212774) (lf 15503777959) (lf 15503777959)) (node (lf 3326221) (lf 8707610881700160389140) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3457359) (lf 1044926379994873894) (lf 1335435)) (node (lf 10994520702001000833034) (lf 138551552344160) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 15906463941) (lf 864791190456238134) (lf 15906463941) (lf 15906463941)) (node (lf 66528306159669) (lf 1099000917913403462) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11610988683) (lf 3506557) (lf 990907378688475186) (lf 11610988683)) (node (lf 100617462112403) (lf 1135024762163740688) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798002144061571270) (lf 136347495596110) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283625) (lf 8707610875103090622472) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159239) (lf 94568939372588) (lf 127558113624124) (lf 12282159239)) (node (lf 8120705081) (lf 6862999537914772619308) (lf 8120705081) (lf 8120705081)) (node (lf 1925349) (lf 1004396184787566604) (lf 1925349) (lf 1925349)) (node (lf 1007711) (lf 7231871351402665394188) (lf 1007711) (lf 1007711))) (node (node (lf 270351) (lf 1135014320695902262) (lf 270351) (lf 270351)) (node (lf 11806492703664705568800) (lf 963865983540903982) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8255266891) (lf 1004418177570586674) (lf 8255266891) (lf 8255266891)) (node (lf 3473695) (lf 7748461254658811691028) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 1098999266498478118) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 810742494416699408) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 43435743043599) (lf 864793390553235514) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028069) (lf 1099000918718709842) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035172900632860393480) (lf 107214597963792) (lf 1044936275599523896) (lf 10035172900632860393480)) (node (lf 64325524299827) (lf 783712102706954268) (lf 64325524299827) (lf 64325524299827)) (node (lf 1777879) (lf 7516979284) (lf 1777879) (lf 1777879)) (node (lf 2056315) (lf 990889783683596296) (lf 2056315) (lf 2056315))) (node (node (lf 14564139145) (lf 878301994572759086) (lf 8560262135479863541828) (lf 14564139145)) (node (lf 67623924949035) (lf 837764096207568940) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315726437) (lf 122610311593996) (lf 7315726437) (lf 7315726437)) (node (lf 2023615) (lf 7748461250260765179916) (lf 2023615) (lf 2023615))) (node (node (lf 1564827) (lf 105564055699520) (lf 1564827) (lf 1564827)) (node (lf 1459212463387459588) (lf 1135002771931398190) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 62129722662957) (lf 972878680957845560) (lf 62129722662957) (lf 62129722662957)) (node (lf 3457327) (lf 7748515297854340235284) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 1062942977796046890) (lf 13355901063)) (node (lf 15906218125) (lf 98961281417232) (lf 15906218125) (lf 15906218125)) (node (lf 102158438020456222074355730) (lf 9298276008120105762874) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986798647) (lf 1099005860212703327) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 138549404860432) (lf 8560235107285029503032) (lf 14161207443)) (node (lf 134702591025301) (lf 9150404801462079504412) (lf 134702591025301) (lf 134702591025301)) (node (lf 120410684874907) (lf 127558314950719) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315707) (lf 972852292208787464) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 837768497676632116) (lf 9003074068540780544074) (lf 12550643867)) (node (lf 68723839311931) (lf 94565516869676) (lf 68723839311931) (lf 68723839311931)) (node (lf 1099008067021611204) (lf 120956211945492) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17249050873) (lf 8560262104693537964044) (lf 17249050873) (lf 17249050873))) (node (node (lf 1368227) (lf 119857706909774) (lf 1368227) (lf 1368227)) (node (lf 1630405) (lf 864790090139303988) (lf 1630405) (lf 1630405)) (node (lf 7584210991) (lf 14967078972) (lf 7584210991) (lf 7584210991)) (node (lf 3440955) (lf 9002983966861419020308) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 9002812839971183280166) (lf 155659)) (node (lf 319497) (lf 117660831187030) (lf 319497) (lf 319497)) (node (lf 12175256455500754599946) (lf 981883681256456244) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7718199347) (lf 1098986069003329604) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624369291) (lf 3424633) (lf 972875381952970802) (lf 13624369291)) (node (lf 12886327468) (lf 117653516173328) (lf 12886327468) (lf 12886327468)) (node (lf 12544308436063486509076) (lf 981890279399964736) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 66527500640313) (lf 7748299118475156291592) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12147925125) (lf 107212853477404) (lf 1098987168514752572) (lf 12147925125)) (node (lf 9076653869361651826838) (lf 85768350105628) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450662432) (lf 1004421473286946824) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9445872513900345131228) (lf 1098999264485212168) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88521223348365) (lf 100066497511478) (lf 88521223348365) (lf 88521223348365)) (node (lf 516155) (lf 9297969756748374245422) (lf 516155) (lf 516155)) (node (lf 7584161895) (lf 1004403883382341674) (lf 7584161895) (lf 7584161895)) (node (lf 3457297) (lf 7231889370199221420052) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3195219) (lf 7969876236634862157862) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 138551552344176) (lf 102816082665643) (lf 102816082665643)) (node (lf 1810629) (lf 100062001266742) (lf 1810629) (lf 1810629)) (node (lf 68727597867093) (lf 120959835824202) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11611119757) (lf 3441023) (lf 8707836078174203740210) (lf 11611119757)) (node (lf 102816619585683) (lf 6862963500321660567580) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 117655261069390) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238713) (lf 765686707470549000) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416376981) (lf 981891932693938220) (lf 1099005860212703292) (lf 12416376981)) (node (lf 12953526455) (lf 810742497369554988) (lf 12953526455) (lf 12953526455)) (node (lf 1925351) (lf 76972189777932) (lf 1925351) (lf 1925351)) (node (lf 115457138689183988937637950) (lf 8707610877302113878028) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778267) (lf 107214866645050) (lf 778267) (lf 778267)) (node (lf 1153027620231119008) (lf 963865983540953134) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726091) (lf 1044940128856637490) (lf 15906726091) (lf 15906726091)) (node (lf 3227941) (lf 8707691946493453205524) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3375457) (lf 8560090984400371990570) (lf 1105927)) (node (lf 3020251149) (lf 94564442800144) (lf 3020251149) (lf 3020251149)) (node (lf 12322920488879339913230) (lf 1135009369000886330) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1135043461982863588) (lf 1044957723592818776) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224996691971784712) (lf 105557613084688) (lf 7748515317645549535288) (lf 1224996691971784712)) (node (lf 4094107701) (lf 9150368772665060474908) (lf 4094107701) (lf 4094107701)) (node (lf 67626072694859) (lf 138546787516500) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615675) (lf 7231952413996934955016) (lf 8389615675) (lf 8389615675))) (node (node (lf 972878684649324680) (lf 107214061338670) (lf 1098999268511744068) (lf 972878684649324680)) (node (lf 102816351084699) (lf 864785692092792876) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852630117) (lf 1098955282677751820) (lf 7852630117) (lf 7852630117)) (node (lf 9445859000902036996286) (lf 9002839847275296391180) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826967) (lf 105559559266368) (lf 1826967) (lf 1826967)) (node (lf 1876165) (lf 819754094670823476) (lf 1876165) (lf 1876165)) (node (lf 16980484331) (lf 1062972119954849848) (lf 16980484331) (lf 16980484331)) (node (lf 3227955) (lf 8707745989688981749780) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1140924423) (lf 3342701) (lf 8560172049193664806954) (lf 1140924423)) (node (lf 11142328850567594852390) (lf 98963563118608) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 981902380672499858) (lf 105559559356480) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130791) (lf 5460866824533992112136) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 878296495806578716) (lf 8560262128882793775160) (lf 7748434236364146507923)) (node (lf 1098979476296319124) (lf 837755299040804892) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029609626) (lf 1004393985495842824) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 1098953083654209544) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 107214463942708) (lf 9002984000946279481426) (lf 12550627467)) (node (lf 33539064438813) (lf 963864884700430380) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047274535) (lf 1062930883168428052) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 8707908114877520871436) (lf 3162371) (lf 3162371))) (node (node (lf 434181) (lf 10939662414) (lf 434181) (lf 434181)) (node (lf 1630345) (lf 864790092018352180) (lf 1630345) (lf 1630345)) (node (lf 16040911023) (lf 129757338239036) (lf 16040911023) (lf 16040911023)) (node (lf 3277117) (lf 9003056024455457079316) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 990893084231794726) (lf 1204357)) (node (lf 7046750217) (lf 119859854442586) (lf 7046750217) (lf 7046750217)) (node (lf 15772377291) (lf 98963563479092) (lf 15772377291) (lf 15772377291)) (node (lf 16443662515) (lf 1004418178912763974) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944059559947) (lf 3539321) (lf 1098976173398392882) (lf 15944059559947)) (node (lf 32439284441139) (lf 117653516222480) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106488855) (lf 1116998268757999680) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643491687329514818043960) (lf 9002677715489687502856) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5838659603) (lf 1134996726765027356) (lf 972892974139195452) (lf 5838659603)) (node (lf 3825655861) (lf 963856088607408156) (lf 3825655861) (lf 3825655861)) (node (lf 876645) (lf 1044957718224109576) (lf 876645) (lf 876645)) (node (lf 1139548161054703836) (lf 6124985642184786214924) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 720662262378037388) (lf 981891933365026870) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564859) (lf 837765195719196718) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044900) (lf 1062972119015325738) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293461) (lf 801722101559345172) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 9002893904764476096550) (lf 1409392645)) (node (lf 129205167038635) (lf 783712100156669968) (lf 129205167038635) (lf 129205167038635)) (node (lf 1810573) (lf 963870383332311094) (lf 1810573) (lf 1810573)) (node (lf 68727329169461) (lf 1098989367538212938) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1140973575) (lf 10939531331) (lf 9003056040948131495986) (lf 1140973575)) (node (lf 6863008549520194945170) (lf 7895981168451274506268) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769431) (lf 138546787385422) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956054201) (lf 8560054936911655288840) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10805747849) (lf 94565516730412) (lf 7969903274725300846660) (lf 10805747849)) (node (lf 136902151184565) (lf 7084369473998944649260) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990891) (lf 891789698409218060) (lf 1990891) (lf 1990891)) (node (lf 2105567) (lf 990885385905455116) (lf 2105567) (lf 2105567))) (node (node (lf 86441664369572614215221262) (lf 107214866743354) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 1135002771931168814) (lf 614467) (lf 614467)) (node (lf 16846250187) (lf 122607895019576) (lf 16846250187) (lf 16846250187)) (node (lf 3162411) (lf 909808493555843092) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 7969822195638356869162) (lf 4765048839)) (node (lf 59926403964941) (lf 810743593928343568) (lf 59926403964941) (lf 59926403964941)) (node (lf 47834460741651) (lf 1116994970223018042) (lf 47834460741651) (lf 47834460741651)) (node (lf 1135041812513980596) (lf 127558113624159) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5570207763) (lf 117660831105040) (lf 8707746009480191049784) (lf 5570207763)) (node (lf 64325255864341) (lf 810733700068573212) (lf 64325255864341) (lf 64325255864341)) (node (lf 12765570287405265141786) (lf 1117010363385905238) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8255266875) (lf 990893082218528776) (lf 8255266875) (lf 8255266875))) (node (node (lf 1946378259) (lf 95668451278894) (lf 990907380030652486) (lf 1946378259)) (node (lf 855786745484361882) (lf 9150449846254446313516) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 958565) (lf 1004403881905946644) (lf 958565) (lf 958565)) (node (lf 8658067553) (lf 1062926485121630220) (lf 8658067553) (lf 8658067553))) (node (node (lf 4362346525) (lf 107215269527616) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 7084387492795500675124) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104127590573) (lf 122608834625596) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424565) (lf 7969939277134040809492) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1138699) (lf 3441009) (lf 8707836073776157229098) (lf 1138699)) (node (lf 11745452175) (lf 963870381587218448) (lf 11745452175) (lf 11745452175)) (node (lf 48933972369477) (lf 963875879145603136) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880247) (lf 630578718649188360) (lf 16577880247) (lf 16577880247))) (node (node (lf 46732801187861) (lf 878300893853155356) (lf 1062970470687408184) (lf 46732801187861)) (node (lf 65424633258007) (lf 864776895597117468) (lf 65424633258007) (lf 65424633258007)) (node (lf 139103053766813) (lf 828737104602660872) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727732019261) (lf 8560172030501967134728) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1286173) (lf 98966986031156) (lf 9003056058540317540434) (lf 1286173)) (node (lf 35738221977629) (lf 981879284283686956) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040927463) (lf 1004400584578973734) (lf 16040927463) (lf 16040927463)) (node (lf 3227907) (lf 6789149498030877360148) (lf 3227907) (lf 3227907))) (node (node (lf 3691372583) (lf 138551552344142) (lf 3691372583) (lf 3691372583)) (node (lf 1613961) (lf 98962489589812) (lf 1613961) (lf 1613961)) (node (lf 13577380161132323242088) (lf 909834883244310596) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3440961) (lf 765703200144965670) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 882796790993616934) (lf 1204359)) (node (lf 7046897673) (lf 13087146080) (lf 7046897673) (lf 7046897673)) (node (lf 1810635) (lf 1135006070466281524) (lf 1810635) (lf 1810635)) (node (lf 16846315699) (lf 122610312069190) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887652990688889487364) (lf 3375485) (lf 9002893911361545863218) (lf 9887652990688889487364)) (node (lf 11289920813158069854226) (lf 138546787287056) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 103367511432038939215151174) (lf 9298276011418640646208) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554777) (lf 7231871349203642138632) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1499287) (lf 878300894926897196) (lf 120960775290940) (lf 1499287)) (node (lf 8120639543) (lf 1134992876326617116) (lf 8120639543) (lf 8120639543)) (node (lf 942187) (lf 1099000913752653832) (lf 942187) (lf 942187)) (node (lf 1056879) (lf 8559955859918876213260) (lf 1056879) (lf 1056879))) (node (node (lf 990878240020267148) (lf 107214598438966) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806208975238779568160) (lf 864786792409727022) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925227) (lf 882803389875388466) (lf 1925227) (lf 1925227)) (node (lf 3490077) (lf 9002812830075578630164) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 990910676418101286) (lf 4630683653)) (node (lf 129204361715851) (lf 85767544340496) (lf 129204361715851) (lf 129204361715851)) (node (lf 15906414733) (lf 864793388271534138) (lf 15906414733) (lf 15906414733)) (node (lf 112434676557187076642734132) (lf 122610312167506) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11745222795) (lf 107213926793232) (lf 909828284765143096) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 9150359765465805717532) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248486510676) (lf 1117010363385823316) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 9445854497302812229816) (lf 7231925392399170682888) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14563844233) (lf 1135001675037114412) (lf 8560235113882099269700) (lf 14563844233)) (node (lf 1531963) (lf 9297978762848117375020) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 1004418175020449804) (lf 1990819) (lf 1990819)) (node (lf 2056415) (lf 8560090967907697573900) (lf 2056415) (lf 2056415))) (node (node (lf 1564833) (lf 1135014320964337722) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 95665028595758) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 1004413779926663224) (lf 1941613) (lf 1941613)) (node (lf 3326251) (lf 1044916484390223892) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355786375) (lf 3228003) (lf 9002839863767970807850) (lf 13355786375)) (node (lf 59927477723149) (lf 1116988373152940048) (lf 59927477723149) (lf 59927477723149)) (node (lf 63228026183699) (lf 102262098362426) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147479) (lf 134155183489119) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 10939662352) (lf 9002902921859335503928) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 9150395794262824747036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733439179) (lf 138546787516512) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 882780298319200264) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107127827) (lf 1135002774548742190) (lf 990907380299087946) (lf 6107127827)) (node (lf 9224227823600260169882) (lf 1116987273641574444) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241477) (lf 891794096455729172) (lf 15638241477) (lf 15638241477)) (node (lf 8658034753) (lf 990899679556829196) (lf 8658034753) (lf 8658034753))) (node (node (lf 6510092321) (lf 1135012670153392192) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821735768159698950) (lf 837768494254080052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 118753631862844) (lf 1957999) (lf 1957999)) (node (lf 3506487) (lf 9002956945263654748180) (lf 3506487) (lf 3506487)))) (node (node (node (lf 5033517067) (lf 3539313) (lf 7305739413381651562546) (lf 5033517067)) (node (lf 16040452239) (lf 105558351282192) (lf 16040452239) (lf 16040452239)) (node (lf 46734814781461) (lf 1116998268757901376) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150697582724241866934) (lf 8707493781512778776584) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981059645083369476) (lf 878304192388087836) (lf 9003074058645175894072) (lf 10182981059645083369476)) (node (lf 101717107957927) (lf 864776897878818844) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 122604673794056) (lf 794719) (lf 794719)) (node (lf 14020102025499227619388) (lf 7969939270536971042824) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10477894764999764770828) (lf 107214464221236) (lf 1098999269853921368) (lf 10477894764999764770828)) (node (lf 68723839311901) (lf 1116987273641852972) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 1004410480183771174) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 7748380189865518874644) (lf 3318163) (lf 3318163))) (node (node (lf 127005338427527) (lf 6443139139) (lf 127005338427527) (lf 127005338427527)) (node (lf 1777801) (lf 963869282075836468) (lf 1777801) (lf 1777801)) (node (lf 1657395039200706664) (lf 972885278027612228) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3547567) (lf 8707628905994274553894) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 7969795171841569341478) (lf 155653)) (node (lf 1035927981061849222) (lf 136352529055828) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979639883) (lf 963869282746941492) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986896979) (lf 1044957722250641476) (lf 7986896979) (lf 7986896979))) (node (node (lf 11476787339) (lf 3252619) (lf 9002839868166017318962) (lf 11476787339)) (node (lf 12886327468) (lf 105560632983568) (lf 12886327468) (lf 12886327468)) (node (lf 64327135043605) (lf 9150548936441364922432) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 666607515668217864) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516339626131) (lf 963877533110681628) (lf 1044942872669356092) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 1134992876326469660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827031) (lf 1004413776705437704) (lf 1827031) (lf 1827031)) (node (lf 141304224719085) (lf 8560262102494514708488) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 86322065875085) (lf 1135014320561684532) (lf 9003074085033454960744) (lf 86322065875085)) (node (lf 95507501207548606221221916) (lf 810743596881182766) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9076870068535266164902) (lf 122610311807014) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375377) (lf 9002758786880050085908) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597579) (lf 3490127) (lf 1062940778772791334) (lf 1597579)) (node (lf 10994736881380318609451) (lf 136350381572208) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 13624713357) (lf 864791191529979958) (lf 13624713357) (lf 13624713357)) (node (lf 68727329415253) (lf 1004418179181199434) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 95118293049477) (lf 3539325) (lf 8560235103986494619698) (lf 95118293049477)) (node (lf 133602945179827) (lf 136347495694352) (lf 133602945179827) (lf 133602945179827)) (node (lf 8191327264458147414166) (lf 138546787287118) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283609) (lf 9002758780282980319240) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14429642887) (lf 107213927071788) (lf 129757136912444) (lf 14429642887)) (node (lf 106115288719541) (lf 7084360466799689891884) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990885) (lf 1004400582834143244) (lf 1990885) (lf 1990885)) (node (lf 974959) (lf 7969741114352389636108) (lf 974959) (lf 974959))) (node (node (lf 778273) (lf 864793393975787578) (lf 778273) (lf 778273)) (node (lf 12953526433) (lf 95663954706478) (lf 12953526433) (lf 12953526433)) (node (lf 7181262891) (lf 1004421476105519154) (lf 7181262891) (lf 7181262891)) (node (lf 3490079) (lf 7969822183543728963604) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 8707908129171172032550) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 864785690750451728) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12322920488879339946054) (lf 9150449853951027707962) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104933028021) (lf 120960775348312) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10035172900632860393480) (lf 102265520603152) (lf 1062950674377441336) (lf 10035172900632860393480)) (node (lf 3557187605) (lf 7895990175650529263644) (lf 3557187605) (lf 3557187605)) (node (lf 16711885015) (lf 136347495694420) (lf 16711885015) (lf 16711885015)) (node (lf 8389615731) (lf 8560090965708674318344) (lf 8389615731) (lf 8389615731))) (node (node (lf 828750302433935496) (lf 837765199141748782) (lf 8707836088069808390212) (lf 828750302433935496)) (node (lf 94905178124558541550665754) (lf 9150422824656682041388) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 1044912086343999500) (lf 7852597349) (lf 7852597349)) (node (lf 1958111) (lf 7969822179145682452492) (lf 1958111) (lf 1958111))) (node (node (lf 1826971) (lf 107215269298240) (lf 1826971) (lf 1826971)) (node (lf 1459221259480481796) (lf 9298276001523035996206) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930605) (lf 1004421476508172344) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506479) (lf 7969876226739257507860) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 1098971775351881770) (lf 13356032135)) (node (lf 129753983303820) (lf 98961684070416) (lf 129753983303820) (lf 129753983303820)) (node (lf 133605092909203) (lf 105558754050112) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 1099005867393450088) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 138551552344080) (lf 8707809059874974351416) (lf 12013756563)) (node (lf 101167217918100) (lf 7084387479601361141788) (lf 101167217918100) (lf 101167217918100)) (node (lf 9224371956933029675210) (lf 630578720997998600) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 120955406352392) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 878304193998700596) (lf 990910679370891346) (lf 14698127515)) (node (lf 33539064504365) (lf 1116987273641623596) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892455) (lf 122610311659540) (lf 1892455) (lf 1892455)) (node (lf 17249050817) (lf 8707836057283482812428) (lf 17249050817) (lf 17249050817))) (node (node (lf 1400995) (lf 119859854393422) (lf 1400995) (lf 1400995)) (node (lf 13356277897) (lf 7896071253637961613364) (lf 13356277897) (lf 13356277897)) (node (lf 7449927727) (lf 127556167467068) (lf 7449927727) (lf 7449927727)) (node (lf 3506491) (lf 1044956069761974292) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 9518817189505810874372) (lf 3227975) (lf 828753594928267302) (lf 9518817189505810874372)) (node (lf 860199) (lf 117660831318102) (lf 860199) (lf 860199)) (node (lf 12175328513094792527882) (lf 981883682330198068) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577896691) (lf 1099000917779185732) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 3449251) (lf 120958224924722) (lf 13624500363)) (node (lf 1573038) (lf 6443089936) (lf 1573038) (lf 1573038)) (node (lf 1761367) (lf 9150566950839874437184) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943320) (lf 7969660047360073564168) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 99516339626117) (lf 89620667564060) (lf 972888576092618812) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 85769423847452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585337444088922144) (lf 120955406639112) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1153060609606975724) (lf 8707908112678497615880) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 121506840682645) (lf 107214598160438) (lf 121506840682645) (lf 121506840682645)) (node (lf 516151) (lf 9150404811357684154414) (lf 516151) (lf 516151)) (node (lf 66528037642341) (lf 882798991828877354) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490065) (lf 7969759133148945661972) (lf 3490065) (lf 3490065)))) (node (node (node (lf 872488965) (lf 3227987) (lf 990899681301659686) (lf 872488965)) (node (lf 96218878664843) (lf 1135043456478969976) (lf 96218878664843) (lf 96218878664843)) (node (lf 1941701) (lf 100063075008566) (lf 1941701) (lf 1941701)) (node (lf 68727597867061) (lf 1044946171204460618) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 774704907278172292) (lf 3473791) (lf 9002983983354093436978) (lf 774704907278172292)) (node (lf 133603213631667) (lf 7084324429206577840156) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777753) (lf 119853210615886) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 7231889363602151653384) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14563860629) (lf 94568939520044) (lf 1099008059235991612) (lf 14563860629)) (node (lf 136902151184567) (lf 810742498443296812) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990887) (lf 122604942229516) (lf 1990887) (lf 1990887)) (node (lf 2105595) (lf 6789167508031340363788) (lf 2105595) (lf 2105595))) (node (node (lf 188431) (lf 963877535123947578) (lf 188431) (lf 188431)) (node (lf 1597507) (lf 95663954755630) (lf 1597507) (lf 1597507)) (node (lf 15906726059) (lf 1062972119552196658) (lf 15906726059) (lf 15906726059)) (node (lf 3260709) (lf 9002839851673342902292) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764803079) (lf 3408225) (lf 9002812842170206535722) (lf 4764803079)) (node (lf 7315234859) (lf 94565516541968) (lf 7315234859) (lf 7315234859)) (node (lf 1728595) (lf 963872580610719802) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513076) (lf 1062972122102333528) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224996691971768328) (lf 107215269134352) (lf 7969876246530466807864) (lf 1224996691971768328)) (node (lf 33538930286613) (lf 6715425576528734748700) (lf 33538930286613) (lf 33538930286613)) (node (lf 50033349713947) (lf 1135043453861691476) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255332443) (lf 7453313342881852227592) (lf 8255332443) (lf 8255332443))) (node (node (lf 972878685320429704) (lf 963877534318641198) (lf 8707908145663846449220) (lf 972878685320429704)) (node (lf 138001260109995) (lf 7896071249239915102252) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693637) (lf 1099000914021089292) (lf 7315693637) (lf 7315693637)) (node (lf 2105473) (lf 972854491232043020) (lf 2105473) (lf 2105473))) (node (node (lf 1826959) (lf 107215269396544) (lf 1826959) (lf 1826959)) (node (lf 1613957) (lf 819754095744565300) (lf 1613957) (lf 1613957)) (node (lf 139104127639725) (lf 1099000916973879352) (lf 139104127639725) (lf 139104127639725)) (node (lf 3277107) (lf 9002893894868871446548) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1140924421) (lf 3285391) (lf 990907378151604266) (lf 1140924421)) (node (lf 11142328850567594852366) (lf 1116991671687872528) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089988771729391762) (lf 105560633098304) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130775) (lf 6124949611188743929864) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 783715955829489692) (lf 8707836081472738623544) (lf 1220629)) (node (lf 134152566751380) (lf 837755300114546716) (lf 134152566751380) (lf 134152566751380)) (node (lf 9224371956382669815962) (lf 1004396184519131144) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 7748515291257270468616) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 107214463991860) (lf 1044956073922723922) (lf 14698111115)) (node (lf 68723570860077) (lf 963864885774172204) (lf 68723570860077) (lf 68723570860077)) (node (lf 7449927751) (lf 1062972117538930708) (lf 7449927751) (lf 7449927751)) (node (lf 3187075) (lf 9003056020057410568204) (lf 3187075) (lf 3187075))) (node (node (lf 827445) (lf 13087146062) (lf 827445) (lf 827445)) (node (lf 15637995657) (lf 9150449850652492824628) (lf 15637995657) (lf 15637995657)) (node (lf 131407344877742) (lf 134155384815676) (lf 131407344877742) (lf 131407344877742)) (node (lf 3350935) (lf 9003074038853966594068) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 8560118003799113007142) (lf 1335429)) (node (lf 466953) (lf 119859854573658) (lf 466953) (lf 466953)) (node (lf 14698504331) (lf 1116991671688233012) (lf 14698504331) (lf 14698504331)) (node (lf 16577880275) (lf 972886377539240006) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944059559941) (lf 3187075) (lf 7969876243231931924530) (lf 15944059559941)) (node (lf 63225610018867) (lf 6443139088) (lf 63225610018867) (lf 63225610018867)) (node (lf 65426915254295) (lf 1135012667535917120) (lf 65426915254295) (lf 65426915254295)) (node (lf 113643749955258445145505848) (lf 6272640657369000624136) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838921751) (lf 1135014318951071772) (lf 120960372588604) (lf 5838921751)) (node (lf 66524279136309) (lf 9150548916650155622428) (lf 66524279136309) (lf 66524279136309)) (node (lf 942181) (lf 1062924286098661384) (lf 942181) (lf 942181)) (node (lf 1153060609204256988) (lf 6789068428839538032652) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 8117288054694580748428) (lf 100066497658934) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564855) (lf 9150422825756193669166) (lf 1564855) (lf 1564855)) (node (lf 16712016103) (lf 1004403883919212594) (lf 16712016103) (lf 16712016103)) (node (lf 3326229) (lf 7231925398996240449556) (lf 3326229) (lf 3326229)))) (node (node (node (lf 106501) (lf 3424597) (lf 7969939287029645459494) (lf 106501)) (node (lf 129204227498123) (lf 810733698323546128) (lf 129204227498123) (lf 129204227498123)) (node (lf 1941645) (lf 9298122883533751631926) (lf 1941645) (lf 1941645)) (node (lf 112434676557187077582389300) (lf 1099000918181838922) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3154255887) (lf 89620666875920) (lf 9003074055346641010738) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 8043555121041219354652) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526963769429) (lf 981902372551442516) (lf 66526963769429) (lf 66526963769429)) (node (lf 136904835801273) (lf 8707628889501600137224) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416458901) (lf 107213927350316) (lf 990902981849858116) (lf 12416458901)) (node (lf 16711622837) (lf 7896026213243641315372) (lf 16711622837) (lf 16711622837)) (node (lf 1925315) (lf 1004411577950584844) (lf 1925315) (lf 1925315)) (node (lf 2105535) (lf 8707628891700623392780) (lf 2105535) (lf 2105535))) (node (node (lf 1319067) (lf 102265521045562) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 963865984212058158) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 882806688410271800) (lf 16846250155) (lf 16846250155)) (node (lf 3244331) (lf 945837291111677972) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 990893084500230186) (lf 9597689991)) (node (lf 4094009357) (lf 864786790262095888) (lf 4094009357) (lf 4094009357)) (node (lf 63228026200147) (lf 1135009369000935482) (lf 63228026200147) (lf 63228026200147)) (node (lf 1135043461982748852) (lf 127558315901032) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5570224147) (lf 119859854393360) (lf 9002893914660080746552) (lf 5570224147)) (node (lf 4094074901) (lf 810733700471226396) (lf 4094074901) (lf 4094074901)) (node (lf 12765696389844703002650) (lf 1135024762163822678) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8255135803) (lf 8560117987306438590472) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946378251) (lf 107214061568046) (lf 9002956972751445442630) (lf 1946378251)) (node (lf 1126004372998078634) (lf 9298023798844391161900) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 827461) (lf 122605479100436) (lf 827461) (lf 827461)) (node (lf 8658067521) (lf 1098955282677465100) (lf 8658067521) (lf 8658067521))) (node (node (lf 6509830173) (lf 1116998271643877440) (lf 6509830173) (lf 6509830173)) (node (lf 12027664488512300269574) (lf 837768491972378676) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906676909) (lf 111057050353724) (lf 15906676909) (lf 15906676909)) (node (lf 3359031) (lf 990907376675209236) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2885787659) (lf 3457393) (lf 9002983978956046925866) (lf 2885787659)) (node (lf 16040452267) (lf 864793387331960848) (lf 16040452267) (lf 16040452267)) (node (lf 64327403610195) (lf 981890277923520576) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577781975) (lf 7231754255613330292744) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931262867980292) (lf 819744752848519196) (lf 1098999267706437688) (lf 10182836931262867980292)) (node (lf 93696104730989123407855654) (lf 864776895999770652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353181) (lf 1004403881100640264) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366077) (lf 8707745983091911983112) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537319477261) (lf 107214464090164) (lf 9003074072938827055186) (lf 33537319477261)) (node (lf 68723839311925) (lf 94565516967980) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577798375) (lf 1004403883113906214) (lf 16577798375) (lf 16577798375)) (node (lf 3252619) (lf 747678906030800916) (lf 3252619) (lf 3252619))) (node (node (lf 6912663591) (lf 117653516222531) (lf 6912663591) (lf 6912663591)) (node (lf 14564237449) (lf 98963563331636) (lf 14564237449) (lf 14564237449)) (node (lf 1657386792662171752) (lf 1004413780731969604) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3473729) (lf 7231889380094826070054) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3293515) (lf 909818389160493094) (lf 1335431)) (node (lf 1400875) (lf 136350381572192) (lf 1400875) (lf 1400875)) (node (lf 1941707) (lf 9298276004821570879540) (lf 1941707) (lf 1941707)) (node (lf 16309182643) (lf 1044943972181205062) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887652997285959254020) (lf 3391869) (lf 7748524321546269409330) (lf 9887652997285959254020)) (node (lf 11289920815357093109778) (lf 117654187327504) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 103366625961301253300994070) (lf 117653516222542) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775554745) (lf 7969741112153366380552) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1761431) (lf 819749701120606252) (lf 1044953867785797692) (lf 1761431)) (node (lf 4362543157) (lf 1134992876326748188) (lf 4362543157) (lf 4362543157)) (node (lf 942147) (lf 666609717040283660) (lf 942147) (lf 942147)) (node (lf 1056863) (lf 9002677717688710758412) (lf 1056863) (lf 1056863))) (node (node (lf 990879889489035404) (lf 1116992774085738550) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11806492703664705601592) (lf 864786793483468846) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8255283307) (lf 1004410480989077554) (lf 8255283307) (lf 8255283307)) (node (lf 3522845) (lf 828743699323617300) (lf 3522845) (lf 3522845)))) (node (node (node (lf 565253) (lf 3178841) (lf 8560262118987189125158) (lf 565253)) (node (lf 6862972516324592599178) (lf 963856087935844368) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15906611341) (lf 864793388674187322) (lf 15906611341) (lf 15906611341)) (node (lf 139104933028083) (lf 1044950569250971730) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222791) (lf 98966985670672) (lf 945857082320977976) (lf 11745222791)) (node (lf 1482805) (lf 9297933718055750565916) (lf 1482805) (lf 1482805)) (node (lf 1549304248956297302) (lf 1135024762163740756) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9187586568371679461560) (lf 7453286321284087955464) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14564139157) (lf 1135014320024813612) (lf 8707809066472044118084) (lf 14564139157)) (node (lf 33539064487979) (lf 7084387488397454164012) (lf 33539064487979) (lf 33539064487979)) (node (lf 1597603) (lf 972854491702034444) (lf 1597603) (lf 1597603)) (node (lf 2056383) (lf 9002812825677532119052) (lf 2056383) (lf 2056383))) (node (node (lf 1826977) (lf 105564055650368) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 1116988373153349678) (lf 1728707) (lf 1728707)) (node (lf 68727060930667) (lf 1004418177973239864) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359023) (lf 1062930883168141332) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3260771) (lf 972870983906459690) (lf 11208351879)) (node (lf 11611234445) (lf 819754091852234768) (lf 11611234445) (lf 11611234445)) (node (lf 102158438020456222141603906) (lf 1116994970223116346) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 134155385667700) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 13087146000) (lf 7969903268128231079992) (lf 12013707411)) (node (lf 101716973740181) (lf 9297969746852769595420) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003542139091) (lf 1135043453861691488) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 891787497708158984) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 1135014320159031342) (lf 9002956974950468698186) (lf 6107389979)) (node (lf 35738222026805) (lf 1135001672419491884) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443613413) (lf 909808494965243924) (lf 16443613413) (lf 16443613413)) (node (lf 8657969249) (lf 8560172032700990390284) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319069) (lf 1135012667535679552) (lf 1319069) (lf 1319069)) (node (lf 15503909063) (lf 9150422829054728552500) (lf 15503909063) (lf 15503909063)) (node (lf 7584211051) (lf 122610042732604) (lf 7584211051) (lf 7584211051)) (node (lf 3522871) (lf 990910675210141716) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9597722763) (lf 3195253) (lf 7748461271151486107698) (lf 9597722763)) (node (lf 96218744414351) (lf 105558753935376) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 1135012667535818816) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 9002641686692668473352) (lf 2039929) (lf 2039929))) (node (node (lf 83418980840616371454885892) (lf 864780749122306076) (lf 891820483057057852) (lf 83418980840616371454885892)) (node (lf 101717107957911) (lf 9150449837458353291292) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 882780300131205128) (lf 778331) (lf 778331)) (node (lf 14020102025499227553852) (lf 990907375869902856) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10478020867438799962132) (lf 1116991674574110772) (lf 9003056061838852423768) (lf 10478020867438799962132)) (node (lf 33538661785629) (lf 1135001672419770412) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040911015) (lf 1004411579695415334) (lf 16040911015) (lf 16040911015)) (node (lf 3178765) (lf 7969741118750436147220) (lf 3178765) (lf 3178765))) (node (node (lf 127005875298439) (lf 13087014996) (lf 127005875298439) (lf 127005875298439)) (node (lf 1908873) (lf 981883680853753908) (lf 1908873) (lf 1908873)) (node (lf 1990771) (lf 1004421477313478724) (lf 1990771) (lf 1990771)) (node (lf 3178821) (lf 6789203551122010554406) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 8560090982201348735014) (lf 90119)) (node (lf 8486322024707295297670) (lf 138551552344148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081278475) (lf 963869283820683316) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986896947) (lf 1062957271447494724) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624270987) (lf 3277175) (lf 882803388063383602) (lf 13624270987)) (node (lf 12886327468) (lf 1116998268757737488) (lf 12886327468) (lf 12886327468)) (node (lf 12544308436063486623812) (lf 9298122889031309770816) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 66528305946681) (lf 7231790284410349322248) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537312389) (lf 981891931620196380) (lf 1098986069003108412) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 963856087936303132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585337444088922200) (lf 1004418174752014344) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 141304224719069) (lf 9002983960264349253640) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230805) (lf 837769597188259894) (lf 121506572230805) (lf 121506572230805)) (node (lf 95509714830349899919687724) (lf 810743597954924590) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1908841) (lf 1044926379995160614) (lf 1908841) (lf 1908841)) (node (lf 3408145) (lf 6789167512429386874900) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335443) (lf 3539279) (lf 1098969576328626214) (lf 1335443)) (node (lf 10994736874783114616842) (lf 136352529055856) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 15906611403) (lf 9150449851752004452406) (lf 15906611403) (lf 15906611403)) (node (lf 68727329415221) (lf 972888576562495562) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10537246853) (lf 3359103) (lf 990910677223407666) (lf 10537246853)) (node (lf 102816485367955) (lf 6641602571436743295004) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798002144061571222) (lf 981902372551442510) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956283577) (lf 6567806576947399835656) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429905047) (lf 107213927120940) (lf 134155183489084) (lf 14429905047)) (node (lf 12416639157) (lf 810742496161595436) (lf 12416639157) (lf 12416639157)) (node (lf 1876163) (lf 828739303625916428) (lf 1876163) (lf 1876163)) (node (lf 974943) (lf 990883186882166796) (lf 974943) (lf 974943))) (node (node (lf 221207) (lf 102265520767034) (lf 221207) (lf 221207)) (node (lf 17248559289) (lf 1116988373153202222) (lf 17248559289) (lf 17248559289)) (node (lf 16040960235) (lf 120958225211442) (lf 16040960235) (lf 16040960235)) (node (lf 3522847) (lf 990893083023835156) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 9003056034351061729318) (lf 13221666949)) (node (lf 1417261) (lf 94563637493776) (lf 1417261) (lf 1417261)) (node (lf 12322848423038629232654) (lf 9298023806540972556346) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 136905641205941) (lf 122610312216664) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1224988445433233416) (lf 107214866432016) (lf 1098979471933276216) (lf 1224988445433233416)) (node (lf 7852171315) (lf 783712103512260636) (lf 7852171315) (lf 7852171315)) (node (lf 2040025) (lf 138546787385428) (lf 2040025) (lf 2040025)) (node (lf 8389615723) (lf 9002812823478508863496) (lf 8389615723) (lf 8389615723))) (node (node (lf 972865490509791368) (lf 107214061289518) (lf 9002983993249698086980) (lf 972865490509791368)) (node (lf 94905178124558541550600218) (lf 9297996777246626889772) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 1044957718492545036) (lf 7047258181) (lf 7047258181)) (node (lf 1958079) (lf 8560117989505461846028) (lf 1958079) (lf 1958079))) (node (node (lf 1237135) (lf 963875884313002048) (lf 1237135) (lf 1237135)) (node (lf 11953940565910645915652) (lf 7084369478396991160372) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429734148749317144620) (lf 122610311954488) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3522863) (lf 990899680093700116) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 7969876238833885413418) (lf 7305658333200028598407)) (node (lf 1433647) (lf 963869282075574288) (lf 1433647) (lf 1433647)) (node (lf 133605361344659) (lf 963875879145553984) (lf 133605361344659) (lf 133605361344659)) (node (lf 113038991888536552793096246) (lf 1099008059235991647) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14161240211) (lf 774708756574732316) (lf 9002956965054864048184) (lf 14161240211)) (node (lf 134152768102578) (lf 837755297832845340) (lf 134152768102578) (lf 134152768102578)) (node (lf 8191345281055680184474) (lf 1004379691844468744) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 1044909887320457224) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 864790095440904244) (lf 8560262143176444936274) (lf 12550627475)) (node (lf 33539064504349) (lf 1135001672419541036) (lf 33539064504349) (lf 33539064504349)) (node (lf 7986815079) (lf 1044916484390510612) (lf 7986815079) (lf 7986815079)) (node (lf 17249018049) (lf 9002983962463372509196) (lf 17249018049) (lf 17249018049))) (node (node (lf 1466531) (lf 10939531342) (lf 1466531) (lf 1466531)) (node (lf 1777863) (lf 8043645206227906461748) (lf 1777863) (lf 1777863)) (node (lf 7449731119) (lf 127558314950716) (lf 7449731119) (lf 7449731119)) (node (lf 3522875) (lf 1098999265290518548) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 7231952430489609371686) (lf 1106053)) (node (lf 3825524745) (lf 1117010368419266646) (lf 3825524745) (lf 3825524745)) (node (lf 12175328519691862294538) (lf 9150566944242804670516) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846332147) (lf 909835982755938374) (lf 16846332147) (lf 16846332147))) (node (node (lf 7453250302387237781643) (lf 3473785) (lf 1044932977064640562) (lf 7453250302387237781643)) (node (lf 1573036) (lf 7516831760) (lf 1573036) (lf 1573036)) (node (lf 48934106587207) (lf 9298140903429819285568) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943288) (lf 990873291008933896) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 810733704834072708) (lf 107212853608476) (lf 1044946171204288572) (lf 810733704834072708)) (node (lf 1515577) (lf 1116978477548601372) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450662432) (lf 122610311561224) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1153060609606975708) (lf 9003056017858387312648) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506840682637) (lf 107214598209590) (lf 121506840682637) (lf 121506840682637)) (node (lf 516143) (lf 837765193437495342) (lf 516143) (lf 516143)) (node (lf 7584161893) (lf 1004410480452206634) (lf 7584161893) (lf 7584161893)) (node (lf 3522833) (lf 8560054943508725055508) (lf 3522833) (lf 3522833)))) (node (node (node (lf 73733) (lf 3277139) (lf 8560172046994641551398) (lf 73733)) (node (lf 129204361732267) (lf 1135043458626453624) (lf 129204361732267) (lf 129204361732267)) (node (lf 1613965) (lf 1116992771199762486) (lf 1613965) (lf 1613965)) (node (lf 66528306045013) (lf 1044957722653294666) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1171471) (lf 3506559) (lf 1098999267303784498) (lf 1171471)) (node (lf 133602945163411) (lf 774704903049543708) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332287348821) (lf 7516979278) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956185305) (lf 7453250292487068925960) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416376969) (lf 107213927219244) (lf 7453376426261984362564) (lf 12416376969)) (node (lf 16711622839) (lf 9150395803058917769260) (lf 16711622839) (lf 16711622839)) (node (lf 1892547) (lf 882782499154460684) (lf 1892547) (lf 1892547)) (node (lf 2105591) (lf 765688906493804556) (lf 2105591) (lf 2105591))) (node (node (lf 516119) (lf 981891933633462330) (lf 516119) (lf 516119)) (node (lf 565315) (lf 95665028497454) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 1098983324385181746) (lf 16040943819) (lf 16040943819)) (node (lf 3309861) (lf 882786895388966932) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3440993) (lf 828755793951522858) (lf 4764852231)) (node (lf 33538124898317) (lf 1116987273641295888) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033618231379) (lf 102261024522298) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863540) (lf 1098997064119550015) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1204243) (lf 13086867472) (lf 990899682509619256) (lf 1204243)) (node (lf 3825639445) (lf 6862999529118679597084) (lf 3825639445) (lf 3825639445)) (node (lf 67626072629275) (lf 981902372954128470) (lf 67626072629275) (lf 67626072629275)) (node (lf 8255332411) (lf 7748461248061741924360) (lf 8255332411) (lf 8255332411))) (node (node (lf 972878685320413320) (lf 981891932828155950) (lf 9003056050843736145988) (lf 972878685320413320)) (node (lf 138001260109979) (lf 864785692898099244) (lf 138001260109979) (lf 138001260109979)) (node (lf 893029) (lf 1004396185324437524) (lf 893029) (lf 893029)) (node (lf 8658067577) (lf 120955674787852) (lf 8658067577) (lf 8658067577))) (node (node (lf 8191210140627507527822) (lf 105564055928896) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 9150404814656219037748) (lf 1630279) (lf 1630279)) (node (lf 15906726061) (lf 107758515421244) (lf 15906726061) (lf 15906726061)) (node (lf 3309875) (lf 9002902902068126203924) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1122439) (lf 3375473) (lf 9002956957358282653738) (lf 1122439)) (node (lf 11142328850567594819598) (lf 1135006070465789968) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970752647314) (lf 1116998268757852224) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130743) (lf 6272523563778688778248) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004465171) (lf 878297595318222876) (lf 9002983986652628320312) (lf 29139004465171)) (node (lf 134152768102548) (lf 9150422815860589019164) (lf 134152768102548) (lf 134152768102548)) (node (lf 16980353243) (lf 860285394489851912) (lf 16980353243) (lf 16980353243)) (node (lf 68727732084845) (lf 7969876220142187741192) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698373275) (lf 963877534721294388) (lf 1098999269451268178) (lf 14698373275)) (node (lf 68723570860061) (lf 9150548925446248644652) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986798663) (lf 1098983322371915796) (lf 7986798663) (lf 7986798663)) (node (lf 3195139) (lf 9003074034455920082956) (lf 3195139) (lf 3195139))) (node (node (lf 1315106070263595012) (lf 136350381572174) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1777861) (lf 9298023803242437673012) (lf 1777861) (lf 1777861)) (node (lf 62129856946281) (lf 891820484734795844) (lf 62129856946281) (lf 62129856946281)) (node (lf 3375425) (lf 6567806593440074252326) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 8707691956389057855526) (lf 1597573)) (node (lf 860217) (lf 1135026965952036954) (lf 860217) (lf 860217)) (node (lf 1053962173196812426) (lf 1135006070466150452) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880243) (lf 1004421477447696454) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957921293) (lf 3219847) (lf 990899682106966066) (lf 24740957921293)) (node (lf 63225878454323) (lf 7516880912) (lf 63225878454323) (lf 63225878454323)) (node (lf 65426781003847) (lf 1116998268758130752) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955257345633878072) (lf 6789149491433807593480) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1237139) (lf 810742501865848876) (lf 1044950569250865212) (lf 1237139)) (node (lf 4362543159) (lf 85769423945756) (lf 4362543159) (lf 4362543159)) (node (lf 876647) (lf 1062972116733624328) (lf 876647) (lf 876647)) (node (lf 1056891) (lf 666609714691473420) (lf 1056891) (lf 1056891))) (node (node (lf 990879889489084564) (lf 107214598307894) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564847) (lf 864786791201767470) (lf 1564847) (lf 1564847)) (node (lf 16712016101) (lf 105015306321970) (lf 16712016101) (lf 16712016101)) (node (lf 3391773) (lf 7969795161945964691476) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3408215) (lf 990907377883168806) (lf 4630618117)) (node (lf 102816082649227) (lf 837755296490422288) (lf 102816082649227) (lf 102816082649227)) (node (lf 15906611397) (lf 1116992771199860790) (lf 15906611397) (lf 15906611397)) (node (lf 112434528969722038816768052) (lf 1004421478253002834) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5301739535) (lf 107212852920336) (lf 882806686598266936) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 774704904257503260) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12691900407449987498068) (lf 117654187327572) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 9445854497302812360920) (lf 9002776794681489833992) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14563942549) (lf 1116987276527599660) (lf 7969939303522319876164) (lf 14563942549)) (node (lf 16711688377) (lf 819749697698054188) (lf 16711688377) (lf 16711688377)) (node (lf 1925283) (lf 909804096918732812) (lf 1925283) (lf 1925283)) (node (lf 2056439) (lf 6789203536828359393292) (lf 2056439) (lf 2056439))) (node (node (lf 1319063) (lf 107214866874426) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 963865985285799982) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 1004410481391730744) (lf 15772246187) (lf 15772246187)) (node (lf 3260715) (lf 972858889278554132) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 8560118005998136262698) (lf 10134560903)) (node (lf 7315365933) (lf 95663149137936) (lf 7315365933) (lf 7315365933)) (node (lf 50033483997203) (lf 963872581281824826) (lf 50033483997203) (lf 50033483997203)) (node (lf 2023543) (lf 129757136912479) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 10939531280) (lf 7969885253729721565240) (lf 5570453523)) (node (lf 7852236853) (lf 810733701276532764) (lf 7852236853) (lf 7852236853)) (node (lf 12765696389844702937114) (lf 1117010363386036310) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 114248065300118170422165562) (lf 8707691939896383438856) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 3959660571) (lf 1116988376039227438) (lf 1098999268645961798) (lf 3959660571)) (node (lf 1126004372998078618) (lf 94563637772332) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906709733) (lf 882786897200971796) (lf 15906709733) (lf 15906709733)) (node (lf 8658034801) (lf 7748515293456293724172) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346513) (lf 1116998268757762112) (lf 4362346513) (lf 4362346513)) (node (lf 12027736546106338197510) (lf 837768492375031860) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980484269) (lf 122609103093820) (lf 16980484269) (lf 16980484269)) (node (lf 3424567) (lf 8560235087493820203028) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5033271307) (lf 3482023) (lf 1062970469747884074) (lf 5033271307)) (node (lf 11745419407) (lf 102260219002896) (lf 11745419407) (lf 11745419407)) (node (lf 48933972369429) (lf 105559559405632) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781943) (lf 990868892962357256) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981046450943836164) (lf 878301993364799516) (lf 8707908139066776682552) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 7896071240443822080028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553297944732) (lf 74771019038728) (lf 138553297944732) (lf 138553297944732)) (node (lf 14020102025499227619436) (lf 9002893888271801679880) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 33537050976269) (lf 98966986162228) (lf 1044956074325377112) (lf 33537050976269)) (node (lf 35738221912093) (lf 1116987273641721900) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638257863) (lf 122606687060006) (lf 15638257863) (lf 15638257863)) (node (lf 3285391) (lf 7231871355800711905300) (lf 3285391) (lf 3285391))) (node (node (lf 100617059360903) (lf 117660831105108) (lf 100617059360903) (lf 100617059360903)) (node (lf 15637979273) (lf 1116991671688085556) (lf 15637979273) (lf 15637979273)) (node (lf 1657395039200723052) (lf 945863680263340100) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3506497) (lf 990885387650285606) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 972868784883204134) (lf 1597575)) (node (lf 32438747504683) (lf 136352529055840) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663117) (lf 9150422830154240180278) (lf 1663117) (lf 1663117)) (node (lf 2007157) (lf 1062972120894373958) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049483) (lf 3416479) (lf 9002920932959310135346) (lf 95118293049483)) (node (lf 11289920815357227327506) (lf 117655261069328) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 103367511432038939215151126) (lf 6443139150) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456473) (lf 990883186613731336) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12282159251) (lf 878301994438541356) (lf 1062968266563715132) (lf 12282159251)) (node (lf 66524816023605) (lf 9298275991627431346204) (lf 66524816023605) (lf 66524816023605)) (node (lf 13060808272824844976194) (lf 1004384090159480844) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 1007735) (lf 6789149493632830849036) (lf 1007735) (lf 1007735))) (node (node (lf 270363) (lf 1116999922186387510) (lf 270363) (lf 270363)) (node (lf 96718788228421268288241696) (lf 9150449847353957941294) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 1004411580500721714) (lf 7315742795) (lf 7315742795)) (node (lf 3359007) (lf 7231952420594004721684) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3211609) (lf 9002983976757023670310) (lf 9463472261)) (node (lf 8633913991695816810658) (lf 85768349646864) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1062970471896088716) (lf 7896071256936496496698) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 136905641320629) (lf 1044957723190165586) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 95667109314694) (lf 107214463729680) (lf 972878680487854136) (lf 95667109314694)) (node (lf 3825639475) (lf 6641611578635998052380) (lf 3825639475) (lf 3825639475)) (node (lf 1549304248956297300) (lf 119853210615892) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 9445854497302006923448) (lf 7748434226463977652232) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12416458889) (lf 810743601377476654) (lf 9002956971651933814852) (lf 12416458889)) (node (lf 67624059232299) (lf 837764093925867564) (lf 67624059232299) (lf 67624059232299)) (node (lf 8929278100447367282850) (lf 1004421473555382284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023663) (lf 828739301277106188) (lf 2023663) (lf 2023663))) (node (node (lf 1269911) (lf 105558351306816) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 1135002771931267118) (lf 1613893) (lf 1613893)) (node (lf 62129722712109) (lf 972878680487878712) (lf 62129722712109) (lf 62129722712109)) (node (lf 3408175) (lf 1098959680723976212) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 120957688053802) (lf 13355835527)) (node (lf 15906218155) (lf 837768490630152208) (lf 15906218155) (lf 15906218155)) (node (lf 102157552558725185994768402) (lf 1135009369001033786) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986896983) (lf 1062977062656868447) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161191059) (lf 136350381572112) (lf 7969939296925250109496) (lf 14161191059)) (node (lf 134702591025331) (lf 7084369465202851627036) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733439131) (lf 1135043453861691504) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980598971) (lf 909801896486076424) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 819754099167117364) (lf 990910678834020426) (lf 10537361555)) (node (lf 35738222026797) (lf 963864884029325356) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906676933) (lf 1004413777510744084) (lf 15906676933) (lf 15906676933)) (node (lf 8657969217) (lf 8560235083095773691916) (lf 8657969217) (lf 8657969217))) (node (node (lf 12953329821) (lf 13086916686) (lf 12953329821) (lf 12953329821)) (node (lf 14430036103) (lf 9297996781644673400884) (lf 14430036103) (lf 14430036103)) (node (lf 7584211047) (lf 14765514812) (lf 7584211047) (lf 7584211047)) (node (lf 3359035) (lf 8560262109091584475156) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10403029131) (lf 3277173) (lf 7969822200036403380274) (lf 10403029131)) (node (lf 131403384971431) (lf 963875879145439248) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610181) (lf 8043744292016778559552) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440295513) (lf 6124985639985762959368) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10182981059645553156100) (lf 89620667285532) (lf 945863679390810172) (lf 10182981059645553156100)) (node (lf 135802102669491) (lf 9298023790048298139676) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 1004410478170505224) (lf 778327) (lf 778327)) (node (lf 14020102025498824900668) (lf 8560235080896750436360) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10478020867438799962124) (lf 1116999922052169780) (lf 9003074076237361938520) (lf 10478020867438799962124)) (node (lf 68723570810925) (lf 9298276000423524368428) (lf 68723570810925) (lf 68723570810925)) (node (lf 16577781959) (lf 1004413778718703654) (lf 16577781959) (lf 16577781959)) (node (lf 3244301) (lf 990883187419037716) (lf 3244301) (lf 3244301))) (node (node (lf 819750800901554310) (lf 10939662420) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638143113) (lf 98962489638964) (lf 15638143113) (lf 15638143113)) (node (lf 8255348851) (lf 120959433171012) (lf 8255348851) (lf 8255348851)) (node (lf 3195205) (lf 801731997163995174) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p35198 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x148c29286ea90a71d841b081d302ba0e2c425884d10a622a444f88550fbe1e5c3fb886702fa461c14880ed061e0ba28d6c5832359496e079817ca4b3155c2bc922083f71cf439c81fb0501495e25a850aa4ab1d9438852538bc60e3c05a826c87431d4c1c481db06f20e82928c5e30b8a17da927c755073d493627d875d0a19492e2a5802f0ee9471e2a591c6a493153c2d08075243e089c923d1cd0f51491691087630e95490e1dc850507c1490635086b10e9548fe03d82268f9322543e4523d842a082c807414f8aa6153c8a8414b829606dc0a7523b81d211c217bc38d05ed47d61c491f4a47300c41e252378772017c1f0420383c6019413c8202a46b0bec8d652338fde48c645487bca45f13ec286817b245b2134915c89f0f2d48a60f09227823a05328f9c65d23e548962fc9223a3a2207a910c6db0db214fa90dc1e3040546b60f191aca42b0e441d5520b8ab21aac2cc4ac58dba13cc3884a5995660a0c5624a4994b20a0c52452098bc617e2902c5e303e609ba901c4fb03b647d428691ff8fee47e642a8852a3ef0e3418b91f583b60e8a8f9c38d03e6178c13781ad05f147b602280d900553e9608d81e106560532433c6d502ba0d1240ac50307261ba43a5477b8c3a03a415b419d8c1a14fc33586508337066c0da819c8a83147c8fc85c88a3b15c402983d880e7150403990eb0aae43b42ac90ef0ab6433401e851d217e1dd616b825703dd147685f87af0ef620143d5877510ce01cc875855b219a0ebc01e855921de155c87685410dea095c1e485c90a3a167c86e47b3a40643ba039c0730d83086476846bd8d821cbc35e476da41a1eaa28ec48508f23e9487490df01be47b2039c07323ea4332039d0e900e6106c86e442190121ff2039c42123ee43bc3d9860121be147428d807300421504293852523e61ff43b68815081e132423751ed8a4e149423c91fe8f674814876855f219a0ebc2108073004200648fb90ef0a82149c2908dc523e61ff43b6881510b21ecc7a280830102437482985a50a3e103c2b584c9202215a486b83e10a52149c2928521040a11bc8f447b38a8247dc87784210abe43348f988050ef61ebc90a80192416437490487fd0eda1ecc03980190a52148412585a5041a089c8f69010a41737046e2808d0116021c829824b23d647bc7d251f3875e0f1401b8f4500fe47ca902c5bb23ee161c8fa8562a3f3219444a8858a3db099c1014421a40e47dc877920b0a52486c8f690cd240a3e9401c855f21da150429091f90406414c13385a1049a07bc3d4876d0f66089c03d90e908424372902d20b0a5214846e08dc5041a404410182772409487e01a825903dd48762cf85c6a43714a429382d9058e3e9483f804101ba00aa8f6c03d075e482c8fb90ef243600fc0208f451f4a47b4402877b0f5e47ac1259208a43700f490591f721de150429485270056486c402877b0f5e482401e90bf05ae09240f7521b875e47b41e48fa508f2037c86f52198b42094c2e3521783ba052290ac55f007a4332909c0ad030a062c0e75211878a1724907c801241b2214433520b80b2481e1069010a3ef15042b090cd075e00f48fb87af0ef620141e251f7a3ee1584866803d0a8214a42908dc11b8a481c0f7820d043240447688059040609dc9028fa505aa42fa8fdd1fb0f654816294852700824812903c55d240e43b2904d1f920a5481e12b90bea3f314a4290820d23f147de2b090cd007a0ebc2a083c50aba43b48fb8073003214a429087fd0eda1ecc1069011040609c4133886320a54816015813301b1480e16b90bea40319e40938308a3e301fc8f851ffa1be136c23751fd902a47ee44a87fca3f340441388202a3ef093412c905301023d128fac42b21d147ce1d791ed1f4a37046e283c5006e00c47a28ed123e301f48f7c1330252073a8f6c551007612141e451eb8aa60b640f751e98cf2049c25351e783aa06cc285879f1152212a07ec0fd0f231eb44368790a3cb02748f1c815112a1df28f0c6990d461d2a8efc6dd09d1477604080aca3b71a7c357874aa3b304d409581cea3af167c2e451d58a7e17b4307874a8e2b0204138824081b3036c06c81ce8e271c4c3968714a343079c17091a09023212440851d38e5617e445391d1915221ba8e7c895102920263b68808a39b22543d951cb8042043a8e4c00310c71684113482f823a073a3bbc777105d1dc63b88862a38f1bd42e447cd8eee1f32405c771101520b640c88851059471620691c3903a1ee28e0c5c9102a225443251bf8ea217e28dec0dd021d20763bd881c8f971f2c3dac8850f6946ee06f810ea37303348dbc8510f1721dc3c551b58242049401551b38246047c01551b18232045c01551af816a032a8d6c065040946ae3ef88a9113546a61c483a0a34f021413982448cab0b7406e82b68c9f1954292864ea34b0c741908313184d468e54c8a9509662a4a8d0c0dd0c260ada8cfc1b7037e06628cec1dd023605328cdc7350e66061c0c681cea33306e40e08198a3270b5c87a5191a32646648c84f399e720b1c7aa519985a20afc84951978e6a1cb41188358a3270b2c8c951958e6a1cb40b18356a32346448c9c2d7058242128c8d079058e431a8c7c05d00c2073a8c6c7330e5a05bc274518b808a043a8c4c4731fa939ae0178039006a39aa8c3c1db073d) (ReplayFast.packedGroup 6 0x13f426944d789fa135a224c5010891134627e84d08f431fec3d047f98ff61fe23f3c7fb0fcd1f763fd87dc8f8f1fec3e3478f8ff61e3a0d9c85503651e6e42a879a904b215441247ed90aa211a3c6c8550f191ec63f687b08f071fb43c147d18fda1f42006c84900191e06424878090632124418487590ee21d2411c87710451f0e43b87c2906b223441a47d3911a1f4a41cc88d107121b644f889c908b227c4224833913e20ca3f0c89f0fc12176454885c8ef322a43bc48439152210a40fc8a9103d1f7e45487de8fab22a43ea466790da199a43fc86d10fd210643688408fd721b43f546d7910a1b5a40cc88510311dfe442877e907f225c41f4859912a21623b5c8950ed520a644a88288e5722b4395488791621caa430c8af0e55217e455872a90bb229c39546d791321b5a333c8870ccd147e42e851e90b7216c28f485990b2147a3d3c8610a3d1e9642f851e83671e940d947a38f4606ca3d0c7a703651e7e3d081b28ef31e7c0d9400d8ef200323b9c77300191dbe3b7800c8ed71dac006479783aa13ec286884d113e1e5c0ab817d113a1b2c37d884b11521f7c16483448eeb152c3ba434987160d221a2c38b06890d1e1c5834689b313f426c44d589fa135224dc4ff0935127e27f849e893b13fc24e44478a02111a222c5010889112e280844a88170ecc205440f8766103a204c3b30811141e27d85068a1313ec284518989024622985c1e52615142e0ed850aa5cf0e4c97351df8a06477a1d5c39107554a9e0f192a6a4e3141493852bb83ca4aea94ac39325294ab61de92aca6430cc494652358b0648d298fc1d924994c0e3b091f4a4d3169493441fb817a07ea91dc61d2475487e2a7921e90cf0e2c433451d87621472140c397050108f60f2823c84830794120423f83ca08fa272c50309c9105e1dd84168cab079c32a4307872a0c1a185c39506150c361ca830c88d30ef4234435b87260d6a1aac39306a90d4e1c98352840b078c102420183c60802103c1e3040d090e0f28242a34f07948d342b383ce0aca15bc1e7056d11c61de847088d70ef423541ff83c607fa255c505095512a628284a8894f14142534305872a0c12184c39506110aee0f382ba856b079c15a42b983ce0ae2122c1e504890f861dc83e088df0ef423744a38a0a128a252c505094913b628184ec89d3140c27444e78a06139a275c50309d54be61dc9302a5ef0cbc97c52b789864bda952c3bd25494a0e0f292828a7b14f495b51e98a0a47a23bdc1e70ef548061ca9200a63b46b410285790801080e2c182029efb3df47c2903f090240ca98dc03b078d4c6693183c6a62f10d40cd53158a5a1932989c11d258e051a41dc85510751f5e44687d6a62308ac1a9530f82c6064a986c63711030f1c4028880a58b03449665029a0524b12985c273010a0902984c79311014c1e02e92ff24354c1602c806508014c0e032858307c14c060f386df0db20aea97fc0bd017600aa1e3c3af078d4bf6297801f24354be61ca866f02360c22285c4fb0ec2142a8cbc16b232d3f0e97c8475090611fc7e152fb86c24afa97cd2f908fa11e47e252f99fa6121489b446d877a11b27bed2f9205612147be52f9890611fc7bb5029a5f23dec2429028a5f311f423c8f76a5ef047496452f583a60d84979c15702f94bc623e9138a5df121423e913aa5db1d6427f92e9089e210c42288a9113e212c41b92570342127a975c1d510ae05f43cec7fb0f394afe0ed92bea5d3057436a844f09a94b9e36f8354a5cb12d42588c808a1f13ec28752e3872a046c18252e183aa4b7e27d875924ae1a3496ec84f1117223444552db89f607542854e8f9d1e31e296ccee71cf205dc7484e8f9906113c6454e779dca3a3c0bb8e76a5af15e42cc52d584e208fa969cfcd228e11dc89f52d19fce452c23d916ea59f1cbc39b870aa59b0ebc01d80fb24c60f1a236c61d08d94b2e0b0809f03254b26282867507ba12a2963c505235a4a9c33a84a8a58b3e1481c847b20654b0e6b88e4308f63832960cfbf223211ec883446d81d211b295fc4fb0ec2142c8ff91a8a57b056422784d2a5770eec2db853ea5374a6c5a9836116894ae60228f7f84ba4772793cf7f1e4e05dc81052b78a5e007c102435787260d5a95ac1b5037e0512959c5a100ea147c11388610f771fb43dd52b1a53a4abe0ee81bf032d4ab606f846ea5570aec0158237255305ac1ac52a780b20812952c5030a0a11a2951c5810afa1d2a950c22b06a94a7e23b847b1ddd4a760ee8144a5370dac1bb8c44a5332c3c629836118f54a5e1de80df08d94a5636f835687571d941d55293877a11b2948c11b06154a3e0f1857904014a361c881e107554a2e05a838d0bc61d7490291d18bf21ef68e887bca51302d4137435987260d62943c3930dbe0d62942c16303314a0e2db808d04854a063a7862d0df549fe2f585e90a7d49f624784ba87870ebc1e1527b80ea08a2933c25324cd49e61f08400a4ef47343be52758e6e1cb435f52738ea21bea938c11d094d47161d985a5238a49a2937c037079149b60da81bf028d49ae1c9860f0c260d52934c07b04510f262a683c8a4cf15342d083af00ea00dc11491fb079120164248804a4cb06d40df814c8f231e4407d479390921e4a931c8070f2b1fb43ca52619dfa3c2c23c8ef0a4bf14ac29686eaa4bb)) (q (ReplayFast.packedGroup 6 0x502604b92dea80f0ae4184540582d2073aa01c79b02f9500603480caa7ff4cf40654c598d961b2462c53fda70605fa9fdc79b0fc94e160ab86cb270a05fa9a4c5c526914fe602291dca7ef011405653af82b2135240ec44b089215a440e840ea31b05bc9d7918ca7eb00343dc415381de054a9f9c73d0e214fc60cf84d4a7df1b9c119835880af010402b802aa7db44847db848522014fae994850ea7d302e410e93cca7cf3b941059020a7cb046c0a453e38a4614cc3284bf784622fda9f0c21d06b14f7e2ac8650a7bb07740cc53c9908a21329ddd1a902fe1e6c3fb4c1d816e032260cd3a1078d30562f080b725bd303e0fb8bf7855600aa5eec22b250d0d1e0ab8346979f057c0b0802a868f0dbc1a34b2f8c224a5a3d1c78b0f452b6e43785f694db058c943497d92fa30545978c19051e29b498f885110ea1e2c42588430eba076456d8bcf0b76171460e876509ea2b143888713181e1b0c36c86df17ba057426b840317ee02449dd4bf7887e2fb62b08650979f17dc2f08bf69713178c05a884b10a248c43c5887524a64f24064497d982a30644be8c1d17120a0c5f6875d15b602ac2eb84f50e26066c8cf826504e208ac456830f062e2f3c080830b060a183415c53bf8e5e1cdc3884b899712305460c875d27b229b24bfc0ab0bae4a140cc871102c21b6c122826492fb305460c875d14da076456d80ab27ba0a0c5f6897d26460d8c5ee81dd250925f61418bed072e2b6c0558a6d03b225fc4be8431115a4c8c18b8363179e2f740ee811b02c622ac115819301ba4efc1ac92ff0e76073a9eecc1914da2e249edc75d27b307649ebd3b3263d4f5636f8710a7a71d541b19388a7a319c43a553cf8bce112230bc6170e954f362f3826ca797077c94253c984a617da9e3c417087d207640e87a4a78b00dc04e53bd8b6a09129bbc37b26ed4ee699e80c88cc70dbc33153b1816a032256dcadb14da30549dc8c1d12fe25f460c875d277a2fb4147828d2762175c1b08bdd04564a1c0df81c102ce05ac456830f062e2f3c9df802b278707dc18593c18e7e0a029dfc0a904c94ef660c8a6d0eba0744286885127661e2c5c48283165e025c9ddc0c9016e2fda9dcc1d10ea64ed460c939127662fb45c48283165e4ede1c1935ca76b1d4c28653b390a221d43c5884b246202d42f19209113a084c065539186f64e429d8ca6d182a074499143478d960d1a9d7c77b06ad20be282882ea75b46a49d5c6fd275321b43f853a7820e040401553a583b64c8a9d1d34b0bed4e1e3af9386a7431ec4403539fa36e143a9ced2310f094e6e0e38144a73308bc2dc5397a3660c2a9cac30f02894e4e05c844aa723074c991538f8dd213b20a9c15302f94d760ea8097263e4d7442881a90f160322331c6cb02ae0e2c3a981d509f6212c42687df245621b41a3834502fa05fc37e86fb24ae01d42d0860301a2171c43291cd0f922164113829b0cc6179442e538d82360c229abc5e126ad4e2e05a9389a3524d840645387a6d64d342fb53858dfa4e0e3ce88a4a703057436a8346a66705fc99980c8a6ff06e40e38146a6fb15e49bdc05924354cae995850ca6f315e490d53778eaa46a29bac16509d54dce2f08448a6e3056436484d6a6df02dc2f080cb043217e29b6c54f26cf096490f876d0b914d760ea935ca6931d449b3931e843f1b2c45785e3043e21bc91887df269209b238dc16f0dd213aa2fdc73f095117d62fd871b0be94dae0e99368a6cf2134428886d10ea4d9a9b4c75f23514d9e37e87210bed4d9610f826ca6c7032c9b0c78d0fed4d7e3b091a8a6bb4c7c9add22d02fd4c8e3b09322a6b3052c08d8338a6af02dc22453558f16032a9a9c8750bf14d460ab817ea69f1b74275534d8ff221ea9a5d33f0a1d4d260d48346a68f05643649345889e13529a1c5e10bf14d06286933fa3f221e299ec81f0f094cee2f3826ea67315e4953533781964cd696a85f8a6671e2c3cc53318eee200a997c6c909a94cb60e3814ca6571bf4994c86d10994c9e98f9325a36e032a991d1a90fee4c768fc850ca6270f14988c8050f494c1e3dd87a680af015402b81cea5db00343d252e98aae16628dcd1b9263d4b860d98860a5bf03242fb92d58f1e21ea969c55126194b1e2ab92d6a57b02dc06552ab8ea6143a950c7e710ad4a4610e8346a51303a430e82b8a4b3003c00d810ea4af1bec2a586fca4a3079c9555213808a484a8f3c4fb23cd48461d79210a49f078c98e524983c64c4a91fc65b25d948e625a92dea45f0e54948520383aa48ba8f9c31b23e547de0f19306a3d712d497051c583c64b1a8d7cfc325a5461e27e92bc91631d6492b48af8ea24942456c389240522ae1c99310915313f497448a780f6471244fc1e325a922761c7928891330e5c950489783c6496244ac389249d0f261d783c8911b09649244885875e48e243bc5a5247d215601c91ea90931d848fb471583ca1c521d1c389074509b61c7826c88230ecc208484783ae46ba286c4fb0a190f4e1d883d287b30ec41ec42f9871a0be2137c38f04dd09a61c78268881b0ecc20642f5871a0bd2135c38f04d51fee1c49186873f0e241cf439d87120e721cdc38907350f161d783c487830ebc1e04461876a11821eac3b107a90f5e1d883d687b70ec41ed445d876a1172231c3b508c5117e1da845e89a7) (q (ReplayFast.packedGroup 6 0x27d62158e548133026420d8e2e8133140c2828cb5196e32744fa84071972178421884331cc2351c9378037100e1e0c551875d01322d660ea8a670a192a7e63993a5196d20fe93180f68fff20fc3ff4a4981a618049764a3d890a11ec732952f1c7d1f065248505147a32ac1878b5919060cc419583370506301c6198cd71bce2edc54f865d03e602d42f3826f0f821f5c16082f496b314146688a8b8ec222b251ec30f0a0a28f45ac875d1706319c8fa87f723f24c7c5454b838eba28f418785050bc217e443d87f926062a8c53f4b59947a0c3c2828ca919022a7459ac75f0bc2075c52cd353074528f6671850506560cdc1418b35147a32a46188cd3176a2a7405b92050eae474251ec283166a0cdc195873b0e66141452c85d70e1a495430f84f5154628f259ac5050bc617845d14a3d94e62a8451e8a930cba47aa551c75d263e299e99f85f894b3379c141833706560cc41238505037a071452c80ab032604f4a988e4b0c9e38fc732847515262cd45d54a598a0a296459a8a6715460e0451e4a5994b22e0c1c08bb8966b07643ae850525164ecc9da8c348ee71dfc3b94a49861e1414a9c8b6d16d62d643ae85e10bf221cc43c886f10f61f5c8fc92310ff24c0c5a6832b066e2cd45b791f3263e2922a9cd5391cc2095c6f3553d84b6379aa9cc4352a72351aa9dc75f073954e612a8de6a6a74d4c3fa53a9a7521beaa9bc4732a6b54c469d55338b5a1762a98c5050a0654b2a97c611254954b606f846aaa570ef491d55299a6a4be469046ff8ea61bfaa93c6e902de0d629d6c7550d924eb2a6cc59f0a9a5362a92c4fb0c5622c496e8690aa47515494955218676090aa8fc5792a0d54761258eb481fb095407e551b85ae09540f755198dba1392a24c2712891545e296820481fb0b540bb80fd03dd164e3418592aa2b14ac90d551384e2486aa88c2571ea9026e03b809aaa1f050409881ceaa1b0594276550b83ba064aa84c0770b3e1032a4cc0d3293149ee2d0825324f5541e17d8204aa0b1b7c386550385f60adaa80c79501f51e463c8921ea9ff047425254fd8e6e1cbc324870ca8bb19e4a2e54fb80ea092c114924729f300f40f74e75806a00bc73a54f7846205ac1a954f381ae0b0414e94f303dd1ede01c833d01a208a43db91cd0f9a1ea414e851503dd5116170944489b7136c95654f5807a0f0aa79c7c90f514eee0e993baa9e31c24a77c55d0ca553b606880f4a9d7002c14e54e98b421722a73c7af0f2603d2a72c3631649224e3fc8892a9c70a743e887a6a9c31bb490854df8a465376299864aa7a7075c9e954db86de30f2a6cc3c7241e171aa6bc3c726621182a69c6112525523e2998244902320443d2548ba3f60f12962c0dd05753796a4587bd113930be18b8c2e9b571574384864a99f312149624cef857a33bc160948f1bca086467c4cefa9a636ac10c948f19dd53561c98395072e07fc00d82bb0a5a0802a69c393072a0e5c15a82b30a5a006c10354d180ea026aa67c5b7011a0912a66c5a110b1532e2d2840ca977151416494ba8edf202c3b754bb8c0652eaa64c60b10b1531e2a781ef0eda475aa62c8050789306660c81eea98715a41e954c180f6169420754bf80ee0272a5ec36106f63152a5dc683090618daa5cc6110c9552de01c80faa96b03a430e82baa94b1f1c443549b87260e5ca5253098c060344a4d831901f64c2431b54b38c260ad2a58c36117bd52be03a809ca95b0cf42d0927aa95706448c554a995a22b3c1b18adca94f1a0c4be54a5810208f2a51c569009a0f62a50c60b01ae1182a4fc1ef0c6e21fc3d6549d89ea1c42a4dc29b0f9e52663c980faa92f180c31b4285872e0e441425495862e2f8aa49c39707220a32a48c6112559523e1ca8397291b01640ff548b8bc617daa44c3751129521e1c586cb10b950ae0dc81c1285552163af938983ae4e22a41c4650955185e30d8616a9031974149831505e951fe36586fca803161ca008400a79f02e49e7547d823a051aa3dc1a90195506e364875303aa4ed41c0941aa85b076405b942d0a1d51e60b786e909d150763a9941ca6c34d841d1547782ae51d63658344a8e7175c38854718cee0c32a37c1d9183951b60ec850ea8d7199408a82f8a8d31f5c3f154678f621e9aa32c61f05d94ca699486fea70b0dbc9c245f3909e214444588750d2a1c942f947dd8fba215aa31d1b300560a8c18454618bc217da8f6c08103ca47b2a2fc1d502b24d6e9ad850ea68716449a1545d824e12aaa2dc6c92655516632d8690a8af057c0c9545581ce038c0e7545383324a140b08242a8a30e4c0b181cea89f058c1ac540f822a503aa26c2bd284a4642a25c7e10fe151262d68240a6bf076c9af544782c64a52a22c6130ca12b6e42e8adaa7b31d449ec544383a251063ae93d6a87f02dc0e8943da76a50ee8db80c8a873058c5ee543784560d6260ac75d03b230528c6c72d23191e8e3d180c8a86b00fc056543383aa4ed2a18c6c90df94fee9fd817ca85f047c182542d8892208e4118850a85702ac0c954298526219aa13c2930689509606e82b2a847049c2545421a4e64ca498f541f823a12a2a0ec50f28374ca437d541985ee505e3ee8886a82b02dc05a8ba6a6571d4c9955413877a0eec273541182c6065aa07c66505ed503620a816d09d5502e3a881d10b8a) (ReplayFast.packedGroup 6 0x36c4067801b0a5a17f416287cf05360bc410247cfa98a1f3a6c8c01b2a2d35f621583ef1afa54bc72e84831c8d35f671d84771c8d2da638684f693eb072c0de81468a331464a5347b785f60ce228cc3eb1ba60fac28c852b16d2364c2a4852d07ca161c1f98df10f6e00f470f8257078a201c3d881ef05aa27d2675c3fb02912da628c852d0b0e15246dc47b79a3e38441d98d7d0a0a140c13192630e2a00e467582d51b2209242d2807b03de1edc3d487af1b3e21643c98ba301f638d4228845516d136e631a8ceb05aa00e412a81771a03539c0f74ceb8a0a140c06780d308e238d24fac5871a0a085c09c8db88a3314646cf8e1b1a0114664fa8d7d00b2072c3a082910a320c24102456b8f92216414e859b2a4114664fa8519058a152406883fb07e6385c6f88481259914662c3939e87cb15942b5856907ca086467589f50a3237ac6cf45198aca15ac2b4821919d627d428c8e1b93ea386a6f5c2c11ba5375e17d82b70036541a6cfc505237114666dc83e50ad20b2c6e943e58ad215ac6f583e51c2e050ca5343e58ad215ac9868d9f1c460f9428c8e6087cb15a42b585871bd60f946828139294d0f962b4856b1b3e388c2568dd71bd6159407681cb037a051c19383e51c49386e6be80592a0d146634185110a3247426cfc5690ad6367ca978e349b3f386c9868d9f0ad615a4a53c21919d5367e6f585690ad614642b2858707ca35f495380592a0e0bc46cf80d705361f3c3c994b7273f04e46824e1b9cc24c346f585690ad614442b285871c3612b49cf80d325994e7e28286351a0a364c171819112da462c09c801b24f14c362b4856b261a388ca97939f1c6a11cc730530d8ad215ac2c3847509064c3471a539f8ad215ac2c3952f1c6a11dc31a8e1b0872364a986d5311a09474601e930ca373367c97c8d729c6b14146c092f91c2538969538d7c9bd715ac2b48d01842e36e2675c5051a024be46754dd78c3e15a42b587330e82161c35b94a71c2d36e62828db925f235d26c9c5052a51362e106821919d535b604082409abf357c15f82cb1b31357e6d982c11b29353e01e83c49a3f140c04184169a0b18d468f84331ac933b60ec91b899a7150ca664c318c62332a31ac09919a618d46b68c310432345a618c2170272372a31ac6351862106c6b24ce3900e1e0ca684c3199da18d46188cd31a0a00d404c85491a9e05cca578783100e086410b83c50832338a6a7c63519a633b46a7841b1bc5353e2d08c311a0a02642a480910e761ccc0e2826506b2106420d87111abe353c70085c907020dbca7d4d5f806a52bc5558abd0f020da43d7921e9a9f219443591cd0f6249ec1b3921e99db18d461880991a9e30c410b8d8b043204e46764d0584b2092c6c94cd3883a18d2668c25505ae351a31accd319a2357c9318deb273e18d42cf8077006a02642a195311a0a085c1068dd701321ccc282874102761adc09c8dcd23ca37146de8d7508ea4be465d848f1b71375e10c8d1b0eea33ea669ccd11abe498c6f5939f0132150c01a863500ee167c6698d058a061ebc3d5878129f1334e04c939f0c6a167c01a8219243e085c10682bd0856338c6828cf519f633ac1608cd319e1341604c85430e661d0409d81390d7e53843274ce399fe04e46db4635806a02649cf86351a0a338c90f4d05813254c471287af100a375c6828e35085637d271ac3b524de11cc09d8e289baf1ebc4028543085622146fa4635813238d46eb95311c4a18042a186f50eea0b5c3d6887f0c7218d423a868523a153e6906809d0b924f360b98bb4a73f00d49cf8d17043202629cfc0990272372ca988e410276393434583f307d6382470f8547078a11cc401884124f937ae931825904aa37aa931c43119a1490e2d6824299c7085c1068ce29c5f0b5c71751f383b61d848f5c3a323fe142a6afccd11abe47aa22dc76b08b621626afccd11abe026404881bd038a140c2a38037078a10c46b691f30dda47d60c984f6a3e72004906854723ae096c6aa51eb885635628f2d1e50d0a1a0c6e251e59ca21a2c6e651d19b7604f47144e65816e07649cf80ca9cc314142b585691af64be46f84e55aa6237e270bc5051b064be470b4e4b82721002711c5051b124be47114e3f81ba0ae2717c2c71b31386e282856b0ad2361497c8e1a99a302646688d649c0b050c6db4de7806e02743c18807078937263ae84ad2745368699f85f69ad308646834d478a9200d40f74d138c26037417082b899a3085c10c8cd099c7375c1608d7f1b763684669c2fb2341334668781391b8d30d62aa94f8947b4b7434a479f90721e7a1e4d1fd0791026604c8e5493eb016c921409999a230d471789f51c0a167c04c85030866351c03b803719a613dc0b98ce3147a35a4a988e3f1bce113c12d91e5081d338e2818cd309ee05cc4fa8e050866351c01b8c351c5e01dc66883c9100e1e0ca9e809c99a710cc6a386ed13ea381401b8c351c5e01dc668854d0b3e16ec04c873b0e66379c386825b2a5e172471f886510d2473c402840f089e0f22668ce6108623952655d501100d30d620d8e549863140c5dcc08d0b6e105a5dbc61305712ed637684f6975700640564ba38a0a140ca954b838c26194a3e0c0b92799026672a842b1c0a026451e8d692a6238fc2398e4b0f82372409d82151a25026672a80991c0a)))) (q (q (ReplayFast.packedGroup 6 0x1d7428355018dea43d2a3bd4770f511bbe377885ca9f70dcc42d43db8ae20f6aa7cc16f02ce11baa79c12706154ff6017803d1d5903168db80c4912b04249fb419f83a60dec44a418382b24ff4a1841818302067c0c154e785b2121460c47978ea61e5aa70c31b1849535e0308204a9a305bc1ad54cd80ca486a618c62d1861532632e8e22a98b3f246e98fea9757003c5d554ad81ba0ada42dc50b23fe1fea36bc6d710b5529e5948b670c5a2d92a4ac0210159520e32e8694a8ef034c3b54b47a5ba143a13fc27f0bd92cf659e837506ba2d1a59ecb3d06d22d52a2fc6330c622dfaa11c59f242101460688050a80b006412053b18a4a148417d950700360aea9cfc60b29e51e4601a8790a61354bca9142d385a64c22607c1e7181d4ace12992b2a423153490851d18ce247421cdc1d707354e2e01b83c49c471d3c7114de58bc6379210fc36d043d4dde0eb938aa47f12cc91f479786d21e5a702c5731c0936ee0ec8dba9833155460c531b8a8e4c6a991c037078d4c862a691d6a61b0944a5652c383ae4ec2952c1d9264522c627d88b0a40b0e3c9024d4f8aaa353a431c25310c549be1bb936a9ceb00f473a52638ce2520a91dc36f28ed276e0e99376934b0ebc937471584ba1c523fdc7610ff5244e3b2932091fb23f44d289b906c2244a4d2c36306f623e247ec9a513b60dbc47e52338a8e2212431c07510c5480e2a883c6a3a314ec29c91b500560f7c25451b981b2043a730c679284538d62b985750e9538a630982df0ca138962bc95129c4712d4a924e1b8cba0bda70bc22b2a4d38462868823089538162d385570a7d37d6278846e9be31d1c39f8505024a12a46f5c05f039d377616a82c11f2d0e6e1cd92331139374e2428fe49ba3185c15c40fd896603f26e5c35d06c22b5a6dec29305b536ee05a943b263d36e62e287510bed368e05b85e10895364e309864a983300f460c4d818102090a6bec7630d6d34a628194049a3f1b7c1508357037e0c12539c1df242922b62f08aa28f9f0cd40a4468988ee120c24087cf1c19166e0ac829a87eb12bc45493c90a110a6e0ea817e81fb1d64a2c40518c060a6a027c3f5009e01442158e4680a3013ca978051085638ea028c051009e161c07e80ed0c6a10ac6a140fd8a32013c247842b0b0e34143e680510a0a06f40e28d43032a2c1c0bb8de280a310bc027c3f50a320ec41f2858701fa151c02786351a0a498ca9880510d1234fc7268e371b4a00f430593130b36167c68f8e288d1301442c3804f1a0a54c431a80fd0a8e14643448d251a7654dc30580d7091e00f4a6b468980a2161c0278d052a620fd428c926301fa151c1d883cf07ca100420f803d078a1ff409c82171b7a36ec6ca8dcb0b3e5322266c48f2941132e39d81c506ad01462c3804f1a0a18d426591a105f6014410b8d2880a314641fa80fd0b0e013c31a92631a0a132c8d082fb2a6201442a383e50a0a107c10b8dbd1b9636ec01e848f08e6167c1e387fd100620248e7884107b249f425c80070d12103c2668dc7240606445834051842e3712027c04f00a103de16f82b680a31f3407e854707ea014407b8da480a303f43e683f50a8e2e8c71b80d3259a0b546ee404f8996360403480fd0f9a0fd428c854700760f1c4018841100e1e543fe880901da013c24780511afa54bc6d180f781a20b149664051839606f40a4404f8f9a03b428c83e507b212ec25c800900a2013c344867f0d1603dc0ea81cb0a0a06f4456850d109e21443eb878b05f2032c5398a7f1b070cac0a44d8181da0fd44fa40fd81fa1f3ea978df881fb1f3c3e680d30a9200e407e8d319a6210cc70047cf8b0e34146c981390f9d03f607e8dd09aeb184c3264d21898e19421fac21707ea161c682813d1a410fd66ba82170f9a36046ba821907ea10bc67f43f587ea38126c0c549043200e4a978d8107ea37e46e88d3101a603f26c0cd0701a633ec07e8ce69aeb085c6ba952f043236f40a18d069af71d64a2f4d758b0e35d409e8d050076151c3e683c7100e1e5410c8d7a9afb0b7c6be4d7f858a0b546cc4d7d8e76071430982fb056e0ad400d8d7c9af7050c09e8d0501a652dc16a8cfa9aeb085c690c21907f633d264ec2d5059e36ca549c08104e208f2265c4cb1b06161c5498d05027a085c6ba4a938996360c3e68a93193a35ec2a392cd059e35d40a18d8a99c352545e44c9d89960fbc6c14a938a0a140c06980d11b0254ac6b944f980020f1a265c4cb1a4210cc6c244cb9b7235ec2a385190b0e374c6bf8ce107ca141427c85030c6a00cc1e287cd0ffa200c404882910fe132c6c083bd247654bc6b994bb1b11132e069848f196e32d464e83d908c213342658443088201443028a93197207643ae92e09b7336e42178d209b7312b40e581bd0b0e18d40768db89ba7106c6c24db987e6051a6cfc8551b1f491c43b4d7d83fe35a613883588f9b1f346be8d8f1ad2364e10c8cfe9ad354bc23d8d689b1f1f34a978d8f090211ec71b8143042e36f26c7c7cd2a5e35f46fc84771bfa050c3e7c2171b6d1f362a48d7d0a320ec41f285050a061f3c6bd8e0d05b211f46fc83bd247611ac9528d9d019e008400d852d0bfa14cc20b8df5043233fc95382f124360a6c3e6851f04e216946c747cf807215246be80ed0a0a140c24292c31b120ef491d846b254a) (ReplayFast.packedGroup 6 0x19cc38c53758dba4dd2a79c67929e553362c194cca4c70484931445b876a116a4bfc4f512fd49e6af19278ab3f578cacf55ffabfe545a903d20721d559ae10b8209207959a6104902aaccf15ec29f53a1a742487a671cce3078940661069018a027404c10690f09ea73d4c797c25704b20934797566581120d2c0728170acc70834b2b5661825e073ab2fc5730bd959768d78fc3090211cc7ed501fa23a083480f565b8b223312b2cc0592c41595e8b9847b1fd5595623c8485041a3f5ab29cf77041a4bbc8a75651a2560834813564fa0360834882564da29e08348194f779eee08347e44f239e4608347ae564ba3060834821502da05a08348a4463b8aa200ec24288810c754b6673b82192c2e4b6479481772c6b082c7c05513ac6a0c5c1918c369b431d746d095129d3f3a7c10c820b2081592605c92048afb15f41005647a03e082c7715645a01a082c76453078b4a4c1c43b53418eba4d042fb534da69a57d2b21c2a125cd5906215840084ff15f413f4ea3ac8208541048ea2ac833b5c1059016ac7f3d241259058ac7b3c141068e9cac1f0964b07563bac7641141058f0cac7708641068ea2abe31644af85639841640f2b1bd34d26d158d6649831b18454d369a695f2a99701eca65563388ee45bab18c48308ea3f52b17c4831d0d58b6af48b50ac573d34125905c9cdf09247374e9f9d3e08347844f2984163ca2b14c21504164062b13d62504963a52b12ce6d041a39e27d1cf9f1f5a11e47d14b3386460c6c59952cd81a611ec9665185986a4e846a74ed585de0bec1764ea18a92461274bd0151d2e085c1048ea09d2f3a5c76a5015842a08641059014ac4715242a78555229958862be921aac3f15f413c921a9d2f083474b561dac3a121423d90e6ac3b435423e90caac37586c7438e8b08f23a4ab0dd61b090a11ec780561b9dee11f477656198c0618e274aceb3041a3a52b0bd6171dce083474c561784160864811561585c6051a14dc1d505354046768820b202157ee1b095faac27009c0f392e702e1584610c820b1ff1583e1268e6eaa3b547473d560da3620532b05c47308fe3c02b04c249223d581e01d848525a556fe30e95beac0b00e47434ea9849a3aa2b01c3191515580639c87310e2157fe3ae8a66a6a71d7c9a9936aabfb130c91355fb82ae4eea831c2591ea13d4e7a9824b20c557e6a2a846aabd357a455c835f15d957de7ea84791f8d57d63af83a285eb197417a55f38ebe17daaf8d513267f4cfc2fa55ef8eba4e8aaf6c6450d7157ae9a69368abd30ddc1b08b42abcf561c8bb55e58cb6126aaf1c3b9076e1002af0d5e106c60dec57555e198be0d8458d55df8456513a37ec6cb02ae1bf29c1c6c9275d1bf69c186fca54350cc9508346abbb57741b1837b15dd577658f836118c536f63e98dbcaa8f0544aa355db8eb22d1e2598b4701f95766ae68a888e8f06fc0e3808f23611d163a387450b620914ad98085039d386e70d95d7834e0d12aeac62b096a5072ae9ca8907022982ae1c3752b8551ce39c873109ea51caae6d5cd14720dbc53a55d186ce0da457f4a3786e60d7451b55cf816e02d45d255cd86c60dec51b559daafa567432855cb91265162ae4cf9d058a41e2ae3c1db0a1d57162eb9254ab870da462155c18ba614fa062c0c50a1956fe074846eab7b042494e55bb82120bbaac4c2a12b120d5a1edc05307b556e63a98e10ab6f56dc1ba837b146956de520837314dd56d61b38c448c83190415282e6ab670224ad155b1807a00e47e255af95f231041b78c94ab5b0d8462555ab8ca21c2aad4cbe517a62f9c4548be2ab4f184c15b5599ab322fac621836715f556963ac875b192130ce32d865d1865568e2d88244ab3b1484ace55a199322bec1b78c4295e30d741b9837515e1567e93c857b0801567629185ecab370dcc1ae8aeeab33565c56c836117b5565e1b9835d15d956561b983751639564e03f807d039d56462d88240ab1f4cfca89558d8986507aabfd1b12afe00aa8f3c4b3022a479aac5c2a1252a56260df8308ab0f1a148bd51e782b2479aac2c1f328d5560e41287f6ab030374a55557f8206051238cc3270e3153ee18f94faaafb14b429985ecaaf70ef41dc945d125155e6abc8aa706c22c8aabcc37306ba2aaaabbc309060e048c90d55498e9e0754aa4557582ae0d9c92d55738b4e1762ab8c1632adf0a841ab556d83c6079c183556b8b6235b2349d2dd0d2555261c0862d2a92143aab4c7390e621c32ab3d4870d960dbcab2c89b0df5558e2b98598aac32ae41bd8b7caabf1d3c31586909fb33f642398fcaaabb0e04556555b877a0ee4251555983ce0ef430e853eaaaf24dc49c853e925f24b4497853e8e330a949c646978daa057426a46938d2e1c64349555582ca0652aa9c62b0df5554605f81ceaa9f075451c554d89de13aaaa5c63301e61222aa4c84f109a222c43686910e3e4a0214dc29b0a11551e22684ecaa4b12a4a9284a2aa8b1b240ac95438df64e0e9c1817caa8318cc4be537589e64dd23b9c773013954fe3ac850eaa7b008400d80beaa730a8490053eb824e0c3237fd3eb0dfd54de08a849ea65350cc1c09328a5d74bac286429ba45a0a6aa0bc38d0cca505ca35552986f6216aa92c12108dd548e1509294a6a307541b59350aa4313ac27281692525545e3ae850eaa27)) (q (ReplayFast.packedGroup 6 0x1d94a8250cba19611d486a5735ae6a3f8423f8fecae6b1204242917e9103220431c514f9f92120c8a754eb9b260b92232c3b907ba048425384650a7d526623b949884530cf4a758228ae67047433684c5094d5c4e0ac9712ae630754286572f8842353a130c5ad04c23602b96c31b178d5cae0ec953eae53046ca6b5319a63203e29f5c67927d551a60f0968288b30da4149942928d2503a1dac04d076a20243b58459294538ee71d92f8ae4f5c541465725ad7211bab91c5610ca55c8616382d705b23e4ab8fd71f058a0b54849571f9f7e0b047cd571da24e121488156a78cde5a9ab8dc4b10d295c6615092f6a6d70d849b5571782ae0dbc0bf57158ece5bb2a4ec76529395c4e0ea924d27921352a54c5230a66194a572d4a915e25744572530da61a0b048e687a9243d4f4628293d0ad97185c15d567184ee486aa8dc5532a3554568cf919903ba5144b3853238aaa4c8a0d1c0412d95033613895150e29031e06381a301995a6e3ab87f30fea222c43a969b0d2906ee0dd81c9028d20ce287848b10662132b88c75502b24eea9ffc0b727fe368a26bc50d2792135a0c1c5c50305479e3ac91e6ae1f083c1098694ae1b1b7c92a570bacfa4ba2b84c5210a5a194aa02c20103fe14aca0257078ece29ca99fd33f263d36f61b48dbcade31d9cb78570582ca4dd42798ac508520662b81c4f50e255c061919302a73b07cc05a85e3113a4e7406556ff8bc65bf63ae8a6728d92e263ae8b8928d9587626e84689f4758747d156fb8a5614cc15c95769e6b092479a569183ca0992ab2d6eb05cd4eaeadf949105cd3e567ca909b058a3f328b4c5550a9243427ecc52b0a46166272ec52f0a4e166272cc5310a521662723c1e52d2138ee8f491ac9c033984a6694f29bc72f3c0c94dc7806605dc04e4da987260e5416e82b29b0b01048dc818723dd350e6a18fe1228a11ec8b44d439fb2120423b913c9a1f19149d547cd8f9a38042178d428f9b38ec6878555007a36a444288070f9a082c10a87b11b0a371c61a85792416378c72e4e3b807a36a47234d439b52350c01a8e3b1a1e391e1fe87cc9c7738ec72e85531a8600d46d487cd07e2380444288070f6230d46f1c2d71bc538ee6a180351b521f3410582151b0a371c70dc579241536a66f1825504ae350c21a8e589acb155c2ec47cd8132085c10c820d1b8e343c07f8e5d1b5235943e682d9293e1a0c0a18e469acb04e46b24da98c0618046d48ba31c751bfe3a986fe9b7b0c5414986cb0e9e18b4ab287d50fbe386a3f1cdbd0fc55be60ea941ca3ff51b48ff95f4906f211441b535b83aa4d6ab73c61124e15036277940c82db05b4b7356f7823a5bd60ee8146914b229437c45abadc616ac27556f390120f4ab78c32d14e55bbe0b786e906ad5bb619b928c914b22943fc91a89127224c34756eb8a5214ec32545ab877615742d556e9866e0a32b73c16900555b9619a814aa7571d8c19a86ba873f4eac1cf538f82de4e3ab71c6e10dca14fab70c5750ce214fab6fc50109f6327ab6ec2712999000e28084fd000516ae2d5853eadb700dcb6791fda3fa0f12208c50109fa01ec2d28410adb3492c6e756d784ce0a22b6ac257238d000e406880910321ff4205800307895b3e28084fd2d9d5b4e414883cada3140427e859f0811530e28084ff29855b3e03b840aad9b13f427f80d308bd5b2e06f802aad9301341ea56c789ea59e2b62c4df08de11ac338941ead87167c20756c18bc22d62b4bc4c52d2d4f3e05c93cea31f0e54337874a840f463c1034f9585b20b1c7ca56bf8cea12a2b5ec6170569527e2a9949ea7f7055c9fd8346ad775aec5038a2f0c622612b5dd541140a18b44b655418c565502b5cc6190c2a1d2ab5bc6710e96186425556b58af208128d5c74f0d960d1c8d586faad67183c306874aab97075c3ad95cb074550260e88383012e05fa37bc6c90ded4cee0e894089b8b02e499d4dc19b8a37040e756b18bce07cc44e51eb8ebe076c8f556af8cd619a429f55c18b9a5702b56c767066629cab52c1d72d495aae86f90ef08f24332b54c1d7016e1d7c2f09336ad4f0cbc91756a5a6c2032ab50c5952d415a8e36e86d90e6e13046be86432a4a0f74910546d8eba51b2b50c59724415a7e3b1870a8f7b16443ab80b524121ef4902569d8eae51b44278851111621d4346969b8e4a17e2b4cc63d1af95a5e33684a888cf119c276457f8afe1d2aad5c5230a6656aab4ad26d03295a4e0838101072e4bfc0e78161274d56ae36d95aaa98b595c97794c4ad23078c14053c1a7820c32b47c2791d2d5a362c890c2ad170da41ba8c3cad13075c8d456878212066a9e7c5e7279e59d41375685889e45baa52c501071e179ca52826ead07046c0a254dd8aba53742ec56818c2211a2b2bd657229d58de2f09636acff184c15d567d8a4214ac2ec567b8382065aa72cb2329ca2cc2b3cc5d70e25060e0e88383012e060ab38cd812ce2090aaebc5a90bb10bde3f987ef0fae1f7caeb82f6acef07841d55675904a1f1207fc04f013103e607f800501f159ce6008be314ca2cd45f8567181120662b37c5570a5616a4920859896b31d745ac56678772599ab36caf318760dbc6384b1d86c62c72ad7d5e12b5d578e3ae875319314e2e2a6938aa55308c4954427f8b6209faad2c7572b494e4e2f393928e33) (q (ReplayFast.packedGroup 6 0x22ec60e8da111ee2634b56899f13365de44cb4da1919a1e1c26588bb1b4223ae4808915121e17849c2828311d54e166dc887923f24c7c4854da1919a0c94b5685390a4e192cadd49398a72149c0c8864b05dd247e45d8c1d1b42247c49c533b8606081248fc283123e0cac0f48960945f0cac4cb491f8656247a49cc8bb0a72149c29a852f050617645398767267628bc49289392ef224ba99dc3b9077a28ac4bd8a1b144e266c0ec862d06425174bb64a2f8a72149c3268a2f0b8a4cec1bf896b12ea17849a8c1d9268128be4f98a232ef228ba99dc5c5269244b486282d112e936864798283121e2454475837f2692242a60ec4f511ee26de0f0832b07551e1e46684cb1b420a0c3c3493d89f614044f4478791761e1c49e85390a4e14d4297892f124a02dc0e883b7077250cc428878b126a22b42c89401098e24e23c3c8bb012e07441dd83bd183a27b451580b701921e1c91594092e2e05644db938f1429307645d809703a2307499d89f3137602dc0ab836b26654cee04b81d10ea217149c29783135130761de83bb271e22ec04b81d1183a0e0c4f980b701921e2c428931f1445307645d809726764d7450a8a2b183a166a99dca1b1446284c0c1c7510305368646684cb11763684b3b8173004a005c05685390a4e14d4297933b124a24d449788ad0b220cdc49c533b83a20eec1de8097267627b450d946f0f0e1e2c915885126a214344db9195271e0ccc50a897b06fa166a99dc097003e14bc19b832b122639748ca82051e5233b44f48a1f12ea02dc2f0859106fa418c99d4f2984323ca26d0c283119923764cb945d141522ee46c88dd11765c544704c158b7617da533c5c528fd230e461945d11a522ee45d88b7119e17842c88b58947b06d490a48bb919e14041dd83bd147a230c1c688bb11c21d6432e88dd0bc222fc425885d0d86543446a86c909ea239245fc7590a0e12cc4ec88d291775ab445f828303d222ea51eca3d2de2238251ec3b9077a517446981df119e12cc51e88bf064a0eac47288dd050617846d085c5117528f61dc83bd28ba234c32d84b30eb20c8446e8591147a141a265c8cd09965c5447088dd0b22237446788d911a223843ab85e1096a299c28344cb919a132c60a5195a32a287c3ae8a26a32b1d5c3ac8a1a8997132cbc582830a7200a400f85270a5e29cc397872d0ece192c8ca8271040a513c9c695bb05714656397922f02e6271429c85270c96531472e81090a72149c32580292d760adc8ca9191123625944c2836d2ca15e3e0b182baaf17077c1d544cb8506132c19b801f0a5e3974bc581df004a14d4bc7819b032e07040b1824305021ce421a949caf1f0edc1dc9790af1b466414044cb8506077c1cb8539004a14d4bc6832b2f1e058c94281970caa132c1a9930b0256484abc7c337076e077c014853905765e3c0cb83b91cba5e4609e8e4aaf1f149c29a85d90a720edc1dd97912d5a192cbc782ecaf23149c29a85d902e6271429c83b70776194ca62978f830a10faa62c3b7077a40a4105820d2c360ff4a62578d803e14bcbc5c32b040930564668025002e305414180acaedb286c51395db141930760e8879924561e2c4269433183a27a260acc152eda149c29a82830bb13056bb685bb0a72149c29a852f0bae5e2c0e88913182a249449a85e1268224ba60ac09703d23052737ce6f1ce55e2ebb685d711d6244c0f488f2982b25ec4b58c1512e95e261dd83bd2a315e1e2f095eeaf0b50cc3cb8662af0702dc2f0940aaab719b4aad578190a21e2ca37577f85420b9abbec25b28dd5dee07986332a854c9e3b584538226114c24f49d987720ef44e9c11d098612924e6c78d018d27061b7947e919b4c9c4e988cd13820edc1dc89cd13b210042c388ac93b3131c4ec97798b2222b2993c9d3119a270405b8069264e2732bbbc3bb077a1b7427784e4aeeb02dc993c1d9264d5dce3c58851263d5dc61db83bd2c3d3f968b6847b1fc9587e8b2914108f245ea83bd077224a093482f50778492095c83b5413815610fa9d1c16528252716481849593fa2714b0f816513f2058c4d581bf02a22344bb581d92eda16ec27e86d507160ee41de8a030eba5dbc2fb93a310f221bc25681b310ba129424a89f6aedf17844ef576d876e0eec21f49c5ac3e058c4d589fd2eda2714468876101225dac055892706be4e22bb6c8d12ed627f4501875d03b202441de843501921e2c4289715276a143c5028a07095a12cc9df927113ed5dae05b89deac3f587c4b6976983ba04240cb5767931e51744fb561fa7ba02ac0f4892682470cb4337839506120c1c0e581232c3e1d2abb2c61908d14f9619793e4aec70774a2854b186f62b92578cae515e252c2aaac1dd2aa95d861a38c40aebf0d8caea47cf823a13143e7575dae664a2497b575b9f7a0b64896575985ae5c7ababc32b25c55d568f78194aea70754975532b83aa4caaba8c08b082d5d3e2d385a90e955546ac99550ae9b157430886529f2f3f8c1638f96ae970b441659120ae9317542e7853eae8f2c3463c8cc32a52332aad0c7630d7d2c76ad08aed963a2bb41bd8c60963b0d8458e5745a7d603a48f457438c2211baba0c085010e16e2b9fc73f0e621afab9ec63d0c8614fab9dc1dd2d2605229f6d3ed2e735ce47d7847f1f7d5ce62408483220d5cde1c08c46aa0b) (ReplayFast.packedGroup 6 0x27dc3c38291096a283c49389051f6a12d49758a0e9f6b5c54466837b06e628444b7864512530cd4173492793ee12d450785270a721e1c148892712525de450886532eda0cd4172492793ee12d45079715211223323c3d0ef124e1e1c4828fb5142214e429389f728765bc4bbc86532d5a23341b1966913595de650883b7077a247cbb6d715021223341ba896eade327dc50784b5141550ee4fb8fb5142214e429383b7077a50ec507864b0c5644642399106a8775c544668a0b21134a944694fb593ee282c25a8a0f2e2a23349d289298a72282c25a8a0f2e2a23340148fb5021225bc1b8835d125226b4a1c94472de20ada7daca0b096a283cb8a88cd03ba0edc1de891f032619140b1896f06ba26b23c3c9270a72149c1de97932f065db487e9467211250ec23f84731f6a1e1c88c5467aef2519abc9d78f095e13d4481578f89ea242abb6d76d2f1e5e4625784b1143d5e3ebb6977914095e0e51184af140d5db6b8a88cd06ea0d8cbc084af2eda240abc0c90b12ea26ccb34c1dd2cd15db60ee976caef312cc4fe576dae2a23341ba836312da26acb34c109261d556e1958654924f249caad84b32af712c44fe555b924e43bc50584b513ed422601483b7002e0ef4a1d908921fe421c7d78475021e0b8488354b184560a327dac3b9077a3ec42478fb4a11300a400b83bd2111249e0b990ef0052005c1de94b1124e43f4a339089a87611cc23f90891f6a4464170810ea8cf28144fe9715274a2332493d55b140a5c54466836106f60dcc1bb89ab140e25b4a338926aab714e429385350a5e12bc50f9715119a0d841bd837306ee26cc511897528ce24baa58c9f7141e282cb8a88cd25d60d841bd837306ee26b4508896f1252519e36f87630c8a175c38652ebae2a23343b0943b25d62824a25c1592ea54bae0ea83bb077a4e3c4d6815725d550ee1db83bd277711dc24090fea21b095460c50fd876e0ee41de90ff091e43f2877c4ad1fc1437e4d6938f14113f861dc83bd29fd3f4ea25923a9fa3025c9dd4f59838a1d2a4b0c96128ba25ba6b2c30f25c51f2e123828e860f19bc18342d385e2252a019c03305a50a7606b833d053a1f2c9344af182c60d4a492d78128d9246e27f84fd08c523ce2a7859f28ce07ba42ac2d705aa3f8a29ed4b115e1114622883b70a7a44046a7880710021ec4906885511e60ef488983bb221a0edc88085390052149c00b810f0ca63edc376847b2642249c2eb911e91e714e4293865309ea446a42ac3b7220230d4480912105a2215485f81391f6d14f622889250a7a23cc16582d705aa35946a78801241a246c16a82d70a7200a42938017021e194c7f1491b8052005c1dd86ed021e3f8c7e8870926423f82479c5390052149c1db8017077a246c47997770bae25c44b6810f2b6250ec6a186510a9e556c0f7896f0f5e113c4028d4f226d23ce47983bb077a26141b78965271e13da72ed1852281359648083b7219a04e47e24cab92020ef46554925924a24041db83bd226e353c40387b1186a0b2c16a8caba1be04e47e9492588a214f449284f112da25c422789d912dd249616582d705aa240429c852709ea194c7f1813921dd14f648083b72282353c40387b1186a0b2c16a90e902723f7222dccab0785114622882bd2309114622d8535076e11442a785490aa645148a191471aca191472e4451877a0edc89b83bb22660ee489883ad1eb240ac29e92fd04e255ec1339067124a0f449838451124d3d661db8901041a3d6222dc3b7057a240422d87a92cd207bcad88139219a085c7ac5669876e24042a48f5987fa450a22dc3b7077644ccbb6852f239a116c2a785490aa645148a1914704c6097c7ac9067241601dc11390cd04ce4bf4b34445b876e0eec899976d077a44dc1dc9131075a116c97e902b2cd215c486688590c02182c8a382df2129116e8e791cd2eda099c43b906704e209748158f5900a615c401a807708b6103abb6c59f0b4a451412f9066ac730864b1c56f1a5fa5a9a9afc54d11092bb62f089f092f710841e3496b8e6e1cb435d490187720edc200896b07720edc200890114361d84ae388570ff24c0c187935f1cba212418e899b12f619bc9c6919d1a1e0a84576490192021d7c8ca96a9ae2a2332480c90111b2597446c83b9076e10042c389e92d52085459a565d87720edc200858705e223344a885e3016a17e44379231240a3e944cb490187720edc200875d1202571c4b5c8cd2e2a3972480c75d07720edc200858710a221d42fc85e10bc6215c3fc88cf128e076417895f51cba0c3c18e831712d62634337919d1a1e24044ed89f2a98b0e64147543b876e0ef47e1914727933f8c23d916aa70b1cdc3865355934651745084939871a0e3c4a1491f895a5972475c1d9019122ee0ec943b0a191e1e0848652899707543a984af268e4f2428742f1919a132c45d8787123e0bc4475893912f64cdc43c828312f625ac2f0891b1b7213d44c25337a3f24c7c4ba4939917607a414189389b435c84b8f49398a72149c29a852f124a24d449780b70bc224460ec931f1546214410c935491d722ec1db83b91202243c05b85e11216076498f8aa310a216443c58911098e5002178c2f1122622ec47596ad03be14e40148331021224e4172978f032530763ab899f816e17842c89336923f23342658787123e))))) (q (q (q (ReplayFast.packedGroup 6 0x4b0436588e10e9e0dbc31591ab0df6228c3cd88a1111609b4b7c81730052005c076810f03024bd417888cd066209b426c813b0496114226cc8e104da4bf474b858711ba1a32221d777088512ae1db83bb0bae504a249c8e107720ef4340444391c209b41dc83bd232a110c5018a1b142a48fc506945d1336124c283884f111612ac17889550bce27b2255c65d04da0c6442d869106be0d8430f89352d8e243a249c3b9077a48fc506945d1336197436a84fb071609b432c4443a32a238422189f91426279427d8493071609b42f084ab2462217436186cf0da6136448381d525b62134915957512e25aa413692fa89b3178437684d904da571c42b87f910a221d40ed83ad235257bc2fc835f0b1216362c6854089b313d417888cd129e571405c9365125512ae136884b28da2352221d1950716238413683b9077a13f436a815d095623744fe940110ba21843c287ef10de20ec3f689e9119e265ca2e8a0b089e57949d784d9093e110c4858111034223644a388cd2bea4224187831f07f656f44ba4947945e5e2a467c4fd232a500447088dd10c220ec4fe826d1187135c45fc9d91415135e22795368957465425584d68d03196c32e97668cb32174425850689af1b5427e838b11c2234491f88c30cba135c42e884b117d135e2f088ce8957057436a84fd0716238413681d928da212c255865b07ea135a255c26d28da212c27e88e107720ef425589f728ba263c32e84d7aede2172255c26d28da212c42181d909fa1bb426b84d508aa12ac32c865d10ba17844f0465984da51b44288875109607641d6895910ba17dc55186590b3e1634340854123fe2e24178894c895709b4a368857109607641dc83bd128e256442e8657095604443d080b7131925662f0898c928f09b4a36884b03b2197442e85e10bc6251c178831923fd124e1dc83bd0cb6197424948e1943e289c8ca96f113e22564b8888e093e3287c5138aed2de221443c588570ff20bc44f888e103b657d405b8aa32ef3086c065576d8a861502b88c1d927655bc650f91952da709b428356a992262332b34c0af019135ee3ac92da859b1d6496d884d245607540ac8d7b059a05ea4e2c3b9077a196c4e24b8983b22e22b2ec32b25fa48baac2c375063e1feaabdc3bb077a2174a4386c92ed925861dc83bd0cb619744b0532583b24c929b1c72f245d4d56b8088cc85d314e401482f1119a4bf40f08331242a0ba4397922f05754bce191952891bb0ee41de865b0cba2372504c4ff09fa282288ac0b713d143f61b792f2931b0ee41de898d28ba2782461c3b9077a230a81bc36f02ae03b40be4fe182b64cba502c75904da0ee41de869101fa271632e9354929b0ee41de894328ba25324b6c35306aa06d4493c72d24291e1e055819a89272824a2e899284db12b47f0896d04da124c511426d92da09b43c389fd138a249c01483b7002e0ef4bc48a13089e44e481b847f021e19148b7449384da1e1c4b689fd138a242c49383bd092643f423991148f0f25b43c3892692db249c25784b312da28127dac3132b0925b649384af138a240c49384af04da3ed42499715119a0dcc1b093630ec625b44d5864528cf1b7c3875363af06249a7dac927095e519a493c9f714162714482826d00520edc00b83bd124e40dc0879363227211fc8b782e11f6a44529b1c017138a00a44829037021e249c13683b708e611d48a582e11f6a440a81bc26d076e0ef4a1d49c584da0edc1de9363138a27dc81b943ba3123f1c9f8c477227140de2569363138a282c4fb9037132204244b7831327e20cdc54588cca7e309b41db83bd21c211cc867503783ba5a9c9f292fd02120bc44b7831d1515271613693a302e64fc408489c504da0ef42578a1312ea113c81b832f2d4e4bf4178831d21c140de136801f0a5e0ef44cb82050626438481b813904163bf29f8c26d27460edc1de93f1095e4624509844f22714fc61368494a6c705cc13696f12f222712975c37b2e2109b6219826ca197432c23f847321cd0a76305829ca1df07740c981bf0291283e93e848f01ae182cb698460924f27dc25a8a0e90f7077498747ff897e0f0e3ff83c28f0f55ec50f449386f65aa2136c87b092643bc961892709fe1e1c14884ad076e0ee4200843100d223644f480b704da288cbc7977703a227f450984b102b2287c97b80cb132e1e1408a877884db02dc9619401124e13fc3c382910ea209b448584f113fa284c258844f0d92287c97b89970cca217443087850fda4fc4065426d816e074413682f126c6276a136c1d1016e500429c85270a6a14bc4a8940b019624bc3c292312cba09b2961c389071e0bc44a850ef924e12b41db83b9095e100403490ef03b24c7c428878b2ed6032a43dc927143612bc50144938b0e14e429385350a5e4bac2498951086259a443c886f10f61e3491887f928761d7c46c925325865a24bbc824f125d5de6929965d843a0992a1dd2eb095a2334a1d88d907fa5972bb6ca13271e26cab34d401099e23342fc943bae2a4652267c75f0bf1124e975892711b20bc43af838913d250042c384ff095a0eec1de81d7166a02dc2fc830f07fa21e443788251b464dcc93284910926474c3bc86c3099e13b450954018bc227a2975c587124e43bc45684af13bd43be25788d0a1130edc1dc94010bf1249e2568fe11416) (ReplayFast.packedGroup 6 0x110474593112465110600f8029002e0ef4087813d122641f446682a12bea266a206c3bd076e44e4470862f0c62007c3768431086644f49b38f56859b212c421826d109e20e4470865b093e069c26a86cd09a6168c24d88510f16222c00f86ed075a0edc1de88d112060b3489c913707f210c4501913b13be43fc89e85692efa1632166c8e10eb2196c00f86ed04da0eb42a883c10ffa200c8e7885910fe15a41e886390d2a103403b82cc867f212c421826d109e20e4470865b093e069c26a86cd09a6168c3ac849b11160eb43468569067e240c22085470cb1110600f86ed0a72149c1d683b7077a44fc89c86511b56244c87f913d119a0ddcbb6433f84da238432d884f11161d6441c849b0d1a15a44258843093e069c26a86cd09a6168c41a83ad0912121c088c03b0a8e4c4a00fc1111446007c24988e10c561d3c088879d0a0214e4293864b00660ee41dd83bd13664b0c46e938f14261bdc221889b2af61104314843122c5007e00f833e8a5f0eec1de90de867f124c470862b0e9e04443ce8501006609b41dd83bd13664b0c46e938f14261b2437d88a11136222cabd955f0bce254419182f0803f0444379801f132e044401985390a4e14d4297833f119a0dd41bd8379121624bc0559780867f04441de83bb006626cc9c78a1311c22374961874f0f3a1404249826d07320bc44a885e710c220ec461401f87720ef4a2e849311c218ac3a781110f3a140429c85270c9600cc00f8025077626cc96188dd14164e3c08d8a132d0a113c27b915d1c8645540b181dd2ec610cc2208a1b11b202fc0c9886105e204241ba93368223216c19f883702220c9c3404443a2ae10c48ac411191c2233c178826d0222124c221884f11160c8caaf4837919e0bc41dc83bd067e517442d826d11c2110c427888b106e1d644b7832328b1233e47088d50646233a46ac8cf04da47ca467c33f10b609b447084930222110c427888b119a233caaf8961064a1a02467c3bd067e216c13688e10926110c427888b106e1d6429c85270c960edc18786810d1a4bf410d82111d4a40fc09d90288d030ee41de945d0066238432b865b12c226b4150938c867f09b447084930222110c427888b00660cfc3408988867f09b447084930222110c427888b0d020ef41dd938f04da264c46782f107320cfc8f948cf91c21d64088826d08861b248fc879d0a0224e44a185e710c2196c4ec899090b709b447084930222110c42b87f9109648c4427888b106e1e74019853900520eec1de82bd2b0a0bc442d82b7119e250c4c4938f1326506c47b93e915e1233e32e83152abd216e13688e10222110c42b87f92b0a2334178832b03c24854397965c822320dc470826d0886213c4458a0502220c844c24111906e23841368493077a0eec01989bb271e285c221884f111628141878839138a14e4293864b07720c6c4d1945d1422113c8b7916b093e13dc1fd81112b7920de13688e1092618ac1de83bb006626ec9c78a170886212c40f884f10722714b5d86210c5e18c43ce83ad0772239451580b71b464dcc2028837134651741508a11089e0f4424f8113064e4e34a718737214655c427b483784da135c4ec8a108f3b124c01988e104da0eec1de89f3135227a49c7844313ca213c42588391116210c3ce898d0cb6113c3f3c49f034e4cba3cec26d0d03197418d955e8927277c13688e1140e0ef41dd803313564e3c4fc89fd0886212c36484fd0e9e124c169885d0bc2280a32cc8590ffa0f02169c389071e0b4a314c3b707760ef489a915b08f24582221c7590a0d0ba60b1853900520ba4a23433f919a0c8c47042e9aed20ada0c0c7370e1d00ce174803311c206044858903067e0bc4477890f27b222da174c44327460ba2221c4f105d10cfe36581db2ebd0ba64ec833f11c209b422182e914162374509899709ae136641b88a885d30cfc1748443941223840c0874f0d960e2c136849313fa263c4ef84430fee21842f3894b05e20d8c26c433f91c206043a786cb071609b41dc83bd28ba282419f849313fa277c22188610bce252c1788363257d110e8fc8506867f0ee41de945d141223840c0874f0d9614e429384430c960e2c1dd862b067e282c46e8a131152113c3f6915d22aa218422089e8867f0ee41de945d05d30cfc0c086cb0a72149c221864b11c20ba4aea81d911a50ba619d836306d20ba44b7433f830214e429384430c960cec470923f067e0d8c1b4897105d30424174433fa47e1b2caea81d911a906062218a23088600cc48a818111c227141c584fb0eb20cfc425885d13e6178451544d986321fea19fc7592da506061dd83bd0d861b54a868a16806700cc22184d905e225744708a2303aa09b43ac850f1096215c3fc8181246218a419f87c113e518a626c8033088623845038a2303aa09b43ac850f109a48acaba898502ae14e4293864b067605f407682e889b3238422180331446075413687590a1e215c3fc836106461fea0c0c1d50eb213ec4e2838b10ba06044ae82f1033f0d848d441818bce27ca019c181006607544fe4033927a06044ef849311c21d3c26c894b05e200cc2f08181140500ce1b7874f0d96055c1c588872ace1e743fc87e70c5205fc87e819f006648ea26cc6cb071609b42f3886123f2143c4fe41818a72149c221864b11c20dbc31583b7077a)) (q (ReplayFast.packedGroup 6 0x10c420e88dd11c24d7447f48e18eba13ec29381e703c607945789375134e46648cf89e30716391c9e086d50bb6262c56d865d022627ba46ec42d0b76518443c878d104a4af46d18069079e100446dd7151cb123569d288c911a622e4294853703ca235446d85d91ea5236e9d288c911a622e43b2928d066207a445e48d5a74a232446988b90a4e008c0f1853103ca00540568433086a077c46d88d511c6527446cc7132f161ce490582812c2e070409c819691ab171489248d38506149a42dc83710b5234625a89c2919f078c0f284f528e602acbc648cd816e5a92463c90906c226c2461c1e703c6231c1b088c311fd231e0f381e3134e230ea37878b0fea4c0c6b284d2917f23244628361116922de80b820d21ed22c60ed93409143075cafa485b92460d7c4d3483f9262273c1af89b483430c8c2c881a0906f079c0f2835306aa070439c8e468f3f3ca4b1244d3862e134a3cec1c705011be64b3898106c6258a37bc1d72c6d1b5e1b196888da316ec132449982ae0e2c0e885010d961d444e088a3113620940d9885d0932368a340c5e11b91196689382c7211918a629d85291a4116362eb82648a4f0a340f381e30a4e5d5c4a04527ae2a149a29cc7510b8a1be2293c52712ae14e418d89531cb25a32293c331127e254c293894512ae0a4c29c81e70b22396484745398a72149c4a2853b03ce14a42c68629127e254cb8a832b12ae39644a0859105261944859462986621636293894503ce163449f82e71226256c1b788ed2d5a5baa2c6c527128a0d9c1b488ed2f16256a29cc1e70c3e14e48c882e7127d14e629c8331127d14e6b8a89490c62255a29ac75114cd149e0f381e50a4e0d4c0da83550e5a0cc490a452783ce0794578853b0a5224fc973835306aa256c0da872d242a149c29a865303ce5c7a29ac95b0a4e23b449f83810a7614a40f181392e2a1934297d02704163baa293c93f0c5a0cdc4ab44d783ce079497344d3930e4dac47a44ab8bd20a0224ac3370662193a249c7370e5e28f41ab448b8eb2520a228c5b51ad9110e0ed84418bc20682206c69b0d4a1d2a1dec47b21c10ede01d83b687771cfc39886b6877319ac2c243b7907e0f1a1d6cfc3235e247c9e4439d837259ea19fc75527520e72178c7612d490ba6163949e85a700c490842cd88fe11d489c429f86de2fba136c1d503a6074454141af835e0dd41b98b10835f300c1bd8ad483431d7c52c417ba1da09348294113866e5e2a088c337051d03f67548ed681e3199426b401784da005c2638451048e03c41368451048e0a22078d4c505e100ce3b195ec805306dc90a4025ac1e547200fc7390e1d005e00f97770066238413680250a6a0edc1dc83bb077a005c27a84ab092a00a44d989af118e044c121875903b227648ad9153227241b445889ad0b4a213c425865b1072210c24f81a709aa1b340888631090a25940848fd48053007c00b84f509561f340128535003e29b412081630dbe0e4c24a826d0a72149c0ee82e92ed254540cb811b0ca2484cbb8870f04fa04f49b14017803e5ddc470826d01e203f40bd92c311ba23644858a13222a22fc0ac81d109fa005c4cb84d7022a1e7a00bc8d9003e238413689b7119a005c187832712ea18c4ae54017803e26dc46681a111c214e40148527076e005c1de8651021e25d418f8fa28343007c01989b31a3e590c13892fc82f709b43ac88b125b6076445b40fd91c209b44818d7b13f903c600f977711c2215c3fc817b01e20b4c4fc88d1120627f4bb591e7131e26dc9aa40f182f603c442b87f9003e5ddc470844f1426241c07e8631059903f6470801f2eee284c427888b04da03f418781a112e253ecb3b88cc8343238400f97771426215c3fc81ae82f700cc4ec852f13ee238445f88570ff2007c4ec88d3120a056414f817b01e606820bdc8bf03b223843ac885110ea2134915884b103e213c41a801f0dda09b4245817b012a025c50689e1016e17842fb942326e50a7e00f829f11c1044e00f9777006626ac4d7844f13b226b2078c8570ff2212c421884f1072007cbbb803311c209b407889ab136623ec4d78759275e276438f86cd0da226b424d81110c6206bc4b24111911620d4470826d075a0442078c8e1022622fc3ac88570ff2212c421884f003e00cc4ec89f70a5e24149d7871f0d9a1b44078829f8c6206860d7896e81e327dc4458835003e00cc470826d075a0ee41de868d0d221224243854701e203cc01d896f078a244c3fe88cd0f92216418c829f0ad22644150909c8227212c421884f111620d441c801f2eee238413683ad0cb6126c24f8115022627f44858a13132e461c9d785a30e2e1b340d081118d1a12242438569022106864fe88e10c3e18c44ba83272efd044e470875902260682166c971035f244c9aa41a18066007cbbb826d109e20e4470865b093e27e40d781ad093613fc425881f11161bb41d68a1513ca17849b983d110ba168c0d085910d190686310862f0dad044e470875904da213c41c865b093e069c4258843003e1bb41de84d309aa168c366833f059a1034089868503420fe41fd916d1dfe10c4219803122e23d7c908825b222d068613683bd12020ff48b34113890a2384317863104da213c41c865b093e045408981a10936215c3fc888b00660eb4b8d856929c632ac1d683bd07f6) (q (ReplayFast.packedGroup 6 0x119a2f2c6692d3117263b095e28b1b03746d4453b802e099c00a92fe8a6f0dbc37e40c583b203121cdc75326510d0e27f9416868318449844299890658ca137c35d2ba1007600a801d04ce14ec31481df0eca25fc1444221ae2a25f2013c7bd12f900760f381e50a764b9c00e826f004e26c442d8908804f009c137801d03ce079429d92e7136a24341b38220804f09bc01381e5002a178c14c8265012236ec45a8b590b225c5446f42999166009a137c26f003a079c0f2853b25ce009c4e489cf002a175c14c826484df009c0f2853b0b1a079c0f2853b25ce0074463801501220d041b0826f13690d0600e81e703ca14ec9738015121a231c14cc09104df36ec45f401d8a6e0a6400e85e5002a2304a208998803b0a642f281e703ca14ec9738015003a23144da939d04324a2a00ec015003a178c2f389ea8443244c4bb401d83ce078c4248fff052600741a18341002a088414c85e509f60e3c2e4826f07361f143e181b305e61caa2e4c0270a76175c0f18015003a02e401382470a761bb40f28265204a153c2e4886510d6473c3d894cb186a4074212901a9167175c29d45e583b2075445a439b8ec21d643ae89cf2e2a289214cc0270a6e265400e801503ce079429d92e7136222e445e82211166091c37681e304c607cc7ff902505320a4c2a7897311ae244c4e48541062e17941cd48bd802a078c0f98f209173235429d4537919218a2293c1d52499134e3618710803b18a426981e703ca14ec9738527003a26c4484853710b70d9c48989728a6f078c0f285371fe5149e0f381e50a764b9c00a81e31172216c7f9852703e6247200ec62903ce079429d92e7002a22f44da88c50bc61d74929923110de305400e48bd8a7600540f381e303ca5c5448988c91cb222f446781f305263fba467c1e5133a233c4cc859120c1233e47a836712bd007631481e504ca134c29d802303c614c4219841f085e571438986dd2c260074467961124163fdc1079054919f14ec37681e703ca3ad47538eaf1d564ff416094c6803b10ccae2873b07220054133801d03c259dc0979550909307cc00a483781da519237cc11b061914ee29d8629802a099c14645278a52078c29881e51fe6083410490610a4e413a29dc53b11c628a4b8a8015145a1ef446489a08a7714ec37c85290a6218a40f381e511c222e44bb8369070226d4578890c8df314ec41b86f911b6238445c88489187055cbbd46f9a7b2005229dd7150df2232472c85290a76193446788bd918622f2467c1e703c6464409c97592e425942461c01512ee230c4be48c983ce078cbab48c38f7a257a424c1e703ca22f41b48381118a2bc445a4837944220dc424897311735c5437c484983ce07941b4838113622bc4484483783c6286429b9715143a39642c890228a6f00540f381e303e65d5c4ca4527865a1662269c247004f5b5c00ac5290a6e078c0f28527002a279c01384d3139228642f0828311ae24b441b8a210bb217146dc8f53204a21e4048820b139920de00a84d3139259dc293801509a62724141892d066207a44b94629ae2a1662269c027002a279c46b81d714321d7c9b487f70fea1e3445c4027802a149c41b89b1004e27241af836306c224b451088cf1211009eb8a8026860f59ac90340158c525c5429388370c52005446487612b8e215c3fc81e703c64c0c424830f063a0c1c461899905ca042426948c9802a23244de81d9139e1d74a3688510f1622e643a936e8c53005431488b91cb200540f181db0ec2143c42b87f926060c3cb3583fb1d2d22e646489bd13aa1d64b95885110ea4d0c4e7483f8b2217e2314c01503c6396401388e107f6407a013c52711a620dc37c883f10b6009c27a978b0c5204f498b87128df3079c45c401583ce12b400a86f9004e5c5445cc33112265592013c52711a620dc29d8529107e1d9442d81df09ea29ccb8296ed1cb2009c3288712804f149c29d8027003a10d421691990336391c09c873f2b3e11bc938485b90b622e4490837d11f122e61b2836711cd216e48b896306d623c241fc83f122e258c1b68980907f20fc1b4837f124120fe49d836513711be600a885b1172149c41b883f2b32149c41b88cf0df2570c514483f8a4e20dc41f48b9802a22e442d82bd0a4e20dc41f89b50df20d8448648c3862e257a45cc9cf10b7149c00a883710b6232445f88c506be0d7437c88b890b7005446888d90a4e20dc42d89a711860d7437c48d98bc20a3c0ec8527106e079446180ab0df2099418e85bb2699230e47e88c311ab175c04896908df3149c41b81e50156233c13286f908625a1a468c8ef11a20f8c1f588d891a323b446889d4802b4e9446a81d9002a26f44e788ef11c201a4bb992bc91df39641f488ed91ca271c25789c291cb0474b4b48e183c6585a46cc9bd0eba07642568401079e368c413881f0f1e21bc9b74015802a5c5451284b513fd005600a88d50eba149c0ec88d90506078c49188e12c2e01a44cf9715126d238619b8e5891b31d7429381d90a7614a429b81e30a620a0c491928d0ece1664aab9015133d00562948537048e00542ec81e51ea6024446a88db11b123763ae85e1266a51ba46cc1e32c2e01a467640158a4e078c29881e511ba00540ef949d09ea236200ac8dd048e008c0f28015015a3d4a46ec8d50eba076425685bb086a) (ReplayFast.packedGroup 6 0x72e0de81cb272a073221bc1cd061e265211cc70923e9073621b8239039918e6a978e12839b1f3433881cd1322339c07f86392646201c3d88c3504aa33ea0e6c437039a04f46744639890a11ec68d952f1a0d10de21b8d0b005e03fc3e686390aaa10cc21883c51a7e4e8472646398f9a10ac6fe4437839a18e421b4671885633fa21bc4371a3619c435589648ce3072c0de9615133910de0e581bd028e154c30f80ff2a62341c30084750ce218dc44187b10e7603fc3e68439086e339c90f8d168e7733fc01e891c8ce31f34a988d0708ea180430f80ff0e761ccc2818999021213dc376870d0ce210dc67f4639839a18e44bb899d0f9a1cec0e58733037a140c0a3810905c613dc10c820b0e1a174404c92d71b11267607f897d133203fc282899b896a12c460249778f9a10ac4bb80ff039a18e44be861f1326266607f8505132f2ffc2598bfa92ef187c3e6873b0e66140c4fa810912ed2606138826492bb14942cc46398cfa03fc4ae86ab005e0fc44c989810c722554a4f8247022118e633e86ab130200bc07f87cd18324b4c2fe86030c0200744968997221a095c12486390b5a10f469149979bb22e8c6cc498181fe383460c89811bd9264e34489931c1a35c423995311c85264e344847f08ea39546ac495d8e661d0404c86b712ba013a0e6ccf5039a072c0de81c51326370411cc2190471261e2a88986932b072c0de814c9327072c0de84ad0299264621987cc92ef10c45b449598a5a194249fc6631af5247607f8cff25a6346a11cc3f9013103fe48e8967123a156411c80ff0d5625dc7148d7f0272354207fc91d047225dc15e87cd01fe33ec67882d50c2633a406e94ab19ce24fc31a40ff92b2026448e821301fd256648e820b0ab208e435589771c524b5c6b9491d847225646f682d51ae204e448e8d1a93031f3412b82551cd210f46a6491d92b237b44c082d51ae225dc6d88239057a1cec0e2820b123a36224c0c2d512ee36c46b880dd057a1f3431a94ab1a99256616b82d91aaa08e409c82d705b235544ac8cfb12ee366411c82bd0e760714105891d1aed25664bb8d9905b2355406e82bd0f9a18d4a558d2c923b0bec9478d69284908e648e82391b9a0b5c6d947498042090a11cc91d12ee36540e58741047203fc0f8830b2342260211cc1cb037a08e44ac81488473156448e89771b2a184c0f382bd0e921cec0e58733038a1d048d08d1304720c2a4bbc2c1052235fc1488976931b10ac3e6497792ee24746d9898d1aaa03fc09c820b19f5263648e8db3057a262e355897f8ab24f7c2968598923b263448e8099042203fa48ec30f123a25644c8897e923b26342ac830f057a1d2439d81cb0e6607143a0898b2ada0c2418586131a2608e6a22891d0a7e0d64354823912a12646256898d061e072c0de8741132607c418589909327263418780ff0ab226044c6830f057a1d2439d81cb0e6607143a0898b2ada0c241858613288a344c48e853f12a208e41ac4991931605224c7c041021d263616882cb1bd9262e18791a11abd26269828204930f0b2467c4985849a53a24c0cc9d1aa60b2c6aa497f859e35824bbce2f1bda0b046d8459387ca164a4bac27104ba0a224b9c48f0a3925c62a982c72c3118e628285031b5a54ac720451b8c72146c8e3496f9bda525c6cc496781fe083404c496581fe257404c4963864630ba4b0cb0b12bf2c1c2598b0e92bb07c46c5495b8c6a34ea4acc1cb037a0ffc0a24957896633324aac6010c0637e45d18d9c92a712d496d4951865e19bcb5386bf0af24dec90d814b233a49624a7c46f0c221b64387494d8c661bea249c6652a6d00a619284932b120c2439680289297172c2e888fa9103022409f96608c8f191c31f853e8ce3155401e8479110104863388121094925262ac86ab1ae9251e3bd938e86b70544361835a928b025ca1e49439fba46247e349418eba17e249fc6ab27bd24f68ef841692770744aa24939a4d21f0249bd22b281124d6463814692631564329492f80c637aa496c5970b2a14fa495c16f0dd255ba2dbc0972711023604685b70481248e0b1892183ba065a48fc1dd256a064a48ec1f1254615e407f47e38fc650a248bd049049a4242484c909046653f429f48c38d96230a48ac5590c221aac17186508ce3128c7308671056d243e000800901f5204640883d690d314c42bc857700ce00aa418c83110d115fe36e870c8af715ec2bf44d989b203c200bc0172e75243600b973c9217005cba44909802e57020d1c017034516ae00b85aa920f005cb714905802e5b820b6c01702d9240e00b8de29203005c5e748ff802e5a8247ec0172d4523ee00b96ae91f3005cb4948f7802e4e5a47ac0172c191d1e00b874691e3005c5fb48ef802e55fa476c0171c09238e00b946291c3005c9d348df802e47b246dc01724fd236600b8c0e80af005c02b48d7802e47da46ac01724a1225e00b889691a7005c922419d802e0672468c0172441233e00b91d49193005c8d948c7802e46c2462c017236900ae00b802a8a7f005c29f42e98c060ba2460c5912d3522fe1068fa8917b584474a48b99fe2083482b48b583863d6236bc7550dad14d61b68534899f178c267453d873214f2091c767024522ce0ed91fe90b71864b0e48498dba5532395c0352a351bf619594688c53097ca24446782d2)))) (q (q (ReplayFast.packedGroup 6 0x3656807820d21a1362e10490469b133fd4106906a9b0b0e4c0e54d3fa34a34fa6bfc0450c75018e031811d07c135ee12682571fe535b66b68eb49aef413c12690c49aeb093412b8eaa9ae73d4c12a8f34936b26d47a64d718a4214b43254d6d84923ba26b4d60920e534b646288c91a59359617194aa9ac3416412490c49abf3fec12490249ab3231c01580d9029135562da81ce936726cc88f4d5384aa3d226a8c25704b23cfa6a6c1e50256036402381cb00ce02240154d3f92fa0c8cb964d3bac7e09641268f2c9a6b585c12b963a9a630d4445a4d2d8aea19ea692c7330c2e0bb2691c37106fa0dfc57f4d21943a0c2268fca1d2719346e0e381b913520ffc0a449e193c200fc0a5420783c20e447d29265040d345e044824288cb474423292628dcf1b9c371892c9a17155c6764d078c6e482a682c7570d2933fe3ac874f19b533ee399865099f3287c7f342078af2081a67ac73f0e621aea482c5b9120933c647d86b699db243c2ec4ce981c2271a673c6e929a1334648786ea92b71d9c4ad4cab809e0f8264ec73b252530be7b186851ecd305604b8ad8981f008405f4bfb8e661944290867a97ef26440ff4bcf943a073a5d1c05d04092e2626196f696d31d8c3384af18232019a576c32727192b6e282820494cf07844d34a598ef6048251ec987090a4b4233ad3d10cea14fa4ecc9d9192528be2998242945b2c3c6629529199928ae0f0863a94533d843458f68944f15149494a259e8a1a0c7a34a23a19e121487a4a21890a450250fc4810906452a50ec6770ce614fa50dc907143305b42754a17848614cc15d45b38b66073a50ad7352289284e34e86a7039d24760ee891c9423185c32a41458372071c4d08144941b021405f4a0b95f60dac6214a05940a282c89586872239282e342868b224128268c4911a8d7323ec35c4a07825a04dc0e54a05a18e430c34190be806727f439b8032815b01fc0564a0387620ecc88449ff8b024cea4f5c9eb0bb127f632289f98ec61c324fbc205120223240e5418f8e6e1cb435c4189831e06240e549f5854e00aa4f9c55713e31ac496b49ef83ba20ba4f6d0c705b23e72158c2b10a7d27ae47d84ba93d31c1439949e5827e04bc3a049e3827e04bc0e5471f85b23d5224ec9010395126e06e802a834f213c42588391086126c24e871f034e1352075c1c1038e03aa385c76311a21c2a4f0c01d015a277e463921693b30c5461144e982da13a24eac90709c9273e2a785531fd9273646284a4896f00d404d408b908212da043c08b010e18e24e4c2d92241271e30b82b6938b2e6c63596491845270e2d98416937b241c27549bb86a209124dcc6dd02e126d612b89b384aa3d924d8c16d082a023a4d7cf9705b20b1485649ad82d626ae0b3802a8cd31aec33482b6935306e49cd49a7872a046c0e54951865e19bc26387632b421aec2ca8597121a12ec2f489509347549cadf49a18206042c29d499f864e56f2014c2a100512676b0a814c93330c8ca70499591b6264e29d8280811b09c4046499180c201740e542c981d21874a814051859201424c6c63b030a072a3fdc3110ff5261eafb8fe692ef02240e5496f8d960dbcb7c496783be4c3a44bc557112e575a4b2c55d295217624adc66d09821afa497c3eb07f612a2027c04f125d15ee027857a9103013c440440d809e10324aac04f2d7924760279754921f013cba748f9809e5c9246fc04f2ec5005e027801691a7013c8ed48cf809e543a441c04f2d9521f60278d848f9b013cafc4791809e5ada3b8c04f1ba11d2e02788f88e83013cac9473b809e5ae2399c04f2d65081e02782068d13013cb374671809e463a31dc04f237118e602791ee8c6f013c71a4617809e185a31ac04f28a1164e02788de8a8b013ca2a4057809e015a28cc04f2425141602792a28a07013c92044bb809e234a21bc04f23c10f9602791f08783013c8ec4239809e233a06cc04f01b1073e027874a8397013c0e741c582ca13cc9ee41bd8e9e554a07fc323096a47ca04cc04f03c61c0438285cb254614fa027c04f037a072c07f823907fa02642a381c51c6e4b343e68635086634fa0e2c04f047254c46b081bd2a5e2e8c72889871b49013e0e289910782013c24783e51a0a18d4a9a43e5837a0f04027848f086e259c04c931b100621fc1f284bb174606f407f910d1bda06f498d880310fe151c07f868312dd12ee0de809907824c6c4018841100e1ec401d804f091e259c2a380ff1c861a0cb03863b19a217fc90f84bf26564c621f2cd3b2a5e2e8c6a694bb1a490f061e08099041a14621e0c1bd03961f341f683e5132234d42188e1f078226921f2c1bd077e264c2398638878303fc9d0404f837a0f3c25683bf039603fc3e6843307fa02641f28547086e0f043fe8807100620243ca88410a3a0f6425d804f121e47943418e4b1ae110de0de83bf132611cc344952f12b506f64c681bd1bfa08e61fd81ca837b06f44c984ad1c1a25540e5806901fe1ccc2828741038a026435b85450d0618dc6628ca310fa1dc48d197750b2507362b88858837b263469881bd0c6a07161fe81ca837b26343e680ed012206f40e28503039a08e470441cd931a07346fe86892a5e37e406980ff0f2107364c681cb07f2050c6db82170131072e21b81cd039603b41fc86351322339a0e6c2150399) (ReplayFast.packedGroup 6 0x12047d651eb8ab216628dac5b10b6a10da6a9c20b1af535466a88d5323690aee79882ba8117200c341808aa3cf535c2544a25944a3d2a782c2151e094796bc5828ea3c338fc8c851dd9b4602dc9dc51db8102476613a9590804b085401249318d461a6449844a3a3d246b425184a50b02535a498c4bb0e6624c28eace0103fe533410081252d7d47463b3828ea38f03941ac51c39e620ae28dcd707051d46d679f82592189318e1b3838118c546ce1aa8357046e26aa8accb0b18ee0d846275145abea0e8cad28cd8a2872f641b18c16a26f4564622836f19353d360d78f4d17c523ce72e95b1230a10c420d91312286451489b9133212a15a430588f2a3132c448d54cf98c8a41544fe4943a3124fc44a14a099412440250fccf9143d46c64668a9aa35f066c5884f6b84aa3daa8d2d0632251405e2999016a01330648a44b11a34a2c44a6d8c7c936b31041b48c94936726cc12c89b49f0708347c182c5201146ae8c2910284df09bc29e8c3ca34b52f4588516ba05245ac8d25173a35645cc23b8feaa35711d42418fd69ef711d42418f7aa34b594c81451958b0a242a8c7c5d7051d45f651685912e8d45c62608e6089b3308c6448c8109b23102797cb4b15162d826b9cf2f1ae512ae29592a7095545aeb2a9662a2c70decad651618bc617845604f279e4e45761069122a2b70834818515785ae0b0484d439f97c62f5c6018ad50a7a1b2c1cf4cf18b9a33c287fc47f08ea43fa46acf3111a9419e84a913722660a748334f5ba2ae3d6a8acd5dd15f9455e0bb8fc6a2ab1cc414051539e3207ba89fd6ef09ed33a60df8ce8a27b05b4276513b85aa30d288fc52126293cc60708f30941757a4505962ca22b157448787010bb1270e38186dd138610fa886d5a70c26361607280e11b0a0ad2884cbf1119a29920fcc1f91215374e6e991489c8f1d9472350dfaafa1cca2d9c5af0b65428e90587650e0218da84ecbff180247ac5f14adb8ce22b6a844c38306ee2fba3c8c5b50b62284a2fdc5fb0f213c6601e8f189ba7374c8c14bcf8ec61c3a1cac395179d41d660c90d10d064352678c5d319e141ce1a5948f0575418633b937aa0bf450c7ef848522f93c6601a80391e3141660b18ea6a0ab1cdc39686b6a09f533cb778bb892bb14b44ae5023a30a4402678c76319e12c465748b1106c62bd280ed30105cd405e29285d8a02b1784b36500f83a23072806d185143d3e6680682d505823e62806d08f058a3eea7fdcc1922853fde43b91c32981348e5538b3106de2c8a674c1b70325081e9be820692a30e544a840998ba202622dbc3770b6d230e1b488c2929b0e044a64903803a240a3a5c1dd0e952b3e567957896ab348c5aa4acf86e22b3a510c483144107260e48ce89fe7160c91b49858a9e261247ec8ff11f90aa637182a899ff1d5c67f4ff183aa4aaa07bc61301ed267e08d899e9b931d94a3349538eb2254a4a4c2df12911b8630d8dc888cf1b842334fef803a14fa7eac581039d126605b84988be71d5c2f94fd187025dea458c5e111613f0e3ab93429f530ddc7e84f9787664c1a073c0e72d893e361b791aa9ecb0dbc9fd4f6383ba5a52344c5a70d1123c60f388f091c755b44714f5f85aa0b5c7d649e1803a02048ee88e113c10ac60b382b0943f450450f8fc688b700ec22d4f599f1a121483a496392c6308418d8c7a910302144404f55864e48ba67cc47f19f12c6e58d8f5506ea0dec56b48c9861255b44644d219a42078c1824f578a56006490d4f5597d20e0457c4b1b963632541b98c169ea706bc7a6cc7d07022bd279ad29709d923deab688f69e67243435d42b1803a0ac41ac4f3181ca072a154c2a906a92b7e57e831b15bd372e081814895d72bac6e58be906ce31026e5cdcb06e62f62575caf91b962baa794c2a706a50e7e0e98755073d3c966ee8fb7058a422a75accc7189e0d8c63b4eafab6a25f2158c23305620d5a14fc29f17a53aa613797369d4f02241224a3d8cb65c6a4c3d2d1147a4bc44c34e9d8a8a23e274ac8e5023a13141f6814c8ceb19d40e74e4b9662392c5924e41967a53925aace412aba2d52678c8fb19e21c040e74e69864239445a94e598c220bb2668c16519a11a4e3ac86310d26254a72ac73327bd394618e832312f93936a668e969c970dec5534e478dba073a721d6392c7933460e188b502c63342720c37506e62af271bd1851db538d610a82091d3137f66fe8e09842e08547734dfda18608647644b6f9bfa085c104902296d73a141058f74920b1cdc4824b5f96be2dbc5bb84b116d52dbe70484af16dd2d7e5b28b5f16c12cce0858103005521ae5998b53062e2ce23e8c7d110d538be91e8eca8d831b048754e1f842a082474e4e13a8f211b46734e0d84021416a4985049c1312d45afc4b316bd23ce1d988f29c0b403c1098eca9bfb403410690c29bf33b9410c91229bdb092c7554deb84aa09247994de3837e023c4644dd984aa3d8c1068f249ba3348c568837915b90dae1b58ad0849f585cb139611049e3ca26e6c46d075937261a780e505752b3e1af8377159d370679f824b209d36ee1ac8167138e0d526dbd05f04963d3a6d9c395119200ac0e580e5061936c6b15825504923cc26d6c55d1b3136a605c94a49b4b3b4c10c90f09b3b0a845764d998e66192a3c8c7912d7e14fa516ca2d18f5)) (q (ReplayFast.packedGroup 6 0x23825d9c655056e045c0a34b81976656fa561c19b250a38fa49fcbc917fe2e046008a6503e61d746f2465985060e9c1d283910176097c13182470bae0cacb8a865912fa4bbc49f8ac31d3e257497492b7201a265c94b961e927f0cacb8a897d25de12b409e819b130e1dec6bb893f0b220fe46e9493f98262b644bc8c1b127e2f6a561c20117ee07fc2be85810a5a49b466892588cb3098c12f80bb07220e941d382830bae0cacb8a86590baa2b0c4ae956307760726a5681c9028d2b0e131825f01760e441d283a70506175c19597150cb2286ca6684008cb312b409e819b1b42268c6c28987158639dc32c838116d60b6410590269767549c9444a1b9436585a32cccc715362ecc6668ccb0b225bfa1ddc3bb0cb136161008bf70dc31b842824d7786aa0d4c09e86e329f2261a5fecbe315aa300c5fe81d3035e4eb2652c2b52afa255250dc2d72c9523ce8c2902c91ab002c6e348b191e63e6446a88b091e73e643a1c2d50e852356162820d1ffd22c61068f748e870b0435bc20d1ee119ce3bd8da088b346148a343bb85ae0b04857439b87360b5c16090ac87374484163908a855f1cdc39f87430ce909be6c282b6817709bc1938263048e0c3c1fd83eb07fa39841dd828d027201c4197813f00de240c2eb8431083a193c05d8997201a0e6a05dc5d70c9e098c4818e6104be091c2dd8da11b9a1edc22c8957055e02ec047816b1622594431685fb98f6331466488b119450abe00e85d50b9e28740158db3055e09ec8ca44598c9e44021ddc32b04dd0e7e3288e290ce60c32137c25f04c6091c18783fb07d60ff42fd828d027204bc038813f00de240c8c785d5086209bc15e8335073e0b7c32594b924d60eec8c4439f857a240c1cb801d048e0bb4806839b2356485c4fa82a70dc235da1cdd17d1ff509be1f585fb00e204fc0378139061e0ce4472826312060ff41f583fb00d2007412f82470b76463c2ea8431083a173c47d826f07365d34a77926b0c260e7c1ddc94311e50e6e35b900d0e9a44245f1426f8baa463c1318903051a01a400e825f0b7609bc30f974d2e1253bc9538a1b24d6184c968894307361164663439b8b920eec1cd8af51476233458043bb98fa46c4652426f84c6240c1cb806920aa36846e6826f254e09dc29688d484df00742ea85cf11f61adc3a683bb20aa463c12f8263050202bc0e0835904de3c9c57a96a5147517ee09c83310bf5268e4d194b48bf70a0ca4683a7074a0e441fe83eb07f6098c19b812f00e201bc48185fa9b9b37346d045fb803a098c12385d70baa10c42e7864f0bf64b4c4be900d25df2e046008bc90f7a2992969cda11b9a2b0c880895707023c9a561cb0f161a2b8456187bd147532f62bd853e92af32f44ab8cc6a20321547db912129ce440272cd5bf1cb211ba22ccc2b196e313c22c8cbea5a3377480f52cd8596085c10a91851de54b161508d9d0e6e0d52907d20f0b8d26e610085050dbe26e2961c5210a5614b471f8d1e9373524c10081ff17ee141400c801b13713f26b2b92ef1fae11e47e4528b9616025c54a47498b6a0d343a488829edb241c2764ae3a516247a56fcadf06460c5c57149d98d0e1a2c7b6494583b2251218cc9d912fa2fa418c8bcaa5574aac9514c37809e072c042802a93b32764188831f186d4b064638066a557042494552a9943a48ba951c109123d4a2e052809f24ff231c94e4977810a25da931c14505012c86009949481fb03f44be831b1641494605380a1118d493e09692458e824fda920c0dd0ee143ce0cb843303252296a8090f28eab1d5445246eb869a1baa6b6cd751ad948de74684851e0d4886adb95d31471288e5118fa69aab526c6aa8d80a41f483c1e24de3838e378a6bbc53b039535866b082571aed27d695489f506a9468e86882191d95083e44e820f0195432e86596aa953b1cec234499ba346266c54e84b11549485e58895af096a44da8f3c2e7258a0bba550ce6123cd266e25a84af1541265e4be899b132d44deaee9136a3ef006c8fb4f8d8c563e32375c5b50dd512862508a26a3eb3cc415b51ed823a19d42fd873f2dce599a86ac0470c751eceba587b297f72fec0e7505d823a3984b5f82049e8f07948da8647126139b6b8a828e8a33079402280812936231c28c4e6983724cb26a9c3df00cd15d62ba8e70804b00941474b399ca239a459249e187d2019a012c1e11f4a053408c80250d825ad470f459384123a6a012d715245200945af457584323d1a07ec32106262ce2012c0fd03c23e940a681191d2e484c927842d085e009207ec3f101fa0a140f0814b029a04647d296b50aea071c736859323ea3a8a07ec14b12ba48a407e93df252e432c0f48997932e25f22bacfd90aae0eac2ec40fd850a15d40f0814d02323e94b5a8ea313c2354c07e49e1829607840a68119021627846a8501d8cc63fc22bad2e90aea155cab18fd9258e5c2c14782890eca0eac31b81b70372445436f830b0502090c010901ca02346148664f57a3da3e7c24190d49e0b18dc29f4e1f9c3e40426b4c55b25ad1b0636082171e0908fe6b48257049a417211ec27124260a1c014823f1eae08f2012c0251a75484e1389404a3ff073c2bd867aa3ef00640b88990a3eb35ec1078d749cdb3a8c104821504b239b28f8c5590d321a8c3228ceca3df05dc07c51ed88fe) (q (ReplayFast.packedGroup 6 0x46be489828e9b8309546e048b3955a2adc55c88b314611d263a481cea32b31ec8f98cc4a01f2b545328c01201e2fc2655d26d080251f46554fc99f920864b0d45f397fe2b5460081d50eb217ca8c9cb2b2be22cb2592c2b7056a0394943436b959e2f4c1b58b24a1ff130c9384deb9c7e52b408d88de9b6f37ac6db4de39bc643fc9e1802aa2db01bc4815135a2da4b2c05289de9ebf0b4489349eda26a3d7c4f6517d80e245be037802aa2db2b8c1fd90ee855f1cbc157516183b22982726ce4d080140ae4f9902b042a36928a3d2d72ac6498a8a1c22b1c7d45060ec954ea273464c8605135859e0b2c1688fbe85630adc15882b4a1e343d4874868321e1442629d828c93933cc4159485590aa2722883c7d7281d440621680ba94835764ae68a7906c229027dccfb905b2449a87fc161011d27264e48fb689b3136463b447788ee120c88c50dfa32e00aa856cfdd22f611f48b2509daa5a05944de427d84fa07fa668ccd12332019a84bc0df13990d561aa8338a10f540c2969506a0d3091c4cb8e5ca0cf3ebc16c9106a08f0e4c159487d90fa064a821d1f7243540e61b08b8e928f251c15a503385ae43fa30dc2b30c360d62816c08500be02fa631c4b3180d2c7e960802a95df318c58f836915dd334600e8cd11ec540ae60c8ef0a04711a41d6501b8eb21a42607d2590c76303c087501583324a1475345f38be6143a04fc09f014a00aa800c09f014a077447089349ff7437c3284f6985f636827a9cbe3187a0d9c57a4355943a0d524ded2972a5a14b44de4ebb838206e40c9434f85fa0bfc1a788b5039539fe73f8eba9df317842f1966d22c20dec5d44ec3879e368a75dc2d71d533c3c10590469cff0b5c572c219041a3a9229ec20d1cfd0a7e14f8ae50a7a3aa2758ca8b202a4d0214fc53d053e2b92756cc191eb539de785820b2085337e67f87530eba337a2f6c5ed039d286e50d88f29873406c1058eda803f1cc400f41818e5e06024a1c943235d28264a18a088df3408c8c2906686ab1be419c40bb98720d5473b86ad0d5602ec2eb974d0862100471d8e9e99af0e4414190de98730cd473b4c33986630e43328cd69cef0d5473b8e9b8bae193a73bc355057a1574714825f048e175ca5c8431083a46ac8c288529bcb582c239847f1bc9119e23382b29bcb082c81c4ddf831a061c0e54d8585aa0b5c7e645ed8a0a17b26bbcebb04164002677ce9b041a3bca1aac43106a929de53e8a3b06c229da65ac20b1d590cfe1b1833e98bf0bb44d183ac98ab421c16391069603186ca27434f83960d3c8e146f7961a2bd451d86f71601313636e9764960f05dc7b44ac384c65a1a4f9d26104321b824dac99305190a7677e8ec31dca3ac414e8ef890a7425c8349139053a44d2370d183229211e48b646b3ad1631f41ae8c548cb30a0414645cd99de11964da837506ba317a1aac6b30cb202ec12f8263061e11941aa8f71077617343708ee5224e377c16c8fb9041637e406e81352042547c17d950313e6361492c94250c36577a370cf530336467c8cc895f11be509419782fb12ba3a7a2e6c30f1ee20eec5c085d310a61edc74f895d12be4f9c37085cc92bf07745614853865e1d8c6f28bce8dc31edc7fd895f06e640b22e9d73323d20ce22e6cc771cee0d745368c4e86ab119435986590176097c1318247061e0af419383352d0e1b841aa82dd134606ec93685cd16223c9c1ac8d770e6e49c44ab895f06f640b22e6c2632d0e007412f85d30b9a4a1c8ef929922b256946bb84b30cea32d45838c73189a214cb984675823a129c397867486ab091c05d86b308ca0af437082632d0e0cd432c825f061e175c5888f27067618641aa873724e240ac545902d98f612cc639502b9e063d848a09165214e00b42aa939e9ff73c0c105903a9ee32f8c5458bfe9e4f31dc585837b198d35de7b091f31fba05dc57a46e19832440a232c6b3003a098c16686e10336037c0ee8107033205840b292ad08d614cc292861508c933be8a18be88dc3097c35982cd0c321b8432c8263048e175c6778b8115ca14f41dd829e99df1864ad7830f057a0c9c19a89a3242e44dc8bd862b1ec241c48bd91f3214e1cac19e87ad0fd60e1a30cd5272b7e1862166d61f059a452c239916e8dc3446c893847f22051ace12f86e1027a261c6bb8b810c323684131819b095a196405d830f19de1acc8f98ad117a60dbc2eb8bee8c330d541a9861929f11ace3598b1a9aef0c9c6bb82ec99df5c747dc46b3826204f42e985cd19de1acc5e784c50e721cf436e8a9c99df33bc4d182ed067133be00e8327143a2e04973830d15d64b1c6fc45f58b2217d2516c591241126560b284e68dc3175c37045f38b2217ca370ccef145a1964131813d2d0e0bb413180bb027a01243b483f90dc20a32485d4d51b091b862ea813d064e007412f8397132a09e413b8d25119e1b844854995803a585c58882a9054e2652677c335145b196405d826319de175c5164e7798ee0dcc5854a2d827a066c256830f145a39dc5f18bff18064bcc56a4e77827a36843db83f91d3d33be256865901760c3c35986b502820cbc09e8cef2139379639c873d0dbe2552677cda11d3e33bc6c2827904ee3cc44e34659866219626e9cef7041640ca6e3ceef041640aa33ac7370e7e19d26bbc2dd1346261a668c19902c2) (ReplayFast.packedGroup 6 0x33b44aa86d911a24adc49f813902564ab41668943258e0fa466885f30736266c5af896106fa4b322f9c97d132e17ca4a1c401235a3a7a49fc19b1b425d944be8997059a17ca090c0eb29ba03acb858285074a0cac1988121027259f44c4893588623a7a090c0eb2e1659f44c48431086a06ec0cd8dd900d20fac50f89351b421dec09081e916bd24d6807897c91e70e44851970a850b03ac1fc83fb050a0a2414789870aba10c409e8331092a38a432889e904ea09e421a819b049e4b644588aa691330ebc1d8912e8f9b4994734808e8bdb243c2f6479d89f613fc2808ca88def01bc49a46bba11a46aa35cc4c70c9d19d68b08be88c7f075c9b080c28bf70d4ca7b89aa8bab08042be925f1fa90d260ab83488b9f49b4a8540eba20203aa2b9ce85084f08647dd4351a2ba4082154cf7904163a220fcd121222611f47db40eb83f217542eb80eb057a091c1a88d710c964ba438c82a905060804216843111e50aa607585d50bae07e41a88d9305ca0424325860f057a0a342eb85bb085a10c415444238372071c4d0814886a30d442e7801d01d607e4323859524ea4adcb8a828d0c7e175c15e826304be091c2dd842d08621074b4395212d020aa4170814b00e201bc4fa8e5d2876250c21186f68553091c44c91ab163a56bc52086b903b2085c75841f9855203ac177810b2b760b9c1a885d50b9e175c15e826304be091c2dd801d085a10c420e874703f20e4414181e1242a38040a6872d0cea0b3403783fd09ca39744fa896112ae109c5028cc518b24caa213c36f2012314c2c88c5083f310c421682e70baa0af412f82470b76007414681f913460b344b190110bf641d41fe9146855303ac1778103021656ec17383510baa173c2eb82bd04be091c00e97150d7a33d41468595125a264c0fc955905524a9c213842d0ae51ae658e95af267e29022b9c2cd23110d4607585d50bae131c13183511b260b9409d8109026e192c12f926b1ae24ba4a5c801d086210744ea857307220a0c8218e968ae70a343b483972d1e366222cd4eb05dd108e7569123042e430211ccda5042a085c78441f98baa173c3ce82a503f103ae11c80eb050617542e785d704c6091c2dd801d0c9e0d4421192e9040e257495b92a9143a24fc4be89971c3e0fdc94c8459063618ac5e8442381d608e42eb864f03c2098c1a882830722097c2dd801d0ae6052c4f6814900e201bc0df81c70236231c08e874717ee26c449f87cd084645aa2b9c42d01d608e42eb864f03c2098c1a88283072200742b980df1c9a01c4037810f0862311a2b9c5d70c9e17542e7867508623cd4834423981d60a0c1c885d50b9e175c00e876711f615cc11c86ba8ae70fe4075801d0b9e17543b388fb05060e442eb82390d7103ae2eb826304be0a340758e9b06a226f45c092e9258e15cc68d8280970327b44be90ef140a0a7c7a68619085a0eb24dec0eb04c60d4412f828d0baa173c00e89bd0b0e4ba4963895d0ae64adc9548281252e287469f8e692ce60fdc86549bd81d6098c1a8825f051a0e5c2ea85cf003a10c47af9259137a2e0406e8675021e01041e68e690802567c71d8280937b464468f897d1a7e43c2075c28d137a40ac263814b00de01c42eb825f29de5d34b84861325ee081407583fd2e7d03ae14080eb132540ae00e8263098e097c2eb89bd08623d7ca77970924b2184c93592f7053e0814839902aa11b423415f90c0a0e70ff49f3502b853e2dba4dec4c70d7a26f45fec3fd029526f62188f35003a098c26385d70baa1af42188f5f07e2007426386bd0b760fa420e83fd11ca49944de84e7059a2ff27afc1dd020e467c623806f02993cd689c82cb1ebd391e25a84b11625378e162908c85570aac86f44278bae098c93292a3084e3db427b4239921e1574b8482389a9b47844f64a1f895a287a59ec08920e50dfe1bf8b3c84fb017413e4ced8722391a24dc1e7093528ae3ae93b2943704e46a649f783c627da483c9071e6926360e8933290230ec440844998bc21262482c73f12092426022898c89af135c48445ab8aba16aa349c4b50d2527ce1c88a2a930f10d41a8c42d098612b42dd9277072248244f9830f027a0cc419583a706a217442189271033606046e48e47153a25544c38da10be625f21a8c4c324ee0e440f09209051227cc09e833102860cacb3e90172e1610c41d3867b19da012409884ad0b7600741f38a1b04e609c413a88cf00ce073c0b6835124b9286e6db819b051247dc8c98da123ea09dc50d49f38862007493b9209051259dcb858de303c24854396901709860fec20e952108d227cc6db8b6784e23a5a4f9d02b1bfa27cc5b38ab09bc70784261843107f610740cd919927964b0484e8109020e04046f1944d13e636dc59452098862482293bc431051e482605d83fb07f2091c93b8dfca01b17742ef88589bb32154b85901f2412376480652cd812e39cc1058f20a5834f2c0cc8161248538062368e0113454a663d99010a13b42742929296a50b36c437c4a1d93da52b48c8479d854a287418588db0f3949de9668da4a4e3007cab9526380ea52bc93b822696cf0df41c08b66a4132ca456a83831805311e480819886ff0dc41b2837f188d47de55d8b5b16ee293c5bd91df83a25e1a8e3c2b7238e0ad28d8c0dd295a2c041594cab815201220ddc1bb1955)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x353c1f8909a95670a342bc8f08955b099c1388aac956315e46d792e90aae0854842868913d7078c075828904f227aa557c3f900492ab6431904c955710cc85747b587e604823bfc0750f6a1dfc906927b013a0dbca744aa993225ad20cec1cf081a4f8c0ce4a2984e20a32275c5d7015613aa3c8c8db2b4513ae82096c7008e02ac27a856128e60fcc1f783e309d51cd630982e11bd513ae2758265003a28a400c822d188e077c14644eb84ca1cd49df8105003a56843c884bb09d609c41dc4a2984ca467c8cc8aa914520a34171978a955300741388aaa8e7b1c4c6ef919b0e7928a69f184ea820b02ac082465984ba19624e3c72f270921a600e9074821b0774038916c820b04142ac96c6820b0ff4075949304ca2aa482089c72f160a34139822d2d8e558c2cc8fd9003a25fc514810d020a467c43449c7a926271cb634aa98bae2aa2555c06711c12aa6a49801d20ea099400e863d236a24b2518c7070e06191431b859891ff007447f89fc94531c1c38187331e09271e4bf82e30336262638387031a0d1746a9290228abf586c10590288a53361483344eb84ca077480a449993260a22211cf19078d0e5e3568e2880ab157c090805486d70e9413740e3a04e0b1c7ff408f89521294397873709d623e202ac5d1051215742ab86bd00aa10d4218841d01c600941f5808f1e6a25f2047c5bb0aba157c2ab828f004a14a42928521072e01bc03881e1084635646e5808f0d7a0dac7308a3118a6328c6648a99161e333424c8cba86d72624175d013042e271a071c0e30a4a14a4218841d023a00941f5806f00e224bca7f873714320a3c0f092ad0291038e20e843100aa10d42af855d0aae1494514929708d211b4071871b05d646440f0836b140928a6012806919fe0b3435e8a2916ae291c5b08b5f1cc928a635e90f11452579c4cd809712c12a9e2f085e3174d28c694982cc80ab157c0908289051e10d42188025279614a40cd8a310032015402c924305021cc45394a3182521d2a1a7c34f04dd23a629285211bad239e0ac93448c47137474e439195622adc51881d90c4612b425a84af15762acc47283cf155e02dc1c88abd2b72178455c4391ae6619b484688e70ec623f46878671039e2a9c3bd8aa907220e4c5568aab159e0a4c6cb46238c462ae2459c8570ff25c02311cab50dda22cc55d8a3103b2545c42b87f910a221d447497010bea164455695ff2d3a244c2ee85df0a9615043118aa6a13b1644b4e4ab5957a22cc55d8a310b225a743158ab0916728c40ec951710ae1fe44258843156a2aa4b8a8aad062e22ca55ac75d0cde2ad4b8a8a31155a4274b444ab5a5ee42345b486df0dba2ac45558ab52b7e22a4b998ab2a13b2ab45188abd127e1b5c6ce8aaaa11b2adc8658aaf146202dc0ec908d213a0322865cab921be432c55850df95761cc439f84c70d7e0c3c19b8aad15162ada865ca310b0e176c39f8ab703b257fc2578ab307d25632851c75d26963f0a84ed09d03b2423495e80b70eb2176cb95942d1096207c22583cf009a5cac427883900ee00b439f88e92b1a2acc558865b013a4c9c3be509d896a2ac2846c0b70bb61cfc3c2878b103e2144225972b079e12ccac68ab2a1131a244f5507591fe27e2839d185219d3f4e7e989da899f57ac2674f338ec6252c2e58f32a0d34044830c2470049411e86790e108e643a2121d1b7018d038e949929701c60522120c1e5118e090c120853b11bd410627a819aa057015405f502186060802737c42d024137b673782551bd9403e941843ea0134e4cb3a87c09fab16d4120471f8e3e3c5a7dbc01d1afa41544a589f8887710ec21c87129f470bec1374a2f85fa28bc0e54f79aac22d42375c6170dd6073a7afc6a912fd3c2619582009b97045c6e54305860a41849c64eb18d7a56843294b1196224e921f0d3eb28e20f82756c21524c1338696e8d049377085c10a8ef2916b338418e83131841022604488b50b6a26ea74dc0772d853a267d182092051392e1b98b289c77256490d4e01aa82517c598414f8aaa053a6ecc1e300ca00aa50bd5272a0a13da1ded0cf077a3e9a4acc52112b113b63749479083613b21a5c0891e620d2c50b4dd19e620d2c4414a2f81120d2c51791c298b33cc462c4da5865636669178d938e5e485265ec34b13911cd639a93f29953441c4274b5585820b5c763493f96aa24fa48bc293122d318e631897c927f24fc7254c59a3ea55f43874c55841240ba5c0c29f2c2d070e0e181c117012f4639b872d22292e0679880f6938f271c8094a598d16561a4facbeb1516304a4f4c8751f85186e30d8bb28e7b1cf438649d583963cc459e49c784124102377c5ef0ddd205640a82ff2ddd26f67308a5887370e6c32a88549357455c62a493fa1123742479c6c919111c3e82389c6811f05ac11b808e8db3243c65e412181d6044409045f386660a3a142c07d017d0486090824f81d60a3a090c28501d600741c883a7051204842f9855d11e61c0419583310e1e04e420091ad0af61b6429989e9086a47b413a824f16be390a387c0eb0e021574144801d127e262436c853313d21844309843523da107413a870f12872d7c0f48996927f15744ac470fa5a24a1236cc01d0b9614fa2f9c12101d60e9c1d28391050a0c3c2dd801d06560cc421884350ba2007c0c08dc90e1e) (ReplayFast.packedGroup 6 0x16362c68a109977007465d4d078b62341a55cd49315711e460f287909bd7153490e4da583c23692250c1091bd506de0db84a087cb524c1f24adb8e7e2b6a749c05d2ce12cf60b38f28838706d40e1489981ca2cf21d9c3b3113137360ed914099a307746684a2b83b228aa6ddd303228924c62ac8930943704d450d4d6f8a9a483a61bc1e5186d0e4e1c98dba99f7158467d49c38e02270a4d8c0191361311ea4992448a6314c496144a1838e1282591c01d23652af62ac8f4689a31b2426840c5812203124f5c01d03ba311a4e7c0472375251e71a9644918b0cb4143488581964b544a0433386660a32441c25d261518a6126905a85330a64856455ba4ea5cfc2dc433d92fa0c6c5e54123867a048c7f5433d8c523fb42ad8fcd067a3c7412c91850432085c1068e931f5a3e144418f692919220e2ad8fcd110618a47f6854d067a3c741e287fd239a231219ec33d02470ff40918e92867b3fac4f586291fda0864749820d1f0a01644ba89ff1f2216841068f85025e18a47f68fbf04ae156c7e6833d1fc6220c2a683eb125e3f3c1e29185241e200c15e8dcd1b421644420927d05923f6a441c55b007a3f32091c20b042a3e140918fac867b0cf4749821907f23faa19ec3fd067a3faa344c69f2e1518a62188fe68ab70fc42ad83f31d25156e10c8fea867b050c4f541238d1215e49bc820100320bec55581231fda18a42ad8f351f21048e2bc820105f62aac9bc80191f7e156c4428123067a148c1228f908d13156c19d8d6f04e209e47c888831e6a2aaa2adcd6f0ab63fb434489468ab715e42dd8abd26f2080400c82fb02462214291855b048a3f347c8824d07fa3a4c7958da1186922162bc8201065e1662091c57904020bec5918739110a1664091828c910b156c7e685bb139e0ff44428e92964716ec4e783fd1d2615e410082fb1ade2c8c2ad8fcd110b221440387b11f7e095cbac8c34957b16ec1fe8e931ade099c1388279157a3e442d0802f139e093411291cd0f5207bc15e8b2311d23682591c57903c616643738502957b09c47c8827904ce35bc4418aab164609c47c88f1d04f215e413380151ade3efc7cd8abd261a3fb27cdc2711e7b03ac1324b2387fa3a4c0178fbf05da36841248b2304c63fb44e785a103de491c112488385f6547c9d8801b13e2220a79ac33d1f7d3cae4e782191fd61ebc40283f1110b22147e64df191a6140c01249eb842e3eb24a3c5570af227ac96348c584e2099c4318f9088cf1dec4a3938f08cd1dbe026876f2945023e015804f118a37c40474479a1ea438423c90ce9e4306443894adf86c22b7a784d3bf2c0212ea782c72f0e6e1cfc0ce4ec784ba4f2c141824489330a3c53987310931229645290c09d3b13c40cd4e41937a11b248ec1dd123938a600e900086f30de40ee84c72596375e055837f83ba0074a85945722fa49b21bcc1111a150d7e1bf837906bd36be0ee801d032e066c936807f02be00fc8b7435f97de2cc41af8bde86f31bb4720836d06f22f4a685d1b9003a07742639134941b5c24953491d829243bc00e925090fb13d40cb487b952a4e9453e423790f608dc09588df020e040429d96e8846f041c08084c702c60e4c0ee82370d5e21f431c807d233121f643e84c702124674491487d83ba0e4c0b184c70202041c357823701020214118891d00491abe00e805711e908de08484c72e2a1abc4918a0d0322041c084810102c60e4c0ee801d0a7608dc43e88f4941b0424491810703ba00745068635118e08c41454a0d9cd20214815492382c646c41a946af820e0404263816307260774b53919d134e264429d8a0d26fa49d4a274669a34219a234fc6af0d3e342a43dc923086621ea6cbc2171b29361614892f69a0f09d4b2f4cb5996a3fd267fc20d19fd0d3e30b834e99ff33fc12c82571e4133fe81282551e5533e612a82c1230932ee4d692869947081429682ba98a735c41734b578e6e1cbc282902095b71cbc17f870e806703ac0194acf8c4218bc2a040338c8a21a401948ff91fe33e255dd2752e7e2b6a559d21f0f5e1e043d491cf006a167c03b840f26da027426493cc837306e40e3814895630084008823713252aae555900b041a42cc1058ace955b368460c4aab95662ac407590b515563b1c5568abb1e792ace5588ab301d642d45558ec7212600bc138904d0b42153c12382670ffa201c40091cd0f62483411281ef06d22612555caab07fa42ca558caab21662ac4567c3fd1d8d2ac65588aab216636bc559827903c615e455e90b5155a3cf4138904d049a099c56787b910ee107c84f4acf955a3cf44028abba6be2aea55ec55721124ba2558cabd15623b1a55ecaab21662acc138904d157a464485a824d07ee461484d4abd955642cc99c857925d20a3c44b8122955b2aac55690b2957304dc9274aab95722aac85a87b515792aae5558abd842e4212555cab304e2099c09c8aaa956f47ec4314aab9f3600e48268ab715563cf255bc54910c61ee440283c507e6426a559cab32166086476381e326f61484a46852b156e347a55dc42f21352ae610c8ec6956b04045904ab395663cf455a90b50af2080497b8d691fb2426c38a904d049a46148c88ab786560a3255ac5790402098c974889702460a1a559d37d1d8e2ab65568ab3156308548424aad956242d455687b9100a)) (q (ReplayFast.packedGroup 6 0x3f3420f8e329f9b140427e859f0812473c3fe8d4e9f7f207c421844b0e42135214ac2950d8a50627dec07100de23844ef45038ab21aa42cc44778f6e09e428141f9819a11dc0fc46b38d662f8c5eb836318051bde9ac96f4801f003c00c86f69f772284ac18da29a0300e46804193803a14ec11681929f670cd46854fb1aa1605841bf4faf890211cc7eb4fad803a041c094849c8327231c0e54119adea046493681dd1c52064a497c11d125e489a5d8d72714ad2ebe2178400975b1b7c8c687108e331c6496284d71b392e862c8883f0e4a341252bcbad175e2ec42c88a57115a2e827d1cc01186233227c9c5c5268128469df85851421365e85682992c62048a1cac3950e1d36560ab834498ab36546cb8c549f23082410b90449e3719ec0e74f139e26083478d4f898ea23f424f2d49313c92526a4989488603524c1804a11a92628424f1d49313c50aeea4982ba9947524c6514f05a9263c1234fd4930d3d023ea49808e8d5f524c3574689a9261a22784d4931e11021ea49808692ef524c4bb419da9260672311d4930c4528c6a498a309577524c55d4aa9a9262aa2517d493145d0d3ea49834e8bdb524c2f64f85a9263fea5fdd49317f53746a498dd0997b524c65e434ba9260d2a7bad49321a93166a498c589aff524c6bf49c9a926272236cd4930db136b6a498dac994b524c65249d5a92627523a4d4930e911756a4985d49ee7524c8214ddfa926377a607d493181d33c6a498cf0953b524c54e4189a926062261bd493186d3d1ea4991f0836f524c0db4cfba92633ea798d49323fd24c6a498930993b524c64e4f17a926470a55ed49315793a16a4991b49b03524c7984bd1a9262f42513d493144d16cea4985b29437524c50d4d25a92634926acd4931ab1281ea498a069427524c5094bf7a9262fda4f7d49313dd2646a49899093ef524c4fb4099a9260262027d493009d15eea49857a9103524c440440da92610324aad49312a9243ea49890e91f3524c47c48d3a926234a467d493119d1dc6a4987708e83524c3a0473ba9261cea399d4930e6534a6a498d288c77524c31d482fa92620ba31cd4930c7118dea4986368683524c1a04617a926185a2a2d4930a89015ea4980568a07524c28144bba92612ea21bd493086d0366a4980d8839f524c0e741cba926072a44ac2792cb11a966608ccb18f24bac586445985c246f2153c25d01021a9444a86a51cda116415386a51cda537c6c08d710ab20204a1a8bab05ca0a841028e96854f1a9473694df1b0202040538241054e0b92352c0810c9e52a46c0823727f250d40a586a5251a0a3a41bc291106d37c607682ec9a0f0754a19922d2e2d334ea49957d0e752ee66c0900e96d7524c4bb824495b7025c56a49f18022472a4afc0412379240ea498df0902b524c09980568dd7240c68394930d620b7428192410dbe524c16e80dd15b6163492088150dd5240ea4982dd01ba2b6c09a890313e22dac4af895d1fb238fc1a6965f039d2dae16e8135120627c41d3895d22860a324f8d493145e3f64985495fa92608ac13a92409207257432a449da926077424e48c5816e02d456090392cd9193623f8481024515ce0ee8902896f121474843c1a9260f02213c25f2a650a5e4af91bc819b03347dd80bb07e23eba066c5870ae602ec1f98fae8177109c7428b6b00b202ec7de829704b2093478b80cd1f110a5ea4989f11f76109c7428b6b007a016405d8fbd0a9a0a5c29583c5230a1ff44038801042e473c3c1920d1f3a19341388881019a0914a468f1705f65bbcb9084b717723eca25bc59f1bd64c8425b80770be2103c49d93c48c9b27c47dd8f471f620a5c10b8f9d01763ef42a6803d078a1ff48e69185057a14b42908569084e3a145b583af1f12168490886ed19a6189c091864d118a107c1978fb3291a099c43b48c59f12109c7428b6b00b202ec7de8f1704ca218c13388c4852f27c47dd8f471f6215a42138e8516d64dec13382711f1202ec7de85a1007a27c47dd84271d0a2dac02c854d075e0f148c287fd042e47346698f9d044a541c14b8f929edf1534a4588769e8f109c1f58e8496d73dd44f8820d1f7527c621383fd1d091ed62a683c4884f109ca498069077e02ec7de89f107f23dbc7a38289051e3e241d283a7049a2dac2bc8e9304f2482c9f687b51832185c15e8fa29edf0fe44f88f6980d200927a3c9f100d20a241388b6a9cab524c72a4aad886609924f8c3f900d208545b58f9d0af2482c2bc8247077e4fb43da8c1905f6547c15e8201003623a413c89f10e1d1ed61df93ed155902ee7a38e8501763eec10b87b51f393d1e21380bb87fa10b47a380bb1f3a08547424f4787fa10b40908aae93c309e49bc47078e0e095412c912c8e0f54447b7416b82d60a7c49f87071e7905ae14f8739127e1c1c1ac816b02ce07040df801d015200ac146827913130ff44f04707845608ccb2f45fb803a097405485fa8a0b1c0c3838504917f22fc7b948c5918a07fa4a4c98912913cd6259953e960f2c1c8914ae7960a0d8c5734f2b90b60eb2510cbb9087d152e5108a1f22f5146e37a854b0a353ca6198828e84531bd42a585a129d221948e687c90c0608a20e6c3b103990c061808bf6907f1d5c41f4f1d8a5a1c641024a118a7e2344487871093630bec07b4023804626c2484d4931211) (q (ReplayFast.packedGroup 6 0x6940848b02834b069438e853682fb13ec2808c9f199e00c439181ab034a1c742788b0302fa3f4417b8bf2882b13ec28080310c22187c39181ab034a1c740b294f916062a3462442af80620f743089297199e0a5c2d483bf0dba212427781bf087e157438285cb003a0abc29f86d909865afa1eec0ed052e333c1ee85a9077e00c420a951909ca10fc39687392e6636b220acccf052e4e3c278891502fb333c27780ed0062187c39185010356069438e84fb082a05f43cd88a30df632ca20ac50109f6312466784fb09de14041b78cb287bb4e3c018861f0e4606ac0d2871d09fe13ec62b8415084213c41ee4415a71e13ec27f8c570062187c39181ab034a1c74a8c899519aa0f765468b12863320b406b42f785c25bba14bc4e309f6140414b8c2909fa32b420d841d082610544f38c9f0f3a00c439387230356069438e83df07ba2ccc4708bf316063f446598bad0dba49544868c4918d62bac18c829305ee36ea271c4fb0a0213f46568413082a279c3ce85a9077e00c426194ff01be138ca0f82af0ab2205420042978f3a0a5c9008caf027a3982657c50109f613f4656879d052e4fac657858309c6480409a8e93105d32bea2e83e723d12a361b79542852f106c01891a11a260a5c1708ce50c264a5ca4884c3083a049c96481e70e4614040d581a50e3a13ecb6f8bf3082632bc5468cb1121a32cc7e88107122932c627d850117e600c40d581a50c9e32c4b868c6b063e228408387f7122a1e6c1b9925a99cb51e4667429785c2184c14b4ccf8a0213f427d8cac8e6b1cd422c480faae61034a6e45a9811616a44078ccf0a0213f427d8e9d1959333e6ab850109f62c0c0bb8dce901f16a4215819b101d246e8f194be901f022c215880f122a05dc6f049158a0213ec581480f901e10646ae96cf102e202c7e7890587c6356a407c42b07e63432345c25505aa351a2d4c08b0b5215461f183eb19fa08642a845a99bf616a434547299f9e203a2d4c5a90e52203e1fe8cfc8e5316a40188215041636d470d8d788d1716a43458e03042e04e46da468b9cb616a620c83f107e6136c40688192d9e38b410c8d0289b7530c7e78d108117022c3948d2e81cf1444b79883c811735042d484fd09fe039c6a285470d1620f442091cf1052200c0458d3908e60f1c002845e8117022c68e80310c22136c69b96d108623522345c0e71a8a00c40458d1d0b5213fc27d84b9097a11cc33e868b1a72349ca4882e309de193a073c0e707d234ca073c80f19ca039c41e880929860ff46a240e7811634744078ce50272349c09980410b520f3c018801d095a13fc27d84b9097a11cc33e868b1a723514597861101be039c2ac941f105e136c6d586af010a2412407c5a90116347401884ff09f63f3c4078841097211cc69c82150432349c48a8d4481af182c06b891a8b5334f466785a919c9333e69e83f91a8a48cc3fe88091f9e0f9c69945a9811604ec68e408b9a82022c2158d2e8117022c01d84811a7a16a41fc8d448b53151c218841b1a9234dc8fe96d08793352c98d41b18b5210da045c42b1a5e00ec20d8d3708620f246a44031811600c40d88729885635020d8c42f0063022c0d88d190e5200c46978e07199e1ea4b6c4ccfa39e107c341d6d11be500c601887290d0606c468c8e211cae333c3d488091f9e0f9c70c4ccfa4963782018c6831a2a1ca40188ccf0362107c72b83c91c5534563418dfe8e531a0c6ff86831a3234543948e331c41345669586830362395c01e83c91a2934ae3418cce9a2b107c7154ccf81163502208c08301021042409c50109fe13ec25c883d108220244018e0a87930f24b684683811606c4219841b1a9234dc2cf96d1239e219404581b11a923464b6a8d2a884313f427f84fb19aa13bc66743db8a0213fc1ed408b811610841f78e628843022c0d884211c0e0fc41f98e5f04323452210c08b1a32140427f84210aa21a0c1f883f31c3a344402683d5101a2064a8484191c591a0e2a8850109fe37bc70183fd19fa01341ea88130f6200b43ba8dce8aa30f8c1f48e028843022c68c850109fe13ec21086831b1a0f8c6ff841b1be654242a8881a9b1b34640458d8d1bf737bc2158e189b1b108434184ff09f6530c4078551908212f2210cdfb07e60864684408b8842022c68c85512db606c46c68e310836395a6c6c5512db600dc3da87fd1012530c707841b1c3110860458037036236341fc83fb1c3a397c68887b508423f3a6c6cd190aa25b6c6c696de811734642a896db07d20f9c713808b1c5a106c7294e279a32363623f8e210836389a045cd190aa25b6c01b808b1c4e106c72241b19a3210b46c685510b76107421881b12db638aa6c6c4350a0213fc6978e6707fa0fa467e8def009a0f544068819083a5b3c6f944119b1a10446f94e679cc637ec68c8e030d06140427d81210d7a32c2731c3f907f6396e701821919f938ce09d8d0c9c4311fc7224e0b89f20f52045c4ff09f6022a6a5c4212985022e04592028e5312146b141b18e5214040d281b10e3a13ec54692df195d346668c8e67086a10b420e8d4b1c1638cc2aa96da9a33346472d8e0b1cc63884b978fce9cc7346410c83e91cc53f3e28084ff2d91396e72d83f11cc5396e10c8d199a32396c1f98e0a9cb73f3c6a5854f1cb6106cb6d8e329f9f3f3c2178e0a9f9f) (ReplayFast.packedGroup 6 0x4e3462992a6810f0164020813b027204a40f0801d08b2037424d895f010e25dc3a08f1d2e2a4854397872d143211bc2538db71e7a0a245af826722f6457c88d8f6120e2363c395408f80b2010409c812903c23a4c13b858103fe023c03e84e392ee3cf4144416d808200744f98639122605b427b44db83c2046c6c144b98a0a5c22250d58f1281126651383ac88bf2dd495f8b508487090cb95418b8316242222ece7b04ae39ca017c02f2c0910860528048882b229459844119062171a205c2471aa235841eec08128690f6e321863d11b62da21e9ce4b16950bf66bd8d5e833b184c0ce864905fa0ae40af8d1303ba21f217eca6d0c260f4c17e978b094209cc14642fd87a64684536813505fa18d413989b705190f4e0b18a6d033a192429181dd2a16220c4d3910c833b13d406b819d288a066a0fdd1b728d9067606b86130ca2184c16f83d2831b10d43808705031a073c2eb828904f20774384890f28a610b40cd8101020e048424c418d8e12063456191ae831b18342ae865101af1d8c322818d0e0207ec06b801d0c8606745098cf123c907ee0c6863d0c8600542eb8288802b099c00a88da831b08dc3b1863d0c8619141ed978b07ba06340cd8703003a542c8778161033a1e44132828e831b0f741ed801d0c7a190c3b1840b031a041c0fd8703039e236c14441fb83ba5e2c00e87630e223c244f581990db6345c0fd8286831b102c1ed801d0c861cdc39f869b11f64efc0c681870202041c357974107aa377a205c3dd07b60074321826503ba0404083840b0d3623ec9df8235030e1aba205c3db03ba0f74132810509d61d8c562863d0c861914758812d12ee1e440e787030db64f1a204c0ab1cd90f761ed80ab23c90f6e73680ab2dd239b427581dd0d3a1d8c562801d0c7a190c46d81cf0e061b6c0cc8161278d0f560958129025a00921e9c10903ba4efc957839d28224ac43a082bb007e238c02c830a852b4f546aa400180020a521e4c0010ddd0f1e00092e0878700048e9434f8002521a18cc0010f450bde000885e836700040d9429780021de2120c0010f4106ae0008886834b0004430417d80022172073c1dd12ee090206bc4371ca9023e24d88c88117041c24e40839cda2ce202fca1f0a963f7202dc5910d2500c60008115071a213c42588390ef2551c249402b825604d44844005869e3682001c5590e6614fa000c00107d20012000c001000a000c1fc8e14800b00040158e1d04320012015c00500060f9c10c8e48800b00141e483eb000600040a18e14800b000c0028dc307f633ca002c2170006000472483e71c39000e0018005090200ec27f84fb078612e2002c00101161544002400983c251f2001c001000600244828d568013000c004802b026604d41f18cfd042a36d2015c0030012022c00e802b0062061402788e08063000c00e808b008a12b401588c7001200c4623824700b60f8c02f841f07ba10d430892972922037c6f991cf1c0e023c432854f082a475a02fc08b008a00c46fb83dd10361ddc06b84591b3500ae045803100fa020c03f89a7105e4684597802b087210446fb83191b3500ae28084fd09fe139c6534009800237ea002c42f1bdd000e0018005011600c4a48804500561cd400481b503160784b77808b09f6016c20f8435269e56bc6ea8fcd1bd1016e219808a8057022c00e80df008a000403e802b00be10cc70c4009811600c43089297003a524402284ad000200240df816d09be2424171922700b63862004c0310c2220bc94b400581165b7c219817c800700f4045800309fe13ec23984b909fa13fc41e88411052200c17b845c800710cc71c400180020a5c00283cf0062140427f80e7001238f46b38611252e398400183db07aa0f4c6c3804b0aca0812004d4c3000700240458433083e000a073c297011606ac004850109fe13ec24084b901ce204a004c001034a380c21094c28003069400083dd102e202c00440018116107c2198001000738ac40688190a0213f4001851308110006045841f0a0213f427f8fcf07aa0f4c00380010a220f143fe91cf08160ff46814297834a0a5c1e38cfd1f9e1086406881907bb022c21a841f0d06381a1e3c297034a022c21a841f1c0e37ccb6888171016530c1ff8e02852f5cbc1fd8296855f095c89d4005811610bc002808b086637fa0d2c42f01150026a6187291c05001628084fd09fe069423982af08be11740028008855f140427f882b0eee202c40183d307aa144427c41a5811606940d5c4331c8906960d2847b0356035c415880b055d06ae1e38fcf10121ff4919808b035610cc0188e531b4e15643549444835706ac04543c7878e0f2604584331a190f1e045813b035710cc6b141a583561ff440488291f9e530cb6681a4835713f427f81ab08be117400282f78a2a0f1a0d5c82b10163f3c0d594c3034b0694157d4c3052e0ffc09d8d66852f0fe426d41ab9056202c7e783c9034a0fec1fc8d10834b34241fe8e488013002428a897b07a905f62408d62811706ac218841b034a16a4045850109f6245464f829702fa05dc2408dda82fb05f42d4808b1aba35ac2a696da852f130c3ce41ab811606940be850109f62c0c6f081771ac5069627e84fb0a0232b474e817d855e00c41ee8ccf052e03b42d483bf0a0213ec659817d0e3610fc62485bb2e9a)))) (q (q (ReplayFast.packedGroup 6 0xd9c2d640998e0a0262155c47305551b460848fb2824b04946a94301837e0c0214cc0ed0531188e3968622833b070436d40238022008a0c6c18d033900be01e802e8c2b0704368434b83820d2a0dbc615036d196632c828e8c2f467c66841c98c2e072238cc3b10edd108e1df84228e2b09443bf44ed82de13b21e4c5f107910e6e1cd87b28e030e646dd46ef9f2222da372c01d1665188e39c8622860b046c18246db836a374236cc2bd14391b460da8cbc869706d41a546c1861a1b042428c54861b0c3410b8d8a8d83096c10b82091f011abe7f2914885770aec176469f928a50cc0d4893710991a0e99e946e8cef092c93246418cee1c621c1c38303aa17147c987212655135e1fe802488bb1904ac596430cee135a14ac7571459079622e825904aa3ba20c0c01d0d05007e14782950eca06340c0801f255e0e740f28280852b0a3c3b293bf2c02066c1ce829505011a6e021848104b502ee16782cb01751a0e05580a113be07740c28ab50d5d194621a84330e21192610e86d08c6f54148d092948c1b0a7c2eac22b04c9172e7ab80428b8f2854b9a8fcb090645422d9cbb114ca2ffcb7f8c0088eb180423a848f08c11486290852d0cd63ac22d8ccd308dd16bea9e854486d3370479682491e7d0a4e365829306d20d122d6c157284d169e70094a68b4b449412c8f4e8adf25dc13243b9ae7e0ee22b6c3f10d790fde35e83f7029514fe06682cf2b91145e8d282571ed511460a5801d21de00fc4ef4263904a06920f1c8e925ad06c621681212ced0266399809880f70c3c71a82151bfa15e41f88edb00f64b1c218851704c6009444b869f0a062f3a03dce35042a0c3c6fe83f10362078c03d8e3683c70fc477582d11c6d06c677482471ada09641388e7308a255ac38a89031fb101ee15f8eb90af2156400e86130a7e01ec0f186530ca216c44a88b2480f715e42ac801d0c2614fc03d856d03624b1a2b6c07b05c2033415e85791dd2153c01c8559003a184c29f91eb0a063a1421b8ee31aea1b940f795bf0f5e5264770407b85c2033401c82bd0af2156400e86130a7e1cfc2d382030b6227842d78ee90a062a847558d750096280c76f854f08da01ec0f794771dc1145e1df82151bfa15e428b92c70ada38dc1238aae8adb007415e82d1057e3bac75c85030c263ccca774517842a0efc7398dfd0af210fc77482590a2e0b4415f8eeb1d7215643098aaf25763cf228bc3bf1c6d0aae266933129e909fe14182451e79092e037807113590796487930b12ee490c13a8d31039505ee880828e81df37341368af880e71cbc39b873f289e1dc2021c0c11da20fcc07790ed219a010c039803d0512099c138905302f6079420f8f6f21b90796077804300e60a24138905304ce43b48668555007a3d14a45886281df01cc0608ed1219a010c01e841d09fe10d4147828921ba414c7a28267049616949318173002d01ce0608ed107fa481a021d0e900e610e40214073808642fc123827f2021010e0778f3d217e030476880730086481c0f2805904e20a349bd948d0a56078408d8d1f242a0aac5b54043848e0304768804300824044169c2d504b503be06083fd1da1030607790bf018201a4834827f857a0b0416a907f04b6560487440ef8b660fc487540c19ed203ac2d990eb07e243b403490cd1c3e082c00e90691e8a00b43da8801241a201c3c187fd101247342d990eb0af2153c2d680731b7e16641f490d7009a030407783d70a2e15bc2b682d30b8e1d441e186f3217d03be15e8579279e218c829827f12621eca060d1cf075e00b42cf8077013637ac9909509297e103c3b580c10bc246fc1c080ef02b6500c43c45b38b0e01a436045ad80d241820f1c57903c624c44bf418b831609922d4c419080115ce1598b01056d146612e88830a31001615e800513d915961d387688aa30934837454ba99a3a7a29bc2d505ae048a291c6370af6100228acbf702ca1752289c1d911091446147822f051912e67d6857284b73e9c12d842b1f3d096e7d3825b08623eaa12dcfa704b610cc78a425b8a223a0c1fe85111d063e7412d80370a9a3e9c6a79185100222fc15e89ed0efe3e1c13884b926f514467d3851108363e82288cf9d04b6153403b859f230a379c1c082d28a0b5b5c4314501a6724df4963889704f2474433844ff84e20a2227ed5591a4113ee0ef941089f3195c0be40038d3216cc00144eb8c9a3d62271c04501b23762018c0b70061129e06b8712893712cca36435383c20cdc74a895a861b406487c423f9ffa0834840416d82da097c047416d84be0a3c0b685ad0bb21574b8a898682db097c14785ad00aa59dc2ec411f8e5a0d5a047d677051d022e045929f1dda120477d408b9d0e3a342398e8a810f11aca958a9d0036047cb10830c80fb09dc6c04017802e016426d9339254e01f448982ef1ae21d9c55d407d83c2005c0a481c709b64924953852d0b0214840df933904de3ac41418271128614842968eb112b226bc4be83ab06a62814b3e823f1a45005e02c807d002e023c0b6401780b204ec09c812903c2007400b8fbd0322138a03ec059008204ec09c812903c20074043808b1f7a240403e8198810f04e40948059010e126c18281fe89370164020813b0272078400e849b04ee356224dc0410042043c09c808712260784b8a92150e5e) (ReplayFast.packedGroup 6 0x13b45a1431f80d2090a18acb7506fe2d8c1c28391062a0d4c5a88a8b061e39b45bd84b52c060c7c97d8b37165a562c5a1435387460d4c5bd43a386fe244c59680f3062a254c25a8631109e20d4244844d21fd0c561bf86570cf219b459b8b7b12a612d4427888b2c062d444898b2d062a0e56318901a870b0dfc27a837f05120774027828f2f161d94195819703be007c0af91ad129e274a1bfcb6316fa0dfc1c28391149a12341e08b7b096a0e541d143c196fa0dfc1a98b511ef24e921d1cb2d061e24cc7f8901d10ae2d0c3fc953913b62cdc5a8835306362dea1cac75303b2143c426886d2456213c41a8381129a03cc319954b02a61bfca2586c50d8e20cc231854d08210e161c88b7d16c62a2c5a8835309862dec25a954900860cc4596437f949a07641bf830f15162d4419b832b16f62cdca648b6286ff0774027811d098605221afd40f0fba3cd2125cb5106e22cb45058f7906be0c3c00e824b24ca131c5bd80ff16c50d7ea918317166d0be610d821305f10d362d785b083430c8c2c881a107461c9444941df809e24820cbc1df02ca013c0cb425fa03a025cb8b42458e0613da117c94b259d06660278ae2832323b44694187903e3b0a095c1350256311a086c10d030b02ac147410d830a2fa40c8810d05be061a086c04f19d2043494e4191809e06145f482ef009e542c0c28be902c2077498783270322050c1bf419182ca013c93684ad098613620c5c04f2081061e0278ebb030a2fa4a85816102ca0774987837f095a130c26c8327133e2bb4971807100de16044fb4185809e066c27a8c77057a013ca85816503ba515c9878465019a061493683f327da5d0c5db93bb1e49061663b8c950c66119415e8c891882013c2568185098a1364640846b25ee113c5db9118830b325415e86d51926193c940889b0fbe219c1488da0818b02bc0628eba823f178c3e1887524a61924af94119ab861c9a083c021212d003e00e800e820302bc0d492910501039eb1a8e9080cf013c0ee92cb00ce375a042cf7705aa593a033c04f285602140a1804f07de10841f3813106620774965801d0c6a072c24e815f00ce02ac79e827f04e20612042c04f03ba4b2c00e8ae307f6114202bc119009f013c07580570156013a02bc187233213c40738187009e047c13291a70a66077400e81010382021402b97151fb216d429581070a76071c3a2902d03224ab474b801d027a0cac1d389cd1e35061e027811f050604240278199037e062c00e8107033224040b0818701ce047c0c88da5009e5c5412e95b31d4e4ef42998fd905d604f409c83a70e6a185a0ccc0e70212047c0c88da5284a5c5431c83c113de281cbc5864f2322265c70f4191809e047c0738101020e04240ee80ab04ca0a0c0c29059032209120c2c52b04020cac6c996fa823f047c514804f01d6077408481070202039c08f8185033202ac00e818b037e04a4096811b0e8e46b455485a88333070429d88d70a622fda0c2c04f01d604ac027811f0202041c08491091452062a08fc04f023e02ac79e411f823e013c080810703ba00740cc853b032608bc0df818502ca240412f806f00ce5d44394423187c6286a0ccc04f04ba077408f85112029047e218811e8323064c4bb811b17ed047e0278109020252ac0ee8187020e09940c9828c81cf047c073828c823f04040838163023e04ac09c813d009e4fbc08481dd0656248c1188c371d8e59040278109023e0cac49181dd020e04040b193ef01ce06441a682311d8e146411b86df0c9e04ac61b813d0e6e12a4374952d0dc62fdc1cc81390676091c0b9858703320d7cb23839b0b660e144be95410c4218bc3f48c1714de306c4c1900d15450d7e2c3864f132e266c2158e75135640cc52b89571f4618b42f18aa30ffd06665558199132e0b0429741999e0e082c81f41918656007409c813d06ae2ecc292957d074e0e5208fc0e7009e058c11b8101020e04240ee801d051a48543979197023e238402b899111ee0adc4ae8e9681cf013c0b18101020e04240ee853b2bbe22ac4d386e304dd013e080810707aa013c28a88de809f0f540ee8101020e013c28a81ca809f013c08381dd003a24041af8289242a1cbc07380fd83ee48ba073c19102120d7cb8a864f009e06140c3872b07aa04040839425232225f407e8d731aa2066438380e70d0a3f6412b918081fb03f420a435f830e0644027810906be066404190c0833306140c3872b0b4906468f2804f851e0e9c0ee84a32e0a0cdc39583d50212013c1e0802b1bbe1cf40b096012b5633ec9e3404f851e04241d381dd09460cdc09c813d0e56040408381c10a7606640c88f21050a5804027897f19f610020ccc1c109ea0662251c101020e128c28ac53b0511128e14783370212193c1d3832b027a1cac1ea810103ba0f0401586351bbe0594a128739242614546b982790b4e23e41dd917b0946265a39cc3d51bbe0424015828f066e193c09c872b0e7235cc2d38e768e7304e41ea8107003a1274033828f06560f040b083a7066e040407391d90a6616d439ac1251e611cae737828f07aa042400e97152cee0a244b2874b130e01bc012472987c610fa393cbeb06c62f6a161c1db03b22a1a114c2c304511c8e6618c9f166a31da38ecc77062e30aa1b8c37306e20e4236dc25720c519063208d9c8b5b)) (q (ReplayFast.packedGroup 6 0x740489251031202bc45d4365952e330c0ec804f003a0d9463c806709f6007c1258c5119960db41d0809124a25c5466493b510a20e743c58c01018e0cc403495bc8743330c1b28c79003e332c02784fb18a2019c125836d152e0764aaa8cc1276a516c42587df049a4e021b2c01f1986013c6658a9703b24ed442b87f907421e1c5b142f5852237c20c8c01f161a2a5c14d8c7919861d842778cc102b23ea45b181d1003a143442b87f905ea131c0c88c0112a20dcc3fd8c2c85eb2a5c00f8b0d03a20a6c63c8cc30ec2143442b87f92e02332214dca97122630046618365053659dc1419715061e0cac5d88cc9185a02d40f984eb109e212c3eb923129020bd41348c5105220874973436583c214046288365122630043b28a970aa2025c5b185d72cee57141418713061e0cac36e8ca50c3e378c61687e3198115460f0850118a22a5c65080b702ae0d944c64501ae1a39bc1d5401f89ea007a1cecccb0d962a5c0ec8c311b7a507461684ad09b50a6e125891318020df46618a97012e13bc660859b245621343cc878b02b20a6c06384eb095a01a4664833700490d961b0836718f2244c600418b8d3e5e1200fc01d03ba013c3c382890316029c0ef91af02be2404125941118a230041b2839d051e007cbc5876504f207dc90980051cde26c448b8c2c89d71d6454b84b983b21432253c04f253911ee53e8c790b0e31dc228c8ad18c910a6027891e877b1c5c39085f8874709941444397809e273a095c04f025509864d683588493308c3328c8083cf4c7c428878b03b24af410d88ac82f759dc8c74113803a044cbc5828f03320fec228411383ce044c0bd41e789ea129a06cc1c1036a036407282ec836f0474232419181d623fa090c04f1ec503e603780710971022e0278b88807700ec3ca87b101f253b407a8485090211ec067808b155604840c890a1214e1844a69974309ba079c61a8895036e010c9008217267242a20dbca13036d079e3ca80f9090a00eca76808b155611ec24081912142184485387b1200a30d4104820d008642a435581b79b56422c12b90aa83230fec090c79501f200eca76808b08f6120409090a11d7e0fe410c90a482431e5407c803b01ea033c24294ed01162aac24081210986534a090cec10432085410590a90086386c802408b80761e5407a80cf01f211ec07681210322022c0f38261136209240db82390d520c1e2ac92d684c3079c0c8812104c2156474f42618f2a048404580ed01f211ec0c881e7072e0e14124c3bf1dfa08541de41e781160e140458191024200ec3ca80f5019e03e423d87b1049203dc0f342498c2609241d18c351d2e0b7ca788d3484930bec0f3c1e71d9e085c1d18efe83cf086410a83a321c5022e0c8812100761e5407a80cf01f211ec24080ed077e079c04582150416010c4d8903483cf0644090879501f21ec424081e7186a091c01282df0592252472141e79e0608541058043207606de16f82c88323048401d879501ea033c07c84810f6203b40c8974303ce06dc61a83072236095c124917920e20984214871a860f3d8412a911a836f06dc61a89b31b6215743848426836f534c0db805907d641720dbd4d30c2630d4123830707da26f473082df1346507c0dc83dd036e0622183c3071bea11aa0f3c385032304843ca80f908f612043d880ed03220fec61a82470c260efc8b28d431b5653c47a382df22ce085c0214191986a095c8898c3504ae0ffc0a190bd042e445a090c79501f21ec40c883fb024106463d88c350f621e5407c812108f6121407683bf09d60644780821521cd0646242824703ce03b41df861d2b7e14045118ed909ba58a410c90f905120644138862921f5140610b8209042a3c3c7858ea509ba0644788921f049a39f44ba8eb68323064496344eb870a157c7e4857905f64a3c13886b525d215448ba41218902121407683bf075a30d412381211e0e0094105850082430efc0768485090230d427581210085140681f82c905f608f462f41218a0204842e3450184ae4482275c3bf01da30d41238481090a085c104905f207e01642808e252e6a09342754451809e077496584508a2702dc2f085128adf013c4c74519809e13ea12fc1d11fe248b412f4515809e342a284c3231989140e0278dae89b303ac037813302522ccc3a0856e898b17843ae942c89470b741a943a38ab23d7c51883a288d72794a1a4465809e5bd2231ce47163212bc58a445f80e201bc00e88c7034605221bcc04f06f11086182948c878f055c36583c6882b153c7504411a3ce0ad21e0c2bd1a990e8e3548d710a050e561468f9b051d0e16261846c86ff085c10a8e7886a70374027810e867f1af44be43158d960cfa125c28f062a2db45b1824b07222dd42578a4d2e2a2dec32d972b109e212c41c884306a613c45b9837f09ea2df21bfc44f095e1f9a1a9d71516f62dd40278b63062a2db427d81df1686059491f8b7284970d4c5be8a4d03a22d8c18a8b6d16ea12bc284884f1116092c0f08913165a26dc1d5971518660c3c1ca8b7a84970c545b68b75095e05cc5a8845f04962a2a1a9ca4d03a22d8c18a8b6d16ea12bca19884f10a220e4445878b06fe2dec32d862b2abe0d4c91c81ad2ef10dfea1988570ff2276cb8a8b5086a70c545b68b6316ea132c5b984af0cb618ac24f896f089a) (q (ReplayFast.packedGroup 6 0xc569ab8823263d0c4687c82191db10c1e27b841b22790bd65e8855d101d0b8e1bf857485b708ac67342bb9cda193a14ecd3f0672172a14dcf950c9a26ba140c02f03dd097e13a8748831314dc06682d90a5d05ae36e940c800705ac0018189122625fa0b5c00304be00742ac816b0206042c18382810b320a3c146857709b214ec1168b1e85031564ab189b482d725fc001c25f009e00740ca83f90ab2165435186991cda091c1f883e907fa23949328e69165e05ac0018437157a3db40c88d13271a5c9c14096b524b20af4122829d042a41ca149c043217a41e485b82ab217105aeb9381950b2a1a6473683f1048e097c027801d0ab20a0c11785e9002a191c309816b052610cc35d4293851a09d479e425f832a0fe45fe422f8c7a005425d41958ab21aac1178195131508be35583f912ba4f7c171825f045e0ff49bf425f87fa49b2117c6ab12ba4f7c198828f0ab24b5cab18659048e0fe42cc82e31b5e0af495b89e307e208bc0f991851eb630e2117d1851b8d07ce2318960832b2574518864a831315646b88598820b17840824171816e1784912937282af281c0818170820b1d5c2fc40618aae1c4c0c4806112260a32030c557138e55a40ab852500c20414146418984e22ab2082c55704e20994219871280c315e4082828319da4de49478f73003601841d2940682ff0c9494741578aae1c4ca8284330729017600c805d02e2281a08fc1890e25044e19282ba82031db40f74033823e044c0ab971518ee2a540198c4f198e1b5c3f787df0fee1e343f987d70d963ad408f801f0ebe075c1c4833503ba013c0bf87cf185632dc08a8665069e176c2f18bb1032a06cc08081f10e3a51aa0cac6d70fee1e340eb81a927a6032c04880692545055eb8a8c77152a00cc6278cc70dae1fbc3ef87f70f1a3ad408f81d717fe0774027815702fe30ac149942902a232fc278819482ff4bdc08d832f0522129ca3a806928f5055e204811f8066313cb8a8c77003e2c2c9b587ef0fbe047c5ff815703e6331a0abc01f2e2a31dc0198c4f161645649b587ef0fbe047c5ff817f25162d841178c2b1b0a2c2c54a801f2e2a00cc6279159023e05fc9458b610bae1d8c00e8c7726d61fdc3f787df0fea21d45ff822f1856024c412815713f60d1443386c30e421b3c3698cbf0afe0f6c64f95cf270e0ef42a1881c845f055c1499429198e32fc2eb84ef045d05fe63b936b0fee1e6c0ab8a9503ae05fa117c76309a616b20f9c15724760a4c0bcc29103e5047eb8a8c77003e00cc6278a9516164dac3f8886d0fde1f7c3fb878d0f36055c8ac81d713f6047c66386cb068e48ec148825f02f203b406882ed0c3e14e43aa85bd045d097e5858033189e5c5463b801f152a4dac3f787df023e331c91d82910d9645640eb825f0eaa187c494425fa5162d840488b0b0066313cb8a8c77003e4dac3f787df023e331c3248346845f1d7ca429377018e02c4059822700da4fd20f9d2f71855047eb8a8c77003e00cc6278b0b26d61fbc3ef87f70f364564736864502ae175c4fe86c325ea0bd41a240c185220d6a019c2371616131c00f971518ee1d7c54a801d00662ec406083350cee0644a1b8b61023e16da0c8c6e724e90306b8a8a95003a030408fc0b7193d030663b81d7003e08dc5858bff06e64da43fb88250f1a1fcc3eb87d30196030461583110e46327c6d183cf11ca084ca358cb6818301a45ff8373098e27ec33e895125ee0cbc6638291029603b418e80c105b607b410c84bf0c4e4d4c806883c806708dc5858c77152a075c2f1803317fe0dcc9b484cf0fee1fbc3c69231108e084c44e403398ee1d7c11b8b0b152a02d42db8b61066a00cc6638f2713b64ddc3fa8091023d007e1179715045e007c1ce83651995007e664822f03220a6c6658fa30c9e0a0c00f8b0d032230041c0822f03c20c840f9832b218d07ce5d8801f161a0644600838104be30b46de81f318a205bc5fb902685370e74117425f845e007c586829b045e007c27b9715003e2c34665819118020e047d1864f224d08be63c819118020c7411741918a0232e40c88cc9062a0c6c2758ccb0e9e0af454b801f161a07445008cc309662d1c1af974704be187c1b280eb05220cc4628913f1149140626185010662078490a872f125d1406661819119920c5418d8a8b18f10c5661684eb19960c54280824706c914060148c5103c20c9c2758ccb0322332415e801f161a28045b18283242a330c397901d245e12b425991d519710c566168191199213ac665874f003e2c3463c83152bf61a944958c50862b13ac665801f161a31e40c88cc9064630b43a78a9703a2025c5b1831518a252c4962431593b61fc443687ef0fbe1fdc3cd837b0d963f4c18a834721fa270492b80510fa24862275c191122631e46648323045f2a2c661419183225c5463c41919986007c58681912722332a0c8c645003a0644263822f1a1d0e7600f829b16190d9600f8b0d04962a5c34f8cc2803f0d9400f8cca86cb2a5c66181d906ca013c3a9850d1096213442887df10da1e2c2758c7900ce092c278839d1982259c628836d28fe4e04129946f194113ae54b8cc303b21d4c28688570ff2013c0ee839909d6332436884c727ca300445a948889d72a5c66181d90ea622cc28643a1809e3ec21ceccc3003e332c3a98365152e) (ReplayFast.packedGroup 6 0x1e9c3d487bb23920d9203cc26300f23ae2131ceab05ba0b7c0668eeb29ce367c76d84251dbd01e63018eeb0d5a2eba003c2671cde3ba4044827d1ce63aac67b8331000e0bec75c807904c61824303817c84c73e5c20f8ede80f31e143f780c72a762a1a003ce6f1dd2168467b91ad1dba0ec41c487a9239a202442c8227044a21dc00380790d9e0f641eb865f04c61122025ce6f1dd2022413e8e731d5616846b694cd051a3b741ad83a71d720884199832503fe383402586c306861ea41c4cc3507110d0e1d8880910b20f641eb8607068636a45c6408984e2074c5ab828d12fa0e943b3832d17ee15f4044427d812216ec75583a304ce22320e9c27116ae0a3419283a5074e09f42be81d2871310bc76d407b80f63b2219fd1bd1d710c062c38dfc857f4964298921a831b511c0c6871285770074955425189ee3a7a114c25104510136026877c80bf00ec10c8037012207946b7859f08363b7a01dc05f012200ec8618e6f22521b6c89182bb220a4e2c8c287fd100e20048e78783241a0afc19f80370a9a01dcb6194bf0136487499086c903a205647c442bf8576441402f803b218639bc894938b1002483440387830ffa473c04886db230a0afc7738037075e0c04887807729b25424a5f809b264217840e8806b237e1dac43c879b02a50c0620d9122857f017c048803b218639bc89486db22460aec8828069057e03340a1911d067e12044d288070f061ff48e7803729b25424a5f809b0a26074460e87fe857f00ec09c90c2857710ac891405f86023d4201dc3011ea200ec15d80cd059e448c20d805f221d00ee15f9105057603341c4911d090244a421884351ea22c1c1d6803b100e4c8a1d6c2bb057e02ec8824389861e0fec6fe42bf87e6382215dce0907120c3c15d824707e6013c8829185057a0afc4af908e85770fcc88282350a2e0aea1c4c43122450d7e139822b1e2d0aee15d9184867f106c88742d185ce281419f42bb83d20af486182d1010644acb3b82ba860709c45ab835e860310cc89142d3809e4ae2130c01d007e3dfc130429d823633aa145c3fb04df013c48e423b874e0cc4195870e847300744634235809e0f94a1a4203808211620e9c3010112072a0cfc1d3033d06f636581bc8327013caaa414d84f217b20a3ca6b182a092a088ce6f0711043e29f82cb05a5018e737816c808f011c099813508560fc411c40478856043c0318e6f066a0cdc088813d07e2051c82a969f009e04e40238c0f0c7649645918277053e4f9a0a3c0630222013c1f183f1066a04f409c804708561584353863b181e051c329827b0e65051e0a68e6c822304442638063066e0fcc9368147022e10bc79e828d079a064a0a6c6a71cde00742f28015175e3e6c50841118222018e263829d08320fc410180470a2a131c00e86bd0c765c54137864707e600740a688f500c62ebc3e6823504760a2a137c4c70d7a145402382030c765c54322801d24ea043c215852b07e623d4932835707c610bc1dc87cd113e08b46fc8a41163a56bc4628ef91221080e26383f31cd1043e1018047009e116408784c70ad9043e10180dd009e011c19a810e84070a44215801d0406131c9f2830307ee0c3c7378335066e09bc4e4877b0a5a149411b97331b2e1c2c00f80331e9a4e946e6924d153e32a46104303a7ca360407b829d87e6052a101c4c704050a6e2a9841484070fcc9bf4087804200444c9822d051d0196219871a80bf09645594053839a014c7be829b04320f6c032805f010e4a3c1388c5e810f3b5402fc3ad00be080c14e83031cc211bc13c89e1010e137c4c883a505190a7610183ad251e5ad413c801b08de327435080090539019614d821907b60194101c6b125ae0e9c2b28061051d01962c18e93040601944ff91ad053608641ed83ad00be073c42d84dd0c460e94b7b832f051e13dc03092d68537118c77b8e8709063bba0e6c3eb00a6050c7be83fd05360732237c3ad00be1cec0e784dd0ba107360a181cd07b7417c326914e839b01644ff8143075a017c44a81cd291a4a9c13b852d0ba2137c4f1429b875a0af4720829a839b050c02f8327065e39844be8f2b0b22073c1d389f480a707c4105846f07b6128c253805307fa5932029c1f10416128c2538e6f029e0834029805f096607342198f1889670b5c83341cd9cde171c7e281cd00be0d943d5920d0966106c7e044b38b3e5b54b9c41cd84ae5ce2029ce6f0b8e0eb402f84830072417c029846d07da4254898860309661ea40e6859f083644ca029c05307da44c2029c57100a6123425987a910120f62259ce6f0b8e1dd49f644a79dde58bc6e944a3841a082c0a183f91de50f6e0f883da88df083410581f107b61934237905f028612dc754446f87f20ff4231c64d246d10261048ea487b71b041ed83ff898e2ff21edc6c11d122574231840907b61b042e583ff1c5d102674484630d820f6c12d84850811118ea79846d285e4a4a1edc2ef07b5102636085cb2c520ffc76c43db9a7e078468d8545144e11bc261882f09be017a1dac03719c50e7614f80cc872b3ab423c417b9cde05ea026c59f0ad20ec42a18859009a0ec48e7876b076a3f84b61438981d600921bfc04706a50d7e040835e86cb153c0f7435f84ba476c1438fd5074e073a1adc2fb074a0e9c485434785f652321a2c0450945))))) (q (q (q (ReplayFast.packedGroup 6 0x30f463a819f10ce36146104179997e313c575942902f2219a1ebc39901ae03bc187801f006657d43fb91f9073203bc92643ad86ba0dcc574419f8b5a50a4584407b8e6e1d8c03d84ad0a16215c3fc864501ae1d848f9831d15aa067c5eb41bd86de06f208fc055023d0606053818086d7015443442c9809e0b2217ac4252a09041e1eb94a88027004c08342d1809e2ae215cc0552e050ade027950a83f70154a4e418d80aa06320e3c25d23b50616306893e80031984000417b81ba19a2093c04f0759044602782ed066a0c9c147828d030a542c79e8275033a5b1c2b24109809e173a02fc04f0ded015602a817b00be03ac26082f5130d040e0ea81d1149501560bd80eb00be040c09381c71cde015421385d9082a009202ac0eb00a9040e20c80eb0212040c15c8c46820705ec02f810307be044404c84190dca39bc20e83eb0f9904460758055084d040e0bd80eb202e017c0848099094a044407584190206042c147801d03c24ab462382890a7625dc0114109821210f40fd83fb056d07ee04c8e6f2545042602f80990212130c6d741f583f623aa02fc17b00be03ac80b405f82f603ac02f82f5098e261a0c7c10b0091017e02f817b01d6093cb3e971525d1017e0c7805f08d239bc075817b086210b4166801f03ea0ade737826e83eb1af41fb8b0f199a2a645b293b71989063e0bd824f0aba5c5432540ef84da03ba02fce6f01d60a3cb3b80eb0862107402f901700aa0ada02fd0171cde1a2402f8987031e548202fd67d202e07d40b494d300bd0adeaeb952081df37341ec80ee84ab5c545a541b1889e29fa0b6ca23252e11e20a6c16d06d102660758e6d036202644c380e0813303ac5e8855d01c20bd41b58705029a02620d8c0e107f603841fc893481c303ac0708e6f09ad0386737816d086a03ac14781b11cde1af4070919112da05ec168897d0742348c12a8408836303ac0bd896481c306c407082b72b4e0acc0759017051e10962188dc881c3038406e841981d639bc0a482b983c20a3a0d8c24f01d639bc7d2811b03c2052403880dd051214ec0e583b50362405c15c441589560a22207d32528d9102651289d9185d0fde8788a5923061a1c8bb43e7886610d41fb81e507cd0fde1f483eb08664be474f43e78ec61c421f1cf250df108be1f583e707ee052c9bf83e907c610242f283372dd23edc3b1869d0c8608bc00a857b0cb2021c4e1440987d60f9c1fb814b066e0fa45c043f7a35a5d7497c43e58296011c20042b58566364415a438f89e2064a120c38f016a09021edc3f3087d02ee05d82d5059e430205dcfc70176096a1ecc1d7147d0ec6b0083b087af035c9f143c994ea310c6d18c3a813700e404d401d803a45f2117c01d045d0c1e00e83068773007426c43b5803a19da0c8c01d0321041e00e8106813f007404f43b1803a28421d7c01d09390eb600e927e871300744d6436b803a3c121b2c01d1e110d5600e84e8868700741aa433f803a3db2199c01d120d0ca600e8db2860700746ac42e9803a34b2169c01d0dcd0b2600e89de84fb007449641a3803a068a0fac01d0b55079600e88fc8357007447d4199803a23d2080c01d11dd034600e88d08137093408089848113001c10c803a8103086487c407b80061afa030c00300c101e674b80032c52102476c406399fe145a02fcbd1083a1392028c0df0add001e772800708563b6a025c01d033100f62cf87fd1002473c906840f264213245da40078096001c0f280631bd9001e772804b1ce600f46fe8e6f1dd201e4b0b80370076151c02885f1000e3aac1e282710ffa201c400828d239e1e0c906835b1d72106c16382c51dbe01dca5f809b264224ecb6140519cde017a025c4331dc900f603d803d07f23b8c1f88edb032a3bac23f804b29ce306406682bd058e013c022833e80970fc476d83f91dc60654775847f29ea1ff44048e6f1dd200f42aa83af07d23b741238d7503d2020402582d31d32033428e897300a212347708eb901d2034201ec07b007a39cc1f88edb1cde065477481e51dd64e2ca7391850ffa0334163895d239a022475c403d87f23b8c1f88edb2e2a0a3c79e8003051a09c4775894708fe000c775803d2e2a19f4737828d03ca0a3c174826518323ae413886eb0311034677189731dc21874949408985ba38fc19d927b0dd63aaa028c7c901a2014430181f50ad5001e2a180910b4216ec10e858b000e098c76d83a304ce4acc1d883e31db9001e2f78cf704fa18242f8860703561f1c3058ee10b0e094c003820d057a0b1404480cd072e3b6a13ec5fd0b0e02442dd821d1d7237f4b0b80070746099417d82bd04ee0dac1474263875e4c449c540898a8617bc9c583b5113a2ada03ccdfd2c2e001c7378ee9009600ec2a480791ce6487c3d5920d243a3b7c20c8e3680f339bc774804b085e38da025ce6f03ca0c0c6ba40079bfa39bc774803b041a1524b0b82170bde17c42c58591011235b4755827d0096099c13c800712fa0b2419480791f2e098c76f83af08323b6a194ce6f1dd217c42f7854919ee05f43618a131dd627e42ff83c91306098a164c7850fde031ca9d8a430506298203cc6070c0a3ae41648ee0800f37f401d82172c2e15241068e6f1dd217bc2f8858b0b22012c133808904fa39cc7558d6d000e0ca48d68edd076201e4131c5a110b2) (ReplayFast.packedGroup 6 0x27b415e877b0ba614dc01e40f5851e385c146403d807a07e44f6832f1f72034402a80f5019a368415e842b029e053483340f59b420af407a414d82e608dc1db80cf056503d627b841b08cd00f60fc801f03f203d442a899b00aa5d6c0668fb90856106c219814f20ce1c7c21183a103e64d74049803d29ce444207ac1f9196e215406682d92232123c88583eb07d2022204ec1770f261e0446a80f4811b00dc04683fb03010236219803707d602341fd806f013a053403a83bf006e411c0d1869a829b027401b9435003a033c01f823900de01d41df814d1b960c0c0a4845f06a602bc14285fb05260a0c8ac8a7705e23d4a0a6c075077e00dc099825b0176116a04ec03701460a24147801705d502361fe803680eb00dc1fe81c5006e08bc04690c900ea3d040a6916918aa08d427f83fb20a2027414384db2919027612d803904ce21dc8e687a903de0b5485b4075845e071402a90d3029a45a401a825709fe414403a8288811b08bc0e2808d20a20a2402a90d3083e3d0401a814d22d201d6133888d0b4201d41338227239a21943dc8781013a53a41c090b6811b0714117808d18a908be0e28233049e3d04131822f04b5098e01b8041038a01541198173049e099412b805904e2523421083b911e20afa12bc1c518a908ce0e282331e82093e21990ce8467071401b90cf01220154132823300823154027827102660ee4607423384b600d40a690d108364324a5f87810f5e1a2c85b414d846610d40a64233a1a6095c85b422f82ee42da0e2c3f3006f00dc765842b1da500de01b80551dad00de01b8ed282630fe474b4037877e10cc01b8e70824f218c44687b9239a201443294f50c66261208fc2651cd900de12c8ecb006e15341e29185100e20043c1920d000e047ca5f8ecd08363b4a08fc3811da64c8420d8ecc814b2d5400340a1843240ba04cc07b0d79014e1878052801f2fa404c8be314c2003c56881d117d62f842f080b70eba12d470884af12fa0f3c4728be4813329840078ad103a22f8404c8beb0bc202dc4b48be90eba0c5470880a517de047c2cf80a107e210ac21783ef1ec245dc04b85690a8615042fe80d117da1c4a050cbe114c22fac0078ad117c62fa418a811f0b3e02945f784030bc2074405b875d1c2202644b480a10122025c21f88ad09de15a42a18be70a821b3422a971281432f8453080a117d5047e0078ad117d229845f591df17c102965f08a6117d6003c5688be317d20c5420181d10eba143442585e1016e38440528be509962f9c098811f024d04c65f1800f15a22f942658be714c22fac5f081d10eba143442587df062a100c148846d24764e3c5e94127801e2b445f18be914c22fac0e8875d0a1a213c41c80a517ca124c5e384cb17ce213443692f712fa06f4b778bd2814b2fa45308beb17c2003c56886ed17c607443ae850d109e222c41a85e1016e38441e791f901322394261941f13a625f4aa0864f1c9e195c226848722fe02940d2868d0b8216f47b386c50b12098a08fc44d092e4e3c1a78bd2822f1644053d6fd2a2e1c9467040a597d602445f08a61014302dc5f4875d1175003e053804f03ba02840078be914c22fac3ae828f009e027c0528e29022e0ebc03480c4814f0e84050cbe90cea298425684c7098625f45f28be30eb2196c287884f1096214444588430f16028418781312abe51645f7861f014e0244b34811e814f013c0ee81c5261e56a2050c0a107f610a2050c4c712fa12b45f48a6101220284053831f024d067e068897c81af1a0c6d140d180f601541b589c7098e35f203dc0032e2a131c02a80d100f6067c31e86430c8a035c3b187110dbe08bc1d88baf051e07964c0828c81a3191406b80d1066e067c02a81350d3a39b419781b12c02011c3b187112dd2021c32183650b0a0f9c4e140d1833e01543b1871100f6191406b80550c861b7c06892751cda14c409b8e97036349640ff898104ee35fa03dc4c70c8a03840cf960107e61d8c00181b1065e191450986df12aa04e432280e1033e01ec0f28c4d141250ec6a18ddd04ae39720d8c64501c2067c31e8643277e3ac20cfc4c7033d06ae80f84812c9d067e31e8643033e0054b7480032e7d067e32187030ec6073c0d58a13086e1c2420d855b2e2a14420bdc1b1150101ee321864501ae1d8cb8a807b033e0ddc0bd839315ea3d4c1be823307a505ee321807b0ec60ddc0e786452e2a1034127866b086e284c338819f0c7a035c45a817b0296043c20582b11e5d05ee33688b5008600ec33e817b252e41e485e8a0f21720fac1804393875a08cc1b84377ae2a18f43218015003e2ec406b8377072603bc019887b0eba4ecc293439386ee5c5406b8a3b15ea4a9458543778c7a190c00f801517625c5406b837714762bd40eb875f27ae2c2a1bbd7150c7a190c00a801f1762067c1b98a7d288600ca0cfc07b2e2a18f4321864501ae1d8c56a8be3033e0ddc1b08b2917ae0f5c119c671039e0e4c11981aa87af2ffc53280151762510c00f419fae2a19145f18a65254a2ffa03dc64500f62ffcb8a864500f62f8c06b8ad50dbe2f5c1b092a514c901ee36f97150c8a035c03d8179875a3d4a03dd71501ae03bc03d87df0fde1f948fc801f00664da498f8a7c80f71b7436f97150c8a035c0bc86dd0dbe1b0c32280d7033e0f5c03d419f9ea6)) (q (ReplayFast.packedGroup 6 0x13c40b2814d0335025e013809715ba07647c985e115a5025e01393b7012e1d745fc80b71175054625a8a64829b139c1cb843e81af009c06b934917f1035e2f0814d10f2035c6dc8c10829b009c3ae81d92639035e05b85e1004e1d740ec87e510f236e4a3085f913062f7c2e185bf0716057436a938110ce069412986070ace0bc406b83190a3e19fc24882f30ccd009e0a6828f004e2e14b8a8150804f05ac60b814d1656009c1878c1314d2178c05a88af043e502c4378bd915ae48c4539816324a61cb49f0415192fa05345958c1302d6305c2e28027061e29a419e85f510de078408d87df242a1cbc917938d04ee09c414881cb02a2065c5ec88df2a4e2b5c0c18c0a832f0db4a3a416b804e05a61879676829b29a40a6800f03ae304c3af80271ca205ac8d487f70f1a05a410d92bd17e505a60a6800f14d2075c609875f004e39440b591a90fea21d40b4416b81a22c6c11b85cc82d317e42f08bf2829b5c546098a69029a009c4be8283170a178c05a829510f221bc3c69231041d053653481d100ce2b5a082c4c70741009e6098a69020a01540138247051e0e9c19b832b12fa2f2c3ab8591071a19745f985e1016e3f0c1e1887310e21b0c445886d0d1e187c3868c170b8a502c378943115ae05346054027965605a4013810482d3304c534800f11421fdc412816914d2304c007875f034629a4609800f11421fcc3eb81d7032e04146098591042625f419788e502d62f2a0d1c8cd17e5009e6098a6905060cdc1958b85004e2f2a082c1a3008204140a584ad04b6304c37e82b309862f2c4be8c0517fe1d5c2c88a3d1122222441d87d5092651ac23e81f100f1068e0208105029612b46098a69001e228446082b312f905aea358c04820b29a46098105001e22843fa887502d625f47e18bf2820b304c0b5897d0eae01040f095fd180a196c2c881a3095a1a544478875020a2fca0d1c04102d625f46098a691f4a00945e587bd05062e120b5ca69009e2b5c0e88c1302d6161cb8a800f032f11045f9416b82d6064eb8a800e82d701046098a6911421fdc41284c707ca05a61e78da317e5055e0208036829b13c40cb41458506294a090c14502ad037e64b8c9305861d740908c9b029a2bf4a19884b109a1f7c915886d01be311489b87970d96365487e897d106e1bea06fc1690242326c5438c93029a2bf434f80de82d3325c5cf8a8719260534a218afc829b048464d8a87192e324c278931f10a221d463785e11b722d4c099c0ab0325048664982c3150e325c277813315fa4dd46378403016e13149ab84ad104e1e3c06492bd012201a4090413399262a1c64b813309de05ac0a6816f02d22a1c64b8c9300aa068c3899443173e00746498a87192e4c7c428878b037e06d402a899d07f23a7c4c0809105d5068e5438c9716a64a6c9ae414d992e324c3ae800f029a05440b78eaf18f603ccba9414d992e324c54381339092100c18a8c6e8253059427981de81bf385c5a940db8bc62a8a028cfaf1fbd01061558051045e010402a83fd1e9201a403a94f5100e1ec412d90f70d164312028c05100d201d411794f5100e1ec4020825b055e02361fe803a80a308bc00f80690b220fac04680df04b2036c02840df80d201d411794f5100e1ec4020825b055e200c42083fb0086306485c927d217a043c117806900ea306415e83fb1c81036e123806909fe02341b44051841a3c7a020c041045e01a403a805500de04a409980df01b6068c60c805121f60b1c1a9908280a30fec02a80db00d201d4117806f025204cc0d1805121ca53d43fe8829009e010402182030c76420c26694a121b212341f68ff30ddd037e027840a81b701540348075045e01bc09481330346013c02080df06a615bc4f8863b01b608fc15582c9029a000c181414da9ea2004906864f0dda106c94a83ab1aa24c848c2814d21750c0e11783fb00f64bdcb8a85211e9a2e8c5b742c987f601541ed83fd059201ec93a94a906aa105a164d3e3127a193a155c069011908fe1fd805500d201d4117806f025204cc0d1856f019e01041a980df003e08fc16482472322461211fc22f00d201d4a7a87fd10520fec0218303047e439c55582ab2942436c24683ed1fe60c3211fc22f00d201d4a7a87fd10520fec02182c720fa180423a846120f612341f68ff3047d0c0ea7a880310fe201c3d88c19243e171479b89711e95068e15e86e518321d044bb8d3a81bf04cc094806900ea037c0d1856f0e8225dc15e8d3b183108be03483fb045e0c0c15e806900ea0154027840b23090c0e03483fb045e010403a804308e60d4c028907d0ade0c0c7a182c9048e461416090bc860741f467c90bc860347ec9c5429faeea2d6a149c67d01a20a7cb8a829285e30bc460d42c980420b2459042f194de305c4928bf885d751bc63741998296042c0cc42d9876a0644a1b42bfacb6007a15ac37107222d4c1b38381168a54145bf42b3898e052a131c23304c6390a158c2fb05690a4e577897c850f0b04555426384c63dea142c33f066614cc27e4263841a45ca127c24f2c75095e81589e2849f1bd4119cae51d5108be34d8074816702cc06542279a4a044a0f9c10d15f1019620f806482f3034449f417784ee138a01ecda1057a00f494480f52b7d00f66d085370079053615e8178807b05348f4803c829b) (q (ReplayFast.packedGroup 6 0x1c847fb83488327130c64b8c91150a12d4b9588510f16213c44581d900860c9c612848b18da02dc10c80ca831b2a1425a972b109e222c41a81d9064203cc31895db09121a44641844d0cae43fa0c1d67f01fd05e6446906a82d317846d19223237d014e0298116802b165c13e80152731058e70b8a7482c3385c61d415f8c3e18cc35e8335001d0546645801f19060fd46214149848e0a3c0f4800f06620fec1fc8148829b0cc4007414980b23a5a0a3c2e72322003a03fc2cf0199016602c807f00aa35ca087c277221901fe12384fe80b3091c02c828f066207a40074059848e1f2c03f8a9300b201546b082151ad903fe172810f001d016612387cb00fe02ec07f80592e2a0a24b3b81e107f609dc0a484db19465ca4172911e820f16e42b18fee81ff091c1478289017601fc13c8277022e0e9c1d28005044e003a05dc12b009e2ae411a802480ff01fc1688065820e019408b807f08660a2407f8bab085e0fec05d800f00525c546b881e113520a9c10291552429019603f80ff07f201942198bab1642051c1fd8331001e0eec8438250828f03fc24a4107886613ea03fc10702c601fca1a81b5037e311c9364107820e09bc083802507ba07844938358820f051c2358b2106620784195812b001e041c6d0861b038e08ea083c3311cda041a0a3c4330a31045e4f682ef001d041e32780ff8dbe1d9432840a7a8662134436922b10961f7c365836f0f2e48ec87e9273106e003a04bc22b1c25020e4f4888e804f196c258955e801f020c532800f051a020c05380972e2a25f4013967706561ef45e44027804e020c6014097801e020c5d84027801e020c5d8809700ce041c05a80a70bc6009c3ae80ff0f8a21e444e9205107e17e41098211159a25f41968156820f009c0ec80a70eba4ecca1940ff804e47e4a19808315a9003e0538027263e215c3fc80ff001e2284728802701fe003c95281070106045c11b81ae828b49d4001896a822f020c3594107812e0a0c041800f1ee2034472840ff8506025e04180971651020e0538097004e03fc521931f10ae1fe4083800f01062282083c09701fe009c52181d9014e5c544be84b50b225a7408381690b4d03fe013811712fa051407f800e822f045c0a2800f004e03440a38a6f274a0d8c11b8a5e828f009c0538145001e076c92688570ff222841878515022f045c0a2800f004e029c51a81db249a215c3fc88a103ce2b4a0a2c145022e019c1418abe828b099c1468117012e051452180671469051605393db004d045e08b897d028a5c5401381d5014e49340b9800f274a03445159220828b009c0ea80a7249a215c3fc8145028e4c0c0074147822e08820a2c02703aa029c92688570ff205140a3814d001e0544007811712fa009c0ea80a7249a215c3fc884b108605cc04b92a513b605e414983610456385c30c8c1109ee5ccc6049187089e079c453906c82a3276c537414d8506009c05380971486079c5934147822e067a0a2c11712fa03445c58027022e25f49c88192816701ac0594117828e009c0ea80a7249a214443a811701fe0a540a2800e822f009c0ea80a7249a045c1878027096a215c3fc885110ea029c04b97010b2217d441f800f2d3a177c2ee862b0c4218bc2a096771305051e01384b503aa029c926885110ea025c52189190b2217d441f969d0bbe17743158ace822f009c25a81d5014e49344288875109e222c5d04107814e025c01381171485035e32e831b0b22341206ac59d0d921b342a040a781ae003c04b824b14d60a0c5c380d5183659dc1958bcd014e5ac45fa40a7804e025c12580d7001e041c4be806715b21f148fc80a6823302d40ec8269263a1f1206ac027020e25f453580970496035c0078283170e02d40338ad90eb207644bc94332f0a22ec425885110ae2f6c04a80932462210c3c580cb00d60464a938c0d02b24dc49c1824101aa00343dc893917e904665c3821d0f822fd2083c19301af035c4be8027116625f428584b5003d035e01393a50732034460d837b023208dc56c4097848e025c14740a792a6007a04bc097004e29ac0ec824717ea029cb8a897d0eb2035c428878b257a51bc034808b028d035e0138097097229aa053c097048e009cb8a8c0714d625f4631972b10962144421878b28de02440a3804f056e259c0b2801f17b622a46064097820e009c05384ad012e091c068897d03b2164406b40a7820e025c068897d004e01540a68151048601a40ec82470b22009418780a682a302444d9414d829a041c04b80d112fa009c25a8adb004e025c068897d096a041c5f8859111b9053604b84f50572187c013810701a225f428184ad2139041e04b824700aa053451a82b909ea06340279041085e041c5dc9076829b025c068897d004e0544068897d0eba4b6c427885711161fe4937800f2cee0cac1878a5d0b22520a06bc0a7061e023a04bc15f14de058404b802700aa4c7c428878b03ba013c5fc831528de5df42018091029a4c3c06b416b889e069a0b0c02702c24c7c428887502be4d442f08bf901a217d44be416182be009c53780d112fa0544013815f14de0344af8897c82bf05ac2e286ed004e076404b81dd009e43cc0df815f02c605940b080d7003a0db4232868117a905ae013838314c628d42f081dd009e36e4879887102c621b429a8a5e829b) (ReplayFast.packedGroup 6 0x52fa058c4c7021101ae00a80010b92003454281d918da3994034823701160542013c4f10265005600a8027008700b451c402780020054013802d15f607d405b8af2805b0de40064015804e000400a8c99151207d405b8c70802b0a340008027002a50fc3e581730b922d2402188bb03524d6a00ac173002a0a32013c28d000217240588027002a00b426487cb00d62bec0608af280d700043e5806b13a2092c64c97850127385c621406b81620054049802701de00b426480010b921f2c0358c710bc250b4bc396fd0b3e3a6c2c791c080d700042e480ef0a1e214443a884d10da48ac013801500d6003426380690f960864b7e83bd115a177c4df8b4900865be406585dd24ae032400740cb9c2e5b9481b8c3a8193054c31392ec802b03bc00087cb150a291451c8a7b0bc25e1c00a8b588163024405840c183b21784a16978712363a6a058c1050019009e00085c9016239946368001004e02c406480c128d903262e48e6515e50306428878b018e02441c740b1804e28e40b287cb148a02ac27893dc804f00040138a891fe2214443a87cb148a2a14136828d14f61784bc38941002b29f4542858b1512170413388cb02c64a844b780151a0d009e00085c91cca31c4136800d0002172428788510f16032c05a8e650f962e5c2e48e65137e143c428878b018e025406580b1035a06a40598875109e20e40b98c6d1692010cba980c12bfe4cfc1de87250bba177c2e096f91492127c63384c10192009c1fe83f11ddd03262428c648183161c01340439c2e59b2013ce6518ca131c0af896f02c1005631292b28003003401381f3001a1f2c000800f066a32443a88a8318d6131c2f08b4f0066010c0b491bf079e21e443788e5002a1fb49188c81049227149a3834f1912385c620404380660cd4541826d169e324402a858700860f3c6d193ff23ba209c034821301221f1c6e28b9b008f260474b40438b0e0cd46488a83098e09b45a788e507ca3204034822f257a08443c292310fbe207c4218dc526ae4d1c5cd8c891fee385cbb04001801a131c0f987cb169e011c0218c2306260002021c047018207cc63587cb169e00343378043245e4be410b80158cde48bc0f8938d052232443a885e104da2a0c02a8171237e100c43c886f0f1a48c43ef92bd1b8a48ec0348b9b18820f940c882ad0029010e3378c8119221d4463585e115060104021922f0566499408d92f907ca161c2cb859502e205a48df8403091e21e414287ed27063222023c1f318d609b46488a83001a011c8b883cf02d208649ff4047891a03040068a83192231ac33e8c230626055c0208043097a210447282b310060f3c8d6804702d248cc70240c1857a32443a88c6b03e609b43e58b4f15060034187832f00025ccc472844d0ef60f3c6d18821051a21149c18c8905b600cc4618c408003308c1c68a8319221d4463580b70bc209b44e58c81049204541e380011882030406487db0fb21f5c41281b310ea0bdc0ac815528c217e436385c11039032608a838d19221d4463585e11f6a503c17c8b9b05220f0c16d88f2818304541c68a8318d602dc64885e1257a4e743c4878517361f5c14b817d04560304a0740c581a20032013c0d11929003606a8a83001a07440f9400d81aa07cc06a8c932b4a009c2c88c771506015400684ad25ca31ac7e1887310f2222c4128da3079e3984ac695130cae1cbc39b868f0c3e18ac3868c94801b03540138c9318ee1f2c5a780d71902196cad2859113962a0c63580c5016e3f0c0b8806d00d621cc43c883911161e3441284530d1a03246d1861f0c5618bc310809307a2325400696790f4a13bc2028c8881af03546498a83004e130c06f887310f2222c41280d7184639847618c6a81bf035464980271f8631aa06ac0270f96063406f89d7150e0b0c63d8c8d263e212c40f81930b1e162c078811d190a31bc03bc44f263e21443c580b310ea212c421875d257a51bc18a946100da01dc06a88e709aa056c3b9411d950e130c7308ec318dd03c6013818d18f61d7454380df191a4c7c0c9858b0b1e214443a884b103e213c41c89d70f96309c1c680f1190a04742618c6f0bc2368c1e784a928c2035427c4193950e22b463740f1895e03c20c6c18d004e29ec2f08a7d096a1644250418d804e16443e5845103b2164425a946d21465bf4b4e88510bba177c315862f0c4221d42fa89bf0a8104a618787cb133e0aec435410d8b0e0f3c034964080c3018496b40c59506043463580ef1839009e64b95a519222a140138afb0252013c045811d00d201c403780c5075d04a60138afb19222a140ec87cb049606341469439025205420c6cc971906196c0138afb003e324454281d91932388c02781dd061e266414e9682804f32443e5824b192e569400f8193004e26640c68a85096a5cac428878b03b22a1495e8c6c831b009c1878c830cb6007c0c6800f150a076410d92390c3e18ac64c845d033659e2013cc830cb6007c0c6800f150a12d4b95884f11161f5c0ec95db004e187c64c9679032e5c3ca358c250c82066e2778150832f2a1425a972b109e222c0138c991072055c1938c2501e213bc64541939922325cad2818d001e2a1425a972b1096210c40f87df0f96130c0c9830f133253cca9c91d5240239848f48c4304ce0a4463683cf089a1a5c05b84470896)))) (q (q (ReplayFast.packedGroup 6 0xc67a80d12e2a0fc420f8433028e16e4aac82cd0065021eaf08a41163a021c0f38442810f458c573407780060fe467a808b07d25c5414680d107fa01540438e6915e2196403b8185128d022e02783fe80672c440194087810e0a3203bc6e5029501ce00180732e2a000402a88a5063a003cadd803327220154452831d001e0c5c3768ae12e322c42039c00300aa22940398001001a14249c88323161d01ce0018055114a078490a872f00e648bc03b8cc5063630aa039c00300aa229400f858700b235a4045828316ca2d84523832100e64cfa045c3f9040d01de0018055114a007c2c3807705062ec406d8a7106362a6203bc95d00ee07840018289022e479c4d083d503960fe41da407780061b640074073a3561bd460c914a80632ec400f8cc72dfe2a6a011c43300e63cf4027804d051e008c48984f68047052409e804f0722040c144807307f204ec02684ad09de549c74b8dfd04ee106c01181370216130c2638a07020201dc27081f706de00c203bc24b16822d148518b3e8063092c5b88b3b14a22de45bf8b5d0062126a039c13d07f204ec0268073047a3a5a039c13d009e01cc1fc813d02762d9c1468e97009a01dc014816f0dd238341d48bf680ef13bc1fc813d02763a5c5b394cf2dba07c414682e31bfa0874027804d057a03b4263812d026e2dac90a852b0e5e0804abb82910e9a052425683ef076601dc047808b0f7e48c43f0886f0126336c14a8cdc8127024c2f182950bee317458c86f30691024e58b8c5b02ea3d92047cbb1177e2ef45c88f8d158d01de66f850710962134428923110da21d403b808b1762023c0498fc315962e540ba80a681272b243318b92811f2e9c56081bd171d022e13487c104d602d42f18a8e80ef214443a884b246201dc13487c1016a2a4203bcbc517863f0c5d44073825a04dc4bb813b009a13dc489828d04560482036c6f5070d01ae127961680af097404f857300e603f2026c04d027604f4098404d809a04dc027925913e204b44848277017d0136026813d026e0fbc027925901d6003c132898100ae46441c2921b03620a34298967709da13dc5104057809e496402680eb1302131c71d404d827a023c1fc84c7029204ec09e804f0d72169c02a800f06220c8415a8dfc80872fdc74b402d8306045a013c0270506000416181d71549009e5bb81d9149d00564dd91a2801b000418e800f061e0a2c09440018f9600340008015095a031402181d9005a31f412a93b510a21e2c0138af503b2319495e806900ad009e0008043001a031401381d9005a31f49da884b10864e0c226804d2e6631ca026c0010086003400a80c5004e01340ec802d18fa4ed442588432706207c2478da318c900b60008043001a00540628027009a07642e487cb263e4ecc016931f109a48ac4258843103e12bc0ec85c9095a01b45a68af7190e2e640ac806b0d923f4461f800f066a0b62036d73311ca11341e78da318e24e0c579404d83b2172400f84af19065ccc472844d079e31b428680b7109621447df878b02b24af457d80690115009e000804303b203142e48015095a00343e5802713a2092c64c8c8b003e12bc64188e5079e31b428680b72b7221442f3878b173a4af403481b715f6062c0494027801a1f2c026806d04aa009c63a406d80020054062804d008607642e4800d095e1434425881f012e009c147404d8002010c0ec80c50b920054006804d18fa12bc2868c87109623940c38c70809b000402180c50b92005400687cb263e212c40f804d095e025c03b8af300da2bda03bc4af263e2134915884b103e01ac04a8076812f31a463f806d80da368a04ac4af263e21443c5884b103e07642e493b3095a025447283cf1b462e5c70b8b48812b07646338b4d17324af46d196c1021a025a035c1d906de01aa03bc3c9187e01b61e788e480d71b2c87e84832841013698f88510f16212c40f81d9276612b457a8c7503b2319495e93571b4622b403484031fee0f3c2c392a12c821c6c61e4043802a00040218a7f095e29f2021c00d0002010c0628a890b921f2c4728a7b079e2a142f08a81148a009c0778a39249a384442580b9103e29542228ff72542058a021c043018a2a2436484c9150a000400680b12e25005606280c10002172403580ef002a143c425881f001a1f2c0268c9913ba2bfc6478c7d00da321c47283cf1b4631c2036c8510f1602cc43a884b1086239c8c3816b077a1b342d1858f0b1601dc408404d809a005464580c1000217246348e65043222b2026c0c10002172403580ef0a1e214443a878b1096210c40f800d0f96025457d8af501922bcca378e6528c222b46d1840700da0132064c4d1089a113cb998af6812b030400085c900d603bc00a850f10a21e2c4258843103e00349b89383089a5ccc74780c9268e115c04a8c66819301ac07780010b92005428780c1001a13dc428878b0192131c23d821922ed032695e8c64812b51bc73288ad1b46101c04a8718818300042e4806b01de0054287884b108600345448a8114724e0c058c44d018229f2035c28d00d61f2c52280ab00aa003400085c91512005454085071096210c53e80b1265e1134060d73302f502c60ae85d514e901ae035800128da21443c5800d0f9602c404880ab28de2d22058c0c1015e03e405840c1881e01a4058404d809a) (ReplayFast.packedGroup 6 0xc7cc803b010a1dec16a80508073003402a8017027207841958337074e00142c380490746220400e812f00ce0b54160805b0071019e00b813903c20cac19b83a7000a003402a80490746220400e820d025e03341628fff00b754f44ea4049866e005c0f4828304961644527824b00d20a7c5bb400582720af444a948d254e09dc4ac8004802f0124007833100aa0fcc006806900b601d410b8017291a0ff4133806384e245340bc8f5c802f0cc403183fb0742005a031c33103c24854397938d05461cb4ac4811b00aa022a02dc04900b24612024c00f066201541f9800d07fa315401fc063230900e635b8f98805b0fccb27400d801a01a40ab89e5003a033c09c8039000600b412e82471cde02ac01f800f230a0cc419a832705be0004024842f2c463ddc02d8d892c9e34041bd809a80930a34000806902ae279400e812f027204fc1fd8277238a151469484ab082e03bc38087f70f1a0244041842f07c500fe01680ab001a01a40ab89e5003a04e409f803907f6024415e806700020a3401f82770092151479285d301de01f438087f70f1a020e063899a80fb04e409f93e500f6283201fc067005a0034034815713ca00740978139027e01bc01c83fb007e097400082bd0156000c0ab8e6f012201f429280830672193cba28cbb01de10cc38096010fee19643c680af018628dc4cd901e8107097400082bd0156000c9f2807b010652cc8e380f5048a0d445458b1a81070af4055808280fb0af4055800300fa01ec5c180839f3217ec1068293073a0b147ff407d873e0ce2033c00d00d2055c09c8039000600b4141832b291a019c217808480cf00b4141800d00d2055c4f2801d027e16bc0f681eb078a200490683bf005a0a0c006806902ae0caca46800907f65c541d382bd13ca04e409f806f0072000c73780bf18b23e64792820d1f060fac21989d3287612544cd801f057e1bb42f88985023100e6016800d00d2055c4f283fb0272007401c803d1b420a0c0728256807300b4055800d00d2055c4f2801d019e04e409f825d048e39bc1fd8091001e4614198833501b22cf4176800113c6012407480af07fa00e431f875b0ebe1d8466c40398536019c01c81ef0f5e1e4ca5b916b08720a62033c0cd1eee10ec520402d801a01a40ab83fb005a11aa02dd15b229900b62198502801b0ff410b830f00b600b4000828f001a0c8c728831704ba0ee401d80ff0146007459e82a315be307a016c3fd042e0c3c0338289005a00ec165800e80cf00fc18783fb03023dfc0f0805b07fa082410b8283046a02b40dc882f07f6015400b86ef207a027c1268b5e80b70ff410b9715061e0fec0a28515013201bc000803b04c2021a024c07d068d00b61fd802d0772136a020c1490049006602482e880231ab4026812280130a24146806700220cc41958009003204e409e9259008207fc7214041851a0a2403380112dd20cc40078009003204e41958055176249640ff805b2c2e0e040208bbf096a2f1202dcac7096a2b2a020c33124b22ec409e8139001e0cac18781e106ce016c31b816705ea5c340e0816f1aca187c4ac94912c823dd4b1d879f24f20f3c0ba90ff0cae010404184b51782296c5d38aa7282a17c47084083977616445de404180822eec5de8ba50eae020c34740418d262f04b608ba680330a340088331001e5ba4187828900ce01545d880190c3e125402084ad012a03cc066836700b65c34215828d0022006424a830f2dd20cc40078bb10512019c30f8041095a025407980cd06ce016c36f814303c20e9c19589b9011e0d5c65581c1071256740928bfa80b72e4402d8b92811f0a34008833100320784195808e80830a34008801906560cc40f08041011f569ca9e910c80830a3400883a700320cc4b7480410ac23e12020c289051a019c0f08011074e0cac00c849513720cc45d88009001e3e643a181ab019900665d8828d00220cc4007832b003219cc29b81f88033002414680110662003c0a180138a6e0222004c3f900060fc400880090272014c5d8400980225ba44ae800307e20a340f0801326fe002424c8bb08027004c39b83f100225ba44ae828d03c20cac1988bb3001e000c4d5839b251e0fa4ac68bb1252e3792009c0112dd2257414681e106560cc45d983f105123f641d380670a46597c0e7867b07d253fc00989f1069a462cb77827e80230a340f0828900ce59dc02083f10006023cb8a895d242a1cbc3968093040e48bc0168199029648a40088019252e2ec418382cc81270fe4020408f851a01dc02097150006003c4ae86d880830a340f0808f0126025c020948d24ca2fda020c00f2e4e029c0208e96814f0c841898b8c813f22e410b82091ff1025e026828d03c20fec95a80428127023c144828d01260fec016c1e1242a372c00e83b9232e00b2049c0931d2d02565648a33158e42745654093851a0784b8a808f2cee52341008bf70a5a499495a8023176235c4afe929707de4984370821b02d9023e14681e100aa046c03b8029242a1cbc184830b0546022c7d286fd00460b845d8838507de0e52045c28926f614ac5b582650146007203bd67700ee1bf4045937b2e2a447c08b408b83c2366203bc04d1f4a0c14144806712bd016e02d8b9480675c54146807704e20ff41fc808b00020a3c2ca859700aa49944c0814506b2)) (q (ReplayFast.packedGroup 6 0xbe009804a8037003c00586ad009a3682003c005000e0b2c01b40198582420200bc00b000a001c16a82c11d01004e00582d7050d002e0058613002e0062005c01700160dfc00583f1002e003c00280128033002cb91807b17d9005e00b842f0015005e0058019051e0cc402a828904ce0af41f880051d2e0b8c11e801680330064198801905060784005800500360fbc932801d9f4a2fda00dc00b07e2001474b4019851a0064737826504560c9ca5a800505be091c16e8e6b057a002c1f8829b03de1ebc3c981e50036012c01d879f04c647ba00dc33505be0444193828d04ea09cc73788cf2cca06742b284ef0e250066005828d07e2001402a8046802f004400681c48023001410b82151d662234786400d800a0b8c10c90f7111a415a005c00b001e0044001801d000a00344ae801704e2078c1fc811707821b640128f3d008a028c46c4017802200344ae800b001e000c00c801b01ba1bac32a804f002d00360058011003a5c54017800d00660042017c00b00225c5414780eb001e000c00c801b0dd60d1408f401b800a062200cc005128e0b5c03c401786560a3c8c58f3c801b0ac4169847680170044001801d000a00c473782dd0016091c02c87cb0be60c941d283a70072257413982750696097c08981cb1562019400c400b8022000c01882dd002e014c002802f1cde053c15e801d04ce0a043d487af239a1e4c01f804112ba306402181d3246a4b5cb5a93b100360ceca93833124da0a3c0f2841f286e003439b843301f6507c00580d308e2088c83640438022000c00282bd00620b7400b80531832374c0108e6f029e0a043d5920d0f5a21fc28d802280830cd4018403f864e00c60028031048e0102018c01100060bbc15e801d000a005c0128283009e4994018803312ba104407a8bdd275613dc1ca896320e500c60088003000a005c0128055006600c44e380611ea900c6008801d00060bbc0028017004a0a0c150803300aa013c01881f71302028c3724031800a251c90b8e1e802f0fe4008c01d000a004412380550f96052401283a5074e0cc419581c904ea17ac6b9812b0375004600e8005002e00fc0078011051e0e941d3804b0062010c8d0858d04f239fa021c00f05aa14dc087803a806300fc007804b05aa0b5c00b8011051e0e94737801d04ce001417d80312c76012401d8233117a04ac68985a10f3e0cec1808224802300fc0078017003a00141418043246a1edc02582d705aa0044200404b800a0222021c017007e00740078e6f000a585c16a8e7f0076184c06e804f008500ee002803a808704d41af918b04c900fe00b8f29000a005c15e82dd05be00fc0298c19009248d4200403f803a0a0c0008005002e0b7416f830f095a00fc19a811100863f2400fc01f01de1c044609194808703a472c8e17296900fe00280171cde588c15e82dd05021eac90687af100a0b7c17d963b009208cc035938b264230642428f13083e0aa200bc005007e0094016804d002d00fe00e8283005a005c06e804d01c200fc689822b04ca015c8c5403f801e0004002831d006e37f416b8080805b0af40164039800a0bf41058d6c806309cc517401d80620014146803f009a0074b93895d1f4a52b200ec031003a00fc146835b001e00e402186132ab50126024820b014101260028cee8087001473f403f803a0a341ad8289048e00c40078005007e000c29b8529019a539c297403f803a0a341ad8031001e00f6002803905aa00ee07382190a7900e60029616804700140114031803a00a6198828c80473bd410590308043001461c401d803a00140258288803b008400e828d00465c544ae80772959008e02680051c990076146828900aa091c0108005057a0b840118029257200c4947971512ba479c4d18a17003a0e5460c403185120af4123802da30a0052014c023051a0a2402a802105c2053c15e8399048e001473a826503de22643d687eb00524a3cb8a895d23ce0cec0028ea300f201b44a3402980460a3400281e10085008e01082e1057a0a3402a8005005200b401c85871f4a59dc1c284ad00460e54039803080734ae4152802905c20374002856302363e940f092150e821cbc39687310dca3d540fe805d1fde104c083402d851a0a2402a8265005a5c547ec91a71d4e299a016c289048e01540a780051cea07bc3d788051a9e0052010c021000a045c146861f256a07845fb8078802f0014007801704b60b546fe4021800a1bf4146401d800a38bc91e8592802b001400a400d9f8249a47c54005800a0a3c146801d00021f2c1f9800d00d2055c0758217063a0ff48c2826700c6315200ece6f000a0034147826500420af4002828d001a0fcc09c8f191cde1f2c138801d05da000cb11803f22a63ddc0168f23013a1eba00ec881000a0a34139813f1b020072010c005051a04fc006802100e201bc01c83390f6e0bfc01d827311020ca201dc005001a3cf41474039851e0a341978f3d04e618544f14021801e00840018005051e0a3409c8e6f001a26044584021828604e4002803c802f0b2c03f4005802e00140348157042e0b2c0464005807202341fd83f303c2005c1958337074e001401c803b02720af402a800d05aa14dc0018f99010a3c4c7f480f7038652cc88680210676499c7c7827304ad00ee1958139061e005c15e83f3039a) (q (ReplayFast.packedGroup 5 0xa3c00380bb029a002c6d08017032a00c2003c001051e0cc400280071cea000414482670016003c0f68009032a004c4d580a51e720f1410587fd01c647341388011058e4194282912c8023002c5559091024e4122004c00700020a3c19b800f00960b0400081e9049607b414480050066013400482190b2210045278027079e4ffc5ad4009800a39d400590991d8a3cec85883c504162004803871504e2412a003c001051e0a241988337001e0f341f8804b00260e9c5f6864f0c1e1ccc0fd827b04f227cc01e40018016091c0038001028e000c01f82bd230a10bc00a400180120cd40038009001600140078001032a5c9c00980110149000600380ab001210bc007801b01a202440028401009610cc1e780190506000491080ef06ea0dccaca91dd1609002600f800704ba0024123801d057a46140ca802100c2008c14180010016161c055841f0866440c043861910a5008e0bf828c8043002c0028cb5004635dc01082291ba5007e123801d057a4614004800701560124014828304ee0004024830f0016001419391ad080212b40a0813d098610cc1768341003e3bc410c86ae805300a400ec0070156002c002800f003a065400980a51b42082c09a80e30af23a4c6bf401d801e002400380a9014609740058005006604d409e840108660064141833902ee08e40154019800a152a004c42f000f091c0058009028e000c00c802d000d00660058009028e000c132800516ce0014005814700063a5c1f7801d0519002600c800904ca074c12382bd230a002c0028331031e0a34139822d047201240ca82ed13121b9200cc3f1001209940e982bd048e0014198828d04e6585cb1d879f243e00d43d7809d046200ea004c30f00160014007800900320994068801b005e0a0c4c0822b000200dc0ca80130072029201bc005009610041ae8375079e312c53c8fbb18c100beb9380088033002400783f107960994068804b00261a9c329873304ea5ba2004c00f001600140048195002602946d0820b009a038c2bc898104023e940f2400984ca006400781eb03da001401780330096187c02682c108020f3cb6e80492c761e7c1e287fd239e0024141822b0002017cacd959701de1d5c0d04009843a002c0028009209e4024a84900304163af2015d3c1017a0f8200cc00f07e20f2c025801317da4f8c00c83a719ad0066005828d13020d0a003c00b000a003c00c80068023082c6d080e304ee00aa006c00505c600440068036807f002c002800f028e001c00180199bfa00fc10a8018803b001493281e1003900fe0028217043200da01cc20b01c500ce0058f990432005a018c2191f31) (ReplayFast.packedGroup 1 0x154005800500020a241338007004a03fc0a380bb009a187c00182bd00f209c400640078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35198 : (runProg 6 (evenMask 217) (s35198,get4 s35198 0) p35198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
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
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h46 h76 h82 h84 h88 h94 h100 h102 h104 h106
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35198 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,Z7322,(R u1 Z3 1)⟩,⟨(R Z965 u84 84),(R (R Z4663 u106 106) u120 120),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u100 Z1868 100),(R (R Z5569 u106 106) u120 120),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2920 49),(R Z6556 u46 46),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3848,Z7575,(R u65 Z226 65)⟩,⟨Z1181,(R Z4854 u72 72),Z1181,Z1181⟩,⟨Z2151,(R Z5739 u112 112),Z2151,Z2151⟩,⟨Z3080,Z6735,Z3080,Z3080⟩⟩,⟨⟨(R u76 Z486 76),(R Z4160 u103 103),(R Z7692 u94 94),(R u76 Z486 76)⟩,⟨Z1375,(R (R Z5165 u103 103) u106 106),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5996,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3208,Z6873,Z3208,Z3208⟩⟩,⟨⟨(R Z696 u46 46),Z4418,(R Z7849 u46 46),(R Z696 u46 46)⟩,⟨Z1519,(R Z5424 u106 106),Z1519,Z1519⟩,⟨(R u113 Z2635 113),Z6272,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3378,Z7065,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,(R (R Z7349 u46 46) u94 94),(R u65 Z28 65)⟩,⟨Z1038,(R Z4718 u112 112),Z1038,Z1038⟩,⟨(R u102 Z1955 102),(R Z5601 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2968,Z6599,Z2968,Z2968⟩⟩,⟨⟨(R u102 Z282 102),Z3876,Z7618,(R u102 Z282 102)⟩,⟨Z1262,(R Z4892 u72 72),Z1262,Z1262⟩,⟨Z2231,(R (R (R Z5820 u103 103) u106 106) u120 120),Z2231,Z2231⟩,⟨Z3106,Z6776,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z551 79),Z4266,(R Z7726 u94 94),(R u79 Z551 79)⟩,⟨(R u20 Z1409 20),Z5327,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2525 113),Z6040,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3238 63),(R Z6921 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4466,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1630 u24 24),(R (R Z5481 u103 103) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2707 49),Z6420,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3463,Z7110,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3729,(R Z7392 u46 46),(R u65 Z63 65)⟩,⟨Z1072,(R Z4767 u72 72),Z1072,Z1072⟩,⟨Z1989,(R Z5659 u112 112),Z1989,Z1989⟩,⟨Z2998,Z6668,Z2998,Z2998⟩⟩,⟨⟨Z364,(R Z3998 u72 72),(R (R Z7639 u46 46) u94 94),Z364⟩,⟨(R u18 Z1293 18),(R Z5094 u103 103),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u100 Z2276 100),(R (R Z5844 u106 106) u120 120),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3123,Z6813,Z3123,Z3123⟩⟩,⟨⟨(R u76 Z610 76),Z4318,(R Z7759 u46 46),(R u76 Z610 76)⟩,⟨Z1464,(R Z5359 u112 112),Z1464,Z1464⟩,⟨Z2541,(R Z6087 u46 46),Z2541,Z2541⟩,⟨(R u127 Z3258 127),Z6972,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4524 u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5506 u120 120),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2764,Z6474,Z2764,Z2764⟩,⟨Z3539,Z7129,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R Z7441 u94 94),(R u65 Z128 65)⟩,⟨Z1112,(R Z4815 u72 72),Z1112,Z1112⟩,⟨Z2107,(R Z5706 u120 120),Z2107,Z2107⟩,⟨(R u63 Z3031 63),Z6704,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4044 u72 72),(R Z7674 u46 46),(R u65 Z446 65)⟩,⟨Z1324,(R Z5120 u106 106),Z1324,Z1324⟩,⟨Z2331,Z5890,Z2331,Z2331⟩,⟨(R u127 Z3162 127),(R Z6833 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4372,(R Z7814 u46 46),(R u79 Z646 79)⟩,⟨Z1503,(R (R Z5399 u106 106) u112 112),Z1503,Z1503⟩,⟨(R u113 Z2575 113),Z6152,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3274 63),(R Z7027 u46 46),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4628 u103 103),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1817 u103 103),(R Z5534 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z2814 63),(R (R Z6519 u46 46) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3591,Z7165,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,Z7330,(R u1 Z9 1)⟩,⟨(R u20 (R u18 Z972 18) 20),Z4676,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨(R Z1892 u38 38),Z5576,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2930 49),Z6564,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3858,(R Z7582 u94 94),(R u65 Z237 65)⟩,⟨(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R Z4858 u72 72),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120)⟩,⟨(R Z2159 u46 46),(R Z5743 u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3088,Z6740,Z3088,Z3088⟩⟩,⟨⟨(R u76 Z497 76),(R Z4174 u112 112),(R Z7697 u94 94),(R u76 Z497 76)⟩,⟨Z1390,(R Z5173 u106 106),Z1390,Z1390⟩,⟨(R (R Z2476 u40 40) u46 46),Z6011,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3220,(R Z6878 u46 46),Z3220,Z3220⟩⟩,⟨⟨Z706,Z4424,Z706,Z706⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5429,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,Z6292,Z2652,Z2652⟩,⟨Z3394,(R Z7071 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3697,Z7356,(R u65 Z32 65)⟩,⟨(R Z1048 u17 17),(R Z4726 u120 120),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u102 Z1960 102),(R (R Z5628 u103 103) u112 112),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2976,Z6612,Z2976,Z2976⟩⟩,⟨⟨(R u102 Z292 102),Z3881,Z7624,(R u102 Z292 102)⟩,⟨Z1268,Z5075,Z1268,Z1268⟩,⟨Z2240,(R (R Z5824 u103 103) u112 112),Z2240,Z2240⟩,⟨Z3111,Z6781,Z3111,Z3111⟩⟩,⟨⟨(R u76 Z593 76),Z4292,(R Z7730 u94 94),(R u76 Z593 76)⟩,⟨Z1424,(R Z5333 u106 106),Z1424,Z1424⟩,⟨(R u113 Z2529 113),Z6056,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3244 63),Z6929,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4484 u103 103),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u88 Z1652 88),(R Z5487 u103 103),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2731 113),(R Z6436 u46 46),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3488,Z7115,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3756,(R Z7412 u94 94),(R Z87 u82 82)⟩,⟨(R u18 Z1081 18),(R Z4793 u72 72),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R Z2001 u40 40),(R (R Z5683 u103 103) u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3009,Z6679,Z3009,Z3009⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4006 u72 72),Z7644,(R (R Z377 u24 24) u40 40)⟩,⟨Z1298,(R Z5099 u120 120),Z1298,Z1298⟩,⟨Z2295,(R (R Z5850 u106 106) u120 120),Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R Z6818 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4342 u106 106),(R Z7763 u46 46),(R u76 Z614 76)⟩,⟨Z1473,(R Z5365 u103 103),Z1473,Z1473⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6095,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3262 127),Z6980,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4538 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1737 u38 38),(R Z5514 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2778 u38 38),Z6484,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3553,Z7134,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z141,Z3816,(R Z7449 u46 46),Z141⟩,⟨(R Z1150 u24 24),(R (R Z4822 u72 72) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2130 u106 106),(R Z5727 u103 103),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3045 127),Z6712,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4127,(R Z7678 u46 46),(R u65 Z452 65)⟩,⟨(R Z1337 u94 94),(R Z5131 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2344,Z5960,Z2344,Z2344⟩,⟨(R u127 Z3166 127),(R Z6837 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4379,Z7835,(R u79 Z657 79)⟩,⟨Z1507,Z5403,Z1507,Z1507⟩,⟨(R u49 Z2597 49),Z6160,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R (R Z3316 u112 112) u120 120),(R Z7031 u46 46),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u20 (R u18 Z875 18) 20),(R (R Z4636 u103 103) u112 112),(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5538 u112 112),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u127 Z2847 127),(R Z6527 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3598,Z7170,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,Z7338,(R u65 Z20 65)⟩,⟨(R u20 Z979 20),Z4692,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1897,Z5580,Z1897,Z1897⟩,⟨(R u113 Z2946 113),Z6572,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z247,Z3863,(R Z7586 u94 94),Z247⟩,⟨Z1235,(R (R Z4882 u72 72) u103 103),Z1235,Z1235⟩,⟨Z2197,(R (R Z5747 u112 112) u120 120),Z2197,Z2197⟩,⟨Z3094,Z6745,Z3094,Z3094⟩⟩,⟨⟨Z512,Z4184,(R Z7711 u94 94),Z512⟩,⟨Z1395,(R Z5177 u106 106),Z1395,Z1395⟩,⟨(R u49 Z2509 49),Z6019,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3227 u94 94),Z6883,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z715,Z4448,Z715,Z715⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5450 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u20 Z2665 20),Z6316,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3417,Z7081,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3704,Z7360,(R u1 Z39 1)⟩,⟨Z1057,(R Z4752 u72 72),Z1057,Z1057⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5639 u112 112),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2981,Z6623,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z302 15),Z3886,Z7630,(R u15 Z302 15)⟩,⟨Z1280,(R Z5081 u106 106),Z1280,Z1280⟩,⟨Z2245,(R (R Z5833 u103 103) u112 112),Z2245,Z2245⟩,⟨Z3115,(R Z6789 u46 46),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z601 76),(R Z4302 u120 120),Z7736,(R u76 Z601 76)⟩,⟨(R u76 Z1432 76),Z5339,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2533 113),Z6064,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3250 127),Z6941,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4498 u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5492 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2739 113),Z6448,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3496,(R Z7119 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,Z7424,(R u1 Z103 1)⟩,⟨Z1085,(R Z4798 u72 72),Z1085,Z1085⟩,⟨Z2086,(R (R Z5690 u106 106) u120 120),Z2086,Z2086⟩,⟨(R Z3015 u106 106),Z6688,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4024 u72 72) u106 106),Z7649,(R u1 Z414 1)⟩,⟨(R u18 Z1303 18),Z5104,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2316 u46 46),(R (R Z5857 u112 112) u120 120),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3138 63),Z6824,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z618,(R Z4356 u112 112),Z7768,Z618⟩,⟨Z1493,(R Z5370 u120 120),Z1493,Z1493⟩,⟨(R u49 Z2549 49),Z6120,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3266 63),(R Z6989 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4543 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1782,Z5520,Z1782,Z1782⟩,⟨(R u102 Z2796 102),(R Z6496 u94 94),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3561,Z7147,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3827,(R Z7479 u46 46),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u88 Z1156 88),(R (R Z4831 u72 72) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2135,(R Z5731 u103 103),Z2135,Z2135⟩,⟨(R u127 Z3056 127),Z6719,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z466,Z4134,(R Z7682 u46 46),Z466⟩,⟨Z1341,Z5137,Z1341,Z1341⟩,⟨(R u102 Z2383 102),Z5980,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3184,(R Z6844 u46 46),Z3184,Z3184⟩⟩,⟨⟨Z669,Z4404,Z7840,Z669⟩,⟨Z1511,Z5407,Z1511,Z1511⟩,⟨(R u49 Z2610 49),Z6168,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3320,Z7055,Z3320,Z3320⟩⟩,⟨⟨Z917,(R Z4644 u103 103),Z917,Z917⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5559 u103 103) u106 106),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2870,Z6536,Z2870,Z2870⟩,⟨Z3615,Z7295,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,Z7342,(R u65 Z24 65)⟩,⟨(R u20 (R u18 Z986 18) 20),(R (R Z4710 u112 112) u120 120),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5584 u120 120),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2955 113),(R Z6587 u46 46),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3869,Z7594,(R Z269 u38 38)⟩,⟨Z1248,(R (R Z4887 u72 72) u106 106),Z1248,Z1248⟩,⟨Z2209,(R Z5751 u120 120),Z2209,Z2209⟩,⟨Z3099,(R Z6768 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4259,(R Z7722 u94 94),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1401,(R Z5188 u112 112),Z1401,Z1401⟩,⟨(R u49 Z2515 49),Z6027,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3233 63),Z6891,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4458 u120 120),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z6408 u94 94),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3455,Z7104,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3719,Z7387,(R u18 (R u1 Z43 1) 18)⟩,⟨Z1064,(R Z4757 u72 72),Z1064,Z1064⟩,⟨(R u102 Z1968 102),(R Z5650 u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2990,(R Z6659 u46 46),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z320 15),(R Z3986 u72 72),(R Z7634 u94 94),(R u15 Z320 15)⟩,⟨Z1286,(R Z5085 u120 120),Z1286,Z1286⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z5840 u106 106) u120 120),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3119,(R Z6807 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z605 76),Z4308,(R Z7755 u46 46),(R u76 Z605 76)⟩,⟨(R Z1442 u84 84),Z5350,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2537 113),Z6079,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3254 127),(R Z6960 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4510,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5498,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,Z6460,Z2750,Z2750⟩,⟨Z3524,(R (R Z7124 u46 46) u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,Z7432,(R u65 Z117 65)⟩,⟨(R u18 Z1095 18),(R Z4807 u72 72),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2099,Z5700,Z2099,Z2099⟩,⟨(R u63 Z3023 63),(R Z6696 u46 46),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4036 u72 72) u112 112),Z7658,(R u65 Z434 65)⟩,⟨(R u18 Z1308 18),(R Z5112 u120 120),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2321,(R (R Z5869 u112 112) u120 120),Z2321,Z2321⟩,⟨(R u127 Z3151 127),Z6828,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4364,Z7796,(R u15 Z622 15)⟩,⟨(R Z1497 u94 94),(R Z5391 u103 103),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2569 113),Z6132,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3270 63),Z6996,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4548,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1789 u36 36),(R Z5528 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2801 u120 120),(R Z6512 u94 94),(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3577,Z7161,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3831,(R Z7567 u94 94),(R u1 Z206 1)⟩,⟨(R u88 Z1162 88),(R Z4848 u72 72),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2144,(R (R Z5735 u106 106) u120 120),Z2144,Z2144⟩,⟨(R u127 Z3063 127),Z6728,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z482 u12 12),Z4142,Z7686,(R Z482 u12 12)⟩,⟨Z1366,(R Z5144 u112 112),Z1366,Z1366⟩,⟨Z2401,(R Z5986 u94 94),Z2401,Z2401⟩,⟨Z3199,(R Z6859 u46 46),Z3199,Z3199⟩⟩,⟨⟨Z692,(R Z4411 u120 120),(R Z7844 u46 46),Z692⟩,⟨Z1515,(R Z5414 u112 112),Z1515,Z1515⟩,⟨(R u113 Z2624 113),Z6255,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3325,Z7060,Z3325,Z3325⟩⟩,⟨⟨Z961,(R Z4656 u106 106),Z961,Z961⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5565 u103 103),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6548,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3619,Z7304,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,Z7324,(R u1 Z4 1)⟩,⟨(R Z966 u84 84),(R (R Z4664 u106 106) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,(R Z5571 u106 106),Z1871,Z1871⟩,⟨(R u49 Z2921 49),Z6559,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3849,Z7576,(R u65 Z227 65)⟩,⟨(R u88 Z1210 88),(R (R Z4855 u72 72) u112 112),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2152,(R Z5740 u120 120),Z2152,Z2152⟩,⟨Z3085,Z6736,Z3085,Z3085⟩⟩,⟨⟨(R u76 Z488 76),(R Z4164 u106 106),(R (R Z7693 u46 46) u94 94),(R u76 Z488 76)⟩,⟨Z1376,(R (R Z5168 u103 103) u112 112),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5999,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3209,(R Z6874 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R Z697 u46 46),Z4419,(R Z7850 u46 46),(R Z697 u46 46)⟩,⟨Z1520,Z5425,Z1520,Z1520⟩,⟨(R u113 Z2636 113),Z6276,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3380,Z7066,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,(R Z7350 u94 94),(R u65 Z29 65)⟩,⟨(R Z1044 u17 17),(R Z4720 u112 112),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u102 Z1956 102),(R Z5604 u112 112),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2969,Z6600,Z2969,Z2969⟩⟩,⟨⟨(R u102 Z283 102),Z3878,(R Z7619 u46 46),(R u102 Z283 102)⟩,⟨Z1264,(R Z4893 u72 72),Z1264,Z1264⟩,⟨Z2236,(R (R Z5821 u103 103) u106 106),Z2236,Z2236⟩,⟨Z3108,Z6777,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z555 79),(R Z4282 u103 103),(R (R Z7727 u46 46) u94 94),(R u79 Z555 79)⟩,⟨(R u20 Z1412 20),Z5328,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2526 113),Z6044,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3239 63),Z6922,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4468,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1631 u24 24),(R Z5482 u103 103),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2717 49),Z6428,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3464,Z7112,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R Z7394 u46 46),(R u65 Z65 65)⟩,⟨Z1074,(R Z4785 u72 72),Z1074,Z1074⟩,⟨Z1990,(R Z5660 u120 120),Z1990,Z1990⟩,⟨Z3002,Z6672,Z3002,Z3002⟩⟩,⟨⟨(R Z374 u24 24),(R Z4000 u72 72),(R Z7640 u94 94),(R Z374 u24 24)⟩,⟨Z1295,(R Z5095 u106 106),Z1295,Z1295⟩,⟨(R u100 (R u76 Z2277 76) 100),(R (R (R Z5847 u106 106) u112 112) u120 120),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3124,(R Z6814 u46 46),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z611 76),Z4320,Z7760,(R u76 Z611 76)⟩,⟨Z1465,(R Z5360 u120 120),Z1465,Z1465⟩,⟨(R u49 Z2542 49),(R Z6088 u46 46),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3259 127),Z6976,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4526 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5507 u120 120),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2766,Z6475,Z2766,Z2766⟩,⟨Z3540,Z7131,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R Z7442 u94 94),(R u65 Z129 65)⟩,⟨(R u88 Z1118 88),(R (R Z4818 u72 72) u103 103),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2109,Z5707,Z2109,Z2109⟩,⟨(R u63 Z3036 63),Z6707,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4046 u72 72),Z7675,(R u65 Z447 65)⟩,⟨Z1330,Z5125,Z1330,Z1330⟩,⟨Z2339,Z5942,Z2339,Z2339⟩,⟨(R u127 Z3163 127),(R Z6834 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4374,Z7817,(R u79 Z647 79)⟩,⟨Z1504,(R (R Z5400 u106 106) u120 120),Z1504,Z1504⟩,⟨(R Z2593 u82 82),(R Z6155 u46 46),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3291 127),Z7028,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4630 u103 103),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5535 u106 106),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z2815 63),(R (R Z6520 u46 46) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3593,Z7166,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,Z7331,(R u1 Z12 1)⟩,⟨(R u20 (R u18 Z973 18) 20),(R Z4680 u112 112),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R Z1893 u38 38),(R Z5577 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2932 49),Z6567,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3860,(R Z7583 u94 94),(R u65 Z238 65)⟩,⟨(R (R u88 (R Z1232 u72 72) 88) u120 120),(R (R Z4877 u72 72) u103 103),(R (R u88 (R Z1232 u72 72) 88) u120 120),(R (R u88 (R Z1232 u72 72) 88) u120 120)⟩,⟨(R Z2162 u46 46),(R Z5744 u120 120),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3091,Z6742,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z499 76),(R Z4176 u112 112),(R Z7704 u94 94),(R u76 Z499 76)⟩,⟨Z1392,(R (R Z5174 u106 106) u112 112),Z1392,Z1392⟩,⟨(R Z2477 u46 46),Z6012,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3224,(R Z6880 u46 46),Z3224,Z3224⟩⟩,⟨⟨Z708,(R Z4438 u103 103),Z708,Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5430,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u20 Z2654 20),Z6304,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3395,Z7072,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3699,Z7357,(R u65 Z34 65)⟩,⟨Z1051,(R Z4728 u120 120),Z1051,Z1051⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5634 u106 106) u112 112),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2977,(R Z6615 u46 46),Z2977,Z2977⟩⟩,⟨⟨(R u102 Z293 102),Z3883,Z7625,(R u102 Z293 102)⟩,⟨Z1273,Z5076,Z1273,Z1273⟩,⟨Z2241,(R (R Z5825 u103 103) u120 120),Z2241,Z2241⟩,⟨Z3112,(R Z6782 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u76 Z594 76),Z4296,(R Z7731 u94 94),(R u76 Z594 76)⟩,⟨(R u76 Z1426 76),(R Z5336 u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2530 113),(R Z6059 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3247 63),Z6930,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4488 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1655 u94 94),(R Z5488 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2732 113),Z6438,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3491,Z7116,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z7420,Z88⟩,⟨(R u18 Z1082 18),(R (R Z4795 u72 72) u112 112),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R Z2002 u40 40),(R Z5686 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3012 u106 106),Z6680,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4007 u72 72),Z7646,(R (R Z378 u24 24) u40 40)⟩,⟨(R u18 Z1299 18),Z5100,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2312,(R (R Z5851 u106 106) u120 120),Z2312,Z2312⟩,⟨(R u63 Z3128 63),Z6819,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4344 u106 106),(R Z7765 u46 46),(R u76 Z615 76)⟩,⟨Z1490,(R Z5366 u106 106),Z1490,Z1490⟩,⟨(R u49 Z2546 49),Z6099,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3263 127),Z6981,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4539 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5517 u112 112),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u102 Z2787 102),Z6488,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3557,Z7135,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3817,Z7450,(R u20 Z147 20)⟩,⟨(R Z1151 u24 24),(R (R Z4823 u72 72) u120 120),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2131 u106 106),(R (R Z5728 u103 103) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3049 127),Z6713,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z455,Z4128,Z7679,Z455⟩,⟨(R Z1338 u82 82),(R Z5134 u112 112),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2345,Z5968,Z2345,Z2345⟩,⟨Z3175,(R Z6838 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),(R Z4392 u103 103),Z7836,(R u79 Z658 79)⟩,⟨Z1508,(R Z5404 u112 112),Z1508,Z1508⟩,⟨(R u49 Z2598 49),Z6163,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3317,Z7034,Z3317,Z3317⟩⟩,⟨⟨(R u20 (R u18 Z878 18) 20),(R (R Z4638 u103 103) u120 120),(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5539 u120 120),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u127 Z2850 127),(R Z6528 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3602,Z7171,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R Z7339 u46 46),(R u65 Z21 65)⟩,⟨(R u20 Z980 20),(R Z4696 u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u102 Z1905 102),(R (R Z5581 u112 112) u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2947 113),Z6580,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z249,Z3864,(R Z7587 u94 94),Z249⟩,⟨Z1236,(R (R Z4883 u72 72) u106 106),Z1236,Z1236⟩,⟨Z2198,(R Z5748 u112 112),Z2198,Z2198⟩,⟨Z3095,Z6747,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z525 15),Z4186,(R Z7718 u94 94),(R u15 Z525 15)⟩,⟨(R u20 Z1396 20),(R Z5179 u112 112),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u49 Z2510 49),Z6020,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3228 u94 94),Z6885,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z718 u94 94),Z4452,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5451 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2668 u36 36),Z6344,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3418,(R Z7096 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,Z7361,(R u1 Z40 1)⟩,⟨Z1058,(R Z4753 u72 72),Z1058,Z1058⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5640 u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2984,Z6627,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z305 15),(R Z3959 u112 112),Z7631,(R u15 Z305 15)⟩,⟨Z1282,Z5082,Z1282,Z1282⟩,⟨Z2248,(R (R Z5834 u103 103) u112 112),Z2248,Z2248⟩,⟨Z3116,Z6790,Z3116,Z3116⟩⟩,⟨⟨(R u76 Z602 76),(R Z4303 u120 120),Z7743,(R u76 Z602 76)⟩,⟨Z1433,Z5341,Z1433,Z1433⟩,⟨(R u113 Z2534 113),Z6067,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3251 127),(R Z6942 u46 46),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4500 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5493 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2743 113),(R Z6452 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3517,(R Z7120 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,Z7429,(R u1 Z104 1)⟩,⟨Z1086,(R Z4799 u72 72),Z1086,Z1086⟩,⟨Z2087,(R Z5691 u106 106),Z2087,Z2087⟩,⟨(R Z3016 u106 106),(R Z6691 u46 46),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4028 u72 72),Z7650,(R u1 Z415 1)⟩,⟨Z1304,(R Z5107 u103 103),Z1304,Z1304⟩,⟨(R Z2317 u46 46),(R Z5858 u112 112),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3139 63),(R Z6825 u46 46),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4358 u120 120),(R Z7783 u46 46),(R u15 Z619 15)⟩,⟨(R Z1494 u94 94),Z5371,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6124,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u63 Z3267 63),(R Z6990 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4544 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),Z5521,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2797,(R Z6500 u94 94),Z2797,Z2797⟩,⟨Z3566,Z7158,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z194,Z3828,Z7481,Z194⟩,⟨(R u88 Z1158 88),(R Z4832 u72 72),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2138,(R Z5732 u106 106),Z2138,Z2138⟩,⟨(R u127 Z3057 127),(R Z6720 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z478,Z4136,(R Z7683 u46 46),Z478⟩,⟨Z1357,(R Z5140 u103 103),Z1357,Z1357⟩,⟨Z2384,Z5983,Z2384,Z2384⟩,⟨Z3186,Z6845,Z3186,Z3186⟩⟩,⟨⟨Z671,(R Z4406 u112 112),Z7841,Z671⟩,⟨Z1512,(R Z5409 u120 120),Z1512,Z1512⟩,⟨(R u113 Z2621 113),Z6244,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3321,Z7056,Z3321,Z3321⟩⟩,⟨⟨(R u20 Z922 20),(R Z4648 u103 103),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5562 u103 103) u112 112),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2880 u40 40),Z6539,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3616,(R Z7296 u94 94),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,(R Z7343 u94 94),(R u65 Z25 65)⟩,⟨(R u20 Z990 20),(R (R Z4712 u112 112) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5585 u120 120),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2956 113),(R Z6588 u46 46),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3873,Z7596,(R Z270 u38 38)⟩,⟨(R Z1259 u17 17),(R (R Z4888 u72 72) u106 106),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2210,Z5752,Z2210,Z2210⟩,⟨Z3100,Z6769,Z3100,Z3100⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4260,(R (R Z7723 u46 46) u94 94),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u20 Z1403 20),(R Z5189 u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2518 49),Z6028,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3234 63),Z6898,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4460 u120 120),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1627 u24 24),(R Z5460 u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2700,Z6411,Z2700,Z2700⟩,⟨Z3456,Z7106,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R Z7388 u46 46),(R u1 Z44 1)⟩,⟨Z1065,(R (R Z4761 u72 72) u106 106),Z1065,Z1065⟩,⟨(R u102 Z1969 102),(R Z5655 u103 103),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2991,(R Z6660 u46 46),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z340 79),(R Z3988 u72 72),(R Z7635 u94 94),(R u79 Z340 79)⟩,⟨Z1287,Z5086,Z1287,Z1287⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5841 u106 106),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3120,Z6808,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z606 76),Z4310,Z7756,(R u76 Z606 76)⟩,⟨Z1447,Z5351,Z1447,Z1447⟩,⟨(R u113 Z2538 113),Z6080,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3255 127),Z6968,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4512,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5503 u112 112) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,Z6464,Z2753,Z2753⟩,⟨Z3525,(R Z7125 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,Z7433,(R u65 Z118 65)⟩,⟨Z1096,(R Z4811 u72 72),Z1096,Z1096⟩,⟨Z2102,(R (R Z5702 u112 112) u120 120),Z2102,Z2102⟩,⟨(R u63 Z3024 63),(R Z6699 u46 46),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4038 u72 72) u120 120),Z7659,(R u65 Z437 65)⟩,⟨Z1311,Z5113,Z1311,Z1311⟩,⟨Z2326,(R (R Z5870 u112 112) u120 120),Z2326,Z2326⟩,⟨(R u127 Z3152 127),(R Z6829 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4366,(R Z7804 u46 46),(R u15 Z631 15)⟩,⟨Z1499,(R Z5395 u103 103),Z1499,Z1499⟩,⟨(R u113 Z2570 113),Z6135,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3271 63),(R Z6997 u46 46),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4550,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1791,(R Z5529 u120 120),Z1791,Z1791⟩,⟨Z2806,(R Z6515 u94 94),Z2806,Z2806⟩,⟨Z3578,Z7162,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3832,Z7569,(R u1 Z213 1)⟩,⟨(R u88 Z1165 88),(R (R Z4851 u72 72) u103 103),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2145,(R Z5736 u106 106),Z2145,Z2145⟩,⟨Z3068,Z6729,Z3068,Z3068⟩⟩,⟨⟨(R Z483 u12 12),Z4144,Z7687,(R Z483 u12 12)⟩,⟨Z1369,(R Z5145 u120 120),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5988 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3200 u46 46),Z6869,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4412 u120 120),(R Z7845 u46 46),(R Z693 u46 46)⟩,⟨Z1516,(R Z5415 u120 120),Z1516,Z1516⟩,⟨(R u113 Z2632 113),Z6256,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3326,Z7062,Z3326,Z3326⟩⟩,⟨⟨Z962,(R (R Z4659 u106 106) u112 112),Z962,Z962⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5566 u106 106),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6551,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3620,Z7305,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,Z7327,(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R Z4668 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1885,(R Z5573 u112 112),Z1885,Z1885⟩,⟨(R u49 Z2926 49),Z6560,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,Z7577,(R u65 Z232 65)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),(R (R Z4856 u72 72) u120 120),(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨Z2156,Z5741,Z2156,Z2156⟩,⟨Z3086,(R Z6737 u94 94),Z3086,Z3086⟩⟩,⟨⟨Z491,Z4168,(R Z7694 u94 94),Z491⟩,⟨Z1388,(R Z5171 u103 103),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6000,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3214,Z6875,Z3214,Z3214⟩⟩,⟨⟨Z702,Z4420,Z7852,Z702⟩,⟨Z1521,(R Z5427 u112 112),Z1521,Z1521⟩,⟨Z2645,(R Z6280 u46 46),Z2645,Z2645⟩,⟨Z3392,Z7067,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,(R Z7351 u94 94),(R u65 Z30 65)⟩,⟨(R Z1045 u17 17),(R Z4722 u120 120),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u102 Z1957 102),(R Z5605 u120 120),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2971,Z6608,Z2971,Z2971⟩⟩,⟨⟨Z290,Z3879,Z7620,Z290⟩,⟨Z1265,(R (R Z4899 u72 72) u112 112),Z1265,Z1265⟩,⟨Z2237,(R (R Z5822 u103 103) u106 106),Z2237,Z2237⟩,⟨Z3109,Z6778,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z556 79),(R Z4284 u103 103),(R (R Z7728 u46 46) u94 94),(R u79 Z556 79)⟩,⟨Z1421,Z5329,Z1421,Z1421⟩,⟨(R u113 Z2527 113),Z6052,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3241 63),Z6927,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4470,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u88 Z1649 88),(R (R Z5484 u103 103) u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2719 49),Z6432,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3465,Z7113,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,Z7395,(R u65 Z66 65)⟩,⟨Z1075,(R Z4788 u72 72),Z1075,Z1075⟩,⟨(R Z1998 u40 40),Z5661,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3004,(R Z6675 u46 46),Z3004,Z3004⟩⟩,⟨⟨(R Z375 u40 40),(R Z4002 u72 72),(R Z7641 u94 94),(R Z375 u40 40)⟩,⟨(R u18 Z1296 18),Z5096,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u76 Z2278 76),(R (R Z5848 u106 106) u112 112),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3125 63),Z6815,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z612 76),Z4322,Z7761,(R u76 Z612 76)⟩,⟨Z1470,Z5361,Z1470,Z1470⟩,⟨(R u49 Z2543 49),Z6091,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3260 127),Z6977,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4528 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5508,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2768,Z6476,Z2768,Z2768⟩,⟨Z3542,Z7132,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R Z7443 u94 94),(R u65 Z130 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4819 u72 72) u106 106),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2125,(R (R Z5725 u103 103) u106 106),Z2125,Z2125⟩,⟨(R u63 Z3037 63),Z6708,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4048 u72 72),Z7676,(R u65 Z449 65)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5127,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2342,Z5955,Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R (R Z6835 u46 46) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4376,(R Z7833 u46 46),(R u79 Z648 79)⟩,⟨Z1505,(R Z5401 u106 106),Z1505,Z1505⟩,⟨Z2594,(R Z6156 u46 46),Z2594,Z2594⟩,⟨(R u127 Z3294 127),Z7029,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4632 u103 103),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1848 100),Z5536,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2824 63),(R Z6522 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3595,(R Z7167 u46 46),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3645,(R Z7332 u94 94),(R (R u1 Z18 1) u17 17)⟩,⟨(R u20 (R u18 Z974 18) 20),(R Z4684 u120 120),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R Z1894 u38 38),(R Z5578 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2940 113),Z6568,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3861,(R (R Z7584 u46 46) u94 94),(R u65 Z239 65)⟩,⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R (R Z4879 u72 72) u103 103) u112 112),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩,⟨Z2189,Z5745,Z2189,Z2189⟩,⟨Z3092,Z6743,Z3092,Z3092⟩⟩,⟨⟨Z502,(R Z4178 u120 120),(R Z7707 u94 94),Z502⟩,⟨Z1393,(R (R Z5175 u106 106) u120 120),Z1393,Z1393⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6015 u46 46),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R Z3225 u94 94),Z6881,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z710,(R Z4440 u103 103),Z710,Z710⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5441,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2658,Z6311,Z2658,Z2658⟩,⟨Z3397,Z7077,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3701,(R Z7358 u46 46),(R u1 Z36 1)⟩,⟨Z1052,Z4730,Z1052,Z1052⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5635 u106 106) u120 120),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2978,Z6619,Z2978,Z2978⟩⟩,⟨⟨(R Z294 u72 72),Z3884,Z7626,(R Z294 u72 72)⟩,⟨Z1274,Z5077,Z1274,Z1274⟩,⟨Z2242,(R (R Z5828 u103 103) u112 112),Z2242,Z2242⟩,⟨Z3113,Z6783,Z3113,Z3113⟩⟩,⟨⟨(R u76 Z595 76),(R Z4298 u112 112),(R Z7732 u94 94),(R u76 Z595 76)⟩,⟨Z1427,(R Z5337 u120 120),Z1427,Z1427⟩,⟨(R u113 Z2531 113),(R Z6060 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3248 127),Z6934,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4492,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1659,(R (R Z5490 u106 106) u112 112),Z1659,Z1659⟩,⟨(R u113 Z2733 113),Z6444,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3493,Z7117,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,Z7422,(R u1 Z92 1)⟩,⟨(R u18 Z1083 18),(R (R Z4796 u72 72) u120 120),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2083,(R Z5687 u106 106),Z2083,Z2083⟩,⟨Z3013,Z6684,Z3013,Z3013⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4008 u72 72),Z7647,(R (R Z379 u24 24) u40 40)⟩,⟨Z1300,Z5102,Z1300,Z1300⟩,⟨Z2313,(R Z5852 u106 106),Z2313,Z2313⟩,⟨(R u63 Z3136 63),Z6821,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u76 Z616 76),Z4348,Z7766,(R u76 Z616 76)⟩,⟨Z1491,Z5367,Z1491,Z1491⟩,⟨(R u49 Z2547 49),Z6100,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3264,(R Z6987 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z755 79),(R Z4540 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5518 u120 120),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2788,Z6492,Z2788,Z2788⟩,⟨Z3559,Z7136,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3823,(R Z7475 u46 46),(R u20 Z153 20)⟩,⟨(R Z1153 u24 24),(R Z4824 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2133 u106 106),(R (R Z5729 u103 103) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3050 127),Z6715,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,Z4130,Z7680,Z459⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5135 u120 120),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2347,Z5972,Z2347,Z2347⟩,⟨Z3177,Z6842,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),(R Z4396 u106 106),(R Z7837 u46 46),(R u79 Z659 79)⟩,⟨Z1509,(R Z5405 u120 120),Z1509,Z1509⟩,⟨(R u49 Z2606 49),Z6164,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3318,Z7035,Z3318,Z3318⟩⟩,⟨⟨(R u20 (R u18 Z879 18) 20),(R (R Z4640 u103 103) u120 120),(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨(R u100 Z1854 100),Z5540,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6532 u94 94),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3613,Z7172,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,Z7340,(R u65 Z22 65)⟩,⟨(R u20 (R u18 Z984 18) 20),(R Z4700 u120 120),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨(R u102 Z1906 102),(R Z5582 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2952 113),Z6583,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z258,Z3866,Z7592,Z258⟩,⟨Z1239,(R (R (R Z4885 u72 72) u106 106) u112 112),Z1239,Z1239⟩,⟨Z2199,(R Z5749 u112 112),Z2199,Z2199⟩,⟨Z3096,Z6764,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z531 15),Z4188,(R (R Z7719 u46 46) u94 94),(R u15 Z531 15)⟩,⟨Z1398,Z5181,Z1398,Z1398⟩,⟨(R u49 Z2511 49),Z6023,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3229 u94 94),Z6889,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z719,(R Z4454 u112 112),Z719,Z719⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5452,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2681 100),Z6404,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3420,Z7097,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3710,Z7383,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1059,(R Z4754 u72 72),Z1059,Z1059⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5642,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2987,Z6628,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z308 15),(R Z3978 u72 72),Z7632,(R u15 Z308 15)⟩,⟨Z1283,Z5083,Z1283,Z1283⟩,⟨Z2254,(R Z5838 u106 106),Z2254,Z2254⟩,⟨Z3117,Z6791,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z603 76),(R Z4304 u120 120),(R Z7744 u46 46),(R u76 Z603 76)⟩,⟨(R u76 Z1436 76),Z5346,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2535 113),Z6068,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3252 127),Z6944,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4502 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5495 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),Z6455,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3521,(R Z7122 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R Z7430 u46 46),(R u65 Z115 65)⟩,⟨(R u18 Z1093 18),(R Z4802 u72 72),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2089,(R Z5692 u106 106),Z2089,Z2089⟩,⟨(R Z3017 u106 106),(R Z6692 u46 46),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4032 u72 72),Z7651,(R u1 Z421 1)⟩,⟨(R u18 Z1305 18),(R Z5108 u106 106),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2318 u46 46),(R Z5859 u112 112),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3140 63),Z6826,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4360 u120 120),Z7786,(R u15 Z620 15)⟩,⟨(R Z1495 u94 94),Z5372,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6128 u94 94),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u63 Z3268 63),(R Z6991 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4546,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1787 u36 36),(R Z5524 u103 103),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u102 Z2798 102),(R Z6503 u94 94),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3572,(R Z7159 u46 46),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3829,Z7482,(R u1 Z200 1)⟩,⟨(R u88 Z1159 88),(R Z4838 u72 72),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2139,(R Z5733 u106 106),Z2139,Z2139⟩,⟨(R u127 Z3061 127),Z6721,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4138,(R Z7684 u46 46),(R Z480 u12 12)⟩,⟨Z1363,(R Z5141 u106 106),Z1363,Z1363⟩,⟨(R u102 Z2394 102),Z5984,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3195,Z6846,Z3195,Z3195⟩⟩,⟨⟨Z685,(R Z4408 u112 112),Z7842,Z685⟩,⟨Z1513,(R (R Z5412 u112 112) u120 120),Z1513,Z1513⟩,⟨(R u113 Z2622 113),Z6248,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3322,(R Z7057 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u20 Z926 20),(R Z4651 u106 106),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z1859 100),(R (R Z5563 u103 103) u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6540,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3617,Z7297,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3668,(R Z7345 u94 94),(R u65 Z26 65)⟩,⟨Z1023,(R Z4714 u112 112),Z1023,Z1023⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5586,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2958 113),Z6591,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3874,Z7599,(R Z272 u38 38)⟩,⟨(R Z1260 u17 17),(R (R Z4890 u72 72) u112 112),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2211,(R (R Z5817 u103 103) u106 106),Z2211,Z2211⟩,⟨Z3101,Z6774,Z3101,Z3101⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4262,(R Z7724 u94 94),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u20 Z1405 20),(R Z5191 u120 120),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2521 49),Z6031,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3235 63),Z6900,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4462,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1628 u24 24),(R Z5461 u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2705 49),Z6412,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3458,(R Z7107 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3725,Z7389,(R u18 (R u1 Z45 1) 18)⟩,⟨Z1070,(R Z4762 u72 72),Z1070,Z1070⟩,⟨(R u102 Z1970 102),(R Z5656 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2992,Z6663,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z343 79),(R Z3994 u72 72),(R Z7637 u94 94),(R u79 Z343 79)⟩,⟨Z1288,Z5087,Z1288,Z1288⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5842 u106 106),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3121,Z6810,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z607 76),Z4312,Z7757,(R u76 Z607 76)⟩,⟨Z1452,Z5352,Z1452,Z1452⟩,⟨(R u113 Z2539 113),Z6083,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3256 127),Z6970,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4522 u103 103),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5504 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2755,Z6472,Z2755,Z2755⟩,⟨Z3536,(R Z7126 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3771,(R Z7439 u94 94),(R u65 Z126 65)⟩,⟨(R u88 Z1105 88),(R Z4813 u72 72),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2104,(R Z5703 u112 112),Z2104,Z2104⟩,⟨(R u63 Z3025 63),(R Z6700 u46 46),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4040 u72 72) u120 120),Z7662,(R u65 Z440 65)⟩,⟨Z1317,Z5114,Z1317,Z1317⟩,⟨Z2327,(R Z5871 u112 112),Z2327,Z2327⟩,⟨(R u127 Z3153 127),(R Z6830 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4368,Z7807,(R u15 Z634 15)⟩,⟨Z1501,(R Z5396 u103 103),Z1501,Z1501⟩,⟨(R u113 Z2572 113),Z6139,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3272 63),Z6998,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4551,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1799 100),Z5530,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2808 63),(R Z6516 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3579,(R Z7163 u46 46),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3843,Z7572,(R u65 Z221 65)⟩,⟨Z1167,(R (R Z4852 u72 72) u106 106),Z1167,Z1167⟩,⟨Z2146,(R Z5737 u106 106),Z2146,Z2146⟩,⟨Z3071,Z6730,Z3071,Z3071⟩⟩,⟨⟨Z484,Z4146,(R Z7688 u94 94),Z484⟩,⟨Z1370,Z5146,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5991,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3201 u46 46),(R Z6870 u46 46),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z694 u46 46),Z4414,Z7847,(R Z694 u46 46)⟩,⟨Z1517,(R Z5416 u120 120),Z1517,Z1517⟩,⟨(R u113 Z2633 113),Z6260,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3372,Z7063,Z3372,Z3372⟩⟩,⟨⟨Z963,(R (R Z4660 u106 106) u112 112),Z963,Z963⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5567 u106 106),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2912,Z6552,Z2912,Z2912⟩,⟨Z3632,Z7320,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,Z7329,(R u1 Z8 1)⟩,⟨Z969,(R Z4672 u106 106),Z969,Z969⟩,⟨Z1886,(R Z5574 u120 120),Z1886,Z1886⟩,⟨(R u49 Z2927 49),Z6563,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3855,(R Z7578 u94 94),(R u65 Z233 65)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R Z4857 u72 72),(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨(R Z2157 u46 46),Z5742,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3087,Z6738,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z496 76),Z4172,(R Z7696 u94 94),(R u76 Z496 76)⟩,⟨Z1389,(R Z5172 u106 106),Z1389,Z1389⟩,⟨(R (R Z2475 u40 40) u46 46),Z6008,(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨Z3215,Z6877,Z3215,Z3215⟩⟩,⟨⟨Z704,Z4422,Z704,Z704⟩,⟨Z1522,(R Z5428 u120 120),Z1522,Z1522⟩,⟨Z2647,Z6283,Z2647,Z2647⟩,⟨Z3393,Z7070,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3688,(R Z7352 u94 94),(R u65 Z31 65)⟩,⟨(R Z1046 u17 17),(R Z4724 u120 120),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u102 Z1958 102),Z5606,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2972,Z6611,Z2972,Z2972⟩⟩,⟨⟨(R u102 Z291 102),Z3880,(R Z7623 u46 46),(R u102 Z291 102)⟩,⟨Z1267,Z5074,Z1267,Z1267⟩,⟨Z2238,(R Z5823 u103 103),Z2238,Z2238⟩,⟨Z3110,Z6780,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z557 79),(R Z4288 u106 106),(R (R Z7729 u46 46) u94 94),(R u79 Z557 79)⟩,⟨(R u76 Z1423 76),(R Z5332 u103 103),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2528 113),Z6055,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3242 63),(R Z6928 u46 46),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4482 u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u88 Z1650 88),(R Z5486 u103 103),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2727 113),(R Z6435 u46 46),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3467,(R Z7114 u46 46),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,Z7396,(R u65 Z70 65)⟩,⟨Z1076,(R (R Z4792 u72 72) u106 106),Z1076,Z1076⟩,⟨(R Z1999 u40 40),Z5662,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3006,(R Z6676 u46 46),Z3006,Z3006⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4004 u72 72),(R Z7642 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨(R u18 Z1297 18),(R Z5098 u112 112),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R (R Z5849 u106 106) u112 112),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u63 Z3126 63),Z6817,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4340 u103 103),Z7762,(R u76 Z613 76)⟩,⟨Z1471,Z5362,Z1471,Z1471⟩,⟨(R u49 Z2544 49),Z6092,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3261 127),Z6979,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4530,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1736 u36 36),Z5510,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2776 u38 38),(R Z6480 u46 46),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3543,(R Z7133 u46 46),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z139,Z3813,Z7448,Z139⟩,⟨Z1129,(R Z4820 u72 72),Z1129,Z1129⟩,⟨Z2128,(R Z5726 u103 103),Z2128,Z2128⟩,⟨Z3042,Z6711,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z450 65),Z4126,Z7677,(R u65 Z450 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5130 u103 103),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2343,Z5956,Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R Z6836 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4378,Z7834,(R u79 Z656 79)⟩,⟨Z1506,(R Z5402 u106 106),Z1506,Z1506⟩,⟨(R u49 Z2596 49),Z6159,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3297 127),Z7030,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4634 u103 103) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5537,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u63 Z2826 63),(R Z6524 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3596,(R Z7169 u46 46),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,Z7333,(R u65 Z19 65)⟩,⟨(R u20 Z978 20),Z4688,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1896 u38 38),Z5579,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2943 113),Z6571,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z244,Z3862,(R Z7585 u94 94),Z244⟩,⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R (R Z4880 u72 72) u103 103) u120 120),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120)⟩,⟨Z2191,Z5746,Z2191,Z2191⟩,⟨Z3093,(R Z6744 u46 46),Z3093,Z3093⟩⟩,⟨⟨(R Z510 u106 106),(R Z4180 u120 120),(R Z7709 u94 94),(R Z510 u106 106)⟩,⟨Z1394,(R Z5176 u106 106),Z1394,Z1394⟩,⟨(R Z2479 u40 40),(R Z6016 u46 46),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R Z3226 u94 94),Z6882,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z712,(R Z4444 u106 106),Z712,Z712⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5446 u103 103),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u20 Z2660 20),Z6312,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3399,Z7079,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3703,Z7359,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1053,Z4732,Z1053,Z1053⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5636 u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2979,Z6620,Z2979,Z2979⟩⟩,⟨⟨Z300,Z3885,(R Z7629 u46 46),Z300⟩,⟨Z1277,(R Z5080 u103 103),Z1277,Z1277⟩,⟨Z2243,(R (R (R Z5832 u103 103) u112 112) u120 120),Z2243,Z2243⟩,⟨Z3114,Z6785,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z599 76),(R Z4300 u112 112),Z7733,(R u76 Z599 76)⟩,⟨(R u76 Z1430 76),Z5338,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2532 113),Z6063,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3249 127),(R Z6935 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4496,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5491 u106 106) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2738 113),Z6446,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3495,(R Z7118 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,(R Z7423 u94 94),(R u1 Z101 1)⟩,⟨Z1084,(R Z4797 u72 72),Z1084,Z1084⟩,⟨Z2084,(R (R Z5689 u106 106) u112 112),Z2084,Z2084⟩,⟨(R Z3014 u106 106),Z6685,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z406,(R (R Z4020 u72 72) u103 103),(R Z7648 u46 46),Z406⟩,⟨(R u18 Z1302 18),Z5103,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2315,(R Z5853 u112 112),Z2315,Z2315⟩,⟨(R u63 Z3137 63),Z6823,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u76 Z617 76),Z4352,Z7767,(R u76 Z617 76)⟩,⟨Z1492,(R Z5369 u112 112),Z1492,Z1492⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6112,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u63 Z3265 63),(R (R Z6988 u46 46) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4542 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,Z5519,Z1765,Z1765⟩,⟨(R u102 Z2789 102),(R Z6495 u94 94),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3560,Z7144,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3826,Z7478,(R u100 (R u76 Z176 76) 100)⟩,⟨(R Z1154 u24 24),(R Z4825 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2134 u106 106),(R Z5730 u103 103),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3051 127),Z6716,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z465,Z4132,Z7681,Z465⟩,⟨(R (R Z1340 u82 82) u94 94),Z5136,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u102 Z2382 102),Z5978,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3182,Z6843,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z660 79),Z4400,(R Z7839 u46 46),(R u79 Z660 79)⟩,⟨Z1510,Z5406,Z1510,Z1510⟩,⟨(R u49 Z2608 49),Z6166,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3319,Z7036,Z3319,Z3319⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R Z4642 u103 103),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5541,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2860,Z6535,Z2860,Z2860⟩,⟨Z3614,Z7294,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,Z7341,(R u65 Z23 65)⟩,⟨(R u20 (R u18 Z985 18) 20),Z4708,(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨(R Z1923 u103 103),(R Z5583 u112 112),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u113 Z2953 113),Z6584,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z261,Z3868,(R Z7593 u46 46),Z261⟩,⟨Z1242,(R (R (R Z4886 u72 72) u106 106) u120 120),Z1242,Z1242⟩,⟨Z2203,(R Z5750 u120 120),Z2203,Z2203⟩,⟨Z3097,Z6767,Z3097,Z3097⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4258,(R Z7720 u94 94),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u20 Z1399 20),(R (R Z5187 u112 112) u120 120),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2514 49),Z6024,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3232 63),(R Z6890 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4456 u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5456 u103 103),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u100 Z2687 100),(R Z6406 u94 94),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3452,Z7102,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,(R Z7384 u46 46),(R u1 Z42 1)⟩,⟨Z1063,(R Z4756 u72 72),Z1063,Z1063⟩,⟨(R u102 Z1967 102),(R Z5648 u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2989,Z6656,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z309 15),(R Z3980 u72 72),(R Z7633 u94 94),(R u15 Z309 15)⟩,⟨Z1285,(R Z5084 u112 112),Z1285,Z1285⟩,⟨(R Z2263 u36 36),(R (R Z5839 u106 106) u112 112),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3118,Z6792,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z604 76),Z4306,Z7754,(R u76 Z604 76)⟩,⟨(R u76 Z1439 76),(R Z5349 u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2536 113),Z6071,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3253 127),Z6959,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4504 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5496 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2745 113),Z6456,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3522,(R Z7123 u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,Z7431,(R u65 Z116 65)⟩,⟨(R u18 Z1094 18),(R (R Z4806 u72 72) u106 106),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2090,(R Z5694 u112 112),Z2090,Z2090⟩,⟨Z3018,(R Z6695 u46 46),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4034 u72 72) u112 112),Z7655,(R u1 Z426 1)⟩,⟨(R u18 Z1306 18),(R Z5111 u112 112),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z2319 u46 46),(R Z5860 u120 120),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3149,Z6827,Z3149,Z3149⟩⟩,⟨⟨(R u15 Z621 15),Z4362,(R Z7793 u46 46),(R u15 Z621 15)⟩,⟨(R Z1496 u94 94),(R (R Z5390 u103 103) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2568 113),Z6131,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3269 63),Z6995,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4547,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1788 u36 36),(R Z5525 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u102 Z2799 102),(R Z6504 u94 94),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3575,Z7160,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3830,(R Z7484 u46 46),(R u1 Z201 1)⟩,⟨(R u88 Z1161 88),(R (R Z4842 u72 72) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2140,(R (R Z5734 u106 106) u112 112),Z2140,Z2140⟩,⟨(R u127 Z3062 127),(R Z6727 u46 46),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4140,Z7685,(R Z481 u12 12)⟩,⟨Z1364,Z5142,Z1364,Z1364⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5985 u94 94),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R Z3198 u46 46),Z6847,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z688,(R Z4410 u120 120),(R Z7843 u46 46),Z688⟩,⟨Z1514,(R Z5413 u112 112),Z1514,Z1514⟩,⟨(R u113 Z2623 113),(R Z6252 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3324,Z7058,Z3324,Z3324⟩⟩,⟨⟨Z960,(R Z4652 u106 106),Z960,Z960⟩,⟨(R u100 Z1860 100),(R Z5564 u103 103),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6547,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3618,(R Z7303 u46 46),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R Z7348 u94 94),(R u65 Z27 65)⟩,⟨Z1025,(R Z4716 u112 112),Z1025,Z1025⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5596,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2965,Z6596,Z2965,Z2965⟩⟩,⟨⟨Z281,Z3875,Z7611,Z281⟩,⟨(R Z1261 u17 17),(R (R Z4891 u72 72) u120 120),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2212,(R (R (R Z5819 u103 103) u106 106) u112 112),Z2212,Z2212⟩,⟨Z3105,(R Z6775 u46 46),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z550 79),Z4264,(R Z7725 u94 94),(R u79 Z550 79)⟩,⟨Z1407,Z5192,Z1407,Z1407⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6032,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3237 63),Z6920,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4464,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1629,Z5462,Z1629,Z1629⟩,⟨(R u49 Z2706 49),Z6416,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3460,Z7108,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3726,Z7391,(R u65 Z62 65)⟩,⟨Z1071,(R (R Z4764 u72 72) u112 112),Z1071,Z1071⟩,⟨(R u102 Z1975 102),Z5657,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2995,Z6664,Z2995,Z2995⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z3996 u72 72),(R Z7638 u94 94),(R (R Z349 u72 72) u103 103)⟩,⟨(R u18 Z1290 18),Z5088,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R Z2268 u12 12) u36 36),(R (R Z5843 u106 106) u112 112),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3122,Z6812,Z3122,Z3122⟩⟩,⟨⟨(R u76 Z608 76),Z4314,Z7758,(R u76 Z608 76)⟩,⟨Z1456,(R Z5355 u103 103),Z1456,Z1456⟩,⟨(R u113 Z2540 113),Z6084,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3257 127),(R Z6971 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4523 u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,(R Z5505 u112 112),Z1712,Z1712⟩,⟨Z2757,Z6473,Z2757,Z2757⟩,⟨Z3538,(R Z7127 u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R (R Z7440 u46 46) u94 94),(R u65 Z127 65)⟩,⟨(R u88 Z1106 88),(R Z4814 u72 72),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2105,(R Z5704 u112 112),Z2105,Z2105⟩,⟨(R u63 Z3030 63),Z6703,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4042 u72 72),Z7673,(R u65 Z441 65)⟩,⟨Z1318,Z5116,Z1318,Z1318⟩,⟨Z2328,(R Z5872 u120 120),Z2328,Z2328⟩,⟨(R u127 Z3154 127),(R Z6831 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4370,(R Z7808 u46 46),(R u79 Z645 79)⟩,⟨Z1502,(R Z5397 u106 106),Z1502,Z1502⟩,⟨(R u113 Z2573 113),Z6140,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3273 63),Z7024,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4624 u103 103) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1800 100),Z5531,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2811 63),(R (R Z6518 u46 46) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3589,Z7164,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3847,Z7573,(R u65 Z225 65)⟩,⟨Z1168,(R Z4853 u72 72),Z1168,Z1168⟩,⟨Z2150,Z5738,Z2150,Z2150⟩,⟨Z3079,Z6732,Z3079,Z3079⟩⟩,⟨⟨(R Z485 u12 12),(R Z4158 u103 103),(R Z7691 u94 94),(R Z485 u12 12)⟩,⟨Z1371,Z5147,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5992,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3203 u46 46),Z6871,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R Z695 u46 46),Z4416,Z7848,(R Z695 u46 46)⟩,⟨Z1518,Z5417,Z1518,Z1518⟩,⟨(R u113 Z2634 113),Z6264,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3375,(R Z7064 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4662 u106 106) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1864 100),(R (R Z5568 u106 106) u112 112),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2917 49),(R Z6555 u46 46),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3633,(R Z7321 u94 94),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35198 ok35198)
