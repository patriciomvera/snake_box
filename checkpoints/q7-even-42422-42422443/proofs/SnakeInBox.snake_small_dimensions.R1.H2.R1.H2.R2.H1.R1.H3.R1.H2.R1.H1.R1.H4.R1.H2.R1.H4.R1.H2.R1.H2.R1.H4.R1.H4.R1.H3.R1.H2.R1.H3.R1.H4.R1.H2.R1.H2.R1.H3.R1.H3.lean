import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s33472 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457327) (lf 8560172045895129923620) (lf 155653)) (node (lf 1269903) (lf 7084252365015470014480) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705601568) (lf 927843783054819386) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443580645) (lf 945866978798223434) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 3473761) (lf 9002956961756329164850) (lf 1138699)) (node (lf 1908901) (lf 702645109854011416) (lf 1908901) (lf 1908901)) (node (lf 59929625469003) (lf 1080987063388209228) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200723052) (lf 828737105475076104) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1319057) (lf 89620398833688) (lf 990900776921169990) (lf 1319057)) (node (lf 12550824083) (lf 8265123213309972791320) (lf 12550824083) (lf 12550824083)) (node (lf 64327135043605) (lf 860278797688422412) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615723) (lf 6789203536828359393292) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946378251) (lf 981891934036115520) (lf 1946378251) (lf 1946378251)) (node (lf 1581241) (lf 837765193840148526) (lf 1581241) (lf 1581241)) (node (lf 68725987057749) (lf 1098968476817285156) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067553) (lf 765693307761541140) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335443) (lf 3350935) (lf 6789167522324991524902) (lf 1335443)) (node (lf 6509830161) (lf 819734302656217104) (lf 6509830161) (lf 6509830161)) (node (lf 5704884293) (lf 927847081589702720) (lf 5704884293) (lf 5704884293)) (node (lf 16577781927) (lf 1099005865245966440) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3441009) (lf 8560181064089500958776) (lf 1155085)) (node (lf 1053944578863022218) (lf 8855220865286147522584) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16040714443) (lf 1117012562409111636) (lf 16040714443) (lf 16040714443)) (node (lf 16577880275) (lf 909801898767892488) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 927831143905607708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443187349) (lf 9297942725255005323292) (lf 16443187349) (lf 16443187349)) (node (lf 5839167513) (lf 990868890211549196) (lf 5839167513) (lf 5839167513)) (node (lf 2072701) (lf 7231970430594467725324) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025429) (lf 136352529055820) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550600218) (lf 1080959575597350958) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138553499295962) (lf 882798991828877354) (lf 138553499295962) (lf 138553499295962)) (node (lf 17248952513) (lf 7453367392674450538516) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11074084997) (lf 3162443) (lf 6936804527508742930474) (lf 11074084997)) (node (lf 417827) (lf 927820693310636048) (lf 417827) (lf 417827)) (node (lf 1035945575865442498) (lf 1135012667535818816) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943819) (lf 6051198663690790535176) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3416479) (lf 9002893916859104002108) (lf 1171471)) (node (lf 1433647) (lf 9150422813661565763608) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 9298276037806919712880) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114405) (lf 8559955859918876213260) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 963865988708352046) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 963856087936237596) (lf 30239992635415) (lf 30239992635415)) (node (lf 991257) (lf 891794096455729172) (lf 991257) (lf 991257)) (node (lf 141304224719037) (lf 7748524300655548481548) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719730843) (lf 138551552344148) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311931) (lf 9150666020136072118318) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101304993) (lf 945860937456959544) (lf 15101304993) (lf 15101304993)) (node (lf 3457297) (lf 9003056024455457079316) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355786375) (lf 3277139) (lf 990885383758381098) (lf 13355786375)) (node (lf 10847144912192639614982) (lf 1134986279256752144) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829040082955) (lf 1117005965339246668) (lf 58829040082955) (lf 58829040082955)) (node (lf 7584210991) (lf 9002749773083725561864) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 878307490117713936) (lf 891820485607211076) (lf 1187857)) (node (lf 1974447) (lf 1080947480969445400) (lf 1974447) (lf 1974447)) (node (lf 5704933397) (lf 891787499385962504) (lf 5704933397) (lf 5704933397)) (node (lf 2039929) (lf 6567788564747913576460) (lf 2039929) (lf 2039929))) (node (node (lf 31337759285257) (lf 107214866645050) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 8265123215508996046876) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 860290893927120932) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138689183988937637950) (lf 9003056020057410568204) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615890572) (lf 5756068777307456864272) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139101174472861) (lf 1116992771199696950) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925315) (lf 945863686705791044) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 6936804524210208047140) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3195187) (lf 891802893421166628) (lf 1106053)) (node (lf 1564823) (lf 8264843985735028801552) (lf 1564823) (lf 1564823)) (node (lf 17248559293) (lf 1008908577555447866) (lf 17248559293) (lf 17248559293)) (node (lf 1099005867796758692) (lf 111063493083210) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 5033517067) (lf 3162467) (lf 7305757431078695960632) (lf 5033517067)) (node (lf 1908873) (lf 8264843990133075312664) (lf 1908873) (lf 1908873)) (node (lf 51132458639373) (lf 1135039055815114828) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974511) (lf 8560136001704948105224) (lf 1974511) (lf 1974511))) (node (node (lf 3422740499) (lf 963877532842246168) (lf 8560280153176907939914) (lf 3422740499)) (node (lf 12416606373) (lf 8855446045267516456984) (lf 12416606373) (lf 12416606373)) (node (lf 135804116164807) (lf 860285394758287372) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255266875) (lf 7748434228663000907788) (lf 8255266875) (lf 8255266875))) (node (node (lf 6107389979) (lf 1080971125838446656) (lf 6107389979) (lf 6107389979)) (node (lf 2039993) (lf 9297996778346138517550) (lf 2039993) (lf 2039993)) (node (lf 68725987057693) (lf 860288695038050342) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034753) (lf 7748434233061047418900) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3473729) (lf 7231970444888118886438) (lf 872488965)) (node (lf 12953329821) (lf 7084387473004291375120) (lf 12953329821) (lf 12953329821)) (node (lf 125357547602052) (lf 1008911876090331200) (lf 125357547602052) (lf 125357547602052)) (node (lf 8121098345) (lf 5460866824533992112136) (lf 8121098345) (lf 8121098345))) (node (node (lf 5167521805) (lf 3539313) (lf 8117513249515194957880) (lf 5167521805)) (node (lf 7315218469) (lf 819738700165857304) (lf 7315218469) (lf 7315218469)) (node (lf 8781650092016033906830) (lf 1135030259721961556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 9003056017858387312648) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981046451145187346) (lf 981874339434151964) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16443023509) (lf 9150404801462079504412) (lf 16443023509) (lf 16443023509)) (node (lf 991319) (lf 76973062479884) (lf 991319) (lf 991319)) (node (lf 68727329235005) (lf 8117414146134136815628) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569877) (lf 963883583041880142) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001394393259) (lf 8265069182209072152622) (lf 138001394393259) (lf 138001394393259)) (node (lf 138553499295900) (lf 1098971775352168490) (lf 138553499295900) (lf 138553499295900)) (node (lf 3187075) (lf 882786898073387028) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3375437) (lf 9002839863767970807850) (lf 13221601413)) (node (lf 1466531) (lf 1080943082922934288) (lf 1466531) (lf 1466531)) (node (lf 581701) (lf 9298140903429819285568) (lf 581701) (lf 581701)) (node (lf 15772246187) (lf 7231790284410349322248) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154239499) (lf 3359103) (lf 8117477222917199183932) (lf 3154239499)) (node (lf 11142328850567594852366) (lf 864774696976515096) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438002440724053245970) (lf 630578720997998600) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147447) (lf 6272631652368769122316) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893331) (lf 1135002774548742190) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730988573316399126) (lf 1116978477548535836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398212635) (lf 990896931314827284) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975676) (lf 7748542315054057996300) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914654638221) (lf 1080981571400237142) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362575901) (lf 837769591886659638) (lf 4362575901) (lf 4362575901)) (node (lf 942183) (lf 882810542942093372) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 6789167521225479897124) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3342681) (lf 7305739413381651562546) (lf 13355901063)) (node (lf 12282290311) (lf 8265123208911926280208) (lf 12282290311) (lf 12282290311)) (node (lf 99740291233316286277107722) (lf 123151745450060) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194319) (lf 6936741458422261956616) (lf 16175194319) (lf 16175194319))) (node (node (lf 1224996691971784716) (lf 107212048072720) (lf 909834884116725828) (lf 1224996691971784716)) (node (lf 131954281660560) (lf 8855364980474223640600) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327135158341) (lf 945830694914506760) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926621024313) (lf 8560036924712169029644) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 84122774184073) (lf 1116994973108994106) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524816023577) (lf 9298167905236374257692) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810525) (lf 891802892548751396) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 6789140490831622602772) (lf 2105535) (lf 2105535))) (node (node (lf 778273) (lf 7084234350616960499728) (lf 778273) (lf 778273)) (node (lf 532543) (lf 1116992771199762486) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 1044942878508122180) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 828752498637864996) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 945846088949710884) (lf 1597573)) (node (lf 2214830105) (lf 7084333429808762830864) (lf 2214830105) (lf 2214830105)) (node (lf 581699) (lf 1116994970223018042) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 115461539594322) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 3178857) (lf 7305793459875714990136) (lf 11476770955)) (node (lf 3959808043) (lf 6715398552731947221016) (lf 3959808043) (lf 3959808043)) (node (lf 12249124496039062568972) (lf 1080977167783460942) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1990771) (lf 7453367386077380771848) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 1134996726496591896) (lf 990907373990936658) (lf 10403094675)) (node (lf 12685041813) (lf 9298239960631389061144) (lf 12685041813) (lf 12685041813)) (node (lf 1108007568553951430) (lf 882810539720867852) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599003) (lf 6936804511016068513804) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 113260637044812) (lf 14698127515) (lf 14698127515)) (node (lf 136902151184537) (lf 8043645202929371578414) (lf 136902151184537) (lf 136902151184537)) (node (lf 68725718491165) (lf 105014501408806) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249050873) (lf 828743702544842772) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 7305793449980110340134) (lf 1409392645)) (node (lf 15100813465) (lf 9297996761853464100880) (lf 15100813465) (lf 15100813465)) (node (lf 5839118407) (lf 927847081992372288) (lf 5839118407) (lf 5839118407)) (node (lf 136905372803301) (lf 6936606350433440595976) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 86321394720907) (lf 3309941) (lf 1044936275868319800) (lf 86321394720907)) (node (lf 4093943821) (lf 8855256894083166552088) (lf 4093943821) (lf 4093943821)) (node (lf 16175079569) (lf 8855446079352376918102) (lf 16175079569) (lf 16175079569)) (node (lf 13724936103172250681444) (lf 6272559594774731063308) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 86321931657363) (lf 1116999920441557020) (lf 86321931657363) (lf 86321931657363)) (node (lf 1098979476094877844) (lf 864776895462899740) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 8120967253) (lf 738671709124853780) (lf 8120967253) (lf 8120967253)) (node (lf 114852675792889672658288700) (lf 7305793435686459179020) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280076) (lf 117660831105108) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7010609527555859234970) (lf 1008901980485746734) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 1044940128856637490) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 8117477200926966628372) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7231862348606289805445) (lf 3539277) (lf 846770195682263082) (lf 7231862348606289805445)) (node (lf 1876133) (lf 8043708236831480463376) (lf 1876133) (lf 1876133)) (node (lf 581641) (lf 9150666030031676768320) (lf 581641) (lf 581641)) (node (lf 68727060930637) (lf 6272631650169745866760) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956871) (lf 107215269134371) (lf 9002956967253887303740) (lf 9731956871)) (node (lf 16040452267) (lf 8855301930079440338968) (lf 16040452267) (lf 16040452267)) (node (lf 120410953375891) (lf 860278797419986952) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130775) (lf 7305649320498383061004) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 107214598144054) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418983) (lf 963856087936303132) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 105013293449236) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609204125884) (lf 9002920912068589207564) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 121506572181645) (lf 1008926174237950042) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559227) (lf 7600923349557583544374) (lf 12953559227) (lf 12953559227)) (node (lf 1990885) (lf 945860937725395004) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 7748398213060121411620) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13745036271621) (lf 3178845) (lf 8560136024794692288562) (lf 13745036271621)) (node (lf 11208532105) (lf 9298167898639304491024) (lf 11208532105) (lf 11208532105)) (node (lf 129206509461643) (lf 981902372551442508) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911023) (lf 765686710691774472) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187983) (lf 1008895936393117712) (lf 9002956971651933814852) (lf 1187983)) (node (lf 63225878437907) (lf 1008889885857841176) (lf 63225878437907) (lf 63225878437907)) (node (lf 7852499029) (lf 105012488142856) (lf 7852499029) (lf 7852499029)) (node (lf 136905641238713) (lf 6789167508031340363788) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101715094446217) (lf 107215269232704) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515703) (lf 6863008546213539004462) (lf 1515703) (lf 1515703)) (node (lf 53332555816989) (lf 945846088077295652) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023663) (lf 8560027921910960783380) (lf 2023663) (lf 2023663))) (node (node (lf 516111) (lf 7895891089861657165840) (lf 516111) (lf 516111)) (node (lf 1581247) (lf 9298167919530025418806) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 1098986074036666436) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 8117414159328276348964) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 1044925280752042020) (lf 1597575)) (node (lf 2214797329) (lf 8264925050528321617936) (lf 2214797329) (lf 2214797329)) (node (lf 1630403) (lf 9298167921729048674362) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 1044956066809110620) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 3244397) (lf 8560172056890246201400) (lf 11476885643)) (node (lf 129205167022219) (lf 7600842268271616311320) (lf 129205167022219) (lf 129205167022219)) (node (lf 12322848423038629232654) (lf 1080981565829988436) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577896691) (lf 9002893888271801679880) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 864780749122306076) (lf 1044956067077619804) (lf 14161207443)) (node (lf 16443138197) (lf 783712102170083356) (lf 16443138197) (lf 16443138197)) (node (lf 9076798001593970114710) (lf 909832137485139980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 8117396131735627300876) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 117660831105100) (lf 14698111115) (lf 14698111115)) (node (lf 32439015923739) (lf 927837185985052718) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218715) (lf 860288695306485802) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249018097) (lf 7748479269057321205780) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 9002956955159259398182) (lf 4630683653)) (node (lf 8265006124671490523280) (lf 7896071233846752313360) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 98531217821735768159698950) (lf 963875879145603136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 8117197971152999383048) (lf 1925227) (lf 1925227))) (node (node (lf 79174300680324) (lf 3187075) (lf 7748515319844572790844) (lf 79174300680324)) (node (lf 1351112876378849292) (lf 837753099212242968) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 131956429406352) (lf 9298167939321234718810) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712114419) (lf 7231790286609372577804) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537345173) (lf 864786796906020910) (lf 10537345173) (lf 10537345173)) (node (lf 31339772796967) (lf 9150449837458353291292) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120868889) (lf 860288693830090772) (lf 8120868889) (lf 8120868889)) (node (lf 139105067245789) (lf 8560172032700990390284) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 103914386186389) (lf 123158389325908) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227823600260169882) (lf 8265105211006091182126) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 882810542673657912) (lf 1827023) (lf 1827023)) (node (lf 3457291) (lf 9002956945263654748180) (lf 3457291) (lf 3457291)))) (node (node (node (lf 2617368583) (lf 3539279) (lf 8560181056392919564330) (lf 2617368583)) (node (lf 56628540203047) (lf 981863889644453904) (lf 56628540203047) (lf 56628540203047)) (node (lf 7046995977) (lf 963883575726948428) (lf 7046995977) (lf 7046995977)) (node (lf 110016824881924623630630988) (lf 7305649318299359805448) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11745222791) (lf 783715955024183312) (lf 9003056046445689634876) (lf 11745222791)) (node (lf 96218744414351) (lf 83568521478168) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970752647314) (lf 846751503112175624) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781975) (lf 8560027917512914272268) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 1135007172595253302) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 1116978477548601372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 860280998322323492) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007727) (lf 8560280119092047478796) (lf 1007727) (lf 1007727))) (node (node (lf 8117288054694580748428) (lf 1117015865977405536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980091067) (lf 9150449851752004452406) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 891820491177246788) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 9002776810074652622884) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10268778631) (lf 3318163) (lf 9002893911361545863218) (lf 10268778631)) (node (lf 1908903) (lf 6420169582758764707864) (lf 1908903) (lf 1908903)) (node (lf 1053962173196812426) (lf 1135024762163740748) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 70926084186217) (lf 7231952413996934955016) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10805715085) (lf 783715955561054232) (lf 1044942872938086468) (lf 10805715085)) (node (lf 11289920815357025861650) (lf 8265105198911463276568) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7852433429) (lf 860268902083624972) (lf 7852433429) (lf 7852433429)) (node (lf 1121531563521933496) (lf 7453250294686092181516) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 828746454143238280) (lf 107215269298240) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719513) (lf 9150404811357684154414) (lf 106115288719513) (lf 106115288719513)) (node (lf 68725718605901) (lf 1044925280483532836) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445859000902036996286) (lf 747678909252026388) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319063) (lf 9150269686876188377104) (lf 1319063) (lf 1319063)) (node (lf 1581121) (lf 7600923351756606799930) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 1044943978019749958) (lf 7315693605) (lf 7315693605)) (node (lf 3391789) (lf 7305793448880598712356) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155655) (lf 3506479) (lf 882795694166409252) (lf 155655)) (node (lf 1564827) (lf 702640711807500304) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705568800) (lf 102260219150394) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638241477) (lf 990902975072010314) (lf 15638241477) (lf 15638241477))) (node (node (lf 2885787659) (lf 3490145) (lf 1044932977333436466) (lf 2885787659)) (node (lf 15637717129) (lf 702645110390882328) (lf 15637717129) (lf 15637717129)) (node (lf 51132458688525) (lf 1117015860944044108) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200723048) (lf 7231970428395444469768) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1204243) (lf 107212584878104) (lf 1044943972449714246) (lf 1204243)) (node (lf 16308986035) (lf 8855419023669752184856) (lf 16308986035) (lf 16308986035)) (node (lf 1761367) (lf 747674510333100044) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 6936777489418304241676) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 1008911880586788928) (lf 3959660571) (lf 3959660571)) (node (lf 12953526425) (lf 8264979110216524578862) (lf 12953526425) (lf 12953526425)) (node (lf 53332555767837) (lf 860280998456541222) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067521) (lf 9002776801278559600660) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597587) (lf 3375425) (lf 6936741474914936373286) (lf 1597587)) (node (lf 6510092321) (lf 8264961079325340647440) (lf 6510092321) (lf 6510092321)) (node (lf 97926681115943859833552900) (lf 105558754033728) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 1099005860212703327) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143932939) (lf 3457393) (lf 891813888537444408) (lf 42333143932939)) (node (lf 8633913991695749628042) (lf 9150368770466037219352) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893197967) (lf 1135026961187029076) (lf 13893197967) (lf 13893197967)) (node (lf 16577880243) (lf 8560280116893024223240) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 89620667334684) (lf 1220629) (lf 1220629)) (node (lf 12684927125) (lf 7084369465202851627036) (lf 12684927125) (lf 12684927125)) (node (lf 794711) (lf 1044940126306500620) (lf 794711) (lf 794711)) (node (lf 68727732084797) (lf 7305757406889440149516) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 33537319477269) (lf 138549404860492) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399648939) (lf 1116988373153185838) (lf 103916399648939) (lf 103916399648939)) (node (lf 123160135155868) (lf 891806191083634730) (lf 123160135155868) (lf 123160135155868)) (node (lf 17248821441) (lf 7748515297854340235284) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 7231952432688632627242) (lf 13221568645)) (node (lf 1351843) (lf 79170474967056) (lf 1351843) (lf 1351843)) (node (lf 963883583311200390) (lf 8265105220901695832128) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943787) (lf 6272559592575707807752) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973579) (lf 3473789) (lf 7453376421863937851452) (lf 1140973579)) (node (lf 25841409253391) (lf 9297996766251510611992) (lf 25841409253391) (lf 25841409253391)) (node (lf 63228026200147) (lf 105014367084580) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980549861) (lf 666609717912698892) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691192343) (lf 1008901984982138926) (lf 3691192343) (lf 3691192343)) (node (lf 65424633159703) (lf 981870486714155036) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691900407449786155032) (lf 909808494965243924) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 141304224522429) (lf 8560181039900245147660) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88521223348365) (lf 981902379597906006) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124061) (lf 9298239972726016966702) (lf 4094124061) (lf 4094124061)) (node (lf 1153045214564941984) (lf 1044940129259290680) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490065) (lf 1098959680724369428) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3293523) (lf 1044928579286925354) (lf 11208351879)) (node (lf 12282355879) (lf 8043744265628499492880) (lf 12282355879) (lf 12282355879)) (node (lf 99740291233317385855918146) (lf 1135020364117164108) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449731119) (lf 6936723444023752441864) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035172900632860393480) (lf 89619861962768) (lf 7748542345840383574084) (lf 10035172900632860393480)) (node (lf 1581201) (lf 1116976278525280280) (lf 1581201) (lf 1581201)) (node (lf 51132995625029) (lf 909832137216704520) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131113) (lf 6936723446222775697420) (lf 8121131113) (lf 8121131113))) (node (node (lf 1677893641) (lf 963877535123947578) (lf 1677893641) (lf 1677893641)) (node (lf 35737953558553) (lf 9298140883638609985564) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675162) (lf 846766896274964516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 1098955282677858316) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 6420151563962208682000) (lf 270363) (lf 270363)) (node (lf 16980091037) (lf 9150512902146787754038) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 945863680263340100) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 7231952429390097743908) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3277107) (lf 8117477209723059650596) (lf 1138821)) (node (lf 1564815) (lf 9150287701274697891856) (lf 1564815) (lf 1564815)) (node (lf 9445602264933595545760) (lf 1116994970222952506) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892455) (lf 111057922941002) (lf 1892455) (lf 1892455))) (node (node (lf 80396297311661228071944203) (lf 3195235) (lf 8560136028093227171896) (lf 80396297311661228071944203)) (node (lf 15637880969) (lf 8855139800492854706200) (lf 15637880969) (lf 15637880969)) (node (lf 59928551661581) (lf 1135043453861691468) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248952553) (lf 846751503984590856) (lf 17248952553) (lf 17248952553))) (node (node (lf 3422773267) (lf 1008895936929988632) (lf 990902975944425546) (lf 3422773267)) (node (lf 12416606357) (lf 9150593950447406153752) (lf 12416606357) (lf 12416606357)) (node (lf 118211661586583) (lf 860288693293219852) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 8117369110137863028748) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361555) (lf 1116998271643877440) (lf 10537361555) (lf 10537361555)) (node (lf 16711622809) (lf 864786791067549742) (lf 16711622809) (lf 16711622809)) (node (lf 68725718556749) (lf 860290894061338662) (lf 68725718556749) (lf 68725718556749)) (node (lf 8657969249) (lf 6936804515414115024916) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 7305757421183091310630) (lf 1409359877)) (node (lf 15100813469) (lf 837748701165731856) (lf 15100813469) (lf 15100813469)) (node (lf 125357547602052) (lf 1080969471202000960) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282196226605860044900) (lf 6051162634893771505672) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 42333143932933) (lf 3178869) (lf 9002956965054864048184) (lf 42333143932933)) (node (lf 4093992973) (lf 7600878297068635340824) (lf 4093992973) (lf 4093992973)) (node (lf 16175079631) (lf 1117024657037197396) (lf 16175079631) (lf 16175079631)) (node (lf 9224480056519836713138) (lf 1098953083654602760) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981044251920580612) (lf 1008895937198424092) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 846777896962130068) (lf 837755297698627612) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 712729) (lf 1098983321835044876) (lf 712729) (lf 712729)) (node (lf 68726792364093) (lf 8560136003903971360780) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85835946946058649289785356) (lf 1008919577168183374) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 102816351084699) (lf 9150512897748741242926) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 860290894866645042) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 9002893894868871446548) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 7231970447087142141994) (lf 11074183301)) (node (lf 1351717) (lf 1116971880478769168) (lf 1351717) (lf 1351717)) (node (lf 7047012421) (lf 8855446067257749012544) (lf 7047012421) (lf 7047012421)) (node (lf 1126030764498567338) (lf 666607518889443336) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3154239495) (lf 3383707) (lf 8560199080687033729084) (lf 3154239495)) (node (lf 11142328850567594819598) (lf 7896071238244798824472) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020455122562727954) (lf 666607518017028104) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 6789140486433576091660) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893319) (lf 837769590745808950) (lf 10268893319) (lf 10268893319)) (node (lf 101717107957911) (lf 1134992876326453276) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 990873288258060308) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345000124) (lf 8117477196528920117260) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506840682637) (lf 1117010368419266646) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389140541) (lf 9150422830154240180278) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 882808887433527356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 6936741473815424745508) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 7231970451485188653106) (lf 13356032135)) (node (lf 15503646887) (lf 9150566924451595370512) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233317385788735498) (lf 131948912214092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 7231889363602151653384) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224996691971784712) (lf 963859940119330832) (lf 9002920942854914785348) (lf 1224996691971784712)) (node (lf 1466419) (lf 9150512885654113337368) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 990866691188293640) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121032761) (lf 747674511205515276) (lf 8121032761) (lf 8121032761))) (node (node (lf 101715094462613) (lf 1135009371618508858) (lf 101715094462613) (lf 101715094462613)) (node (lf 1405189058262908952) (lf 9150666010240467468316) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 53332555817045) (lf 909832139095752740) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056439) (lf 6936714443421567451156) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 684626313297985552) (lf 221199) (lf 221199)) (node (lf 516155) (lf 1135007169977679926) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 1044942872669577284) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 9002839860469435924516) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 9002956954059747770404) (lf 1138823)) (node (lf 2214830097) (lf 783705505100316688) (lf 2214830097) (lf 2214830097)) (node (lf 614467) (lf 1135009369000935482) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 115455969452114) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3211625) (lf 7453367412465659838520) (lf 13624254603)) (node (lf 102816082649227) (lf 6862972505321892069400) (lf 102816082649227) (lf 102816082649227)) (node (lf 12249124504285601153036) (lf 1135020364117213262) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7852679251) (lf 8117450172732132589576) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 783715955829489692) (lf 9003002015344788996178) (lf 12013707411)) (node (lf 16443220147) (lf 9298275989428408090648) (lf 16443220147) (lf 16443220147)) (node (lf 999917328870719638) (lf 882782499154460684) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980598971) (lf 7231952416195958210572) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 5637767203) (lf 12550627475) (lf 12550627475)) (node (lf 16711622809) (lf 8265006131814288850990) (lf 16711622809) (lf 16711622809)) (node (lf 105181121531399715726983244) (lf 1098983323579875366) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17249050865) (lf 9002839851673342902292) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 882796793678037030) (lf 2483134469)) (node (lf 12953329809) (lf 864770298393133072) (lf 12953329809) (lf 12953329809)) (node (lf 6912860231) (lf 8265069192104676802624) (lf 6912860231) (lf 6912860231)) (node (lf 16712016101) (lf 7231754255613330292744) (lf 16712016101) (lf 16712016101))) (node (node (lf 86321394720901) (lf 3342709) (lf 1098979471933669432) (lf 86321394720901)) (node (lf 7315365925) (lf 9297978751853001097240) (lf 7315365925) (lf 7315365925)) (node (lf 16107962574) (lf 9150593984532266614870) (lf 16107962574) (lf 16107962574)) (node (lf 13724918087124272316500) (lf 6567707499954620760076) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10268876947) (lf 1134996726765027356) (lf 10268876947) (lf 10268876947)) (node (lf 1098981675118133396) (lf 7600923335263932383260) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 6510256153) (lf 860278798225293332) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792889672121417788) (lf 7453367388276404027404) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663780156267462668) (lf 119857706909780) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150620029098) (lf 1080959575597416494) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 105015306715186) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 909808495837659156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3359055) (lf 7305793452179133595690) (lf 1105927)) (node (lf 15369281669) (lf 8265069165716397735952) (lf 15369281669) (lf 15369281669)) (node (lf 7047012361) (lf 9298239982621621616704) (lf 7047012361) (lf 7047012361)) (node (lf 8389533805) (lf 6789140484234552836104) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892722831) (lf 138549404860483) (lf 8560280145480326545468) (lf 13892722831)) (node (lf 11745419407) (lf 9150449835259330035736) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970954113218) (lf 860280996443275272) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130743) (lf 7453223273088327909388) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 107214598209590) (lf 14429642899) (lf 14429642899)) (node (lf 135801968418967) (lf 981870486714220572) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510733439131) (lf 81371108990996) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 8560235083095773691916) (lf 1056891) (lf 1056891))) (node (node (lf 121508719730837) (lf 1080983768276009050) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187741) (lf 864791189650931766) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876163) (lf 1044940129527726140) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 8117333094534983532580) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1677860873) (lf 3244381) (lf 7305793456577180106802) (lf 1677860873)) (node (lf 15637733541) (lf 9150666003643397701648) (lf 15637733541) (lf 15637733541)) (node (lf 1053962173398212802) (lf 1008923970718318668) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 6936777487219280986120) (lf 16040714415) (lf 16040714415))) (node (node (lf 88520417976457) (lf 1080953530431176720) (lf 8560280149878373056580) (lf 88520417976457)) (node (lf 11289668611578869858322) (lf 1080947480969510936) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6241820693) (lf 74774039224328) (lf 6241820693) (lf 6241820693)) (node (lf 1153058410315284712) (lf 6936741460621285212172) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6789122479188201341064) (lf 927847087293972544) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639129) (lf 7084369475098456277038) (lf 12416639129) (lf 12416639129)) (node (lf 51133398294605) (lf 990896932388569124) (lf 51133398294605) (lf 51133398294605)) (node (lf 2023615) (lf 738671709997269012) (lf 2023615) (lf 2023615))) (node (node (lf 778255) (lf 8043465042451602014224) (lf 778255) (lf 778255)) (node (lf 1564859) (lf 9150666024534118629430) (lf 1564859) (lf 1564859)) (node (lf 7047258149) (lf 1098986069003329604) (lf 7047258149) (lf 7047258149)) (node (lf 3260711) (lf 8560136017098110894116) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 9003056033251550101540) (lf 1204363)) (node (lf 4362346521) (lf 9150368766067990708240) (lf 4362346521) (lf 4362346521)) (node (lf 1663171) (lf 9150666026733141884986) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 120953527591004) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624369291) (lf 3285391) (lf 882806689282687032) (lf 13624369291)) (node (lf 837765199679471754) (lf 783709903683698712) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322920488879339945998) (lf 1117010363385823316) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846332147) (lf 8560181037701221892104) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013756563) (lf 878307490923020316) (lf 1099005860212736104) (lf 12013756563)) (node (lf 12685090965) (lf 783712102706954268) (lf 12685090965) (lf 12685090965)) (node (lf 6510272597) (lf 909804096918732812) (lf 6510272597) (lf 6510272597)) (node (lf 16846250171) (lf 8560117989505461846028) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 123156241842252) (lf 14698373275) (lf 14698373275)) (node (lf 94902964506261946789871642) (lf 95663149383726) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 123709890977949) (lf 828755796300333098) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249018081) (lf 8560136008302017871892) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 1044926380263669798) (lf 4630814725)) (node (lf 1335331) (lf 8265006115321614434320) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 1008911876090396736) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 8559919828922833928200) (lf 7315742795) (lf 7315742795))) (node (node (lf 85771571798154) (lf 3219847) (lf 8117450201319434911804) (lf 85771571798154)) (node (lf 1351139265865924644) (lf 8043618169236979400728) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 131956429406352) (lf 9150666047623862812768) (lf 131956429406352) (lf 131956429406352)) (node (lf 16980549875) (lf 7453151215494289850380) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268876933) (lf 878307492130979886) (lf 10268876933) (lf 10268876933)) (node (lf 31339772796951) (lf 9298023790048298139676) (lf 31339772796951) (lf 31339772796951)) (node (lf 991329) (lf 860290892853379092) (lf 991329) (lf 991329)) (node (lf 139105067245757) (lf 882782500026875916) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121506572230805) (lf 131952334995540) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548349) (lf 8855446057362144362542) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 882806688410271800) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 990873289130475540) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4765048839) (lf 3162451) (lf 891806191956049962) (lf 4765048839)) (node (lf 10846928735012479320070) (lf 1008885487811330064) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 860169) (lf 981897974504865868) (lf 860169) (lf 860169)) (node (lf 1957999) (lf 7453223270889304653832) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 819744752043212816) (lf 1098981670956924988) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 963853888912982040) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241820755) (lf 882810539452432392) (lf 6241820755) (lf 6241820755)) (node (lf 16577781943) (lf 738667311950757900) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026202252887867526) (lf 864793393975787578) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 1134992876326518812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 765702102982148132) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007711) (lf 990868891083964428) (lf 1007711) (lf 1007711))) (node (node (lf 8117414157133615939732) (lf 1135030262339436640) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100906021021) (lf 9298023804341949300790) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 891820484734795844) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 7231925407792333471780) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10268778629) (lf 3375457) (lf 7453376416366379712562) (lf 10268778629)) (node (lf 15637733513) (lf 6715317487938654404632) (lf 15637733513) (lf 15637733513)) (node (lf 51132458688581) (lf 1008926169741606988) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132323242088) (lf 7305739390291907379208) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10805715085) (lf 837759151089598488) (lf 9003056050843736145988) (lf 10805715085)) (node (lf 12550856883) (lf 8855401009271242670104) (lf 12550856883) (lf 12550856883)) (node (lf 64327672045637) (lf 666609717040283660) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410315186360) (lf 8560054939110678544396) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 828750302635278472) (lf 963875884313002048) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416639129) (lf 9297978763947629002798) (lf 12416639129) (lf 12416639129)) (node (lf 51133398229021) (lf 105014367191076) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105473) (lf 9002758786880050085908) (lf 2105473) (lf 2105473))) (node (node (lf 1319055) (lf 9297843639466133225488) (lf 1319055) (lf 1319055)) (node (lf 11806208975238779568160) (lf 864793388674187322) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564549) (lf 1044943972181205062) (lf 7852564549) (lf 7852564549)) (node (lf 3457325) (lf 7453367401470543560740) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155659) (lf 3522863) (lf 9002893903664964468772) (lf 155659)) (node (lf 1826971) (lf 7600761199080276983824) (lf 1826971) (lf 1826971)) (node (lf 12953559225) (lf 963872580610654266) (lf 12953559225) (lf 12953559225)) (node (lf 16443547845) (lf 1044946177043005514) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033271307) (lf 3514795) (lf 1098976173398786098) (lf 5033271307)) (node (lf 1515657) (lf 7895909108658213191704) (lf 1515657) (lf 1515657)) (node (lf 59928551710733) (lf 1135030259721961548) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200706664) (lf 7305757404690416893960) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3422724115) (lf 107212584943640) (lf 945866979670638666) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 9150566928849641881624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5839151175) (lf 860280996711710732) (lf 5839151175) (lf 5839151175)) (node (lf 8389615675) (lf 7231925394598193938444) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 1008913531800387648) (lf 6107144219) (lf 6107144219)) (node (lf 16711688377) (lf 8855274920576303972398) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057741) (lf 765703202493775910) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658034801) (lf 7231925398996240449556) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 765703203366191142) (lf 7158066364012550996100)) (node (lf 10805813401) (lf 9150404794865009737744) (lf 10805813401) (lf 10805813401)) (node (lf 15302435010) (lf 963875879145537600) (lf 15302435010) (lf 15302435010)) (node (lf 9076870068535266164902) (lf 134153237332076) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1946296333) (lf 3482023) (lf 8117477220718175928376) (lf 1946296333)) (node (lf 4093992997) (lf 9297942723055982067736) (lf 4093992997) (lf 4093992997)) (node (lf 16040714439) (lf 1080987063388209236) (lf 16040714439) (lf 16040714439)) (node (lf 16846315731) (lf 990866692060708872) (lf 16846315731) (lf 16846315731))) (node (node (lf 46731190542357) (lf 107212853379100) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443220133) (lf 819740899189112860) (lf 16443220133) (lf 16443220133)) (node (lf 8120967255) (lf 1044912086343999500) (lf 8120967255) (lf 8120967255)) (node (lf 68727329366109) (lf 7453331359479384997900) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537050976269) (lf 138551552344140) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393267) (lf 1135002771931103278) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135030266232520860) (lf 945860936517435434) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9482761497348356702400) (lf 8117450179329202356244) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 10000375941) (lf 3260747) (lf 8560118005998136262698) (lf 10000375941)) (node (lf 1368227) (lf 963849490866470928) (lf 1368227) (lf 1368227)) (node (lf 1035941177349128326) (lf 9150548936441364922432) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250187) (lf 6789068426640514777096) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154255887) (lf 3506557) (lf 8560181066288524214332) (lf 3154255887)) (node (lf 11142112669538808283150) (lf 864774696439644184) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033483997203) (lf 105014769737770) (lf 50033483997203) (lf 50033483997203)) (node (lf 1135043461982863588) (lf 9002677717688710758412) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838675991) (lf 1080959579020197934) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407855638) (lf 1008892084881031196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 945860935041040404) (lf 1794139) (lf 1794139)) (node (lf 139104664395965) (lf 891789699281633292) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914654638229) (lf 1008923975214694486) (lf 103914654638229) (lf 103914654638229)) (node (lf 8389107771) (lf 9298276001523035996206) (lf 8389107771) (lf 8389107771)) (node (lf 843877) (lf 105015709368376) (lf 843877) (lf 843877)) (node (lf 3522833) (lf 6272640672762163413028) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3342675) (lf 1098971775352274986) (lf 13355835527)) (node (lf 11745419399) (lf 8265105194513416765456) (lf 11745419399) (lf 11745419399)) (node (lf 99739700883462732043010058) (lf 117653516222540) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194347) (lf 747672312182259720) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035172900632860393480) (lf 927831143100301328) (lf 8117477227315245695044) (lf 10035172900632860393480)) (node (lf 1974465) (lf 1134990677303197720) (lf 1974465) (lf 1974465)) (node (lf 64327672045651) (lf 909801897895477256) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306077753) (lf 7231871351402665394188) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3825410069) (lf 1008908582051905594) (lf 3825410069) (lf 3825410069)) (node (lf 66524816023607) (lf 8855446047466539712540) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 882810541331480612) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 6272631656766815633428) (lf 2105591) (lf 2105591))) (node (node (lf 270359) (lf 6715299469142098378768) (lf 270359) (lf 270359)) (node (lf 1135012671898730652) (lf 1008906378532257846) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990851) (lf 990899682979577924) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 7305739405685070168100) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3309875) (lf 8560199067492894195748) (lf 1204357)) (node (lf 8191210140627507527822) (lf 9297861653864642740240) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1597507) (lf 1008908577555513402) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 1044950575089516626) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 3260771) (lf 846777892263657528) (lf 9597722763)) (node (lf 1044936279761125512) (lf 9150287705672744402968) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 59929625468941) (lf 981897974504915022) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974505) (lf 9002857859474782650376) (lf 1974505) (lf 1974505))) (node (node (lf 5570453523) (lf 1008913529116033048) (lf 1044946171472969802) (lf 5570453523)) (node (lf 16443187379) (lf 9298167903037351002136) (lf 16443187379) (lf 16443187379)) (node (lf 135804116164759) (lf 828739303625916428) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599027) (lf 8560090967907697573900) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 1135012670153392192) (lf 10537361547) (lf 10537361547)) (node (lf 12953526425) (lf 7600923345159537033262) (lf 12953526425) (lf 12953526425)) (node (lf 51132995575837) (lf 882796792805621798) (lf 51132995575837) (lf 51132995575837)) (node (lf 8657969217) (lf 7231952420594004721684) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 8560136018197622521894) (lf 2483101701)) (node (lf 10805780625) (lf 8264979093723850162192) (lf 10805780625) (lf 10805780625)) (node (lf 125357547602052) (lf 1116998268757835840) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905372803303) (lf 6272523563778688778248) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5167489029) (lf 3195253) (lf 990893080339775544) (lf 5167489029)) (node (lf 7315365931) (lf 819738700702728216) (lf 7315365931) (lf 7315365931)) (node (lf 15101190289) (lf 1135039055815114836) (lf 15101190289) (lf 15101190289)) (node (lf 2007157) (lf 6051198665889813790732) (lf 2007157) (lf 2007157))) (node (node (lf 10182981046450943836164) (lf 1080953531236483100) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1098981675520901284) (lf 837755298235498524) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 8120885273) (lf 1098955282677751820) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792889672658419804) (lf 846753703007846412) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127537679366701088780) (lf 1080977171206242382) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001260109995) (lf 963865983540953134) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 882810542271004722) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 8560181044298291658772) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 8117414162626811232298) (lf 13221666949)) (node (lf 1315106069256880132) (lf 1134986279256686608) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 4765294601) (lf 9150593972437638709312) (lf 4765294601) (lf 4765294601)) (node (lf 62129722712141) (lf 9002677715489687502856) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5301985295) (lf 89619861889040) (lf 909830486070214716) (lf 5301985295)) (node (lf 11745452199) (lf 8043645190834743672856) (lf 11745452199) (lf 11745452199)) (node (lf 102158438020456222074355730) (lf 860277697908342792) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130803) (lf 6936714439023520940044) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282175639) (lf 864791194952532022) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669463) (lf 927827290783072284) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357895706) (lf 1044940126843371540) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606779068) (lf 8560199054298754662412) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121508719763613) (lf 1135024766928781398) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311901) (lf 9297996782744185028662) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 891816086688284732) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 7231889378995314442276) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 7305757427780161077298) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 9298140877041540218896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 136347495596108) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 7305676339897124077576) (lf 16040943791) (lf 16040943791))) (node (node (lf 1224996691971768328) (lf 963877532305375248) (lf 8117513256112264724548) (lf 1224996691971768328)) (node (lf 32439284424723) (lf 963853888913047576) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135158293) (lf 1044940126038065160) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554793) (lf 9002758782482003574796) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88520954912905) (lf 1135014320964337722) (lf 88520954912905) (lf 88520954912905)) (node (lf 1405189058732695576) (lf 9298239962830412316700) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 53332555817037) (lf 909817291058266148) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056431) (lf 7231862348601457147924) (lf 2056431) (lf 2056431))) (node (node (lf 778267) (lf 7600743184681767469072) (lf 778267) (lf 778267)) (node (lf 516151) (lf 8855446061760190873654) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 107764958199876) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 7231970443788607258660) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 8560280132286187012132) (lf 1204359)) (node (lf 4362346525) (lf 783705505637187600) (lf 4362346525) (lf 4362346525)) (node (lf 680003) (lf 9150566947541339553850) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 1098993770618060882) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3260777) (lf 7748515317645549535288) (lf 11476787339)) (node (lf 129205167055019) (lf 7084333434206809341976) (lf 129205167055019) (lf 129205167055019)) (node (lf 12249124504285601103884) (lf 981902372551442516) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7852679219) (lf 8560172030501967134728) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 819744752848519196) (lf 1044950569519480914) (lf 14161191059)) (node (lf 12013838485) (lf 6862972507520915324956) (lf 12013838485) (lf 12013838485)) (node (lf 1108007568553951382) (lf 891817738975625228) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315739) (lf 7305739392490930634764) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 10939433036) (lf 14698111123) (lf 14698111123)) (node (lf 1531963) (lf 9150449847353957941294) (lf 1531963) (lf 1531963)) (node (lf 105180088500219139439820828) (lf 860285396771553322) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 17249050849) (lf 7231970434992514236436) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 9002893904764476096550) (lf 4630618117)) (node (lf 15100813457) (lf 7600923328666862616592) (lf 15100813457) (lf 15100813457)) (node (lf 5302181895) (lf 9150512907644345892928) (lf 5302181895) (lf 5302181895)) (node (lf 16712081641) (lf 7305541231908302716936) (lf 16712081641) (lf 16712081641))) (node (node (lf 702640716170477700) (lf 3252619) (lf 7305793462074738245692) (lf 702640716170477700)) (node (lf 7315169293) (lf 7084387477402337886232) (lf 7315169293) (lf 7315169293)) (node (lf 15034073232) (lf 9150666042126304673878) (lf 15034073232) (lf 15034073232)) (node (lf 13724936101522781798484) (lf 6789068428839538032652) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537312403) (lf 819750800632234030) (lf 10537312403) (lf 10537312403)) (node (lf 1098981675520786580) (lf 864776895999770652) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 991317) (lf 747678908379611156) (lf 991317) (lf 991317)) (node (lf 114852565098911132447113276) (lf 7748515293456293724172) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663781805736230924) (lf 119859854393428) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150620029082) (lf 1116988373153251374) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 860290895269298232) (lf 1827035) (lf 1827035)) (node (lf 3211529) (lf 8117513229723985657876) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3408207) (lf 8560172049193664806954) (lf 2617319431)) (node (lf 1368103) (lf 9298086833846011674640) (lf 1368103) (lf 1368103)) (node (lf 860229) (lf 9298276011418640646208) (lf 860229) (lf 860229)) (node (lf 7584194637) (lf 6936714436824497684488) (lf 7584194637) (lf 7584194637))) (node (node (lf 11745222795) (lf 734170311808974864) (lf 990895279363031100) (lf 11745222795)) (node (lf 16040452263) (lf 9298023787849274884120) (lf 16040452263) (lf 16040452263)) (node (lf 981902380672499858) (lf 828737104602660872) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880279) (lf 7748371178268217606156) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 1008906383028650038) (lf 12282159239) (lf 12282159239)) (node (lf 135801968320663) (lf 1008892084881096732) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003542139083) (lf 1098983322371915796) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056879) (lf 945832894810177548) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730829) (lf 1135026963804553306) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472891) (lf 8265006136212335362102) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876131) (lf 105015977803836) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 8560054952304818077732) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9739988966106397196292) (lf 3277149) (lf 7748515314347014651954) (lf 9739988966106397196292)) (node (lf 1515687) (lf 9298239956233342550032) (lf 1515687) (lf 1515687)) (node (lf 981897982089117834) (lf 1080981565829988428) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855513644349823500462) (lf 801715507710803976) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731940489) (lf 1134996725959720976) (lf 990899677409542212) (lf 9731940489)) (node (lf 11289920815357227327522) (lf 1116976278525345816) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 7852433477) (lf 1098983321566609416) (lf 7852433477) (lf 7852433477)) (node (lf 9445854497302812360888) (lf 7231889365801174908940) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 720660063086346376) (lf 927848738507571264) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711622839) (lf 819750795330633774) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605909) (lf 990882084351082532) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 9002749779680795328532) (lf 1958111) (lf 1958111))) (node (node (lf 86441664369572614215221262) (lf 8264825971336519286800) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 9298276005921082507318) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 945864779774967878) (lf 7852630117) (lf 7852630117)) (node (lf 3309863) (lf 846766897147379748) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335435) (lf 3473723) (lf 1098968476817391652) (lf 1335435)) (node (lf 6509830169) (lf 9297942718657935556624) (lf 6509830169) (lf 6509830169)) (node (lf 1728707) (lf 9298239979323086733370) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 127556167499880) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3375473) (lf 9002893914660080746552) (lf 13624500363)) (node (lf 1053944579064422562) (lf 8043564126041450856472) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12322920488879339913230) (lf 1008926169741606996) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662547) (lf 891787500258377736) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161240211) (lf 89620667269148) (lf 14161240211) (lf 14161240211)) (node (lf 16443220153) (lf 8264925057125391384604) (lf 16443220153) (lf 16443220153)) (node (lf 712789) (lf 945860934504169484) (lf 712789) (lf 712789)) (node (lf 16846119099) (lf 828739304498331660) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 131952334995532) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94905178124558541550665770) (lf 963865983540887598) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103053766813) (lf 846770194809847850) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249018049) (lf 846758101054357524) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 6789203553321033809962) (lf 9463472261)) (node (lf 303139) (lf 9150449830861283524624) (lf 303139) (lf 303139)) (node (lf 118211393151111) (lf 1080969471202066496) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 630578721870413832) (lf 7315742763) (lf 7315742763))) (node (node (lf 85771370446980) (lf 3375485) (lf 8560172059089269456956) (lf 85771370446980)) (node (lf 1351139265865924620) (lf 8264979098121896673304) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 16107962512) (lf 9298240000213807661152) (lf 16107962512) (lf 16107962512)) (node (lf 139104933028069) (lf 7748299120674179547148) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537312389) (lf 95668450983982) (lf 10537312389) (lf 10537312389)) (node (lf 31339772698647) (lf 927827290380402716) (lf 31339772698647) (lf 31339772698647)) (node (lf 794649) (lf 882810540257738772) (lf 794649) (lf 794649)) (node (lf 139105067049149) (lf 9002893890470824935436) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103914386186381) (lf 136352529055828) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362575931) (lf 9150593962542034059310) (lf 4362575931) (lf 4362575931)) (node (lf 12987084341976450695200) (lf 891817741928415288) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3408145) (lf 9003001981259928535060) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9597689991) (lf 3195219) (lf 909820590465564714) (lf 9597689991)) (node (lf 10847144912193109418018) (lf 1080943082922999824) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1663051) (lf 1008919572671742028) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 8560027915313891016712) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892968591) (lf 837759150552727568) (lf 7453376426261984362564) (lf 13892968591)) (node (lf 1581231) (lf 981868287690899480) (lf 1581231) (lf 1581231)) (node (lf 5704933445) (lf 882780300131205128) (lf 5704933445) (lf 5704933445)) (node (lf 16577650871) (lf 9002749775282748817420) (lf 16577650871) (lf 16577650871))) (node (node (lf 1253401) (lf 878307492936286266) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 8043744272225569259548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 860285396368900132) (lf 138003407855771) (lf 138003407855771)) (node (lf 974959) (lf 9003001976861882023948) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615939724) (lf 1135039058432458864) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559197) (lf 927841584031563830) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 909834889686761540) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 7305712384087305895972) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10268844169) (lf 3408225) (lf 7748524321546269409330) (lf 10268844169)) (node (lf 1515685) (lf 6862891440528599253016) (lf 1515685) (lf 1515685)) (node (lf 59928551710789) (lf 1117012562409111628) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161132323242088) (lf 8117396129536604045320) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1187981) (lf 864780748853870616) (lf 1098986069003436100) (lf 1187981)) (node (lf 12282388627) (lf 9150548914451132366872) (lf 12282388627) (lf 12282388627)) (node (lf 51132995510293) (lf 860277698176778252) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410180968632) (lf 765688909715030028) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 828750302635262088) (lf 963877535526600768) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622839) (lf 7084387489496965791790) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605853) (lf 90167202013220) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 6789167512429386874900) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564833) (lf 6420169578360718196752) (lf 1564833) (lf 1564833)) (node (lf 11806492703664705601592) (lf 8265006138411358617658) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564517) (lf 108864469827654) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 7748515306650433257508) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 8560181053094384680996) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 702640712344371216) (lf 1237135) (lf 1237135)) (node (lf 12953559201) (lf 981886979388571706) (lf 12953559201) (lf 12953559201)) (node (lf 15369543845) (lf 1044946171204460618) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885804043) (lf 3539297) (lf 7231970454783723536440) (lf 2885804043)) (node (lf 1908921) (lf 8043483061248158040088) (lf 1908921) (lf 1908921)) (node (lf 59929625468997) (lf 1117024657037197388) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194345) (lf 7453331357280361742344) (lf 16175194345) (lf 16175194345))) (node (node (lf 5570207763) (lf 963859940656201752) (lf 9002956974950468698186) (lf 5570207763)) (node (lf 12685090995) (lf 9298140881439586730008) (lf 12685090995) (lf 12685090995)) (node (lf 103367511432038389123694614) (lf 765688908842614796) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8255332411) (lf 7305712370893166362636) (lf 8255332411) (lf 8255332411))) (node (node (lf 3959644171) (lf 1080969474624847936) (lf 3959644171) (lf 3959644171)) (node (lf 1515673) (lf 9150422825756193669166) (lf 1515673) (lf 1515673)) (node (lf 53332555702301) (lf 860285396503117862) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658034785) (lf 7305712375291212873748) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1089541) (lf 3440961) (lf 801732000385220646) (lf 1089541)) (node (lf 10805813393) (lf 9297978747454954586128) (lf 10805813393) (lf 10805813393)) (node (lf 13222035588) (lf 981890277923455040) (lf 13222035588) (lf 13222035588)) (node (lf 1908841) (lf 134148204101727) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 3506545) (lf 909828287046959160) (lf 42333143965709)) (node (lf 2885984269) (lf 6863008534118911098904) (lf 2885984269) (lf 2885984269)) (node (lf 13893165199) (lf 1117015860944044116) (lf 13893165199) (lf 13893165199)) (node (lf 16846315699) (lf 1044909887589253128) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182728842672787832836) (lf 963877533110681628) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16443220117) (lf 819740899725983772) (lf 16443220117) (lf 16443220117)) (node (lf 6510272537) (lf 105012756578316) (lf 6510272537) (lf 6510272537)) (node (lf 68727329366077) (lf 7748479264659274694668) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129237020685) (lf 113260637093966) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399583387) (lf 927837186387722286) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553297944732) (lf 1044940128319766570) (lf 138553297944732) (lf 138553297944732)) (node (lf 3162371) (lf 8560172037099036901396) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074117765) (lf 3342667) (lf 828755797172748330) (lf 11074117765)) (node (lf 1400995) (lf 1008885487811264528) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 9150566950839874437184) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250155) (lf 6936642379230459625480) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 3539325) (lf 7748542341442337062972) (lf 5301739535)) (node (lf 11142328850567594852390) (lf 7600923333064909127704) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438020456222141603906) (lf 860264503768612872) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023543) (lf 6125057699778824273932) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 1116988376039227438) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 1080949679992700956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278219) (lf 945837291984273428) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975708) (lf 9002902897670079692812) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506840682645) (lf 1008923977362178134) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860061) (lf 837769591349788726) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 1098983324787834936) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 747687705345048612) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 7231952437086679138354) (lf 11208417415)) (node (lf 15503581351) (lf 9150548910053085855760) (lf 15503581351) (lf 15503581351)) (node (lf 99740291179273090748661770) (lf 119852807913548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194343) (lf 6789167505832317108232) (lf 16175194343) (lf 16175194343))) (node (node (lf 1224988445433233416) (lf 89619862028304) (lf 8560199085085080240196) (lf 1224988445433233416)) (node (lf 1974417) (lf 927825091759816728) (lf 1974417) (lf 1974417)) (node (lf 51132995624981) (lf 945860934235734024) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131065) (lf 7748380185467472363532) (lf 8121131065) (lf 8121131065))) (node (node (lf 3825410057) (lf 1080966176089964602) (lf 3825410057) (lf 3825410057)) (node (lf 66524279136281) (lf 9150593952646429409308) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956382669815962) (lf 882795693293994020) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 6567779561946705330196) (lf 2105583) (lf 2105583))) (node (node (lf 270351) (lf 6862873421732043227152) (lf 270351) (lf 270351)) (node (lf 1564735) (lf 1080963973643927606) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 990899676537126980) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 8560118002699601379364) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3326259) (lf 909817291930681380) (lf 1335429)) (node (lf 1318945) (lf 6862972500923845558288) (lf 1318945) (lf 1318945)) (node (lf 565315) (lf 1080966172667183162) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1044950569250971730) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403029131) (lf 3309923) (lf 9002857885863061717048) (lf 10403029131)) (node (lf 1400875) (lf 9297861658262689251352) (lf 1400875) (lf 1400875)) (node (lf 12249052438445024641036) (lf 1008919572671791182) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2105585) (lf 7305793433487435923464) (lf 2105585) (lf 2105585))) (node (node (lf 10134659219) (lf 1116999920173121560) (lf 1098989367538319434) (lf 10134659219)) (node (lf 12685041829) (lf 9150666008041444212760) (lf 12685041829) (lf 12685041829)) (node (lf 135804116066455) (lf 860290892316508172) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599019) (lf 801717706734059532) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 1135014321366990912) (lf 12550643867) (lf 12550643867)) (node (lf 16711688377) (lf 864786791604420654) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556701) (lf 1044940128051331110) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657838145) (lf 8560117993903508357140) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 846767996659007526) (lf 4630585349)) (node (lf 12953329817) (lf 9150422809263519252496) (lf 12953329817) (lf 12953329817)) (node (lf 1630279) (lf 1135012667535753280) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 6789032397843495747592) (lf 16712016103) (lf 16712016103))) (node (node (lf 5167620109) (lf 3277173) (lf 9003002001051137835064) (lf 5167620109)) (node (lf 7315218445) (lf 8264961083723387158552) (lf 7315218445) (lf 7315218445)) (node (lf 16174932113) (lf 1135043453861691476) (lf 16174932113) (lf 16174932113)) (node (lf 68727597867093) (lf 6124985642184786214924) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981046451145187332) (lf 1116982328255512604) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1098981675520901268) (lf 9150422815860589019164) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 794709) (lf 860277698713649172) (lf 794709) (lf 794709)) (node (lf 114852675792889672658419772) (lf 9002857861673805905932) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280084) (lf 1135020366734786638) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001260044443) (lf 981880382318870574) (lf 138001260044443) (lf 138001260044443)) (node (lf 778327) (lf 882803389875388466) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 7748542319452104507412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3490125) (lf 8560136020396645777450) (lf 13221798021)) (node (lf 1351813) (lf 927820693713305616) (lf 1351813) (lf 1351813)) (node (lf 860231) (lf 9298167925027583557696) (lf 860231) (lf 860231)) (node (lf 62129722662989) (lf 6125057697579801018376) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9731956875) (lf 89620667195420) (lf 945859283089244220) (lf 9731956875)) (node (lf 11745452175) (lf 8265006119719660945432) (lf 11745452175) (lf 11745452175)) (node (lf 133605361377491) (lf 738665112055087112) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 7231862344203410636812) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429659287) (lf 100066497495094) (lf 14429659287) (lf 14429659287)) (node (lf 100617327796375) (lf 8043708243428550230044) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 1044916484390510612) (lf 121510733439179) (lf 121510733439179)) (node (lf 1139548161054572732) (lf 909804097791148044) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 103914386137229) (lf 1008926169741606947) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107741) (lf 864791189114060854) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 909832140706365500) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 7305676355290286866468) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3490139) (lf 7748479285549995622450) (lf 1122313)) (node (lf 1368229) (lf 9150593946049359642640) (lf 1368229) (lf 1368229)) (node (lf 120410416439435) (lf 138546787287116) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 8560054936911655288840) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956877) (lf 981874338628845584) (lf 945863681135755332) (lf 9731956877)) (node (lf 63225878470707) (lf 981868287690965016) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241820741) (lf 1044909887320743944) (lf 6241820741) (lf 6241820741)) (node (lf 141303956283625) (lf 6567806579146423091212) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101715631349909) (lf 105564055633984) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526455) (lf 9298275991627431346204) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057755) (lf 945860936114782244) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056383) (lf 7748371182666264117268) (lf 2056383) (lf 2056383))) (node (node (lf 188431) (lf 684626313834856464) (lf 188431) (lf 188431)) (node (lf 516143) (lf 9150593966940080570422) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 107759388057668) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 7305757420083579682852) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 990882085223497764) (lf 1335431)) (node (lf 6509830173) (lf 8043564121643404345360) (lf 6509830173) (lf 6509830173)) (node (lf 1614019) (lf 8855446063959214129210) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1044956072647655516) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3342697) (lf 8117450199120411656248) (lf 13624270987)) (node (lf 129204361715851) (lf 783709903146827800) (lf 129204361715851) (lf 129204361715851)) (node (lf 1695823) (lf 1008923970718318676) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 882780301003620360) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013723795) (lf 837759151358033948) (lf 1098993765584830546) (lf 12013723795)) (node (lf 16443138213) (lf 7084333436405832597532) (lf 16443138213) (lf 16443138213)) (node (lf 1108007568553853078) (lf 891789698409218060) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315707) (lf 7453313345080875483148) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 13086916684) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487979) (lf 9298023799943902789678) (lf 33539064487979) (lf 33539064487979)) (node (lf 105181121531399715726983196) (lf 801734198536060970) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17249050817) (lf 7305757411287486660628) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 945847188461338662) (lf 2483200005)) (node (lf 15101075617) (lf 864770298930003984) (lf 15101075617) (lf 15101075617)) (node (lf 5839052807) (lf 9298086860234290741312) (lf 5839052807) (lf 5839052807)) (node (lf 1117024664621465828) (lf 7453115184498247565320) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 702640716170477700) (lf 3449251) (lf 7453367414664683094076) (lf 702640716170477700)) (node (lf 7315365901) (lf 837753098675372056) (lf 7315365901) (lf 7315365901)) (node (lf 16107815056) (lf 9150593986731289870426) (lf 16107815056) (lf 16107815056)) (node (lf 139104933028083) (lf 6936642381429482881036) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321931657349) (lf 837765199141748782) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 8265006121918684200988) (lf 1499191) (lf 1499191)) (node (lf 696345) (lf 860280997248581652) (lf 696345) (lf 696345)) (node (lf 114852675792886373586534460) (lf 8117450174931155845132) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86322065875085) (lf 123156241842260) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150619963546) (lf 1135002771931168814) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 846777891391242296) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 945837292856688660) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3490127) (lf 882798992701292586) (lf 4764803079)) (node (lf 30239724199943) (lf 963849490866536464) (lf 30239724199943) (lf 30239724199943)) (node (lf 565257) (lf 113255335444556) (lf 565257) (lf 565257)) (node (lf 8389501005) (lf 7231862342004387381256) (lf 8389501005) (lf 8389501005))) (node (node (lf 13892706443) (lf 734172510832263184) (lf 1044938474891575356) (lf 13892706443)) (node (lf 16040452239) (lf 927825091357147160) (lf 16040452239) (lf 16040452239)) (node (lf 1089988771729391762) (lf 860290892048072712) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880247) (lf 8117306059743079727116) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 1080963977066709046) (lf 14429642887) (lf 14429642887)) (node (lf 7010591510958326464662) (lf 1080949679992766492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 860278799299035172) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056863) (lf 9002956940865608237068) (lf 1056863) (lf 1056863))) (node (node (lf 6936696433977169445004) (lf 1080987066810892384) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107357) (lf 8855301946572114755638) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 103361341546556) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 765702103854563364) (lf 3522845) (lf 3522845)))) (node (node (node (lf 84122371432583) (lf 3293533) (lf 882803390747803698) (lf 84122371432583)) (node (lf 1368201) (lf 9298275985030361579536) (lf 1368201) (lf 1368201)) (node (lf 1053955576127045770) (lf 1117010363385823308) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974385) (lf 6936804508817045258248) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 734172511369134104) (lf 9003002007648207601732) (lf 9731940489)) (node (lf 11289920813158002606098) (lf 1134990677303263256) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5704818709) (lf 1098953083654496264) (lf 5704818709) (lf 5704818709)) (node (lf 1153058410315284664) (lf 7305676342096147333132) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 828750302635278484) (lf 105564055699520) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526455) (lf 8264961095818015064110) (lf 12953526455) (lf 12953526455)) (node (lf 51133398294557) (lf 1044940127917113380) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 7231871355800711905300) (lf 1958079) (lf 1958079))) (node (node (lf 1319067) (lf 8855121781696298680336) (lf 1319067) (lf 1319067)) (node (lf 1564847) (lf 864793388137316410) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 990900776048754758) (lf 7315693637) (lf 7315693637)) (node (lf 3326247) (lf 9002857874867945439268) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597579) (lf 3506491) (lf 6567806593440074252326) (lf 1597579)) (node (lf 4362346513) (lf 7084369458605781860368) (lf 4362346513) (lf 4362346513)) (node (lf 1613893) (lf 9298276008120105762874) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 127550597431391) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 7453376419664914595896) (lf 7453250302387237781643)) (node (lf 1053937981793255562) (lf 8264925054926368129048) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13893198023) (lf 1080983764853276756) (lf 13893198023) (lf 13893198023)) (node (lf 16443662515) (lf 8560199052099731406856) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 107212853313564) (lf 14161436819) (lf 14161436819)) (node (lf 12416491669) (lf 9150368772665060474908) (lf 12416491669) (lf 12416491669)) (node (lf 8120885333) (lf 945832893937762316) (lf 8120885333) (lf 8120885333)) (node (lf 9298289549712696230074) (lf 9002839847275296391180) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286173) (lf 136350381572172) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 1008901980485681198) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218653) (lf 882810541734133802) (lf 139103322218653) (lf 139103322218653)) (node (lf 17248952545) (lf 7305793440084505690132) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 6936777505910978658346) (lf 10000343173)) (node (lf 319523) (lf 9298023783451228373008) (lf 319523) (lf 319523)) (node (lf 127007486173319) (lf 1116998268757901376) (lf 127007486173319) (lf 127007486173319)) (node (lf 7181262891) (lf 9002641686692668473352) (lf 7181262891) (lf 7181262891))) (node (node (lf 85771571798148) (lf 3391869) (lf 882808888305942588) (lf 85771571798148)) (node (lf 1351139265865875468) (lf 8855274908481676066840) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 1728595) (lf 9298276029010826690656) (lf 1728595) (lf 1728595)) (node (lf 16980582645) (lf 8117234002149041668108) (lf 16980582645) (lf 16980582645))) (node (node (lf 702645114753925252) (lf 95668451049518) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 65424767508519) (lf 85767544733724) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120967193) (lf 882786897200971796) (lf 8120967193) (lf 8120967193)) (node (lf 141304224719069) (lf 7453376395475658784780) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230797) (lf 138549404860500) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026781) (lf 9298167915131978907694) (lf 35738222026781) (lf 35738222026781)) (node (lf 17248821469) (lf 909832140437930040) (lf 17248821469) (lf 17248821469)) (node (lf 3440913) (lf 1044916484659019796) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10134560903) (lf 3227987) (lf 8560280135584721895466) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 1116971880478834704) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50033081294923) (lf 1080977167783411788) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 738665112927502344) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 864780748316999696) (lf 8560181070686570725444) (lf 7600842263877932630150)) (node (lf 1433745) (lf 1008889885857775640) (lf 1433745) (lf 1433745)) (node (lf 7852433491) (lf 891817738707189768) (lf 7852433491) (lf 7852433491)) (node (lf 9150697582724241866934) (lf 6272640659568023879692) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13745439023113) (lf 102265520750650) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 8265105201110486532124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 860288694903832612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 909407) (lf 1044912086612508684) (lf 909407) (lf 909407))) (node (node (lf 8117414155484147122316) (lf 1135043456478969976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980123837) (lf 100061195894838) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 909834883244310596) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 8560090981101837107236) (lf 3490079) (lf 3490079)))) (node (node (node (lf 684626317392527492) (lf 3440993) (lf 9002902918560800620594) (lf 684626317392527492)) (node (lf 1351817) (lf 7084252369413516525592) (lf 1351817) (lf 1351817)) (node (lf 42336231399437) (lf 1135026961187029068) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792662171752) (lf 8560117987306438590472) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1187977) (lf 878307490654584856) (lf 909835983628353606) (lf 1187977)) (node (lf 16308953267) (lf 9298122867041077215256) (lf 16308953267) (lf 16308953267)) (node (lf 64327672045589) (lf 738667311078342668) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056315) (lf 9002776796880513089548) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 981890282822516800) (lf 1269787) (lf 1269787)) (node (lf 136901614297241) (lf 837765193303277614) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555767885) (lf 1098983323445657636) (lf 53332555767885) (lf 53332555767885)) (node (lf 8658067569) (lf 6936741465019331723284) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269911) (lf 6715317483540607893520) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 9150449853951027707962) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778560549) (lf 108858899685446) (lf 6778560549) (lf 6778560549)) (node (lf 3408175) (lf 8117450188125295378468) (lf 3408175) (lf 3408175)))))))
set_option maxRecDepth 524288 in
private def p33472 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22e43ef47a791721e9a42dc8b910b51d8646487608b9722342e547e19116172a3efc8890b951f7644785ca83eb1f7c0fa47d98fba07d23dcc7e103e91ec63ec81f481171ee404540078f62001a3d7c7af000d1e9e3d3800687370fac1cd439f87d60e7a1d0c3eb0741152e2d6854a8a0f16bc28344998b62126224ec5b109391196209846488d3104c23444638826118a265c4150995447e27b911ea423091c908520187e64802215c417085547561f891d4a3cb16cc8f2442d882e10b28e0c5b7238147b612391eca3af0fcc8eb51e1883a47828a4c3832291485611091a6a303106c8c0515d881e45728bcc3eb22f1078620b81e0a243105c89042db87ee0b6a254c5b909510a6e123829a853f091c14f429d848e0a722afc5b50abd109620b842488eb106c23a4473883611ca1acc3f506b10d761fa835c86bf0fd41af44d3883a134a1dcc3f307710ece1f983b287630fcc1d8426d848a09b2150c24705410b6604a82d889ab107426a44478832111a28cc5b70a31145e2db85168a2b16dc28a435787ea0d5a1adc3f506b50c1612483048547091c151444588321112220c4190881110e20c844288ef106c23b4479883611e226cc41d09b114462db85108a2716dc289440b87e2102a2e1c5b30b85159e2da85668ac716d42b145618b6a15822b2c5b50ac9482e1bf920aa397091c8e551598b6e45628b1c3f522c540d602491449ef701348a047db8fb607d27bbcf771ef613dc81a4813916e204a909c6b3106e22c2908c2cf012a0a7a907c68b1161483612487130e1a0c1206cc0d901aa0092905c3f50da605341ad520989be13e427a8fa289af107426b4f7789f213d47bb520789da43b2902c199019e0832901c217110e06bc3ebc82f0fad480638983b28857010c21551ff8cce19942f451fd87ea05341ab51fb859a0a727a8c47d09163d428fccfab09c243c28fbcfbd21ee13ac88951f58eca1dac3a344d78d52135a8f9d1db16720ef459751f1846205da26bc11f09ad47be56983bd158147b620d86490bd147ae0229152a3d316cc11887950b850ed61f983b4a3cf07dc0ff8172a3cb08c42e1442d809e10b28f1d1dd044a07fc0ed51e1822a13628efc305004a0a4c0cb83b68c3b188430e877885ef090417b51dd844a05ca8edc3c307922ffa8ecc41d022a135a8ebc713076945de3c99176a3ab1e5c20551d3883a135a3dbc8790f6d45261f8822f07be102a3fed1490ff9474606282ca876f0fcc1db51cf87e61c4c1db51cd831e07728e5c649013a0a828e4c6710cda17a28e3ca6f014a2d9a7a7c16702c63ad27a5cf4b1e9e3cdc23e8f5a9e9f3d2c7a7847b1e753d3e2408f4b9e9e3d2c2438f32a38b399c0b18f7ca3871dac3b186faa383053c28a51bf890611fc87a51bd806a46ee2fb8422906f21e441b47cb83ee07fc0bd468b90f21f2a343c68b0d0e1de28dcc8390f9b20843e651b7890e122471e471f8bae176438f51b587e21e8c11b840aa3671e5c3a651b18cc20fbc06282c8a35f1dfc38186510af21ccc34091ad917e230444f44018f020fa411183cb080146ae33086530d0146a63c183fea34f16ac3c585bca34b201c3e351a3817e1e443bc51a182ce058c7c6519f82c613e409548079172201a8cec6530caa32120bec17d0bfa17e487e417da00617d4802417982f207e40be434587da0d128cdc51b0a4e2b628ccc823232f232c3fe51958b5616f40d6919390fa1f4646087d0a32308bc8c7c14f02f546368a48852817f1c3c38685e8817702ec00580bea317191423b8473003a1c542f4518983d603a28c3c7110b3a1d328c2c1850a99460e3308682a303024c23c517d8b56088c8be85bd22ff20ac441c885110545f61118402a2f701148a78024a2f31c2c0c4839ea2ef19943bc44298b6a0fcc38e877883c3013421441df83be07dc0f051758be609328b9c22d02f51ed63f288bb0f6945c601e80f7016d45be07e80b88dfb1c4c3bc46f98dfa1d9437c516d8e4a13fc35a516b807a03d405c5169844a05da8b3c3a70419226645a889881e7072407980b4a2cb1c9c35a51638dba05641ad4841908222e44185161908222e43f1515f82da05a4106515d8bf600e42808422a2b713b4083812ca2b31b740ac8514a2af1fa43e4c89b0f91455637686ef0ef1454e04880b4a2a3106c324809d08ed453e088810f041945362dc867309513f4e1568fd2884f105c21347519fe60ab47ea474f8e9e1d8c3a847f79fda0ab47e647b38f661fda41fc7f510f220fa8a5c2ad20a94526465889c907722e442047a98f5220ea426c8a5109921860a7820c8f5b1eb443048938c0e450a3d5c7ab1125202e3d6880a907b1eac41e4809908622d442f47f18fe222ec404514791761fc28a2c6032287105c2145141882e181421647ef91721fba89fc0ed227b22043e0c8a50f8144ee0a98157004944e60aa8151004944de0a58149004944d606280eaa267195c054849283e307c40f5870507421ccc898c819119622f2897c3e90801038e05280e285b3091416c829a94af297c52d852514ad44b60fc81ff03b944ae89590a70916424a895c48508fe426a894c48b216d449e27d84e3215544963b48763031e0ed2891c06300ce0832890c0490859447e26e84ef1f69447688e911f005200b4756511fa23a39040198e28a23b00ac01880371c55) (ReplayFast.packedGroup 6 0x62c0eb50e59e962294872848b22154d1e08e811904194d1632a8b10a6874d0c2c2858915014d0e5728587151d4d062c285870afe2d6a99fc18f07ae075a99ec7830e0615e4947533b87e6063c1065339831e0eda99bc2290702475299ac26305b5488e111882324454bfe0a392fea6670ef4998c291249d4cbe1d09329225d4cb61118291077a1c2c0c4922326570e84994c81b104946668cc82c8a39f0f6c8e753278446488a992c18f23ad4c8e2cf822b23994c868cb882308054c7e38592eea63b084c3bf80a725954afe3b092bea313084c3e187d523114c6e063821325374a6c89ed13d01d14b0e96180e8a63300f405a531780aa098298ac64705414c4e10b929aa6231c0c399530f807e01fa986c0c523be22ea985c1590a2d4c260a78516a60f16049184bab818e03145d541f1852207c28c5c78123154c1620e841b0ac14bbe14891b125de0e82981c29123614c060c781daa5ff1b2c1a252fd8332159297dc77f0426194c05291768f731ee442c52f9832a083297bd1d101d54bd6382870318294bce3eb81b0a5e31f5440f52ef90361ffa976c255110949460c1870524a206c2918c65324614bae3eb8730a5d3117425452e78ede1d32972c03f230a0092971c043084d4b861e492d2a5bf187c22352dd829a05da96dc1910b360772929c29f0536192492952d9a33e22ea0d6c12503594b5e13e840aa5ab20842a652d3a25e4b460d892cf8faa20aa966c0c701d14b2e32892a0a5931a8c36f485183062142963c7fd0d014a4e0c5818d004921461e392928f8b1f1442852c58d3a47621a7c20d069e0b6a961c7c10fb14b064368854a57f227434052bd871a46d295dc7a30b85473e0c791cea54f1984062887b1102465c3e0888d23624a9c07452b98eca1dac3a652b78f060f2c94552b58f060f0492d52b390a6126a958c6d50ef14abe22f92ad8cc6126a955c6a30ef14aa633182c8a54f0abc34052a58f561f92951c7110b321d32950c0c50cc245da94fc183077e06c2920c3cd24814a7606280e8a53716243c083eca5330f349335297851e46c294ac18325271c141d048618b6e2182948c783251f44bc399928d91162092945c21f0152496a944c13702620092943c29107414a1603980eaa507088c8bf528184460eec8bf527f8cc2496293ec0a524ed49ee0248426a4b31e3492c527983d6496a41cc24d0fda20e293bc0c5052203a48d89275a32e1eea939c20702e549c6385845f0a9949be066849ca4db084c05280c50cc21dfc935c65322ed49a62c49192a4cf08542c4917ea4cb1c742b35193842e029490a9193110207ac3e080e8a4c705341ad5261818e12742298682a4bf031492d525d808a02da92dd12f245203a292cd23324af22a434052558ca21dfc2c881850e06117c39992390a99494e0cd8564a4a31ccc3ebc7d7118d493e0c4870b074149360d891bb01d1492e0fd820702e949260a6835ca48f0a3c16452458f02161432b918ba3160fb28c4d1890361490e914912ea4831e0c897523f8322159291ec623088d48ee0c2857d0e06153291cc8211189464e10b9192a4631dfc9189214a40b1c1445d8661052222748cb8819240a0b220f8c7050e6607c445e9237a32e0b2291ac19b0e3a1592342c125035d19fe34287550cfd48ce10a922ea46321f4440888b111a48b2917c78d225d48b6399922b8eb21a02914c7c31055489e89782bf244b1fec41452238f1e44ba8c9d215232606c28bfc78f225e45fc1f65221911a1a0a90fc183036148763888564a437197c218849ca4331d4c89748a9905a22a290bc0af0caa0afa902c1eb074147ee1f691f99106229a8efd17501d5474642987baa37f198c16551bd836203b48ddc7c10fa546ae3d68834a3531c0c2a5519fa35a1cca8cac20702f5462e399888b10f944fe11080a9227e0fb28c2c05d00be08328bec7af0fb945de074868122eb1f14454482f8e0620ba8b6c0c701d5232e12491de9193085c8ca48c1a41247e245fc02b233d22ee3bf91aa917317d48b648b78bfa459245ac3e922f9038e10980e2915f16d490248a5890a46fa451c48b2379226e3879176911f09148fd488587de474243cc3e9235121be20791ba905f16b48c245bd847a45d2079c03d01e50bce20d918a84830904179440387d2100a164c3ef059111ae209846a8993087c89a43ed8b5616f21a3c3ed068d098611f826084bb08fc12e425f847e097a12dc23f04b50b2e1f782ca858b0fbc16244678826119a1a4c3ed06910e761f5839c858f0fbc163424d847a093217cc24105f10bd612082f487ff0fa41ff43fd87d20ff21fdc3e907f5108e2078422887310542644411882210e2263c415098d133620a84cc8a9b16b42a6449b8b62126a3dcc82f0f7120b6417882c900b20bc40247c5905e1f120fac88503e91f5644287d4909f22144274857910a215a410c88510dd1f0e44287c2800f208400347ed90421fb2407c821101d1ebe43c87ae90ef21e443b486390f2218a045c8a50115223645288a29003229440047fb914a1fea433c8b710cd222e46088be90db2304436484b9182212a40dc8c110351fe646087f88ec3232c3b047b191961ec2435c8cb10d5214e46588529033232c40c481191962042444c89b115d21d644d8874902f226c40b4873916a21ca421c8b51085205645d88148fbf)) (q (ReplayFast.packedGroup 6 0x2e29eccd890626351401d8d5509d209343f588370846354405d848703aa35223dbce150f6e03f467c47b7954e4fc40708d01007637646c4824d0fd61fa434587b711124f649fa93f927ca13ac07a8ce6a7cb2a9c01d80e1049a1fac3db93d90d164f929efc10327bd4f9601d80f51b120fcc1fa8ce719ea041c34f812d27ca0c129fccd890a0203d467381070d2604ac35983f507e24fde1b3836917a54fd6553803b01c209343f587b727b2348c1448cc6a7e3340401d8e151b1203f468e8cf91a164fbc1868d2aa7d718649f44d019c2a37646c48de91a22378469e80371a024fac9f7c24d0d2613b408387e30fd61fa442d868b111210e4095852d0d654fae0708037154e37c41868db9049a1fac3db93d901ea336a9ecc05502c201d29d6c4ed22cb1a4c8b24e159bb24eec2ef83111c2a34446e493ed27b1385601d8e15275a22ca70ac31127760c646c493eb1c2a4fbc9f882891ba54fce1b2836915214fc634888b7051238729f7c2891c414fb61f983f72799385627a8e14a7d70c2c9dd85d10bb20c649f54e1589ba38529f5c7690ee61bdc1258aa704aa0a349f4c68d0c6d376622a8dd8a7cf003400a938aa7cb067c9f1c00d00364f8607e80b6a7b703dc67a4dd99a2237642de80371a7a4e6418893da9bb334441fb83f10fd61fa43f2868b11121eac9f08cdb1bb219dc9f14dd99bda36246f08aa70c1e0fcc1fa862b1bb237c418c869f1a7a0c1401b801b002a041c01e80f500fe0574093819f26314f8e07a82e8a7c337b4553860f00de1f943d587e9111234449f0862b0cee4e3e07e938ea7c3189c1258aa704aa37646f8830d051937666c48de10dca1a4c6dc83070616372469e84ed116d00a66ec802f005234426ecccdb006a331a68ccd0527aa3462671ccdb08a63762553caa704f2338a151c5df05454f7e08383f307ea3624182869f1c294f4608281071aba36246b74083810602146cf93d51bb9338e553826f19c5337e225845919bd4ed614e93b50535338e9e88ce3154d4f761528da6a7b7367c1528dc8a7b30a946cf53bb87e60fd4952c113060937e6952862a99c7338c6f4827719da4eec2268df8a79b02441514ce3a7b24f6c671827719e1338e9ee93cd04ee338a9e6d3d504ee4f329eec45d0ede0fcc3bb83f507ee4f742eb864b04da004c14d53dd87e60fdc154829d04ee334a9edd3d904ee33329ecd3bb08a611646ec53d78fda16f29eac3f307ee4f4e324809d05454f46553842507ee0fd42e6826d279f002421353cd8552334a9e5c02d0b794f2657193c3a7862f829e3c3890df54f162eb8476a7870d8c1b38c2ca77f04149df920f117d4efe2f793bea78316c406681f493cb27941b289e8a72b04149ca53bf8d2a4e829dec7af0fd54eee1fa83f72773188c035826ca76f00dc0b09394a76b175c009826ca76701fc9d8c013016d4ebe07e82e8907300ec2ff883908454eb63f6824ca7574b3c0d74d938c0607826c8c49f22a1360e2a791809aaf01842234469811218fc2344aa7954e355c6c98d83055236429d4c1d507c94e9e0b2812aa74b07541f983f127471d141f253a18dc613e43594d33833e34ca9cfc7e911121ac29cecb7306ce2a529c3c7c301d5364e5538d5727324e1a6c7c69d0d89362e30184249b130fcc1fa8d87823e1aa41824d338e420f925ebcc5106ce2f5a680c3f707e2334634682e8954f0a0468093991b0609f46c483f30ed20fd43b983f11b1e2a9c6998329062a0c8c6c986f51b0e362c37291f3072e2f2c09c8bff06c647ba553cd012732360c13e8d8904120fcc0fe83f507e2048c9ce939f062e0c946c38d8b072e09fc668817302c22a9c1b283cb23de1afc561539f8246363c68093991b0609f46c4820907e61da40fe877307ee364c37a86e504fe33440b9816115460a44560539d84fe048c68093991b0609f46c4820907e607f41fb83f119a205cc0b0939b956a0a4454a539987e60fdc9cb4d0184fa3624104876903fa1dcc1f8939b06460c946998d931a020a046c786f50dca09fc668817302c22b4a680cd010502363a680cd0127360c8c6998031064a364c1878d8704fa36242f784f927314e6e6808d8b056e36429ccc695020a4e6417b880d100e1a2c455812b06d21aca9ccc36506c604ac90786b2a72f024414d53958256455c2de53938c0a10aa9c8c0370256455c126538f87ee0fc4174538d8c32111a9c5c0ff00fd4e263b487730ded4e1e6c882b51a014e1634a86b2a707180c21553818d3a47829bfc6610d014df61f587050ec14dee3c6925b843e496a9bcc223044228d2955c6a725554dde3828732a6eb029c10981b0a6e7181489053718462053c2e187650a2d4dbe3d387c702554ab606692aca6db053c0ba47b58f6a09329b5c19b0e3a158a9b4c79b0ded033e06780d100494d9e3cd9362a45348a42014181814606040d8439f83061c141cf53658f0215bc1f653638456170a9b0c22125990d1e3658147068d4a561e7829125294d7e2c481b0a6bb1644928535b96262b04928c3c724a14d6689c802505fa0d6a9abc65f0d0145ee048824722f546768ce8cbd0cae32029aad35521621b9c88d53558dc61bac8595353a6a62c2c2948af8a6a714ac2a08cb2a6a314ec2978af4a69314f49a4534f8ca61cda9a6c1590a314d2e381918aa69314ec2918afca217) (ReplayFast.packedGroup 6 0x4140d09395049a05743f5868b025a11640cf872719a506869cc8d951b4e06840d18d9884b30fcc1f887eb0fd21a2c444812d1a661ad20d1d399050e369a0d0c1050bfe00ec12687eb0d160a24095816119a5042608484551b620fdc1f8868d275d04260d085ff0076103c553823f03460414084860f272a09340ae87e30fd61fa4403868b106e2224096842308b2067c10882590d2a1ad435987df05f216443be863d24a1096667a93db276504260d081a304b238840d08aa702120ce41438dc684b317fc01d824d0d2a04143f587e90d16222409585410d65068e1548d5083432a9c1548db302120ce418e8dc482130fcc1fa83f717920a445ba4059800e182c02c8dab1b9234ec687803b0bfe041412687eb0d1620dc6ea810910de04b423e819f1b9e024c9f0803d08ae335a084c4f71a7501660038059010f0acc6934059800e182c02c808681170ce41b54087856637b202cc32b010e0a9402c4087811613dc043408b8bfe00ec04382a5049a04142078aa7047e0f9c1fa83f707e21f8c3f5868b106e04b409584230346068408483bf17a62e3c1a082ef04b2095c3ef87a70c72118406493ed011633143ec410987e60e242a08c10810f4e641528d3680b34e646ca400799fa001c6b093991ab20ab46bd40078c1635940848d5f1aba33f459283f307e20c6c18e8d2f1afe041401c869500b222c4345812d033e001c1f240598bf60fcc1f886b50e420f940ea8d73117235ea003cd7f0d2a17ec01c81050776103c67e8cc3154e1dbc3b483e70e421ad49cc88ab116222cc6ac88070d160bdc17c812d0256050c1cc8211000e1ec43e781b10ad21d1a003c23f010e01640034b2586360c7469785011afd042667e810919ce35745538339164a13d46bf4b25964a13746b74bc78b9e177c3624b259af61dbc3b48203022a1a7426c8b251ae615949ea8d59178e0c9c3a64bc787e60fd41938d610e560e5c5e64b258d3a045426c8d7b03a2153c6b5832708fa35841f983f507e22c945e783bf178d339e1b08d2f0a0213f46bf8d7319ce1d141954ce786c20fcc1f893a90655042608485f71af51ede8d282f682133574553833919fa0fcc1fa83f10f6e34bc084815d17a62f241b48be919ce0c9c35f8d6107822faa673cd5d154e0ce402283611afe0cb434a86b3039e22ac09f880702060bda084caa7067233f46618ce70216042407e83e707ea0fdc1f88b7517a62884062821f2585339e6978cfd01fa2a9c19c83f307ea0fdc1f88ce71afe1a5417b880711561ad45ba8a2117a62f24062821f2569339e1f983f507e22f4c5568bc9064e04e46b083bf164d1ede6ae8aa706720d8467e8123020a00e43db8d6f01fa059409587c70f92201c41a82f708461a446bd848708fa35cc6b5854f09b24f640ea832a901b09742e482f68f6f00e40828aa706721a5c17b880d0d1604b4095819f02ba0584666872781ee4eca305c3f307ea1edc3058cfd0e4e35fc34f830510c7003400d916e8e4f1edc3058d7b0f6e36243058d6f0d26340467e8d6509d21c9c9dd8d2f07e60fd4182800d0206006c43186b50e420fc49d688b919cd218e01c84e911621a2c096819f01791c9e6bd85df27da356439393d110c51c9e2ef93ed1ab21c9c431cd2f06220ab46b047278bbe36246b784e90d26218c45886b50e421c9a431c69310c51c9e1f983f10e4e1c94673cd61275235ca431c4eb10c620dc265915d0a8a11f48c08d6a915b22ac358460b9b860c546808d89154e08fc187830919ce22b46dc8d391b82342c6da840f0a021a4c0839399275a366445588b10c7a216c3ef88370872182c309915d0a0636f423e8441093e36fa456cce7061e370c18a8d011b122a9c11f88ad1a22378469e8dc92732105434993ad1b3e22ac31e87df0c1e0a046f448ad954e08fc20788ad1a8a33e469d869309d24e643938d370d6a18f445587df0502183c6a648ad915a34746d293990502369c1568dd29b4b041c28080391a1e4eb4458868b274d34761408e0c915b2a9c11f860f0dca22b43498d1d1ba24e641568da4915b140420786b3115622c445687df106e1eac8ae864d0c55339e18b87b719ce0a04710845904fe33d26e1c3171c4a0c546808d8907e61da43b983f10d5a370c6a88e1100721404083869304fa37141878dd505021bd470e86e523b61acc907812c9b871ab410483f30ed207f43b983f1062a0c3c1848d3d1b9236e4140827f1bd21bd466d81730dca05848f74d018f6e34042f785fb1bd20a046b24d018f6e339c2f88d011afe0a047104d018bee0c5c6bd4ce79aca0c5c6f847b78f6e17fc2fc8dec916f13849d347b79b120fcc1fa8dd91c2a340401d87b7116e347467c810709d6339c695869f061a0c14685800d002a09343f5868b025605740b0807f198d339e6808e151bb21edc45b8cf91b124f7c68e48b79b1222dc6738e0d1b864f7e01d93ee9b87362470684eb020e00ec1f983f51c421a7c18683051b86003400a824d0fd61a2c095815d02c201fc6764ce789ee00ec6c4828727be09343f5868b0176067c8ad812f1b8205740b08ce7007a01fc9fac01301714f7e01d93df049a1fac345812d27e3067c05d53b3807a4eca9ecc00d003602da45bcd891a8a00ec9ec8d3b049a1fa444493f11aaa13a434988b71aa14fc61f983f50d3e0c149f2c01b001a))) (q (q (ReplayFast.packedGroup 6 0x2bb2a0bd0b11d02116484d5407811e501aa0ac04300fd403e8018edb08fe403aa09c05f0a315046635865318dd503e3298c2ea81350245878cab0a6632eaa06c19b07713fee7fd900f200611ec80b540ba7fa4d8c05d5409a8122c242988af2a81314fc29c8ca4a6a314f49a853b180124ec27f2cfe31fca394aa03c1bd01695016a028e5708923962a02c45108ae3fe29ebc00b27ad3f962268fe4a8071d9c3b886c10c661bd2a00c02b1cad4ffe1d382a0a7fb075405d53fb88a61164870500b84c60d727ffc26306f53fee8058fff09023fea805c47d090e402a9fcc06117a54fbe0c783b4a7db2204446867a9e4b3c9423e8f209da73b4c7fd84851d9d3b4e245847d1da54f7e23f8f2ca7b7024405c53d7802601fa887d0fd221e11fc7b153d1876e4ce40cb80bca78300f405c53b7858220329d6c06108894ea60c58120a10b1e0c8424db5807236d29a5c56f26954e5601b9394a69f1dfc9a7535f842e4d7a902c3c52409497e10f925ea4f3088493c4e218ae238826ccc0351b311bf61f986fc99c70fbc9e04cdf99be338a957c0cd255d49c60c49270a74f087c94e5269879e49a28bfc22122fd4aee0aa92baa74b0f24919437b829a0dea1f3c03b07cd0e7e1e3839ea66f0f7499b5241842a490296dc22b25b5228e118918e881f103c45151498f2e45229d1c18f07714e862a78478a6171b74985534d8c2a185c3bc53238d920d1207dc01b001a03ec0e580b6a5f301a422152e183fe07e40ec52d58c361112969c7770ee216dc0ab85172587019410652bb84d20d7295ad2a9195214dc58652a98a5e14f457b40d1844e03441064909848a106431180be920f241c48485e8a193085410f821b13c142ee85d848708fa432285dd0bb090242da94fc649013a167423c52618cbe031c41588290f86215c446926101d54a3e33585e8a4f3031489e9214a47b085c3c792e0916b1e3c45a52218ca61dfc340520f818e197c24e51ef846e4aea8edc09b0aae11e28d2c091054146663b3876d0e8d45763c886f28b6b16d497c515b8e260bec1ec83b503fe0d5a842c5790e064c4499e88c503c64b52730c2290815396e1c581769c43061410b81b09c2b085494f4e0d86ca0d8c5854de58d2a0bda6ecc56f15c937461bc81769b9f041c9c84dc7839e47aa68ecd1d16a9371604882cd0535370e07e91ea9b83073c92e4dbf806e093245bc107116d36f627686b29b6b13ac6cc4db181220a7a6d5c2df22a5181e174827505b510b6303842c8f731ee424d4da7859a09b225ac4b505ce12ca6d2c5cf0541366623f84229b2b0f8c3a44d73801635be2e791429ad7222c3974d618256483c35a4d5f86b60d7417f8d5d84d617a26a6c0cd255116ce6a682e70b6535560668663233116ce2dc85b3096935362d985b90965352669d84029a8b1e341fe4d3ba44220a269cc11509a934de03084429a671e542cf93629a5f164405382130efe0f3493c92d29a3b2d6c2b78b529a1f1c740cd83b69a031e0c381928e99f301ac91e4cf587b2475a673c7990df51bf63c986fc86f70dec1ae4cd38bde4e82662c05b04bd330e1538e7097a718642224bcd87460a825e4c7110abd1fc656c853f18d110de3248478847b0124021804f009a1814301823d09c21fc421b4b258b4206442d449938b4216a4459c1910acd1fc63f884df1f851fc615a84df1ee910de26f8ec4847b1fc411e845b086d2036307805504bd17ae042863b101910de7258e41056a38a211ec5cf0bd61734013800b0012041c4598693164a08f472f8e2b086e216c4558bc8886f105421c84cb0a06151422384791cb2396c30680850c7612144c9843722f908f63498107082a08f45e68e3d17a610e426585030a8a111c23c8e351c6e183431d85470b9638e444487c90d6a456c390819f0b4d2f365e68bd3a7ae21925e6c2b50d26041c21c8503088e141474e4b258bd61a4c59288b127412c960838b2497931a4c9d04b258d1622fa459c5eb004e22cc71f81071dba09343f5868b02c604aa459c1071166407475593b721662c94842901d060e0ac486d4b25804e058c9ca48b388b60ad4730480d890a119a3f8c5cd004e00243f88fbf1ee20ad476047f18fe2111c2818b2511663a9c406911a964b3d8471d880d82c62032459c8b302c60ad472e48b3901a0ad480d480d820e1a4c21c88650f9a04aa3f8c7f11e86401c15a91028fe311447538e5d056a38ea3efc76b0eca1f6636187488f631b749a647278b9e173424f84450b8b004c23b446187b64c8a1f3c033005a38ca043c087064e343a0d0c69d0213153c8f040598bfe00ec1264007800e016408481a084bb17f434a824d05ee201c3f1425984b21f8c12685c70b8a0bdc3f8825c84b31fbc403880c834334443058dad1a7a041423081a107ce096418e8df084b300dc2fe8258834334f41f983f109f213cc0d08df088c334f41f983f10d2a37c423084f3034306846f244618d2a37c418e83e79a7a2a9c10481fd07ea36e40bb833908c1042602c80070c162a9c10481fd07ea04246848cf907ce342c19c817709ee11860b28aac87cf13dc1f3831d1a550f9e3058d09020a17fc01d869504b309641264399a4820be63d8882282130424277810909ee35249d284f51aa90bbe10a92d2834703f405d41a183aa4e8a084d3990bfe00ec0848d951a6e) (ReplayFast.packedGroup 6 0x536619587450661534e2fb817ca98b399c1548e52a967410c1548fe2a91f09446cac6c30c111dd6a7994b2860703fc1818d950d7e1dd41f18227070e04e48f380fd03ad0c0e3b3877106060e24a7d4d3b8f1a34ec919430385ce0c0c25982df05ce0c0c3ba838700fa08b43b68767298a523c3a68747064a0c9c14694d302e5523e11694d9291e1664a8b949f01fa43940bd8179027653baa8bc76d0ece0f643a487cb02f20c6467a43038eda1d9ca8b807d070e0c0c3a687472a370c9c0bc54c183060bba181c2df095a0c0ca4f9517070e01f411680d301fa1284252951b298210743b685a30f96159aa8dc09f0332168aa60c38729815466121824f004953063b685a302f204cc09d95190f9605ec2b394c1226d54663bb88610aa65182a8ac13b02f10c0e33583d92a2a1f64a5b801f0605545e2569504aa2b1db43b383d91a1e168c3a6477581e21dd25e8c36717a1544e1ec83b6965342c415a8fe694f729ec59454cf8caa53d2400c81d10023532a59d4cf2965544679582b51fe541467969051054e3fd2a87c3c317ed54369a384d494f70da453d550b801e007405e47758eea5412a84c2911a99541e31486828eeb0b9c16f87670ee208d42569493299216643ba8e0d28962bf2706c7710c3651eca654bef9c1a2fbc1b48aae8eeb1ddc3ba94229f6b3ed42748fa4aa0b4d44a548af10a6a2c2aa81c78d080554061b28369155147e68fc867e97db2fb41b18b08a9ff11347a1430387b252441818249251d0c0e1ec8303292153f6a549351159d06b610881ac9f17058c7c554fb8d7e1bdaa7cc78d0cfa53de454922e9abf0dc4a458d5e9abb0dc4a458159286251dc6ae5491a40252448eb54f58f1a1a02a79d4cf04360854544454b8e0606142be854a96532ca41b18a8c97df38345f754f1a9e20f041e68b2ea9e32dbc1df8c1e97eb2c4c1b18bf4a9b71dc4a6d54ef83fe081c04f9136a1cb190425084729e97164452348a59e964394452848d091243a2a76c05b04c11a162c78684a9d719449bb54e983f2170aa73c59b247d2ea606380c5175153962c8857b0b1a328aa71c21b04222802a70c88b0e59537e08f84d8a9bb16643a354d3829a534aa56c13923b950e617d94ad0769289602d9438943f00f403f49e5944a27941b48367143d289651e89f906c62892a6dc4a5261152a62a094a8a8c31db43b8946094f729fc1b28a7aa9b317742f1867487ff1e241ff54d7822a04faa6ac47f1f51311e2b88c4697e72ac41b28ad097af2fcc5eb54d380ce52baa68c6511859533e1118217043a29faa66d2bb26b15066a0c845508b63a0aa0cd0bd08ae3a2257ecafd0a56150429b8c9a95fb506457a851d15f952263009488a997186c22054c9846a170aa61c5cd2985531e00b8013001209a489c806ca6a7518c56f5349a6924d4aa39d47928e552ce5678211166d52c6a588529296553163bb876d0eea1d9c9a694892987173c33a54c18bce474a60ac18503063052a5fc5910afa31eaa47c5db291d52be3bb876d0eea1d9ca5754bd811e02341065465809202d28b3c7770eea527ca329166a977019422254b987ca0caaa5bc643053d52d604c820ca967147461f54b1988a14d461c54af8c3a09b2a41c30f0771063633386690ee20e1ca41418b844a04e41c391e303b601ec03c818b031a00941218249065552b60ff835aa957002400980bca95314f429b8ca6a94f011405e94a5803604faa51c247049225fca06895aa943004c222549f8c860a72a4ec05f02b5526e0239152a7df0f5c18193eea933215c4155497802e1112a4ac38702f1524e2ec85df0ce9338e0c18ce2a923065c14f47d78b1e1f5aa47c5e10ce952360c783d705f60ed2a45c24504920d626cac76d0ece36529bed37d0e0a0f1c45e8730a913185431b528f8cde4a3aa43c30307694f7e86693df217d3ede7db84dd1f5152161c486b926d1520e98493ad11450bfe1b8826305fd5206131837d286151fe022813e85ff0bfc1ac547d8ece1dc41c486b90de951ee28a851102ae1112a3cc41d08321442a3bc2ff06b551d6803844d200151ce89d8516a8e314d461d546f8726339a70ac0af1c2951b60c881d8a8d71abc398546981be0832a33c2171401512e28b944b0a21519604a829ea8c715046415271a4e24b0696092aea8c3159c0ff8518a8bf1c0c0c287d78e621f5c0d747db90361f6aa2ec705073950f63be86af2879516e2c5945988421252a01c3892805515e2ce923ea8ab0e8c14e54538f86207aa28c2fb22c5513e0ac835ea407480c1f6544d8a8214dc6554bf386d20d8c5f9544b82a6136279bc4210b1a3cdaa21c0af0b0e510aa24c1ff06bd511e0a19322a88b0bac9915443842e487e1e1921e90f321e494693108f6b11642298ff880eb1ed403a54418a4e3262a1fc03b084550f62c58736a877113c8704f17a2563c74789847d1e2d50e63098410a86f11f443754358336064c26c5433807600cc79d543182b20d72a17c01500fd50b683190570896416aa15cf5f1e76112c7a254299d4e43e42269102998b184c6625427a21a3d7c23f90f8a84b08541e6887890db21b44125423a68e1362979c18525e64c42a10d41f1d3a112474b541f88ae114487041b587460cc20d9c1b303c606d23ecc76d0ece1f62a0ec3a307c9506e6558c3d06ca2f9aa0cc5290a6a)) (q (ReplayFast.packedGroup 6 0x2a9c1408de90c1e2dc46d6827d1b720ce413f8cdb00aa09843f9880b05e20e5c6e483251bca37c2041caa7050237a43078b711b5a09f46dc833904fe336c02a82610fea2a4411f8d110052020c4a582f10f5e104c6ee829127aa367a178caa7050237a43078b711b5a09f46dc833904fe336c02a82610fde22443f9888915220bc40828d3d065237c437285ef0d624814315494b9a22020c13f8029154e0a046f4860f16e236b413e8db90672336c02a82610fea08fc1f9876907ea1dcc4a587af020a34f41948df10dea1b945e54b719bc209f46dc4a9184fa2a9c1fa83f707e236e45b88de11b5a0ce45b983bd1b9209fc1918cdb1b7208240fe83f507ee34f40b981611521378655383f307ea361c3058317062a37840418df11a7a105408384ed00624dbc13f8cdaa6df08fc02a816126dd2dc66dc8aa704120fcc0fe83f507ee0fc45b88b7d06720d8c6d68a93062a09fc0b953f9893e4fe2af8c0f5143d3ede7db84f709c243baaf7c21b043e27d236ac6bf0da957b659f8c6f0b1231a2af5c09322d557a6048916aabcf0244af2c1cf2bc703f492e44cb820e13b434984ca9ecf00ec01c8f66abc30644115859b03b5577e3688510ab8b0e14ae255dd864e0c740bb419583320652ad5c03d2b55576e0a7822502e94bae975872eabb3458ca6f9158abaf16bc5a055d583361c741da55d3872208bc20552eb918e20b48974685879a1a125f6cbed1895179e2ea85e70d891a162c792eb0d09574630086c4ab9f181421255cdab361a7434c82090a2906560ca8024a8f70e2c0bc46d58f220e2c37b44cf899e1b54a3d5297a32e4a5aae5c651252157261038518ab8f08042b3526583364992ae2c3df0815570e38a87190bd157060078021027d529600594a4ab7f0b9c05d4a4f85ce293aadec5b10b56323aaddc047016921a623281a7108a21d42ca463f8fda21a2044c5b10b5a022431f846aab4b118cad28592ab731e64adbc6d10de556d600a813eab670acc6e555b1a2c211aaad7c093017111962d885ad08c956b60e8925c8b2716b42d58592898f16b42d78693098d56ae0498024a3570a2c6dd486f8b5a16bc2748693235621ba2c9c7250b2546ae8d584c688c716c42d6863b08c511960428464ab53069c2ca55a788ca569641d8870ab47045401251738aa6136426a86d5261101de03b9172aacb0334ab255a18d6e1af4947547587ea1b4c3bc4437813a10da891c06b2b454156007801d0171414e891826c9cd7414c82a84531cd51ed6ad087b528e9568e3118444ab43397472b844b1cb14c561d493149f773eec7d4847b1f65567e35286a10ef1567662b843118c944c689883a0ab371a6c34c8778ab33084c1e780a50361565e38185750e59565610f9593879644baac8c135027a0362ac7c21f077a44ba8dfc0cd237d460e36786cd0bd145d63c684c922ea460aac6c79d070a561a914c21f24510dfe0a682310da6482c1bf817706324da2ac5c37f249156262b488b4a45348a4075558787ba3982ac2c46f0951560e2858069088d56063688516a6730f5c99c557f8882532cabec61f0ef155ee9a68636aaf31e6c2e15577848a0b6aabad1cb05b518c613a8630aae7087ca98541fa83e330aab8c065088555be3309506aadb087c8975261843e1e34930912eaad7198416587fd2a0d55a633086810ffa0b2aa83c7852a0d559e1489256aacb198c9568dcf0595558e91480e8aac305340b95157806e09348ab8126aabf1a74269555d8bb218daa4bc5dd292d556e28e89bcaab3197ca985243a48603b2aabc0c726f55556382932eaaa71a7c182555184260f3c05292f2aa9f0134213554d8c8a11caaa5c3df2a930e048da463184ee05ca316c6310c5a02fa997c3bd05221e3433095490592079c0f5932eaa931ffc8cb881b10460e840f1922ea4af35349568dcf90ae200a097c78d24ae0ff2094c5ff09d6373a000c12f000204a2aa3c107020a41d2aa1c78b0f02314a2fbc5ff0bed54960e89524aa271c4ca8954e38432538aa3bc6d728ed0bfe36b82fea9031b4ca40544786ce511a937c66324dd4fbe38b93eea8af1c44a2b54318dba50c2992c3db26491ee62d887b8869f0fdc1a7541380c2504a96ac4a525a9414615a8fc89f9b54cc8284ef59dea0ad41578fcc9deb3bd41548eceaa67550ca9955458c8211ca831d01920c63d7aaa1c2b7055a0acc7645533aa663b341548ef2aa670ad4a99520980c24b52605cc0b07862d22460c8c1241213dc26e8fb8a8835104652483390e620caaa0cb81171e0efc58d553f98460f2459f553d842a53d2a20d44115e654ee28d8afaa88314cca2051fb8f1647ec34054f5a9ea540a9f6c78b27da0fb2a9ccfe705524112a9bc2b11df954d67f48f1d054e411aa99c2af056e3f2a716ce2d055e0ad47285531a9ea48baa97ce35089638eaa7ac8a929e954b627084f3222554ae11983df23a9404e26e9012aa5317cc88d45f78bee17c480c55278be617e42ff90f8aa4b0114a6b551d8d261ad2a60c5290a6a26c2969c3bf2981383622092d51c1a54742a992d29c5b38b41548e2a95570d945555063854e418a661ce3d1986397aa91c7670ee253eaa90d00320ae0a9485f551fa26e05ea88bd11721fa137c877511789ba13d488b551da5aa383400a84d8a9bf1aa4a6f5517806e3922a79c5f90499) (q (ReplayFast.packedGroup 6 0x396072891b260a2604219965b1276105c20c841d12e215e44bc840d13121dfc3308651222e1ab433e842128751036072891b12f225c49828981095625d422f840c8867106c20e87052cb903960728435098610cc25789888987261410b878112e21644b2d893b083610744ba83ed10f621f442987d111164abc956898124ca2574a5a84852cbd10d60728985042e1e044b88591033e1c8400f84170022106c20e88e1016e22941f685a510fa49943e8966912b910ce0728985042e1e044b88591033e1c84b2d893b082e106420d841d0cc219448d393ed10fa222cb2f895d24ca1694880844b21e903964b8965b1276106c20e80e5078e2574932843312ea12ac4c4931d095a2382219c98112e21644b2d893b08be4b0441740e592e210cc4c4965b127612ac4ba80cd12e216440cf801f082e004420c841b083a12c447080b70426029cb36845f130249944ae89792cd210843e98f310f8211440724433acb624ec98e88e1086612b44ba4433acb624ec32886610efe164420d841d24aa2604932895d1eae23144618857111a49bc227867a881b25c44ba84170832106c20e842121ba10c44be85370a26053c47f40ab8b3259ba051c8d1081a105c20c841b083a59ec2cc89791302108422f90dd21d2438c79984350866193432784c3098a02ac051917cacb70b7cb2d567d92f214bc4c2567b882e106c4528970acf308848fd4e21a37638829bbc65326ed59de0fb840aaceb194ca9a567384520f848ea5671870a46d2b37c41b083a2f22b36c4170832106c79f84491e6559ae4708971003e105c008841b0b3e166448d80b7130225e4053845f08423ccab34c0a72969599e17d832cacb70b84b2d84b6a60b166c982566588321074b31c14f0a2559861189578a8f31b44a3c565f878e4ddab2dc6732cb559764ae870324ca2602b2dc41908360374254504d83fe07e40ed5017883a14bc29b85350a3a24344ec9613138d3fc67e990d5209a0aa47f84fd3acb63f4c80b565b854a0acc830565985225952982c1912609595eb298417083622944cb5655a6c249d46a6565381fa594600f80110171593e3cf9362ac9b14fc293964d137a1b444d85645883210740a181452c895936293964ba8f226c28a6c0dd2299592628989b0ac8f11fc4cb564592a61ec44d8564385c20a7ab20c6a509a558fe93d954f03b158f60da8334a01f089499d4ed39da6403aa36c22528d958ee2c78b44ac7314ec2978c3ea8e351c46264e5b829e396ab1bc7790ab2580ab1ac6c10df158ce30f86dd1aad58c61bc91fcac5f085c2b89202ac5b0f049bb562b8b12085c8c556298c3e1b446ab4467892e119a904c669241151a6a5e9468ac4f0f2450646ab8ec61aaab12c7910df5588e2998cb0ac431a7426c561f812a025c32555278ee21d9c37d45f7aa4e17dc80185ed20011af635b86bd0bd158760a98514ac373eac2788fa4ac3313dc27a8fc2ac2f0ca437c56159f4e13e487d4fe79fce1b8c7f54ac983ca2b2211ec427047a1092b09c14f2c231b4428a51ad8caa161c8fd467d8e5a46b433e544f8dba513ab07c22f2ac15836311827522c609b2b05c49f25f15826009800b2715581e24f9122ac0b0274324829eac07567c26c5601812e128c23a55ff8b9e4fa2afec5d90ba218daafdc60127d157e62aa954cabef155c0dd85a28e4f1c9c24f91430012002c9e28444abeb127c22255f38d3a574e2a784d8ab171b4cac555a3818e02940745243843e0f240529242aaef084c05392a0a9eb0efc91954eb86c653d2a5ac183078e06c2979c57d25e5521e3ce95d2a88b09f41975423851205ea958c5b725614f562c2918aa5574aac182536f815e0bba97bcb130b222a3293ecbd7161d03b601f95a281cf039c0f380eca4f307fc1da51f98f0606142be82ee9143031c97b920e83cb228417189ef03ca2a0c05282dd153647e457892790b0e2b628fcc2dd15360b8c4f781e5150602948fc8af504260e3c8da8dad253a2ae43e183d5114e22ec57b51f995b20b8c4f782e515e607945418785014a084c32a92a105ba2a6a8d9c717290d421638991b29eaf1dfca754ef5815e195c15f4df1a3f248520f2c2dd03c937b60ff81d691430b9457941e595b22a6c6f68af705c60b944f78af30152194c3bf920526fe4b2c55c88a1113a0794110818f07a6204c8cb8af1236246d4147836106ee0e3c1d88aad288a2bd26f6cded05c627ba6f6c2e507c208a48ea8af31bda0e3c57a4ded8f0a0b7454d86611bda46c48cb889d0d02195456c4ded851e0a448e78ab89bd30374acf94229bc31e1c1f64ddd85360254a5a4dc98d7e1be26dcc6d30df536b6109927c9b3f15442694d65a9be1ec2481c97112de0092480c9031202009269ec62f0c6617a2043c08719f934463b5851899b73b6c1528efc9797179c1964b738aea34025b8c2b71d952a4626e84f51ead252e22f90849123195432b8cac9017195432b8cc08feb1fd44058c770a422b8a405c51f0a722b6a3facad918ca14b463647f3848e55da358c6350f320df437d439785fa0d5a178d29303ad090677a905720060a9c79d4083810635941208d112732367c1548dec8483020c6b282b51bd9020e5538b711b5a0a0413f827d1bd2336c6dc860f00aa0ce413087f31016020c12082f5020a1a5469e83291be1020e04193991b3e) (ReplayFast.packedGroup 6 0x106c20e8faf1d7a25f423f892592c62692476c0ab082e10741c586bf06fe1be485588c1131e26d4139831512a240e419c9080902310644bc80ab0872521c051819f082e107449d8963077e204435f88c1063e0a0437c4811883610744b64439882e107419183251181106605584392cca26c429a89cb0832249c49283bb12e9106620b841908364c144b089c3133212ac21089a908be4374228844f1d220a0c87344398bca174c2f085db087251e447689b0887310e429a88111395260680b89b892c70eec1e694870145254e218926e91ff1e3434140ab815623fc28e899691ff02ac282c417083223fc4b18953090a26042828f3092a7105c20c841b083a254a4b1c48b08fa258a47fc41911fe261423f84491e89261620b8419083a43bc28290e09303105c20c841d1e82112479a49798a56147448249638832106c20e8f3f0a0a3d22055c7c90155243e298890e902314dcb329479102102ae2f285d30bc2105c2ed841b083a26c448f89c70156249c98289c31332258425589a908be14dc21090e3120e138409c8fa092c334cc4e689990bca174c2f084170bb610744e486511f6e04e447640ab936217942e985e10bb602ac476c537120d02ae4d880ab05d614d44e588ed124b26644d88421015e105c20e898f1e423cd419384e11d71247e29789b091db0eeca4380a3079a273435f838b065902ae05587c912c2247c4938925139a23b44b8958d12c525c6a6089ca91db26c449289cd0bca174c20b841d11da272c36286af1263434426e90c091db26c42f285d30bc2176c29b8907290e028c4cc89b1126224944e6856912e24c144e1870308be26a425684ab11da272410f95ca9263105c20d841d126125c61128925164a04e40eb4925924a26c2498d0c709ba42da492c5e10bb6174c2f28d33138e14cc48381391a66271c29889cb082e107435f88c0921b24344dc85271209243628d85211219247e05589610032405c00fc5231371006600c8d330a3a249200cc0190a3a270200cc5290a56007c00c89a1123e08c41c581391bda47c200fc52b0bca174c20b841d003e24c44de86c5121e04e4460401f8a56007c28e8905290e258e1e580a291ff106420d841d220a141487f401f803e23fc23f893a92c325843e494c092c31f24055896312e2272c4d88961079259c40514961882e10744b08979217241ac7ca84df063243024b8c963015626044c2897092db25b493285a6936b105c20d841d220e11fc878498f882e10744c4ca911e6a137c79e4985a36a0e144de83830a42243a4c0c0ab130223fa4bec419083a25f24c0c93b12f2591c00f497d9f2e14147cc4979883a26024b1c7c9015615a420e896312f224ec4be898192c2137427a906f1f320c64868497d937a26e4b268905290e4a0c051497992f226f44dc964d12ea24124bcc51b0a4227644868975a90e25c61e480a292c715a42f285d30bc2176c4d889cb138e14cc483948701460f242f085db0ba617942998907290e028c3c7896112c6270c0c2962e92c7085c20d841d24ca258c0c1920292c3105c20e895d89c213dc85c4953a1c6141486e493b882e106420e90b90a0a42d247fc419083a3c8c2828f2691d34eacab6401f8832106c20e90c30a0a431a00cc0230032007c0088900905f117c41747c9acca51e43e48537102314d448747c9acca51e421cc9bd0a8224121a2c0c525f502ae47f84390156074c0118011027e0c44b3289b1068a106420d841d0a52112483d8fdd20fa3c1c83f85ff0d26484c6cc4345882e106420e90750a0a41ca055c43901560d1419847c7a6520e7a1a2c36111fe0eec3e389052c8a1f244a983451022208c4748405014523a610d83fa8f93106420e87b106ea26c429689bc868b0d1497f86c72c951f1e1b08419083a0e0c1c58373014626f44a987890d920ff44138813068a4bfc0a09648815723fc05589050f8e0c1c1dd85e50046106c20e88e90f91246e05282ee91d315a40a68177045a08c411788e9137245fc05147c7860e15a42f2802307be0f8c1ec80a3124a0c144b0814d030605dc116823111d226e4052923c815723fc1dd85692c9a26e43e383df1a660f6405580a3124a25844da899722f24bc470a47c78bca008c20c841b083a1f1c4de852d13621ec43e4c30524ca0f5c2d347c7a8f214ac4d8443991fe0c9c18e8313082e107448d893b0a0a25747ed8f051f0a419c0199547116e1f1c3e4885b0fd210e42e38dbe92bb246c224893b882e106420d907b20e63f747c38f0720d23d9c2ff8db5237222da48dc4170832107483a844920f923fe20e88ff09ba13dc48d832706263e2248dc8ff09ea137420b841d11820c4484048ff882e107447f88c10622105c20e907509be41e247fc417083a0c9c1898f8509c241d2102c2050ef12386369835891a3063c1d844cd8b5e16b426646b18f864e9a33dc2fb06b20d5c3b592788c9f1b4c358464d8ed61d8c37b44c58f2253ea261c5a9114912c630994ec88c31dac3a440e58152039a051d67d0c9a03944c784c312e212c4256898912ea1184051891a88c31934072898f015626044b8965b127611844ae84c524e1193607e84c2898b15cc4bc44c3acb60ba4b3e84c301ca263c255966b12e9130eb28967a895f08840744435844210ce89e83ec81cb0394b3e41f1878a07c2206c66123f5))))) (q (q (q (ReplayFast.packedGroup 6 0x3f2c124903f048a408c10f80c511a60fbc11d833904ae0d0417683fb208220ac1428287070e07d4734904f1222061c03893bd27950be62f3898d043e0e0c06280e107de092400e8245048e003c4bc83b11c5a063c4ea817f12b202d449985ad079202947718f0306720d0417c83fa910b1bfc381870529450d0e411919710560fbc062821f110a0d0c0fa4ebd8f0655b492088d69cc70924122837d11c1248e2ba89229c5b0924122824707660ec43b594488bcf0e041218249065a0e142f34e15849209141bb8ded86b20d5c3b28db583f2102a6a4c85724dd24be11791d4870b56341248243070a521cae0832a91ef23dc29f892e9987053cac04b258ca654c24ecc37106ad27064e083ec939b160447349cb8f0656524e3d2830b0626ea4e1c58311cd27062c08976936f4a0c2c089ba9293092412393a2928f25244e88947125525264a489290ad6248a4a4c5710b0626ca4a3c577136d25161de83c9122d250e10f9502928326341e2895a927f261c1de8966927b26cc4918977137e02948fc49398cbe54f249bc76326c524d610f955891b317540078599228622923f9c0c7256d0e0e1c182df07060b8425b80dd0ce61fca1c1c935070623649d74935870623641748935128624f44a286550baa090c123800f095a03fca4b9143283d24d61c18939127a24d449b48d9927a24d41c1893911b2250c49bd2830afe24fa46cc93d05ce236405489370486175400e85e3048e003c34684ab2286525c23b82411da650ac23e82a91df124de1739054926b0e0c49c83bd079624dc4de89489227161c941439f82720e1c1954383873e0e0a47cc243048e0e04428cfe120820aa4846439f873e24d44e68249003a0914007879d071e0b8c46c88511cc2244c05a80a51dc63c4419c8f0290a30b8c46c824505ca25141cf893504920074007885107be56344a48913016a194c0528eeb06723c3a428c24305ca2514171838f003a091c00783df2b1a252405a96748707251c1c189c111f10e7e1bb838311f20924122944f1282238429689468707092412283832c6224d21c1c22f139a270c1c18937073e0e448a489c71292244c382818305c6236442887d5118a272c45ec77f0ca61cba428c0a52b324d7c2b4957912850e7e1c689c712260e0c49b914912921c144a382e5128a1e144e689c304860914329872f117a20641cf88511f8e0ce47f44851939a251c1c682e5128a1e144e18383126e45244a487050ca61cbc45e8819138e21444ec49c78492090c09c83dd065521461c18937003a09140078913073e214419c82a7138e3baa4ecd1490bce42ca4e6c38107760e0c49b824904860cb419589cd12920f1c489958d0bcd2736b3991492b81270e12482430d5a270c1dd89cc9387270c48986ad0492090c1ee89cc93871ab41248243138625241ef89cd87020cb24e3c2e30169270e0cf89c3138e1ab412482432b820e1419849c793860e0c49b86ad0492090c1c8893f0b1e0cc409189c70faa23144e489cb85ca25124e4c77f26ed271e0d980af1279270e4a386af127d0e0e124824707a20ec40fb83b30ec6102c1c188f9070a251c4e0c539127d25e60cd8978937b092412383d924011cde33682da8e6b1cdc3a9873493731dac3b283d12cee0ed24dac3d31a1d20760c4870b07420af43fd881c85eb09842e482f493630ed41d889a98c8e36c24d2c1d11343024c92e4999ac6649224cbc3db03b5263e05b925d007a4db24c2c4f509be43b226dc4f109de136c87849818aee163c2c18cb892fb085c10a8213147525e612482470e3a0ee24bac5890e6525c62b385610e2216a24b6c011040e035c06d817b01da05da4b1d0c907f525863c68d4892a3398c815844d205124ee49d8e8308a642f249dc44d08963a22493c3912ce524962299090923f39ec2258e7e920f113422c90a0920b531474043e98cc20fa2476ce2d1985205640a87e49023116482c47c98f3a1e6417443e984aa0b2a1ccc3e9030a0e622f2c6d306b917861e98e608bb70f5417445d3830a15ec1e4936e8abf443c7a890eb090a3cf220ec1e32261106e85d90cd217e11ec86a44198436540a20bc7c3099106be1e988d081a709548df40a387ae4c0200fc3c70306048c0d74019a9c221f2008c7c90146006400880d32cc226e428e801e81a7241400f40a38a46007e4d8801f124e004400c85e50ba6106c20e891f138e47bc11885c3014655e43bd87630f2a08544e5855f139a1b144e183cd0b1e1abca96945e8047447c7d284e121d9007e011801926ce106428e801926ce007a011c011003225c409c9657102200642f285d3082e107428f88c113b247a43624011803217942e985e10bb6034c4bc8907138e00449b388ec802325e449385e10bb6174c2f289070032008c20b8011083a26c409f8125223e3e94487c4db1f45243631a828c920b14a4aad4019aca60062476c9cb0a7226c2282c22503ae10e60ff81768033006421c88110a0a59944768533121d23b6b2689049023146c29289bc8a0b26c429889ca887300642dd94790a46106680b89b081a716ec2f285d30bc2176c48689b10a66241a055c0d3095100664c08019083214144cb4019883202ac21c80190832147c4088505134120460558439083225e440884f509ba23b426e84f509ee107449d8329131e43444da89249277) (ReplayFast.packedGroup 6 0x334052821320de4e9ca1587890f761f044cf919710a620a47318d4d237e49bc1fd894f0552112c19c8fde91b3090c12382410bc6007423b81870776229446c87450abe13d44d388e712ee41a44d9482fa1760b944d7818707ca25e441749afa176061c1dd82e507ca25e486690c7135e41a44d1891d218243a24d7c383018a26bc95b8990a1d31e0c83d50cd8706031448c898d12fe084c05281850afa03a48dd9598a18f0e0c062818707762754494878320dd430e2248f42905f0e0c47188d711ca23d447792c1105d42ee85d90550baa003c8a18243048e115412050bb87060b0412185d5003a178c123800f08ee415485d82e91a661a348a190630482430423e848b1e9943060c383bb0706008400b801d001e240c4c888e31346272c3c1882324be465c1578d4ca1770f740c350b78706091c4ce896713ba195c05482911df942ae32994f8a103481446e507f87064a7493b87c312d6229c45d507d80d24b0a83dc57d2aa141e60539188a0eb066c38e936b09ae0ed2837c0a524b50bb6a4682fb1d9a0bb24cbc18f132d41a6063821f01524a2c22f80e90eaa4acc3dd5067844a479c0eb50598cbe1954a98503f81b6009281cc37325b940ae1e4928290f31e0c32b83cb10f140a63a2869d286a475a811c77f0ca24c4280bc21723593f763b887670de93f6e10c8073198b477ca83461b8c3655f241fc411107e331235ec27905b5004600886bc81db00440764d3d802234f27e5c0112b553f1600895c2832b00440ca42f180220bc27d7c011252518b6008862c9f3300448c14f97802256427c4c0112b413e1e008951e9f0b0044a774d5f8022357a6aec0111ab93d9e00895189ea30044a634f49802253320c5c01103153d06008928e819f00440674f3f80224d62799c01125113c9e008917a9e0f00448e44f0380224b9277cc01123fd232e00888ca9de700448d140bf802202fa766c01122713b1e00891369c5b004489d4025802200922f4c0110bd1385694687349c1b166c8f74d9f8da2396c19386f69b3b0aa415a8ede97973b1c1578fc494f715c491e49c9a04a0a9c77549bf8da2339a102c203040926163bf92ca92d30f144e4495f89e22612417c579105d25163c1962c91ff198447f493f80d65832267c5d9099d16de2db95cc8e0f0b4438349158d4a367a1bcc3792c1d23ee2f98dbe80ef052c03b48f98f3a57121cbc2232bdd05460a8839691a71e3caa140d980220b041c180d891a3186c70647e187f229ea383c64322cd10763669484873f18d4a3742ed8ed60d7a0c3c247030e090c20e418983124c7a0c3c2ed0706061c14880fd0486091ca9989be830f0e7c1768249048e061c900824312be195407e89bf054a0aac76d439f85da0924123818724020e7c171893e873f0b9c176c8d1077a234c46887e105da260c1cf870711fa14fc4c542ed830e0bb41c1801d0bc612ac4b7847712e6515c4bf92710ae625da468c249048e061c90088d10e0e25a2468c249048e061c90088d1073e23ea469c2e50fc123461768249048e061c900853f1a662592467c0a90caa45da3f0c18705da4cdc3d74707830e092412186bf07120cb21cfc2ed0492090c1cf42ed85da090c123950b1f990bb61248247030e480438382ed128a2462383c1872a161f8412482472402090c38388d112b51f861fc82e30fc20924123818724020e0c00e800f11a623723f0c7e101c2091c121801d001e233a47bc7952545234e05a829111f11f861e18249048e061c90082ed128a256a176d54905d91f764ad818312310e16330953085db0bb41248247030e48041c18243003a003c1488965070a1f7415487e1119f02d47e647e185ce092412381872402245c1248247030e48043f083830492091c0c3920124fe259a3eec38507060a4400e800f27c21f723f0c2e312b51f761248243048e061c90089171d9a02bc4af43858492091c0c3920107060a4448b83c912b645241c288fb0a7e25a23d7c3830e130b0417442ed8492091c0c3920105da245c4b2870912b62514489895e8e130924123818724020e0c121801d001e0b8c05a88dd2a662504172896685db0bb446980fd0e0f091c1e182431f990bb6469818712560bb41de8919070254aa176c7af048e0e0c173892d048a408c33088cf05c60a1448c8e69264e4cbc02a88230e121c1c176919701920b223d7c2470486092481f82452046008400790410672245419591fd027d0bb612382431f96092481f8245204608ec1438285209e39a430785f3005a1f743f087af228e0bb498b48d3830e007400780b511a623e448c892b22920e1447b49bf8486091ca9b8fd6928319843c592c7236123e61248245048e0f0c811903f1de6029446f8e1511b60ce447c48d3801e007405a8249048e061c900824311a325147e645e7815e238a0c3c1870486091c20ecfcd01fa415217cc7050f0658b420e9290830f061c2f38249048e0f2c1e7894111a224620c3c5e70492091c4c68187077a0f244b588d11265061e0c38387071224444ef8539137d095e41583fa830f0924123838304ae0a444b583b1031e061c47a80210486003c195813f00fa1f2a12bc5e7131a09241228247204640fc820833912b2398c8fe89df06d224420c3c2490486061c4ac8e6306e22f2a0c3c3830bce091c4c682f912d60ef41488d9d0486)) (q (ReplayFast.packedGroup 6 0x3c05a87dd070603140c186b10d8d1f763d78383018a0fbc1248245048e1f7448c895b014a0a443638d071dde3b7c0fa8341028227644a647af843e084c48c40eb802e061c075821f042626341ee893281d7005c1c182c1030e03ac4b5897907ae0f4417489d512660614052898d070603140c383bb105e038c037887b10561f543d7487b830e0eec12182452ada0fec3c48361121a277a417c9d512660614052818707761ef43e887af836215dc49e40eb802e0e0c0628343030e0a44075818312660f744c687af0f761f048cb88290f670b243aa958e8f5f0e0c94e80a9134503ae1c18291018a061c1dd86c701d616ac3ad89db25de12ac4ee40eb87060fbc124824503ea050407589d912b103ae122824701d6050c19d834112220e1c81046c787060a440c383bb1006207c1cdc2c90eb24a1a075c18707760e0c1f78249048a091c1cd901f103e07d40a1833d12220e1c81e4021827205e200bc3430042005c00e800f0f661ebc25582e50d1a1b1c481899b01d614ec4cf46c7830e0eec3638983110a195c11093d48d8f061c1dd83830f06497c38486c68f5f1c843d783830582061c82a82e907a242da3d7c18710f620bc1ee87ae905f061c3d783d1105d21ee9368382905f0e0c90289168f67061c1dd838311c61ecc4798661235e23bc4bc90808f67238c1a18187077612ac478858525060b9446f470b814a4a6a384c58525051b1e054899a8bc71dfc328937e8bb71b4437b4549855e4072075c221070603140c383bb048609143c7932724be20ac3e180eb00de0a341c980a90a91175620282e88a930e0c0108017003a003c4718549120111a610985912cd10d0e23483430b7619dc25d454980e61322234c5d508d20d0c2a4818707ba24cc3bf818707760e0c90286531176245c44f8979111624a4491931088d30e0c23483430a92061c1dd85d507c20f5449589170312176c49445d5870617541a144698a920d0c0c3838311ae239447885e311ea0f841ed846911ba0a4499792570dfe1c2c22e94e711dd178e2f1818707060f4c84045e38706175633b87088a930d0c2a485d511ca23c446e81830706061c1dd9205052223d46a687ff232e206c41183a129ea1c2c46f88ef0bb716648f745d58a920d0c10985d5014a41fa2eac3430a9217541098383018a029407487bb232e46c42ed829112b5176e1ef81868bab0e0c062818707761e348374549868615242ea8383018a19dc0c383bb014a4dec2ed83d11319176e0c383830582176a2eac677030e0e0c16085db11e915264bc83430a920e0c93683428a931dfc0c383bb070623bc381857d0ca64b621a1c3830d8e03142f183430baa061c1dd8549105e1ecc48c878f108f4a2c48e47b38442061c1dd83830f66029494e87c1110220a49899327131a256c38994a2905f0e0c0c383bb12ca24ac052897904264a744e887bd030a1f444a381b090031f44acc47b38442061c1dd8383014a388494e46c78bc60d0c2ea818711ae23c446e897911de15c41e8818707764a0c46f45e38bc61b1a3b0c29110024a52363c3430baa061c1dd838311ae2394478821703060a446a688030ffe220c40d92870ea6270c1f645e3868617541c185e3135624ac1488213014a353493a929c8bc70e0c06283430bc6061c1dd82e50d8e24844b9878f20dd1b1e0c383bb07060a44b2a8d4d014a465c911891886870d0c2a4c2e50bc50d0e2ea818707760e0c1a188e511e2237c99392831056215c956845d0a92273447a4549830e0e0c1ed945711ba4cb44774343830e0e0c1a184690a92276c4d583db12ca0a4492b8d4d08ba1ffca2b881b266627422a4c383018a061c1dd878f0a924a2c4c845498706061c1dd932710561f0c264885710f511a60c383bb070625cc4c683db12b60a4492b8d4d08ba1ffca2b881b266225fa1a1c3430a9211a4363894c88d3061c1dd9327250620ac41185850b0215bc42b9197134e0e0c956926f1a9a46fc23488470f6612c22a4c18707760e0c4c189ab0f0655b4415885724de09141248955289e10c44e24343830e0eec1c183ef105e260c4d587830b62198c92f956d1056208c4128857232e222c9568d4d11b225944a489790dfe27441578761262215241a148d985220e0a417c383030e0eec4179327250620ac2c087c310ae13244d3887b88a249ba417c221030e0eec1c18973105e256c4bc897f26ca4d2c43d8881232e1f046a682af26c120be3c0822113820e0c43d91972a111b1e1248245289e398c4bd85251315178e2ea85e3125a061c36383dd130d1b1e4eb89ad0d8e27740c383bb136d1b1e0c383bb07060f841ed898712ce4c9c1488d548bc723cc2ea89d7135a061c1dd85e313ba1b1c4e389868d8f061c1c183d512ce0294b2c45e391ce4c6a2ead0bb105e26b446c89dd11e624b410983830cc616c40c383bb0baa274c4bc89670e0a060c052928728a64a722eac8f3125a084c1c180c5030e0eec1f785d50bc60614381857d129e261c3c18ebd0732208c0a087610d8e0d0c6af8956929f061c1dd838307a2259c05292872312207a473c0a71339236641788f3217624b410989ad030e0e0c16080a5253a1eec8cb8d4d0522176c4b3482fa17620bc00785d52286005c2ee8445003a02d40c383bb070609240108243048e0b94346824111b22644471891d1206) (q (ReplayFast.packedGroup 6 0x297c1b28a209dbf011c9ed482f97aa3b7c626456f905e15ac2b78a60a01f08744f44fdd8b02462a7a3c0111fb93cf638d85e89c7f3d1c79e844d1c7d40260b381651c9538a67a781651c513f7e4968fcf921a474a3a1c7430ef13ee67a78e2e9f6b1b8c78d49b7936e3ed27d9d4d51f653aee75c8ec308fa3aea7dac367179d3ebe32b93449f4730f4579836317cd3e2e27b84f909e643da36dc61b08891b5e36d86d70bd13d26160838307ee0a4c1d38ec7041939be7538e6f055239722b2cfc5032a15927a2c2a11e4f177c1824f03a7ca02e40ad89328c8b19143bc4efda2821be277bc45b089e38d2779c01b02b53bbe1d3820c93bb3cac4ee8f209dbf0d9c5674ed1879e2b524d6c1fb040e26b40b94db582ce36d2764ce77210e11348444ebd9c5e3c4c2268f14937301a44dc4de99bd21bac37390d89cdb08940eb4b7996f20d8c5514e6b9cd642f422790b49cd7112422a90c49c4350a49fd8e9708963a72408ce6b1c4220447364e21889611347374a599d4e113c74e493b9276296485a4de9a11e1b8c8454ddd876e1c6c46a4d859b0a1dacb124dd98e2636124d8c09113620a6a5f9d1d31f6d2f6e5ed836715a92f865f98be09b6b05947234d9b9f1639da6cbc9710b45361635f87910e91355614a88d5830e094446a4c9b8ed61d8c37a41bf839606fc1064be397c60f2c1e48b5a97e70f2cb134be398820f3c59a4be194020f3c51f4bd780924f6a52cd0c508b23a124efc22510c1277622c8e3093b73e6447a49d9926602e24eac6350f32470c327861d04d9274e7d7820c8227044c01240ef81f203bc10645ed93a63b6c2f68ed893a717cc2fc8f5e93a302fc3a349cd9d8e45a24e3d41d0661271618188f484b3041419c825893872f5c5f9927c938330d41b18be2937b17f46df40978136025c48e4197832e26f47a282a720b526f615482b51ded15762ae8204875f0ebc15041979da240241578fce8327065c0c980249373143c96f49a3808a05a40b68933134602dc0db8900936f0d8c1b48be081a30344a5549b383f649ca1fac3f5029a08324d7cd0f29bd26b6099813b01b126ae23687192b8e12a219ec2fb07a20cf24d3d311247246a24d1c00f1266011479980b6933f1e542cc85c2933b14242a88553132105d6971954f02e926463bc85b325a92636357858f0e69262e118814f02ed261e1e892bc92ff17fca1f497b81b20b6a4bcc2cd2c0925de03380630419224e023889292eb06dc10644e392ea138c7dc84fb1f45138e27184e51f5525d67da8fbc92e70264106496b8452063c1e981d692cf0dc47a449658da21bea34dc69b02ce058c7b4469b9ca6059472046878d8a256c34c869b0d0d256eaae86c48b6716cc83e461b8b66186a4acc5b328d1255e2d9963692ab16ccb01494f8b66403a4a6c5b31bb925262d992aa928f16cca86493d8b6655ea499c5b3297924b62d9959e925716ccacd49298b6655fa491c5b320a524862d99474923b16cc8af40d18b66034248cc5b326991a1e2d986868dfb16cc37e49178b664cea488c5b31e4d24362d99346920716cc781434f8b660d3a480c5b32309226e2d9889a8c3b16cc30e48f58b663bca479c5b322a923c62d9914e8ef316cc3bc420d8b660832477c77d28d523ae11292e102ed239e1c6967291cb2b3c28d8aca91c73e6437b48df8b6641f422248dd8f3656da46dccf50d89236609c817691af148c64d48d5a36617a2466c2dd0535221600d82a090f717c401c84229093031c32f926a908f14a464b482f94b2160453647db8fb64a1a3d7cc270ade30ba2f3c5e70f5e31ea3eed19b15b614cc63247af990a15d463445e78bce16042b58c7e8d8f376456e45e798de15bc63345718ae2162463f45b980124fd224dc427084a00242e68444891f061422f848f1092214c435849b0eb215321b7c58511690d6e33985b907ee37a21a1c7710ece19bc33580eb0ded0d063bf83cf0ca625d219ec36f137250e41ad87631b690cee297823b8a6e2b7a0facf63054e4192075c6c10d7217a2065c0cb153614fc5da40cb8a6214cc55140c9860a0c4c6874017860a0c1c687400f830e0eec1c1801701d623d41ef89bd07c6237c46e88d7042a060c007881f10564864943400f870607d406480cb01d6061c00b88f507c6235c4de88dd03060a441ef88df042a007400780b5119a0eec12482430476091c3ea833b1d923bbc0d58037020a1e9c77e87e329e50cee075801711ea061c1f185e711ad07d60758187002e23d41ef83e311ae26f446e818307060a4446f821507760fbc363833b06c20e1c1b883fb11aa236c4118143232e07d43af82c8867703ac0c3801711ea0f8c46b89bd11ba060c1ef86c707060a4446f821507de092412282470686236c19d901f1b2e40f419e81f486770e0c1f78245048e1ebc0fa8341067640823d7c245048e361419c8d9a868703ac0c3801711ea0f8c46b89bd11ba060c1ef86c711be08541c183ef04920914a27835711d605042d781f481d70e0c0628343030e0eec00e800f01d60f7c4de83e3016a1f743d78847030e0f8c3c6878f125a12ac49547b385220314401882b0f651ebe0c380eb07be26f41f1801d001e02d43ee87af068620bc442887b105522160c383bb264e48bc4b284ab12cd21ee05286b1070520be052818701d60f7c4de83e3003a) (ReplayFast.packedGroup 6 0x1de41aa8e16a5b3045c18252d5812202f28bcc0fd27b52dc6487917916e14b4e28e8af0a31b4d5c8c6920ea57b194c3bf907aa23f20a44468f109f6b3ed478f4fe185a252da6b5c7591ad539ee22b84491cf53c46329867e93031e74730490f9e223f8415a908c846708cc3ce840a8ad726042c0856a89e74af45ff83c718a9008e88f802309e6243a7decfbd1f154b3e1588f5ea597544486b4c399e72400415a90f88e3f1c7c223452d8f124c846a645219872148428f852d159114865698521187d30e66228acb0a7230e2963c5fd2235336ea998cdaa587446c15a8f60a5834b048024f3589be3cd2960c4df1ff93c2635993850d263c2285cc4f509be42e295ed4f116711c7e38f861aa4ff02bc15e526b83fe49fa861c1cd03820832810c1950acd3ece0c381cf2b8113fe0e481bd0419139e3b890c2822f045c93544e3a042138c27f84e69b731e6c6dc4ebb9d763ecc242848b1f414a4e9499440a56f190423952b3a742177cae9464588f219063208644a5571344b0850a1a556426422490a0a557113c22a90909d7300ec75c52a38eb24a42931c49f278a4eb23a5c7910e9547dea25934885470eac15183048fbb1f748fb8ade86770cec931853d18d14a6e07590cca1db0cd48768330a5274a4ca9d8b08a5271484b114fcd806a3f3275cc033006e3ae2947c4372baa4f4a946c5170a22054caf943c1973631ac6118bdf07822b62944cc8b185a0f345a4527f83f2075a93ec02d049941be1e4906e90f315e443c4d9f8716367a4b6c1fb12d90e6610a83988783086c1e042f1830e0bc291ec587247915c62c38570a04715e481140c98d3e032235ec6730d793bd61e78ef49abb1b746ae49ab8cd626aa8b9c54f0b9e11e400d85d109b1187612a861c91d3084c474467d8efe19f2342c7830d090e662d6839887831984a7542f987820be248dc3c91235047608e91729e7f522c79f5279985a30bc3578c22a4ef162c5b450f18b0648f45aa4fbd89de3ef27c5cf8b2c353a86173800f1d413ef627a8fbca07b30bc2c48b3089cf139c81e90f097df11448484ab386d20d94559482f97de20ba939caf706c62faa4edc9db00224e22852c47d214949ae08d820ca4c70cec56c4847908e329a92ac13302ed48f62c68591195148e696781b2a40f2a242958b5ea3ef14ac63951059c5a1452750cef9220918b63168fb89c6f3a8471b847d1c793a86245847f1d4140868fb9021240e138a2c1c5bb2682160a46bc52f0a76235a911c90d12a9160eaf685810b062d2a59dc5850b0e2cea00cc78100320fb28cdc6d12c49407e80f877899eb1e4c1ec87131f721d34186919b19e948663c9874ca4270cc41ec8304a407026c23a5201816202cc01251ff827251ea8fcc7131f7147c609a813d0049477e3c483fca39304ec0998024a377469c6ab44d7a6d6135c860461d954e18728d7c61b20fd2fee5fd83c3166946b61de83c9165546a626b88c0810f021c0034df99bf216f28d1c8f1027d0dce1f282fb06e5423e3c492d29faf0f9421485a69f9b00e475646258db21892093c12700021084aa347518ea20acc3a882a9209d39c67388e5e80eb00b403a4fc7839e3f322b5c56b16c539c68d18e70939327247e347f18fe231b277dc2a9056a3bea734ce691ca20ab472a4e6985520acc7344fcd8622423a66dcfcd19b60aac1588fd69fdf0ad415b8fee9de33bc41568f10a34f17342ec86c4a20344047c351a3854a3a2a8cdc19b0b45462e1f283072181411e82382a521194616763802511e205da8c1c6470539410e84d8f13055e410a8bfc6470ef145f67178e53056a3a028bdc2b11e3945e615982b51e2145de15a909aa25342ec4904f25a2523c927eaced9055e3f528b4c29b1de62532184c6dd02b20d74184944ea25312148945041a0820adc1559046a08342341579040a2cf414c40882af1c41421e8468f110916421a828d0531c420adc49d4ecbaa6a3b2c15790509d973b2c1548ef09ae70a746b9829aa2bf053c36f5155a17644ec1f9861b22760e9c46f514f8f6a38848a3c2b520a50d7e0ac86dd05f60d7a89ec01317a544ee14e829b0bae52827dcc7930e911a9e353832c936f4f244db9501158926de4db93c29c8705940b38e429c5338a47dc5139a9060f9289bc09927fd44c61918178a21f006c14d51078a121de2882c64b0bd144060228178927b17ec2ff94d320391c5e300873b12790ee61dc87171e793ef67c58fbca1ff024c254412982c204a2876c2fb07c943ae36884c4a1d3024c32550cd8ee21d9c37b50c78e2e1c6c69e50c581260d64861c76b21853bbe84d8e81089a428a70bceef1299381670b847b1c0942ee32390baa187192c36b50c18e3a5032781c1c91e053bce0098ef292b306f44998959001202e285dc3a9053942de49691d2a11f0ee41f2508987c602ea840c5cd124541fe2d984468e87187449146f58e7a1d0a1bac37501d61bd2829d0532a5e1164a7f4da58016369283ec5d923a5419636983752c49416e3c88920a0ab222c39a437386e6498a829cf311e72114c719503d89fa138a810c4e30a0247da247c57b091d26b61c389aca03f4ac436c85e89ff33fe4798844f1e713fe622a90c291cb23947fc844f2001239622a8449200d149e4728ac91872149c61d4bdb97b63152472c8e50a6614846214a21946e)))) (q (q (ReplayFast.packedGroup 6 0x4dde5938b5906ca2cd29b7c20112e14d96136828ca6c30d641ab935f8eca53a29acc279286146dea5f91b6a1a308c408b50b989c213e48684c7f84624db22b7c57718fd07162b790b8837307140dc8900a5930034a175105a94a535c88252078c3e4b228edc00f27b23f2a8dbcc850af632e28d6c09500ca037a8b3c13d1c5a06ea85cca5b14e215d453449318eca4702496d0b91261136e49684daa27310dc8a64e41805e00e4720503d967640f2889c3712771075e10081fb03ad443629c8a9ea20f150429489f0a1ef1b8c7fb50f1a40e14f42918a84a07f035c81f50c59e821892833c117129132ce25b94c90965211e42388d70a6a1474659462588761892333d1db0ccd24564ff85148417245410591af0aa6251a0ddc1c70376083226dd1e10aa2441c26d4d0f813e38b25b1c7112c81257e0d28f5889b724b48ec43b389b60eca454c58b0b1a15cc5b146a59152540a1d8cd0f29be0ec21d9c95f21ee137488943b187660ec435294348ac306442b04b6196d215d45b04fb9a1e257b2653c0a701cd22a6454867e93ff1dac3b88773203d211e46b8846935f26bc6c3491f88fe122c8864885838627622b2d1b71d2e123471943af81320eba261c647075a22144a442ed89860bb42b2891f2c2e05e248fc28d0acb18d4261c2ed098604e4653420b8402082c8d744c3a18a1a3414684c305da247c924876b0aca3ee248fc68d051a247c17284c30f2656fc17682e702f224eca0c83290e921c4c4ff80a9226127fe8f9906706ca0f244ff5131a35a543c59850c58d1a0a3489882ec8acb0ca40bc44c389861a34255891f2b7e0b9c1728565127602a40578a0d1402282c32b83651c424c444ff456585da1a34adf82e7051a44c42b2828c898756fc34682ed05ce0b9414682e126b24d7c19191e70b52130c89c88a522ce431424f954c89875814261535f927650640548be0a6b356fc34682ed05ce44c42b2c179127650641948565056e4d529abca47014a2d122b2c56514954d3637386eb1ec143161f2871d21894d069a08c4f079e2cda9a0c3cb07922da295ace21056a1ed2385c2210e15431619191e7227142de2c1963b1909329e0bc82ec97cb30ec5f28365194d419e51483c314013c0e641852918e53b4625388de8d6b195c35a4ea1817e1d22738c5b3041a237c06b80249c0b0fcc85b926499bf04e48334973812a25ca492c93324b9110622090c514fd11061e48ed0833b111c83f801303390bb6176868d256a24941468ce70df21b3c36884ab08820c94828492585da247c34682e705ca24922e2c4410886175c2e24925924a24ec99080a913c924ee49d8e3b08aa38ca49dc45708b63ce2492d321136d15960528b4885db1a34173828d008e3b7c05c8093124a4ad434682e7051a011c05c879f123e0b94170868900263a842b28edf04a20bb41878e711275159676f88111c42011c05c8093011a004c05d800f136e0944738865712764ff40e783d707c60c942b28f030106337c7024565845618942b292730842138c0419222a4e72edc1488c129d4312ac9888445136e0b9c05d879f1f9e34cc9b19419234e166c0e8832f29be2304750927317b53a8632b83cb26aa30fa492cce70df21b04750491f8d1a4d02483c925120e247a9a3c0c524514cee29b853515c52fa65f48363187d4c16062906ea5d7388440882a90f693d1e36793048ccb199437e466789460832332c2e7001e19943338f469e0702ec05c80131e0545fe3c192eaa1ff313c1de8c18a18b0f2c5474ea18d9e3a82738c811055a3882734ce691ce11a9e3538e7aa163127c4524e9389163a4a856c08d21fd0bb600782ed2189429e9cc917f23492c8e05287e18fc22c8c53f836716710bb6023800f0122526c1769396924b42644928e78a14b54e4858509388de027a78cd33b1e32122424590ac9e333c742438f189f933f24849848721493f2684d90ad08f6429a5b8d4b3213521465b88fc910a14ad61729347051a541437c8ce70da2149c19286bf28320f2c95a52f1a5e22b541e28ab4a6972b5c9378a968fe31fc49a985330a622b8a9a3c6352a09484e9098334a68b0c146c3961ca6834d0484c845b1cf14d0622a84571cfd424e84b8481212502de49980b6a677426c84b848d1e254cce053908ea54b24b42694a659256574252bca572666299428f8a6e9cf70cb4952833497df39ec5f78e78a66714c428d8a6689e753c42794815aa9e05e21b6c36d102a0932996d32d015e02a4503532d967e02945214fcf8f3e0b9ca054b2996523c6a286c50d1f9d4ca68f7932781fa4ff2988d12326214c86a188afc9d1f116c74747a1845e1e84205531f937212a27ecc2471fb13a863b586cd1d414c7620490bb0ef146560fd9194a023186483f4fd190220aa47104ed59fa23b541579010852f0a5c16d531b8ce6453406e95749f273e4c7c684f921394c5e48c85e8a62350c422092f90c3e0d7297fc67325fd4c163688446a6030d644dc8356a5ff037416d52f187960ef456152ef801256d236bc6d706b13f6682080ea8a933b742a48fd89f930ab41598fc8a5cb03f45eb4f8b9f163e4e27a84f71f254b7e07e84bca2f72b843298ae4a08f194c58950418c86191c4794ef1a0823bc478e4b71a08e3fa2487cb71121e45ec7f452dda81e30aa16cc409080e42ec9da949f05b2) (ReplayFast.packedGroup 6 0x48610081208b3f112474d4117a5ba195c08b409987120262259c7650d55026614380988783191c14f40998702026418f830b06360dc407e807d01e20b7c08088f11772336c9478be32a0a0b9c25692db2a9e167c2df84b307823c9476982b112750f0603e82e71272445c1e04be3a25a47344a64bb985be026418d80fd063e0c2c03e94a52a9e18245f1874f19b60a7c14d85d72baa2ee42d14be38702336c947807d283224ec5f182b11da52f8e9448541158a2a041e68ae49773061c3ca8ea081330a1c04c4b5f98da150456c4b538af253945a94b259362063c9cb4a59a1ee31541e78b389323417c88c493985ce38fca08853916bd22464489410875b11ec41c41178caa314a04cc0990712296204cc389095a24e408b810101fa0b7c07882e304fa336c89d80990f2a2c9204cc371066602645dc83ad13212c9666d8f232c0a01f459284410a6e2f8a592cfd5164a126c7924faf895a126a49cc389127229624c8c9b9132124e61c48117095a040407e82df05c609f449c933f1f5d24e6256893907b23ebe89d8f34927312b41dd89391f5e2c9603e82e715c630b45d18c871916086c3308b24927312b41b089391f5f3ebc2df91551e693ebe79a96050936229279acefb08b623b249cc4ad00fa0b9c2a08ad7158a2a045708e3f1271045e1c481169e4749ac4a6926b122d045e791827d06e2045c52cc07d2a09045e08080f10666045c52c8795241a1d22791c27d01fa0b7c1c4914f01fa4d946b983d914b30b9c52c8f099c7e1504764c80b16bf322c3298c8694b32d7c52c4e3f80fa0b9c7d7807d05ce45ea657c07d15f92d7e22d845122052a46368915c93b71ebc0b18eba84c3183c13049558a12187c35086de92a33ccc0bb407d80fa01dc2b5c139292912ce8f0949312a912c62e6942887cf1d9c3b687488773052492a422da3520cc203bc0ff045a01dc104838702f501de07f80fd070e05e42b58d93045a463c3e5828127fe15ac1c3828100ee0ee40bc832706320a0413c940528423b244a88caf07ce53cc19c87e3056a1fbc2588f2280ef15ac1408077077212ca2ecc7130f2a1d22259d40528420ad479184491e410ee6a0282b3284101de173822d070e05ec2b5817905020b8c16f814d231e01dc18883b90bb205f4a02942107ce09343f48889056a3af471f86e71e122a4479a43b982f20c441dd813b0c4e463c3e59195096617747c383b911ae2d7a1dcc62f0c664334254960508e20ee44ed83e48bbb091ca0e45d9a3b21a849b485d88ad703f41c38179027608b40bd814d231e1f2c17382df05c641ac80993ff20fe4be42ee831506460ca42eb84ad053a1be4a4895d50b5215ac46b90d4a0d708b4216908103c1404e1c3914f02f20c8c8284e73a0264b0208ed371023a598a72ec795299138de30d84469acb115c22a8e5c8f5f38dc3d74cafa0d639cc226906c988335948b14beb98822fac1b28cae927b2f7c6368365184505f649e817c848b09140358024a0bf4054154905ea86b51f4a018f40a85f0adc72a44778caa3d6a04dc09b08ed50a612a8aa72ac2479c4914f4591da090422c8efa87570c4c1dc40998132045c1d58f448a3327fc28c45dd8296582c22385dd1f094b9e3b492e6a0af0a941599056a83f065c2248240a83b23b4120844d032d503e2ab9202923f247c24290e6a81b395c22d9000a7bf33e416d92ff29953c9679293dea817502c79c8f5f090e3d62a05d40b21f2122488c540b891a122c8795081a1020a329b2cefb11da114c0cb45d98bb2174431b9364a7ff40449fdccf9051943de1e583c916dd3c9e1d18f2728a9418e15b8ed89fab4b2c37190f721b60ad47974efba0c63bec7ea4e5988b6113c72c527f8cae49fa77dcefb20c54b1e330901699630934a7992c69773083408b82a296bf32c45af8529189a2d9c9fd8bbc96bf310c5af8bb927f7198469d4cb1996214a465d4c47988e2ce286ad19d26824352807c397201d412e1cb904b043228ea090c207024240fa77fc2a91dfd412e1cb900f159d3ec6154904a9d23121c23e8fb08f5f3a5c74884851c6515c63d785850ae1403e110900ea7eb0f2c94853ed995215e464e48858176011444253e1811a037a955c0a516dd49f69ec947ea193432453f4aab95562b1a926c20728ed476e2c48587149946de5048a030b0a2832844c61d04d93dbe09081f702ed377626e8f6e980f1c143818c0698931df439645718f5e15b4624456b8ae215aa65cc16f008a05ac09c80b68e671254399884d118530161e38c04994715b42c28ca2972b15fc2b9858b19710dd6731837481a303442dc49c1972a2702424c77f109135569d891da8ae315c48db42a381320a8a337c5fd24f91896337862492cb1e6c4b24d1d8f06564a14bc0d5052d054e0a992aa8d7b037435e41138492044a4ebc00f05ce275a4ddc00f05ce26ea3a0c21324991c5e3a0871686eb1b4c1ba4bd19aaa3772343c6010d0d1a1610d868496c30b9c844456b9a3a15ac5b04b9586d22f425bccb791729343e0ff82071a1d4f561de8b2ca7a72ed46088caf240a32aa805d00b040e4cd29e4c27525fe0ba29e2cfe10ef14276893909ca78702bc0548a08a02713d480953bda7ca02ec8e78304a75f130c3bc492f871a24ba9d1c26305d14e861319430a71315b458349ff8eca27fa9c2c22128cd)) (q (ReplayFast.packedGroup 6 0x198416546b181521ac43d9500783c20cd2800c3890df13d866b084ed0e4e10b415a90069eb345cc8a1800b001a4aca6d2c5f910b622ac7ac4d6189da1c9c7a192e31323114471d497992f23bea276c4ed08fa121448f824b13223ce432b82b31df63cac2fc92e31c7600b4aa78ec11b4a0c741838f611e1a058c27c8d609b4b092cae78427084a58f46d24991923e13b423e899120020acc99390bc817b02440ea80bca003247c4c882a9056603f49fe8bd7209d3d6632b951c932313b4240891f049611f487984851eb203f45eb89909e9b4e440018074923f13b423e8481123e43cc21690149ac3041434a8d60923f13b423e891f1e9a4002806c0fd063d3d36276847d090a3ce499390bd1e9a3b7c8a5459d8b3a537a7a6c47d090a03f479c491f89da121493d842d1db113b62768f4d123e10b415a900ca15309fc0bc4077829e24cc03b4e9f8b7e1cfc2d446b58d1212f2276c0fd017649ec87384872212075486582b3201a09fc22b8e9e81df044407793d8899717d434984ed0996216c45586b49c2f080470b48858406221284ec3cf24fd328e2bf8ca289871d8c26149a38406268a488c20312210f061e092529f831e547e0509580864a3a098c149026141ae144906aa10b1dc48bb504b87aa421249cc6d912713f3620f8fcca01f035cac242a3a09616ec807411b82360a8a14bc66d052d02d602280b512eb070c1018974a093088c2dd877500fa4e124c7d5c122090fc61f8931c81ab03548b5407780ee263a492c2031249130e3b684c29f870dc47f14fc18e2253727d5c973053d3e5e1c986f89f070844109821513d13dd603e84bc9d8b465c16245158efe4c7a222c5150a26187c2224e4da16e3ee26f6cded0f1a1e0c6444ded98561dfc6174dd3855241226c1c3351aff4724987490da386549c32548b3866258f46c340fb9b06153c2ef960109b203ec48647778eee3eac22b845511651dde6c5877725c639323bbc7771f81335e049800f007a35543b78ec7037d22ce72682891f81224e01e95ae8eef1ddc2168f748eef224c3bb8ec491273f0c07e82a91f062f5c22c8faa8eef0ad47e14773a8c222cc254876b2b911dbe50f93b300ba017c0df46f399f24bfcab893de896746d425e431f81760c5418f83230652003c1018045036e070c09c82510de626c4140826f04fe224c17682e91cc237b43b187670172023404989331de6192c3b7850b096617a486284b68edf12a425b46f385c209bc0e181d10de61d9c33985c309711bce0078f971dbe0b6a0aac15506ad1b1e363909d215d1b1e36390a909d2425a363d12709ca42522dbc6c70b0a4e22279c1d10e9d08260e881a284074e3c553825504060a1c1448d9305d9080e17384f3154e0954101820904fe224c1764209954e0954050828d04124eec30585d108550826104832c84074e64104876f0ed2080c1f88fc727fa1d1a279c27d050a0e1c18d84f31ba6116c66b44f38ed21dbc10487490ee61bcc9cc83f303fa0fc42db84f303a2170ca7e83bd0796307a2dbc5b70dc64f746bb45b79afe0acc7124209865246e41048635271d0826193943b237208240fe942304121ddc3b4877315fa16dc28a95d12a4a4b9aa1dc28723732a9c12a86f106420a32378c0f509fb45ac05d813927ad04b60d484fd007204b48dc842287171bc4a1d813907ae47fc1c5828306691bc6a1d81390de250fe1448178a877089409c839302f2470c99c933f00fa43ea51bca5b250628daa14c07d001e240c7c3541180fa0ba29ffc07d232a025406f53fb85d24f16166828ca75310b46c9828ca73f02840734e1783fe080c70b4915922a082480f4ee3a73e0ad41598ee2a73f40bc1588eeaa63f198432981f099c708446714f578b163d5a944cef312e536f63498dbc8c5b061c35f862ca0b74194944905aa6370954a18524b840e22144ec803d24954c5e0fd820702ed4b7600d800b052625ea49fc93f19f14b06174840505194a3e030807ea1f700f49ed505d80fa02ea82bc1cf03453fee13e827f04de3f4e21682ec9da3072476884fe9d533f4c75484551d313f4e22b845b21f53eeeaec93489d43061c3c8862f0c663a82098c131275111863b284609f4b1cfc39c892b262d106e7e9841a9f4315046364e919f763a447d284811f413f4e7fd90571fa60a94159847b20b931c62d785ad18e10b4e17482d30519326e3a39289193520ce9c091e10e1a1d1a087c833084503be08780ee9937326c3a352898e1e1c3469e5255a6221ec28d4c2e9071e59ca8bdc5fd273e09328bbc207263d457628a8afca25b355c9fd5119807e05da286c50d04193f9e7f386eb0dce406a87bd1d30765437661480af166d3ff637c95049bbb4c6c17444e189c213dc6ee44e19ffa13847b6506b850e41aa86ad5cf1b162372798d4210f5e114422b90dd090a3cc2840c38912c941b62e1879f096d41ae13c82eca0bf1b4436a4375a18e0dd2809c0c50cc23f6a7f1d31126153f567f191771e253ac698a93c494cb23cc5324ead9d623b0c1548eac9f9b3ae47e647c78f8e490247fd4f711fd2fb603e82e717d9256e300895a8fb74e349fd43eb87d603143ed4e9b8c3257d2688c90d2be52f8e2cd93629773474c8ec811902ed037e02e80de927310ec28b459f88ae167a3a1cd3309791aae8a684a9040207ec1038d110e85) (q (ReplayFast.packedGroup 6 0x127c251811d04193dae1e583c9176e34cc58d4f658f463ac450a83812b0e552458d83df07a2084c5db8b81014a194c928859117353cf6111821b15e13ac616f8eb09e5f0a3c15c4edd87924f52758cedd1e5e2ec45cd8eb100fa2a6c10d82e7176641642568ba69e5f01f478fc53d15353b7675883cb176e3c7c76e83bb1e470e246c24f1f80fa2a6c2a08bb49dbb3ac403e8a9b04360b9c5d986271dba2edc88f8d1c9dbb3b743138eb105ce2ecc3c6807d1536086c2018829111a2e6c32a867e9dbb01f454d8eb107063b72780c3cb2a613b761b48363176a2dd431786330da62712768c77f26b93ade32991fa9d630b8c16f8b8e9d0b0d849d0802685ab0b541744e719e023ad478d93bf1e3d2c8e59189e499633ab415782b51ec916f62de8cb09c8f116c7af4e378de60ba2712c2e906e2402a03bd1e527ad001600280769233001448c4e1d800a413a07dc00501f503be00280ee9c23001496c4e09800a468a6fec00528513756002928899af001466b476f800a1dba04bc005012d06e600281b89b670014768450d800a14324b9c00512e536ae002924a92b300144ac4d89800a3e9216cc00505b129960028a649af700147584d77800a3c8a6acc0051c6d34460028d108d5700143554cb9800a32e26a8c00522d134ae00293ae9a4f00148b3420b800a082a26dc00509b506ee00281ba9a4700148334667800a199a68cc00525490676002819c837f00140df49d9800a276268ac0051ce1130e00284c28e3f001438f4d0b800a4042684c0051fb1341600290408c8b00143224cfd800a430a27fc00509fd271600289c48c8300143204cf1800a4ada676c00524453336002901e95f300148d74a7b800a461237ac0050de91c5e002871693bf001483f46db800a1b6a4eac00513bd2676002899c92ef00144ea4957800a25da343c0050d0d237e00288de8b6700142d9461b800a186a4a6c00512ad2526002894c928f00144a44933800a4ac2495c005128d24a6002893292470014495491d800a24a2481c005124516d600285b490c300144304901800a247247ac005120522be00288ae91e70014480489b800a226a478c00511e91de600288f287ef001447843a7800a1de2106c0050419093e12785370a56325a127d2d315f1046e0028fde81f3061453d40d1800a06dc8f881c30b65019e0028ced199a024412788d5278a0a346d8829b0bae0e9c1fb826d00ce03e40c780d081f336c42eb94a701f2046c19547c9801245e21d3cdb10bae024414d89a91fc20e9c1eb80f9124203f43e440f9800a09b449180f92761235607e8ede849f33b404891a7178e469414f93c5049e0c9446a818f1b5533b6002824719da41043778d3d12560b446d84cedaba22f1c04891a5053e4fbc16f80ba999b024403e80bb044a091c05c803d2201331e19192d695d708649424631829a562c9058aeb045e521c188863095d7193c5754be9844a18c2575d58b00fa4e8a3d3c4ad0f4d19b6336929a955b001401f890302da04fa1ffc36907fd2aae1098215158a01f45194aa78d761b0c2f449d3800a25cc8c249c1800a08944e94833800a05e403d91848f4f0df47f147778e8e1c4441945c5893e17123b4c4f509ee1dda1d5c3ab07c90ccea2283328c17182c22884491d05182e85a84571d09104e3058f6b08ce3e542098f9d0f4e1da475b47a78c163dac15a8f9c8ed30aa45eb8f7e8d730124ad7460b88ce10b47ca446788ae391c13f84571c8e104c7ce8f6b056a3adc01e93db05523dfa209c4131f2a03fc723846708b20a047cd44679f3a03f475b82b51ed5104e07e8eb71f3a0ad42168f6a8133001404c43f7830e1b4c33d9667287209ac36086b91e790fce1f983f71fee0ad486d43f785620adc80e43f39dba3d8c1598f2e86bf00147d5417380f205ca11fca6114ba194452141fd800a434496440b7800a012405b419380f201ec0c94043a6165144889835e804f009c9fb8aad06ca2b22013cbe915e90016553825503fa009c021828d25c60012101c7e9111236f2021c42d0009009e13e8203004e109c002402787e635ec1f98005009a010c024802703fa0014553823f1a4e38746788d511c4a01544de87e308a637f43938e09082602143d38105020e36cc6c48e1087e700140248467000a0fcc1fb8cfd055e35cc6ac4467800a012400583f307ee0ad4154829b1a09080eae7800483fb362c002408793822aac5754083885a0a32014cf8329c64322003c07900f60092002c0050052020c676827f010e001c1018d22810f0014014808319da09fc043408388aa020a043cd77056a3872002c281000a0a24666802988ae020a002c0052196092c01480870c160a1c1964029800a0ad41588dd4800b020c1448281000a115c666400585020a1c14490cb0106001415a845719e100160148083154e1da40fe83f7010e34ac685860b1a4e331c684866f05520ce422687e31a0a346412e8d15107611f431d800508ce4552865c0a104060a0400350c58e721cfc30e491992321bea7d8cfb105660a947c04fb19ee60ab47b247f78fee54824afc54f086d06a64af81a9034e3caa4afc95f21a501b60368f669ee30acc7b84f2383ae3c8a3fbc7f705663ec21f8d49f07e142de91086530efe467a857ce2b285e397a827d605129a460ca4f90850ef1405603e833a8597) (ReplayFast.packedGroup 6 0x28962d885af14492ec62298df4975f13c43554085810a16c42d684832b4e28525d6cbad1bde2ebc9718cf2975f2eb46f7845b1b16387a5d6c6ab0bf613d422a86911c3e382c5d3c4491bfe4fe422b8cf2973712342c94b8f9ada35d47ac8d7096eb16c462b4aed9b422a6e0448dde948b03fc66449c19382359a50ac5ad0b56120cad448698b5a16ac6728ceb090621a2348c47f08ca21046cc41098d2204224e0cda1054a372a4cec79b0bb51aae3558e2692df1c74a7347b1896a57e42df86da8d571aac6c082811c461aac6c087b119ee11642168df28f631aac13f8d808d571aac6f984570f61118e23e84628d570ad4696804901fa1aaa3d8ccf70f620ad469647b1807a03dc355c2a927b636a217ac33905e90d563d886aa869b0d541a682ec923f470498482310f362674b3048d991b224365628537184523662d88c210b5a309c2d78c250b5630a44b781270462053c00283870772228c03d8079004a40fc0ca89d321250fc614e83f11292175c2ef814d22bd226629e852315d91fce48f94268ee742e42094667832208940a788610cce129c3b947e78dd63b2a38fc6e51bf1196664892af193d15ee2af84850916137c871456ba34e1b7a197c21f2ac5049e2b58285044a049c10388d8824f28542bd87f30ad601f41978d37024e075401e93db051209fc31cce6b11ca0acc152942c88e724340754127865e01f425b856b142a2a6c4e0822502ee07fc73683bb0af60cbc69b814d0b3624ac2b487f300de34cc0cf86770f3e1a24346827f00f60b8438f8d2306621ab42398639178e1b84093836da2a2507a093c5f700fa05748508b751f6e138475c836d049a1fac3f3868b1132049c32c82b50f06301c39888c50f8614740738a4496eb17dc0ae88e51d7209343f5868b00023aecace88391f3d11ce03e800f08e60a747c2471f8ad6285454d89c1044a05dc0ff83d71cd90cbe2b5807b142a2a6c2b58225138205dc0a4807d001e0094255814d0b7e561c197827705d219cc16d8293128d0cbe50a85bf2b0e2a6c2b584ab044a27040bb857b0b3634cc03e827f051209dc195832f07ae3772197c9b90e3e355c37d83d7234e0cba093c12708422c6e7cf844f1f4d2a6e03e800f0012004c0a581bb139928562b580790ad6089403e906d142a25442e187672c9e47bc0078f9b138205dc4758149007a3f2c01284a9012238da4e0c07d001e04dc0b489c092a3089403e800f040e017406b8950942b0a142b548f980fa003c03d807913811fce971856a8c6b01f400784a700c227022cfc63508aa167a31ac63508a2113c74a46359d1e437a2bdc1391315039631a8a9b0af603941b087f3171e0d8c5ba86d311f213145db48f99636189c47c8bb31d6228543f98b8f1703447c4e54b1b8fe62e3c47c8bb30f1a039431a8a9b06c62dd47588a15043215ec8328bb70796272c3298b1b104a54c43568d6a963715ec07283610df123e63f98b8f0af618d454d80e506c6193c5ba47f38fe618d454d857b11f208dc29e8bb08fe715ec172958d16362edc5d9877f0fe63d945d847f39d6249a450a40e581ca1fca3a5c38f130103963a58b8f0af608dc07288f9176d03963a58b8f01ca3ac450a80c70c6a2a6c57587bd0fa2212c2bd8eb1142a47bc2b48b9b2266117c5d78e0d163611a45c083d12ce103965d38b9b0e962e3c31a8a9b09562ecc7b58bb701ca14ac5d64f6b846e23e42bd40e58e962e3c8f785691d62285431a8a9b00e615ec3bf865101ca2c6c65387c3114e48ac7b540e58ca21d2c5c791ef0ad215ec7068baf0e0603947b5c77f114e231433f872d0c4e3c7e35688dc81cb3ac450a8635153601cc3e180e48e973ac450a8635153608642bd874b07f620ac41287c311161fcc3cd807322da039c5d38b9b014e2c6c6998be309562edc5d7902317651fce5d886351e3d1d2e1dd857b07960ef47b58bb717022ec435f87132b121d2a31ac57b072615ec7588a150fe61e4431a8bb31f06598469980bb0ad22c6c5cd932d0caa3f0c313867f114e46248a48f6b171d3e0e31a8eb105d22ec47588a150c6a2ecc2bd87f3290e0f841dd8b1b2326161c5cd46358fe615ec31a82e5171e3e0c5d8857b2336148c5d64f839d622854118899f09563dac5cd8baf20d22e9a3f9ceb1142a2edc7c18bb11f562ecc17284ab171e2e6c3f98ba69f5715ecb3085690f363ac450a86531f562c6c05d80a5079e46247e188a70c4e3c427e1c6f90df6573c49d962928553eae329877f0af659842b48eb1142a0e2c5c08b9b078a1c144b480a91f3b231446187330f86223407384591e213e0e5db857b1d6228541108f9d1f062eca7d2cd3d23853e762bd86350a46339c3688bac9f37053c11289c12232463a7c1d26916360e2c5c083c50e0a49145cd4bb58b0e40aa2bdceb10af62ed417284b6976b15ec5da8b8f1f0614a45d64f8397361e247588a15043e2e9c0638f83080620ac3e180a901d13e562d98bd29f070d947e18b748af72ed42a08a9b0a522eb429d8bb117363dfc7588a151f062e3c2558bb30c521e142bd8361128620a4446867f050e13b22bdcb9b1efe2e3c758814f29b608c450a8383114605dc03d8079024625b4253820d138205fc0c98195163655045d7857b11d125b60a7851312da12a27c1cbb50a762ec42558bb30f0a3d927bfc14f0462)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68413880570b5e16ac2ab8c73192e122c240455789e2127c01781a104e2015c94695df2cc61d943b58327030e155c24587f08aaf1284138802f0b5a16ac70984cd0c02137448a846d193913c60179151064e0ca466d44df878e1f5a266c27108aa387a265c5af0b5631cc2108c96898f0c64017448189ba384a23dc27100ae122c2448e1a88d7112c13840859aea02146b64271808209c2231c68d005e180431b86ef0dda1904075427184e237ba208c49f00c21ec21d6c2811bd509c602b82b51ace00bc15b83251b95090e29a8c7c83b316b42d78b5d18e2029c531410f98ce042629b8adc820f166c0c8822b03b102f67bd8dda81031a5c08684cc80af01046898557051201042f58d128083573c017c041005e015c6c592e31a4a116c6644057a4f600be3558081005e015c2788de6805f00bc02bc457017900be017808100821aac2d685ab1a2637bc6f3872500ae21c408340578082344c3558def0102379c392802f0b5a16ac02b8107a7e2165a02bc6ab1bde02046f3810f1bbe0104689802f10ee22c402b831f1342073c08340578d561ea46f780811bce043c6ef8725017a16c42d685ab1a7e015c6ed849f191e32347e08c9280af16c42d780570822172445c40bd805e020402086ab017a344c6f78de719ba042408788931bbd043e24095a4821302f40408baf1bcd02f635584f5017903ee02f805d12e902f607d802f001e020405e8e1b19d604246a5831f1aea00ec1458e03012626840db81c3026a23d2084c0811c3600bc01c828b1126380a05ec6ab021200e405e8cf308aa387c2248dff27f20a0c70583ad1af9042607d802f0212354c679831f1afa115470f84491bfe4fe441c847b1c150426355810f017a1154438803b1076118c22481090486332c18f8cce84870a0c6b693f91ad104266a7831f1af103ee3558081008234a46908cc9090e13ec2c980fb10e200ec3d4883b19fe118c68d82711a06289468b845527f23492017c02f01fa0104522402f810201040178108820f56cc6b340bd8bf602f2017c02f0d5613d4083410f890e164a084c0fd1a25041e07e80fb8d5617ec0208d291a4202f6243810f0b25020635585ab0212132c0408d3f09f202f403e80f719ba058c578807d0b6212b457340bd8d6602ec084408981260244576408181121acc2658def02121aac2d885ad2a4a01f44d1831f01f6497466e8d671bbe020431d824308d5022635584cb1bde17d46f184df098e216c455808922ca372a044c1090996041c69f80450d56137c6f184c710be210c05e8da10112377c07e89a4820f1aac26584df1bc6131c42d88ab10ca1f343498def0bea041c6de8cd3117e1b9c6f591ab19b91ace2658def021207546e582ad1b42042407e84cb1bde07546e58edf0566359a31ec1bf0345172e22b844919de338424f8619281e237a265c4cb0b96115c672845519de1124670849f1d36503c25a85c10b65172e22b86ab09ea33cc1458455007614066778281199d132e355810901ee1dbc26584f508aa14041448e068a0303dc4d185011aa6353c1458283007634c2280c03905160a2470f44cb81ee1dbc6aa8cd7024e128c25a410980821aac6948d13021233ec01c85010516346c22a8d250996257c683845719920a0c1548cfe899701043558d1319f600e42808d290516346c2d68d1f09961052145c463108250da084c0410b9633fc02085eb00821aac27a84551a4a18f468f8d290bea0a2c68686e70f5a20c441a883b1112118c35981091a351eb602086ab007613d422a8d251a5250dc68d844927f2345a31ec03b008234a435584e910de369426345cb8082172c2f5c4571991172e02082830aaf11546924243a2c219ba020c6ab175a17d45db8041006a122c43786910486105470044238b6216b462d8449093e37d220ac5ab1a6e31a2121cbb700821aac5d6848b082a090c2fa869108aa381c22b8ce50506155a20ac0350bea122c211883510ea2e6c15a8d7508aa3864141845719d5090e2d6854f18cd01065d685eb008210b420a8557097e090c5db8bad0d5616ac392848d056a0abc6ad843718de3f046344415808217ac5d68415085a155e15a8d6c882b01043938d8b25c608f47078bb119d1090e15a8b8e808317ac5db86ab175a17d42d685ab1bbe301c6968de3082a1a4c263885d0f5a20f452784b5093e376c5128d8d008210dc4e78da10c7a172c30682731bd501062f58ddf149e1aac5d68d2d1bc612d424f8ddb09462edc263885f10e62e6c6f3885d107a301c2d785ab0aae11bc64b804103f2144a020ca251b1a090c10682731c5a37ac020845319b9293e3558bad176e34b46f184c710be21cc5cd8de70bd6377c5a68fc1149d2d365db8d2d0bd6377c2d885ad0b5e32546468f7f093e2bbcaef85411941293e2d8859b1a6e33dc6498b4d0ca2029c5278c909a6f16c42d78c6518ae127c7bf95df16bd34b62f58ddf176e2eb43558d2d1bce1c9424682af1b4234dc21b8fc118dd34de2d58c689a5b17ac6ef895f1b420abc5d64c079ace0ad45d645eb976e1aac5d684850b6217ac42288750b26301c6f385ad0b562dd46338c6919ef166c256932c980f0ad42168d8b25c635e422d8cce976f2eb435584f5176e553c15a8d6706460adc6e54bb789ea13e469f842d056a34c226fc4df1bc52ece67482891c1d) (ReplayFast.packedGroup 6 0x549403e95ac81b70104224845119b902ae9b98d3e806b07b401a40858b661b6a02bc54f2c02344201ac035010a04dc2e080ab04e2015c22a85cb0822350427b81090a9e036c20a410984e202ac01a8085026e170422a85cb0822350427b80570212036e2458dfe810b02ac087808504e2015c0d08d4f1aa6103c41887a9034a036c6a041a58156043c02b82711a96122401a849f0349068622a8270821f015c138810f091604dc0d284ab095a06820d2c08516e9068602b8271021e122c09b8085006a16b425b84a1093e0684240937116be319c3cd86d102a625320d0c05704e2043c245813723de236405585af18e231d4083823b1681043e2668035174e09c206dc44d144a332c13d8d34810b02ac06d8270806b02ac1388035010a036e27b810e810b015c01a8511034a119441d8831108a21d4055827101b625fc22b80851a620a0c6654085834202120d2c0350a2202ac13880570b5a16ac7018d43040a069c2ca8875106a21ec4bf84571c0e35b40d0c28310d1036e13880570d2217c40558e19142a353a01ac13701b616642b48271034a115401a84f70342015c0558d53056a0a04698403580ae09c423f8137006a00bc356875f0eb616c41458c5718de19f42558c6a834b04dc06d85990156041c2b4827100ae00bc356875b0b6207a40f987571a860814705848b167e315c63781a5095612b4398823f118a115c9c340db84e2015c06d84c7021316b463340db826e015c13885ad01b6081423f8b43024e0422102c0ab04e213dc6a140db805e067c06d87450b4d036e055827101b6119c02b82b71aa504de2d585ad026e09c4102842118f508162d685ab193a04de0178137084616bc2d5824318e611ac2d88c5d094a132c21e8c690b523a7c4b8871108f60812265c5510a123a7c1d3446b8b6216ac1218c5d1336108c09b802f08d6154463485a91d3e132c7c486b5190601f429c8ade899716ac2d78c73074e11ee36884de88d710f42d885ab048631742d78c73026e51849b784a8887b16ac12185b118ba16bc6398423026e015c2a7849f2bbe10f425e807d26a510f62d582e726ad090e02b80af0b5604dc5a28271026e16ac12144238b5611ec02b8137078f40549ab424388422d5211dc0570ebe069c0d28df708d634ea0d0c0ab04e213dc6a74137896a09c42d581370322132c0d08c6903da08ec25389d5067508ee055827109ee35020f6c44904e106ee34783a6834309c402b847f0916382c24f84491bfd04de13885ad0b5631ec2108c9c821f13bc6a540db89ee09c2055c27100ae0684263802f04761a748ec8243021e06842d885ab18ba31a405580db243a07fc09b869d23b21dc42528516826f08042d885ab18ba12a4284855d0f22137a06dc10f0b56090c0d080ab246a30246348123005e1ab43ad81ed03d21d5c64283c7005e08ec34e91d9022a043c2d885ab18ba266c1218191026e0cea055c10f0b56266c2d88c5d015616a406d802f04761a748ec810f0b6216ac62e8243015616a40e98c850ad206840dd850b229a12a418c8b9f0cd2575464085151811036e06d80d723e104de4ea8137207d02ae11d8243021e16ac4cd85b118ba00bc34e81a100ae1cfc3a294570846136c055935688471f647a0423b8486043c0d08123005e16ac2118c69087a08ec39c856703fe16acb0884df8a6a320a11dc1230342043c12185ab18d210f42d88c5d0846264c2d487190cce08ea21ed2650b56302401786ad0eb607b40f487571792158464283c789be2d12121c5ad0b56043c0d084f118f507664048080821f015c2d885ad021e01f409381d9048629445a780a718b5090e0ec810f024e08c40d08123005e1ab43ad85b103da07a43ab84f1133e2cf462b8c630fae0f1c1dd8c01063257520ecc1d9021e06841218127046200bc4cf851329b6155408a843c8aaf1b4448f443d829e24e403e800f064204ec4b68d15087a06522aac07d001e598c8e0843d0ed604ec8104513824600bc356875b03da07a43ab85af258a3194aeb8c7924ca30143eb4243834213c20ecc10f024e01f40d0827100ae00bc9c081d92c26131c2d6824318cd1446138805708fe122470144f184e2131c02b410f834209c402b810f098f11fc2458e0a821f068401785b10b5e043c27884ad15ae31642889235098e0c641908327236a458c89888d90a262f72288c5b1095a315c56b802f0d5a1d6c0f6859b0b322cf463182e30d0a2362278c10f04e200bc22b8511064e166c1908319236a57542784511834248d48f784c709e3003c01794a525de44c41938d7f19b1131e49b94e6821f16b408741a18b5a068423d851109e2127c2aa810f0a2200bc263832725b5131e0d0847b0a22131c02b802f06420c9c19491b52baa44c46b182b51bad15562d793712cc2319429a8c768a270d8c6db4511834211ec2d885ab18ba127c25184a1034211ec2118271083e00bc2d58511270215642ad900f08da266c28987f10da21de4a39803f0b3d144e2d5899b084600bc984890113fe18042cf4511893e068423d84230b5a16ac28895df0a26598c3b581ff0ac6327465b853916011206288935f0a25108e2d785ab18e5068601781a109e2128424f84810aae015c138848b0b7e00bc69b84dd084637d42aa859908d629947074557805e0ca402b8d7d064e0ac46eb4481805e)) (q (ReplayFast.packedGroup 6 0x1f425b418987260624598847f1682147459f418980fa280c118948705ca0b741dd8b47163212245a583d5133e2cac0c48b42894b194c9fa4489894a2d2433b8488894b0e3c8da82dd163248141e88b2a891312245a38629045e14a45a0838d23220014144827f165112265a384a5150201f416e8a03163255bc44e9197236212241488b2a89130d8424484c787a246d2252c2e305ba280c8098b18891314ec5a2447f8da211fc3468ce6890314d459f447f8912120423f448988f62d12240c07d096e1e6c11896130aae0d6a23fc3f9282111ee2978b3e887307dc21c4473845e05346e844678fd217244448cd28203119c256810088d703f41408cda88cf0a1c07e8281096a12842528d8b051212b4335807d0bba11ac69e90cd08ce1a7445295df0fb911ae79887f088cf19ac3b690cd1a7a3e2434e899282030b7c07e810105ce530c14086150ece109465982e70cea190ca4988d1283d1196aef869d28950196170868d05ce0e242dc897700ca118e7e9828c80cb0b9c34683890c9e339c36780650df2003c4498472889b012481a8efc80c7018c9f0443d8f120cba211c42308ae11547534423a1f2116c74b44119aca50321d6d5050f320eb420884150c0a450c0048d8b08460e2467344238ed61b446ac4411875a541420884158d1a4002208c60508561a341f543f5a7261be21f5cef713223d0a1d6c68d2a0a24ec7fc9629050a339a1c1cf1308aa3c6a1aace3d1c560acc718405d80ba12a21a9d33b16bd0d4678185230a7631da18fc00b0026025c03f431782da274a17bc3a71f8a1912145d10713f214ac53342838b8a3a6c24f8009002a055c25a940f0b82345213dd159268909c6016951684930cc41eb8946848b46dc8ed8f4b14e1090e9eb803d143e501c07988f2847f08c41fa423b81224c62102d4df205107ce35e91cb229907b657587c528b507a60628aea83b31294a6541cb8ee21a2416a9248821f0f8c08741bf859e0a6a087c6c3021d047634483a6821f1afc699869f04921d0c3c98ef9023a043c2ce873906320c340eb926b2ce60c5c0df91cf129e0bec94f856905c2072c0ec8d8b20d507661d3828d0c424ee436f83550969072e037890f13ca26dc417913f0f1e53f20dfc6bf0d3e1d0c3c9811d062e0c3418c926b03ae092477c91871a660b840d38fbb128e006c14d8cda834f23e4a56411d8e86047490c81a727ca48320d3c11d0e860c6482692b91136357a08ec69f04921d0c77c87930e72072c890830d074e0c5c08e835305fa0d440df892905da017401e8024823b1e4c170906b0b724ef484490fb0519043e18c81de821b01f447382e882130b041c18f0681df0b44a4f402b80560faa06dc02b257d02f6015937c81631aec3618f4081571e4464d408f80be4c3a044c1cf09e5020683781eb123501961738bd7012216e48b58da705d900d630089230bd100be0de8db2805700ac22b802f011e00d4280402f811e00d40448065005613dc01785af0b5617fc0408cef015633540b2868d026e1b846df863f0a8502ae040808f006a0a1c677408f88aa00aa020c0f7001e069401e8040806b022401a808f0126498a047c28900ca00ac27b803908aa381c1458e1e8113036c0408ce1005611541448dfa8103115c015c0db006a00bc01593731bb501067639319024e18d425a402b808200d40158cdd01ee003c0d2803d00ca048c13f82850512359c6f588fb0fc620ec04489cd263100ae0208065006a00bc015845b1bd618640408d67011e03f4684800f1bde3684a7987e31076118c54d408f805e1a3409b40818082116c1d64065806a00bc03280ab00ca00d404781c301024174a524081806a070c0178081006a070c03e925c811f019405e8035016201f4007808f01de06dc2d98f3281df0194058807d001e00d4022808f1d8e2492047c035005e0234047886106324b149b980891bc607646d740b1806a00bc0778091294a073c058831f1ef62702077c02f021202067bd802f006a0114a6b8de306320c846d78dbb017a00d4022810d0d2e0204432880f05ee0ce407782451b19042605e803501a3073c0c380d0817b036c05e802e80cb036c01a802f021e1a740d3804523b20194084811d125207b40a7850b1b9a073ca6b411d806a011401781090d3a47640f4800f022a009419081f3231e37f4030811c83e707a4007804502125494a6b85c301a21d94a3941ed806a00bc34e91d903d20c7c06d80911252142c6b482a51b450426118822b29ad019601a802f0d3a47640f4806503da07e44424065806a00bc34e91d903d2003c08a804501b6023481f80252b7a019427781091bed07b601a802f0d3a47640f481ed03fe023c05a41ed806a00bc34e91d903d20c7c02280db041a143443081570a16263c4888d69039e368c1528dcc83d30454022807d29ae3ecc0db81c32402033c0ab820c834f069c22a82891a9d043e0878d4709ba07a40f684551a9d07b606d8d4105064fe46988d4300760a2c6a941e9821e069e22b8cca834b018450f41378c02186431b410f88ae115409b810f034a00ec06d8035034e33bc67081e91d3633941458cf283d3004c03480650169069e27e8034834b13745d9413788aa04dc6bc828908ae333a0d0c07d134504de194802e81b7112406d8041089e37aa087c0fd0069036e14480da8213) (q (ReplayFast.packedGroup 6 0x18046c4450d8d421432397c07d19711c2e17d83568d5706e497745b78b1211ea285c50b20fa560a2bec0a51492194c5264575815202bc505456f8ca2162c27dd2a32a611396385931303d6200443e44cd85a20a8438783a6886322a45a98b5a81a7034c23d4141820212da069c57d0ade31ba00cc43115ca006456283cb01a60064562812f25062b7a069c43115ca04bc2668ade803304bc56f843115ca034c57082e313d6006455b83c5260e2b6200cc12f15be10c457284cd025e2b7c2188ae501a62b8417189eb24d211ec1e984fb2baa0bac2728a970452088432992151be23adc43f87590cbe204cac6833d00322b5c5718aa901ba1b949918141122d13ee0978adf08622b940698ae105c627ac934847b0442194c56e85b70e060064ac686ab15c513960978adf08622b940698ae105c627ac934847b0ca619844a092052cf20a3c55b89b50b6d085e1e782170b12194c75b87592c5512061e99548825f10c457280d315c204bc1a982e3071e0b744f591b5152e1984062920525f62adc1e9847a825f10c457280d315c22b14240812f06a5127668081e3134d04be2188ae50796034c570865309ca27ac2568ad70cbe04bc91095311b160a2445381e710ae12742179420825f10c457283cb01a62b84329865f244254c409788a703ce0d8442b921b12ca2b6a272c79b045610c457283cb01a62b843298ad90efe087c4e58935170255cc4128ad70c4e1d6432d8661111612943978a970ad215d435684fb09ca037456e88dd0322046cb1f90ee88630cec56c87e71a6611ec21885771f822b72218c7d7158a034c5708d3308f64e9441583c9086227ac3f8c0a5231110c621887d7158a034c5708d3308f64e94414888d0fce12b456b865f2a0e2b8c1c4899c88631f5c56280d315c234cc23d93a51056215c56d84ad15ae10c416f934a8fcf1afc1a947d785c627ac3f387d715bd1f9e06983812ce611ec17189eb15c246d41ea82dd156e36b454b47d78442034c57087e715c61e1416e8381152e59cc953847b242a36b42b487d68fcf034c57082e3071e27acb39847b05ba2a5c6d68ab707aa12ca3ecc3df2ce11f5e8258ab68f9b4c94173810f23f112261cd87ba81a70b9419d8353071212ac346896515b61d7c56282e115ae10c454b934b09122164037880501a60bb2244c2e713d612ac264848915ad1066330821b0832258441587c5889e35223d8c1630a251eb63f38efa896308c4aa784b108491e863d087a9a5c620523d0c75f06a501360268e088f270a3c860476f9c0a169a3b5c8ed1d9605842d5475f9b161d6eae786f88eaf10148c5435586aa42bc15a82b11d151cc600d809112f51c9606293a724b61b7e3dd8755246d021624f84b5281e57e42e085bf010908ee3288ed081f700f411d8dc701f60092341c58125050fa6062821f0f1a55b447f88230c4e465c1f4828c859719843dd87c3232e229c1658255051a189c34146b3843e086456846ab8d5e2b6234ecec50f7516b6897922f0b5915f62c7857d18cd1a5e91e92771f711a4e3cd86330ef2238a17bc4a105ed1a46b0c8fa909f243f2342c16b02de0832047c169011d00c675c8ecf00623db21cdd19710320e6a33ed5db108d19d66e0800f263200f412182851399121e12589050cea391407e8bd71cf2121c27b88388ceb092c4828e810566579c73b44879cf219d473e84871d0119d6125917d1d020acc9938e768cd70e9c8e18d090ded03ce009800901e603d4a0388f2855f3bc476582af04fe0c941878323050239c471742af9d960abc2169042855f19ac7658675055e399c1408459208919d63358ecb0502107ca0b466b84fe3b2a333c6bf1d423c8a322c7af08b61fca130c48d08f500960c391eb012206dc0e18113004a26c416783f68407080c4de4003900e1fbc19c8de500060982320d2cb0c7e4b3c80c463f8566418a31dc4131ee23efa31bc07914f518d68da87a11ee90176030805c8c5b088433080c5226a49d4164462182f2061c282803d139918560b293908bff43148d345fba09225f459b45f58a4e22d412745f185122fba2f5d38d17dd177664f85cb830a246a23ac03b1c8100e601c803728010bce179920308ea5514b0f820c8b93175caff45b1a5c247722d7d283153e23fc58445ad8f121e0c66045ab99623ab47b982a71f011676587807314e501b6137806c8b2f3b745fd44dd91fe13722cac58d01c9164e17482790e6d15869ec915312f50e961d283e48abf16142c58af08abb2c4c55192051581156e6ce89c88a87157c37184ed26a90d361a690888a27156c7c685130aba150c7c7455d8502144a2adc42d0a27144c75a8f69056a3e422a1c4590a85144e2ae8f8f0ab6144a2aec55b08aa3e322adcf9101fa01249ed8f7d055210b47b4455981261556024916e8a27144c1448e448a8709fc7224517a7b62142289c4571f1914461ec8dd88a03164491c924089e71bb4320803489e30f8c3168d8489b70f8c26d86bf06c21be426d86bf1d4113be39c873f074d0556134815489b734cc26d934889bf34cca8244dd96f24fcc9ce44db86c234cc8759504899b160456c439b83060a441cd44818ca611ec5558ac5079e1204948875924b112062c78ad888c71a34231447b890211ea265d0c7238511ee23d8b45169206245408537167d12268e8895288ff) (ReplayFast.packedGroup 6 0x4e4282423d8e861afc20a419d8f22038433b81270462267c25b87d9166a06745a88cc32c26536c2538cec833b140c0708677096e08c44cf8127001e0e7c072837f164e1b2c0a3819d1286209c4338813068e095497f8437034645342178507047a0e4c78b419d824e19cc118899f06c21afc6e483b90c9a1af4349862f052a06740f9439f8312087c330878d018a233a0c4c39f18d613c43328c230f1a1d4c521818918da2d7c314812708f602045c0856923d231ba0c4c39f18d61d4c521866518461e3427887b32cc206242b480808f6700641c48753148601cc3328c2309e20e7c63589950a56107463284b712ca26743138d3d22ea341435e80e48ea701f400c875307123e823a9c39f18d63ac4330807d0032199461184f10ea634cc23d953f1a76189c3148c6d12ca14ac63247538cca308c03e801904360e7c6358eb10cc231bc4488f008ccb19941718a428ccb13c41cf8c6b05ba039406286610ea60064097838d08f646d46d692fb0cc91d4e16e80e5018a0e7c63584f115d6404c3dd87c318da465c453838f236246d414888bb0ccb300c1ea8c6e89e331a4278853d003113c67ba839f8d1a19941728c230ea61e641c9839f18de1e0c2788c690a461bec3688c6489e30b943d9439f8cca1d4c1c987a102ba1a34173806509e231a40978231073e259499686cf0cba3fe2278c2e714860e4c17080e5018a0b94611878f20de13c423d475398da1d4c33282e5184631b43c487b382ba04bc61182e714864cb4a9f925f10651d4e29d8c688ccb0b9461182e71486006410c80730a8231b417080e509921f043e188290f6634746018c6f0cca2f7c1b1833b07f634cca9f46658d1a0df436986648e3304e4aed4035806a1bbcafd4095812a0274254465d9aae1f2c4ef45d3897a1ad40dd454d9ba642ca272c0bb0b72049c50f44b18b121392177c185014e4dd417787cf0ea621ac2a642f18dba056462088af1e7d009e0c58be50ba6009c0c58be5024e4ddc03e8a21127a029c17882130d1a0b8407280c501d21eec42980bb09624b8c32e84ab18611976937842f1ff1174e32e941a85e3009c0c58be5024e01f4178806f0ba6506c05d871885e3009c0c58be5024e01f405d802700fa28840c58be5024e4ddc921878317d61e242e9941b127a0bc438cc2e109610bc634683c9014a4b8c1788c1107b23cac22a8f2085e31ac4419418b804e01f451083610e3201bc03c807b031658e43c7924326ee04e411288eb05e215a4940483385c203920c5c0a1031658e238cd6390316009c03e8a2106c2029438c418b8ba6506c3c7802700fa288411082e101ca4a7492f87c107760f24440937707da15a40c544b1927a12c4013807d01522882258c02706c212c438cc02126ed12c6013807d144224f42588be5044203942c3929d20561f0461f88811bc112c649e802700fa28841b0812711464ddc053865d28361a342318cf90962414a2e9c02700fa288400783610e3219742e99377027208940b993171f36211a2e9c78d043e174a32ec7190f1a009c03e8a21043e0d8409393770ba702949d283c910561f543e180e9248607ac03781ab024605e2061d3a51052223441287f91056213c3e183c9014a555c3c686550ba6533c9459217194e19fc32e80c308b24f2cad884908e331c64b1c8be48e331c6432a893c8e3330fc314802700fa28840939377014a0d8433f88a70f86039c03788a3296104be093812e8c8f271c19a43af8c8e0eba38ac7150e323e92239c22f08e647bc3d1854305ca0b744c3807d096e05e421c88f3001e4c5c419812702ee052470e809f08de12844a394d90b4d12ee438807f8a920ad477f405d80fe017425d4873ac0a52dc02e4871a5c60a2487e8455223521be2fc952890db36d46cd4431a9ca10c2434c369190d21965ce85291745217e03e82e728111c6e6b08f5e86eb0c0c82d426b87ae19ec17d948d04d6449438d837490bb164483c485b850e4d62090c0510241211620382e88d2f160c34b8e4c9087411c587484185ba03922a1c2370f46331c85482370f46331c2a1480b8b3e0214322457d87be46d22a1c42d0a8514564fb89fb13ce14544f1454384fe0a0417182370f46170c8da932905ca0f741ef83250df2169c42086911182153c2be80190a86202a2bec9db1c5215f423d484183ca4cb4714423b8426029c11d483d91ee0c747e0483bab9e3f0211fc7cb232a08fa3e6d24110da48ea0b7c0911af505ae03e816f02d624920d3c1270f9a049c0d380651ee9075e09c88ea834f0e1c09c88eb024e30ec09c8225034e396c28e8c42834f069c2b4812707c6313c1eb8bfd0e0a30ec1dd8c4d11de23143e18127185201f40938a3b01520e1c09c817900de039a0d3c13924d6075c0d348358b2250941e692d0902b11042a08a588acb159440a40b984ea02e2418c53901c902e61c081390712541407e81d1038601142e1964f0ece0ba413880b8902b38e47498ea4901f0a3c97f48098d3e38423ebc27d19b51f36b1c94708c7f18fca884189824e06220d3c387034d1cc64a8919482e7052c0b9450b8d9e24621edc07d0fad0b6616682d882330464285427180161cc20dfc3db0f9900c67e68030834b02540df403b807609c207bc0f7034920061088aaa87ff086c1ff47f383ee385a3f3c1c912b11f5e0fd8daa8d43)))) (q (q (ReplayFast.packedGroup 6 0x3ef2071cac915720efc541404387b247e2002c231000900ae420804301c600ac5aa80f9002e054c9368ca882a70f7c33340f99082038c503804314b6005c963818881c7010c3ce8017047a00ac654838f05ba17840729205181900ae1fc802b0a7a2b22021c02b002e1f6402180e314c2210406282c107f22b243ce8aeb0f76465c8d8838f0bc249ca071c0e3002e00ac0c483f91592086405489851081038e021879d01c628ac1c785e081c703e400b40438fb2005cb3883d10086298407c8a2a8087005c1fc802b1592010cb3883d10fb2038c6098dad1081038e108877f014a194c9508840808759c41e887d9002e2d6c07c8b2c8057005c01580e3024e281c021819d0311010e01580e3024e521c1c8822f0f3a0b740218b5a81c7038c493838b290e0eec00b81531826303451592310b0a06220a9c0e3124e0b7400b80e505224814072801714c232a4316806f23fd03e6902884081c700ac16e8a0716aa088400b878b01ca198406288cf031100ae015801701c645240cf9487077632a453085832325038e42094872cc24ff42b483910056067c1dd932d08e6048c0d987d30f8245245308213253900aea438391045e1e7401582dd0087039400b86532cc215a41dd8661117642dc44f86ff1116142c39a86ad0bb61be432e82891b165082015c01705ba0394330802b068a296a015c217002f038c6078153187a03e4579802b00862d5c00b8a5d00e6144465687832485038e0a980f915e600ac1c480e302be32b435f899d0d25054e07c8af301c600ac00b8a5d046e0b7407280c500e606c207cc02b01c6010c5ab801714ba0294b30856901f230f44c381af181e060c0a940f981c600acb30856904620e240218b57002e29741e480810f0632b482f85990daa3724a91818908fe327c367828905de19748ca92e881c70dd4656804316ae005c52e80a5194a038c61e80f9193e1c443c783c92ada20ac3ea802b0f221afc3a483d9181e510c0c440e386ea32b48a4854715e500ae0218b57002e29740ed836f06ee2bcc0218b5703b60f3c655801714ba02940158c3d06d2038c0d585010311038e00b8a5d187a272c41587c300862d5c10980e303d614140c441ab86ee058c579415f802e297461e89cb10561f540218b5708d20622015c1db06ee2bcc0218b57079e005c52e80a5042655241e882dd181e03940c18705252a0314015881f0faa1f0c0d5815f01c50dde0218b5703b60f3c00b8a5d014a084c1ba8377187a0b7407280c5253a1eec1cd8987181d0dde0ed804316ae0ddc2c8818886ef076c00b8a5d139620ac0218b57079e1fc21bac04316ae005c52e836f896232920edccab00862d5c00b8a5d195a0dd48a48c3d07921e24ab6882b1106076c652836f0b0e06221b7cca5002e29740218b5704260fb20edd1e900862d5c00b8a5d0ad216642ee41458c6658d2021c36f15e6049c652801714ba010c61e821f03b60514656436f8a8e1a4c00b8043187a0dbc1c4879b04562974039815d03b632b43c189bb0da226744b28be3083a1b04232862f096e3d04253866b19da1af48ac80e51f464d1a1b7c5411955076e00b8d33047a329429d8caa828b05142b4878107da221c4168d1c828b05140218c3c828b005c52e8127194a088409c82250f1e06240a28c9f0ada0fb4443882d03b6100465641db802e29744cb958f181d05160c48127194a04e4112819103b60dbc0a28cac86df0eec38441b18712005c52e879d2b1a102c5ab83bb07a2038c2448c0e835f0f3c8a48cac82a7005c52e821303621f4c3e0929d108105160c4814523d232920a2c017028a14945ab41458b0e45248158c3c8087005c52e818901520b7407280c5008632b40a28af3024e329411080c8828b062416e801714ba03940548219253a062416e8043195a005c52e80a901ca031410c80c9194a04343d188910f7e1ef440987f9057a0a3c1488c0f0bc206bc1bb838f05d62f9ca238caa821b0eecaa440c98f0216142194043802e34cc08691a92811005e0c4807d15e63ac40218cad028a0b8c61e821b0f061994201836f1056208c6528857232e1e6c3a186d1095a1e9c32c8c9119662f9c5ab8d4d0b4e050c14784cf02a6338c60784292182040406480170df11d0e03e8af30d2714ac64c465983123ac43cd84ad17c61962332c07d06eb51345794145828a0b8c61e414580fa0fe41ba404380fa2bcc1718c3d043619945ab853d289a32943c894c91d6212b464880cd0cc606241f782c100fa2bcc2b48599193e061422f92710f72303c0a1814517ce010c64c466580fa2bcc69985478a7a32921bac3751f4514964dd81390a4a0a1403c93171f3608f446b4525827251ecaed8cab0a4a3262282c0a710690dd6579836113763ac41718c3d04360da465585470cca2d5c2828c910d260dd465646939a3a1d844118c0f232e0bec8df825511c1199657983691956086c1b089bb04d6136c6078cad077a0a4468e8823232e2064162945d04aa0bac470454795e60b8c61e83691956086c7588361137607ac0668c910a0a2d5c13584db181e32b41de82910e0a4cac68e45058da60b8c61e89bb0a0a09e4319862f11c2271417582fb195a1f1c607450595e6086c7589065195a34744118819252a303ca2884ad252513c6a018108882b1f342a585471a010e7e30193ea868f) (ReplayFast.packedGroup 6 0x1d402880fd095a03fc080859f22461714146824b0c89040603a82f7195d038605787e0813701d402884ad01fe026c3cd875f12ca111204dc07d00320b8c173809b01c221a461540e185c601f404d89b70032014416f84ad01c20da4080843107920f2c23d8d331915040616f809b00fa006425682e300a226dc070836917463184066878d01fa08d4a18925522c60564a2882f104aa09a4a6f82fd115e2524ab48f672a6503865c58c21185a0334200931b2ad5026e03e801900a20b7c07e82e3095a0b9c157828f013615045d18c61083230b204dcc2b1742317c643821b0a5901d602882df01fa0b8c256807d02021724119931117a6004c14f8075136e0aba03ac1010b9212b411a82331f2a026c5e9805300a2362c14082f301fa03fc07081151da61ebc0b3807484670a046c580fd095a03fc1b68d8b0502014407e80ff04663f9475e82b51ddd08ce0808281006a17246c5805105be03f417184ad01fe01f44db885b086250741dd9667053904063cd8d8b0202014407e8235095a03fc03e8487003203c401a82810c9a267448e94210466501408d8465056a20e40b38e32890f03fc07e80510f36362c2568035050219344ce891d06db0db479844458b3e470c48e42f780a21d6a08acd8b02290bce0be80350bed033e6dc86d3006a4da2028c051071232ba028c0ff01320a1c07e82e300fa0e24190831d00a239740ef82f7102a435c22d8e8a80a303f407f8099063a0c8413e8389050e0b7c11a82e32b9e01440678d7719b5033e03e88152831014607f8099050e573c2df831d030e08d439c899f0d860c0c1d38ccd0db201444dc859e80a303fc04c828704fa17dc02880fd06420e2411a84ad01c211141798053019e1ebc4ed80751da5033e03e835280a303f407f8099063a0c8413e838905be08d417184ad2b9e014424385bf019e267c18180f119d9033e0c382e71b1e530c06796212216169a067c5510aa613441d380cf0a19121e03e8e5d03be0bdc40a90bf08ae3a2a235c4ed284d11a64c4857b222d119688b8989056a39ca219c9c90ab62f2a178c23506c20eec07f807d136e4c4416f843122c6514436e8c4106220c3c95d810705e2014441d83e4886301f400c82e70802219463b8c2d190e318410d878d225e52644a9440186d214a461243e9839e02e48da40fb8272136a07ac0f501f5000e34a800311590efe1738b6d0792314a1d5c7691eda13e48024391919a0f921bac90f0dd6190217bc2e71e1108ce2f890a0822b045478984571c5d045678c8115225507de19a833107a2361a0e0c07d001e03744e992fe812f05b401f817100fa003c04b84a314f5062e34787a4826f0e3c119868d096500ae460802a80cf07540e8832a806b0704033868d0c024fa430b95fd031604dc01a868715fa23dca2541c180ce00d4a82418b80ce1a3438b8686827b4f942dc815b11090486297818a80cf1a3431782810dde00d41438121001e07040758067064e04f40fb42838a6e062209ed587026a04f466880d90b2507de93e8cda80cf048425e806705120a1c140812103820efc8da93290ed50706090800f1a0a0a1c31786ef0dda4a6c33541218c5e07041408121064e0e420e0c6ed0dde0a1c080866a8243019c317828105120a1c07e8d090ed5019e01a806702420b8c16f81f70d7e070456a88fd152a481455a90c702021de20e0c6bf03824aa20fbcad10d7e2c440e0c3cb250605062c280188243019c2dd84bc8167227c44588bc80cf02cc033812105c612f2090c0350166019c584890b077618bc14082890dda0a1c3008627159e048416f8101153e1de437f84cb265e2af2090cb09159e1e3448589f507d255b454f882906ea22347888b0c80cf18bc14486ed050e1804090814101fa4ca4993800f05d255e41ba806703ed050609081c1028107de0fb83aa82831bb43778cb3096e05043a282e31fad070631786ef006a12b400780191b16070445284a109e507063a282870b4e1c541a1877882431bb43778be3025e4d9c1158313064e07040ea8283095a003c09042839b160a246788f951e6104861408d8b0512014414386ed04f20d6431780350242342414184a71a16343c10641219b161bb437782870c021194aaf8121041a3bcc17b8343095102ce0598187050e46d431780eb1a0a11ac1dfc2e90d7a12da1c8c0fd19b502ce01a8b09050e189c1c886bf13022c3456780b3170227d2059c62f030e03ac6828035050e260456786bf161a0a0416f8a9f2aaa336c55e80b3218e4f421c8c0351612189c1c882e305be2b3c3ba8a9f0d7e198422090ab16190e4601a8a891612189c4fa83910d7e2c321c8c39117022b3a1c8c2dd24da2a7a1bbc52f049d03be07e8f16806b0a1ca1f8287006a1a340779523291103be01a80ef0b921c3c3bc40ef806a1a3403e800f0d4247a425e403585120a1c8ca87cb00fa1a3413c895b06ee03bc01a4377850e0dda077c76d0c5e0c640078327076a3344077873701d500d614382890d1a256c317919500fa003c01a8d090b260a1c0bc8377864e18d2069c43101a50dd635b810911e10dbe3cf91e484af41e412b43459cae0acc74b42ef9f62104a0edc0932b7506c69bd884917b500e601c8f6c835f01f41738655138506ae95c889a833b0a040afce53090e45f208ac08517dd03e687b83b3022a)) (q (ReplayFast.packedGroup 6 0xb9c3cf807709564544272827f283d0b1e03d82310c6d0afe255879f05ce1a3413f82e109ca428403082bf0db501de042807724c50afe48790bb1d950aee07a91eb01720a320b5c0b902d6529a155c539003109a616693b484bb029c9664247a3a6119211acf67061e0552119c53101c9089ea18815902722fa210ec3cb0e11080e09c85b083e304e4a3641e7865a0cc48f883e483bb003c05d8a1f07b63e6a0d9c2e12771061e2f98df88303289c51f836313f5050622d9228822b17f4101410b8bfa21ba07fc39301fe1be47bd8605085605e207fc60303c205e49c183f481df1da474c84f91c9102663b4961480fb12d42d290b080eb02142cf4059852635ea028c019024a11ea00ec05100fa541403a838900b2199c1dd80ef0c4e0c0c08582df003901d61c4807500b2091c35f80ab0ad201f4875805105c617d200ec361003a01f402882e30eea016404c90eb29fa137442f409986c2007403e805105c61dd402c93490a4e43c435f84c5013215a48fa40fda9ee19fa04cc05100fa0b9c81585af17da0d8c47f8b7680eb03f403a80ff01320e24077828101e323b422b8240813303c407e807d00a20b8c07f8099055e4d44417409981320c743eb40f180b20c0c078810b9cc6416a078c0fd00a201f402c830300ea03fc078810b04de0c249a4410ba91e0dc414693652c0e33e4484864b1ab903c603e885b269103be6e480588137534462a405985c6014400e807d0eea03bc04d934101e20b9c65e8b65189612d468e882b1042105441287f9109e1f5402882e7092e320405785911dea4a440c08493092a016438095b081e3014400e809b268203bc03e877501e2125c0858b37189e4374614877f25e6164408a8681216e229c44f87010faa213c3fc888b030206cc24982bf0e6a56c44de41158cc20b7c5c9410b80a254c41c2875905be2e7c5df8b1d0b221292078c0510969026e00e80ef013603c4085807d205614f49a1410b803a01f4028877501de026c078810b0b0647ec33082df1641042e085847b0796161427d410b8b120f3427d40f185ce234c03e80510eea40f41f691fb10fa1d64330888b01e20d0416f8b1681e30b7c5cb409b803a026a077c01d05ce03bc078810b022a2db41df89131911045632b83cb0b6e4a0a085c2e7022d026e085853d0135042e03e82e70a7a2c42078c0ef003a0b9c32a811708f6160c81540ef80a20b9c8ce409b80a201f4173844115162c249338ad0803b0b7c00e822701fe03f404c8321063a35dc3eb401d803a01f407784db1c7e007403e80ef09b60144173919d0a66224200ec0f10ad2026c00e821d0a660b9c00b840d1d61026e16f80f10ad20074171807d01de136c02880ff05ce042c04d83d7022a059c745411580a20b8c078856905ce0074085807d01de136c627809b01fa089c1eb818f267e045437f8723076a0c5418c83f2822b0b8c02882e700fa03bc26d8c4f01362e4c62588bb113e222c07e83d7187604545ea889d232e19841f7877f00ea036c396833f0d5a0b1c14782ab0762262208ac98304d6523462686ff0d5e3122085c2e300fa03bc26d805104360da41b1810b077604540c383cb197e09ac5f8410b85c601f407784db00a2042c1c284fb177d042e03e84db05ce275c5f68bbb197632f413587832522305c3ac81f081e3007407e82e300fa03bc26d822700a20b9c11a80f102160b7c04d821b022a05041c28016828303bc00e807d09b6089c07e823501e23ac4085c0fd05c60b7c02882e701360d8c08a821b00ea01441738141177632f460b8d1d05221c14411882522fe20643fc9287073a0aec085943304b905060288385177e15bc5cf4115879643fa04dc09b189503c611380fd003a01f407784db01e20eec0ee81910a66087402882e71d62005c33091fb1946179a078c01d01fa03bc03a80ff02ce14cc8048e971d16159419188391cbd007607e82e300fa03bc26d822701e2007408a8569046a09a416f8140822b0b7c03e80ef09b60b8c178811500a20b9c1798ad1152a2b5433088bb1d6e22740f394fd232e132c11942f380fa0b9c17942f180fa03bc26d82e300a20b9c5848b0d159e09a416f83cb153e13ec33088bb03ce42dc44e86ff232e08ce923933881e301f407784db05c603f4078822700ea014417382330ad20bc44858b09161a2b3c13482df07960f5c9f7933f153e13ec85f8d2723b222ec79e90cf113e13a482a42f18ad201f407784db01fa03c4113811507ae4cfc0c38d2705be01f417382f105e7088c94183cb1622103455242f185c6014403e8526822b0b8c03e82e725e24a0c16f811515a108ce03e80ef09b60b8c07e8227046608d413482df02820a6c941939b20c109a6028807d05ce2c245868acf157a0b7caaa8a9e846b0f5c8e6414180fa03bc26d82e702822c442c08016828301f411380ef09b60b8c07e8233046a050456a423580fa088c1c28141154908ce1dd91cd25e103be07780fd055d03be16f805100ea58140779014835f0cc4b1e910f1e4d045654a8ad5240a2ad2080d2051579026e6278b93240a2ff203ac07501fe573c04c40759b16014403e95cf1ff9014607f82df00a201d4080809b1f5e10b4146930b279e09b42e684248137014403a810112ca026c07e82e3095a03fc2cf912326220a34125880b1e3206bc21141018136) (q (ReplayFast.packedGroup 6 0x13b40c4804109ee104a020c03302d6422a019c053008200cc209836102ca42a400c40538066104c0208097217a13dc0294041812e42f486b848b1e5613b404984571d1201047354053812e014c85e409f843e03f204bc42d00660d84ae783348067025c744803308ae42f2019c42d0c820d84019875121ad025e04b827f0346190204bd2e30272025c07b8e6a812f09fc320408f850a004202bc2852115014e41c8ff280673fcc07a8e89005a00748f5802521ae070c0db805312ae40b47f985f92116093401987e320e21fbc403833904b60bd41608395272d00ce31f801d0122011408991eb038606dc4ab82ba804b01140124023801e023c02b40118d1a00440ee827f01ae01e41728097004603cc34680eb05ce3bec1708033011e05b4aee80ec806703ac1728077006614ec29a8be48067035c34680f3012e03ac172807705ce027c11280331db204848e3409f81ae4c5c011809701e61a3477d82e10fe621841174097813e025c08a80f301d6035c172807904fe0b840ee81af01db0b9c007808f02da25cc1af802701da173c0f08464813f03ac06b868d04ee03cc09586e50bde045433b827f0866037c30782df0c56225c44a87270fda2224aa786e50bde0b9c0079317087216ac04f89bd1b7a001c198811f1da904ae08a80f304fe12ea08ac68d00220454011832501e61a349c982de822b1a34011832505c242ec17280eb03ba0c9c0199393004e2394270920912aa06ea019c023049604541938032822b045412581dd01e604cc09585aa8267092c079868d01ae0b9c007808f02da04cc00389732a9e0b7a08ac24b03ba03cc3468123022a3bec019812b85c206ba08ac24b04ee04ac15a82a7006e048c0ee80eb0cee17cc12788710dca1c7c08a860f206e22cc812424f8496048c019412b8246092c0ee80f304ee1a34075812b1dd210cc019812304963bb445986e5022a3b9a095c68d01e6092c2f680eb1b7e1f943d586770256183c375862a82571a34079824b0bda03ac6df87eb0d1600dc09181dd00463bec0958033066104ae0918313116622dc7a9403380460c4c07982770d1a03ac06b815d006600dc09584f7272617dc6df87e9102e0a6415a82bf2066093c87c42999dca3ce4782824f8dd6022a019c677006617b47578eb31d82183c19c86eb06d618ac40b8894806719dc15a80331ef2093c7df412b806e0a6415a82bf272a041481d861502560ce42e387b6857f19dc813824f21050a6601b86770bda4e440828ee11e1a093e30786eb030d08be03b884683bb09dc06b8077029a1794a18884680fb08bc1f8402381e609dc34680d70046266413f92e3049d008e13f81dd01ae4b8c13f809701e6336c1709605068e1a3c344868d00ee10e4127832b1a56130c90385090ace0a642d2807d00450a662d19218849f190422a844f1ff23fbc87041dd81e6336c06b82e7001e023c0b689730266001a098c0a51ff103ce93d81311ff600f413b868d01ae0b9c00780f3249247f4ad784e70c120c4c079813104ee035c34689991ff618e2079c2e701e602ea0ebcfbd004d03ce03b81d701e60b9c25a86691ff613f4032868f07c64f9412482e7278207748dd90ac83af03ac172868d00ca0b9c27e8ffb065604c43fb82e71ff613f401389af08aa18ec3a884eb222904c601e82e722a6024409840eb85ce03ac06b807700f2075c04b889327fa07749718fc906a1075e0758ffb05ce00f428b40eb81d601dc173809703ae1a349718383055e364478b847b26ae029429d8a4a83af4b8c14490a08263035c09c82e7001e2732075c0d700ee12d404b81390e6210e44ea884681af01dca82868d00ee26fc12783771131025e34680108047008c0c44057807e0c5a008d2e3012e0a6403b879905ce1ad425a8ce70df21b4cb148011262e12a415f838b044a348c02b813105ce08f403b800f0b42403c00340118df226fc09c92c50021025e14c807705ce1ad425a800f19ce58a40758079012e12a406b91c881d7339cb14807705ce1e6435a84b505324c5c254806503ae470c28586f9001e0b8c178846d01d50bc667386f90d3226fc26942e380464cb47fc42bf8b46153c008d1c30f32142c37c82e7001e168c4d580110b510a66032827f05be0b9c03b806527ae0b844df87dd19ce58a437c869925921ad425a9605053621cc45284a9261e08040fd933f23a6365a03bd2e300ed037e77d844f032d01de34682e7001e09fc17084e505c601dc093822b27ae4b2414d818f11ea4cfa03bc0770d1a09fc17082e305ce139434484ab0f3e003c06f807b04620dbc9ff807913a605a40a7814d25f23fe447281af12460ac473590bb0e8a15ac1d341af835e0cd206fc0770d1a09fc170827705c60b9c27282bf09560b949eb96430536175c2e785df275a3fe4591867b01be0e8c1ab808f0661037e17282bf05ce4f5c14d84e51ff22c8c33d83130fe6236a03bc68d04fe0b8417182e709ca12ac3cf800f0c9e1bec4df86cd2c52037c7fc88e500ee4f5c96482b1056a39ac3f98aad17e64cb203bc68d04fe1e7c37d82e709560b8403b82e30c9e26fc06f86cd2386142c37c868905ca003c03d823106de4ffc03c82c713a6006c14c8169060a1afca5c429980360a64008876e81bf049c11593d71aa24b24a4e80df122d0b8e17384e505bf090422a8efa80ef) (ReplayFast.packedGroup 6 0x17f41ec86bf0f22193437b85db219a2484366860704c20a043469213002a07ca303c289064618140f982608c0b002400992ef046212b20f9c7db03e60ba2300d26115cd17f634680f28bf71afc05545f9802e48cc41587c3099e039a2fac0a9078d17ce0a48f6e8be300f48b892d521d117b60df8cf48bd70b844bb45e99c86471212ec21304b909ae1be826a8bcf04e4310412b8256179a262c1390989178e09c91e2800b049c002419d850e06722eec8711d55092612483348bab17ac2cf406d84fe01b22e9c5ef0e3d14b613f852c8b9b579c7e3439b87860e6a292c52503450476347811c8adb15b43468ad106b609822b6d0810ad9171e3cd93c68b8b116c3d7456d8ada2b4a1adcac906b61e6c29a8ad286b700641738ac90b8a34cc56a865106b602a4a2d435b8b8a2f8c566822b003234cc56a86510efe2b24426884f1186229cacb85e30d5a1abc54a8ad306b6435488b45c580320b9c53f80a7159210840d186551e7614d486a8ad28adb14d4564403b897a412401d856c8b731af42b345b78d5614ca2d8d34d1f6915d62ba847b014a0da22d7c8c903d610d22d4c3db03764cc421945a58ce652ba007c671001d0dde09c95db06ed015e02b8fec899b133414d4041ac0a0102134ccf90f6a09a47e8447585ca0ac21c2c3090a6a0e1201dc21f05e900e623a803b0071168e2d1810f0345168e99281a2880b068c699805301e506f60de8287050a10140d181d5017203cc1308d3309fa4b9418e8fbd1122108a0dec1bd00ca0a1c142827d0346075405c819f2c9e12d42cf849f063a104401d8fbd0b7a06243f58e910d1652a400041bd834606f40ea81c9839258fa007c00f0cd9007600e93c28b43003ca1a4025803a0092011c01d0045060600e818083cf003c0f342bb803a0aea163c00f058d04f600e813c8057007401541db803a076a003c00f000d167600e941489cb00742724593803a174a11ec01d047909ae007826a8b13003c38a4515803a14522c2c00f154d160e00e88448b0300742ea405d803a01722bdc01d0ce915d600e85748997003c265456d803a17ea2b5c00f11c5158600e85608acf0074668455b803a1672145c01d05150c7e00e831e848700741214063803a018a087c01d021d072e00e81ca8aa7007459142d5803a0b522a8c01d1c4902c600780b08157003c055454f803a46b20fec01d03f900a600e80288a9b003c8f840b7803a02da0c9c00f032502d600e80b48a9300749d14547803a28da299c01d261d14b600e800f1b05149e00e92c08a4b00743f34519803a41b2169c01d05a5145e00e90948a1b003c28c450b803a46a2282c01d1bb9140600e860689fb00749e444f7801e2742151c01d054513ce00e8884848b007412244eb801e1b5a274c00f2041071600e81c489cf003c81f44df803a276226ec01d0b71134600e91c6899f007499644c5801e2732261c01d17c10d0e0078342897b00744be44bb803a258a25cc00f1a790e5e00e8396896f0074ad64195801e0652259c00f1f3112b60078f86894b00744f244a3801e259a245c01d26f1122600788f4817f003c05f4487801e3b3223ec00f1c590ba600e82e88473007411c446d803a27ba222c01d13ed10fe00e8a0e887300745174433803a28b2218c01d145110ae00e8a30883700744f34419801e17a220ac01d142d103600e89fc8803007450e43f5803a284a1f8c01d14210f6e00e8a188783007452a43bf803a294a1dac01d14a10ec600e89ec873b007451a4399803a27ea1cac01d14dd0e1600e8a608707007452f4377803a295a1b6c01d14810dae00e8a4686d300745254363803a288a1afc01d13c50d4600e8a1a868300744fa433f803a27c218bc01d13f10c2600e8a768607007450042fd803a278217bc01d14150bd600e8a0885e7007453942f1803a29d2173c01d13d10b8e00e8a38857f007451d42b1803a28f2153c01d14090a6600e8a0c84c3007425b424f803a12e2117c01d146507d600e8a7083c3007451f41df803a29320eec01d14d906ee00e8a68835f00744f941ab803a29aa007c01d001d06a670a8d4482db10fc7b3416ba34a190c85341658a9a3faa0a1c3d3224a1782028c051031104ce32a8188825b050c1cc40f781ee2672095cb9519464fb2090cb1b089211547d6411595a614ac62240bb817604541aa40bb822a39a405d801d17ae506208fc01d17ae39a208ac42d1d06041605d8455006503d600e93fa817702ec6c58e82817700d474682811caa1a3474584f5083e0074305883908fa12dc24f8e8680ff152403f81f480a756fc047805300ca34cc0e8867d09bd014e5b092190e2206ac8c087130e9e0b9c17093cd1ff602ec08780f5050a0c849b9868d0bee1fdc7348ff108361164029863b0ea204b4082908281eb0b9c5b080bb1ff606ac90c871305c24f3400880f510a1044e346859e81f7053400894ac81ef00d44b240f586c2136c07d91e281e7007425e40ed806a0a32075c2b305623cea06bc1cf294d015e6c58056812f40d4019405780664b8c22d8e54808348d41e0918325f900ce02080a10066422c86b827d0c7d014e20980410142435c86981a903be0982020c01d1e56010435c94190066015a020c0332116007402090bd00a6104c05c94650e5e5292029d0d7008242f4276937321b213e40c44041a1ae))))) (q (q (q (ReplayFast.packedGroup 6 0x12008c5db08210006346800105c201d40d1801109da581409d4011802201ac085411986d62e7c1e393a680d701ac0ae833a80d701d423d82e5000a08540d182e1002209f403583610d1a12ac1e48efb07f60a3c4119197023200640ac80a500e638ea0acc3f51a9a0db208cc387002101d603a8011070e01ac000868d2c9e12d419d84ed093e167c2ac8d611ec212340b8407580220e1c03a8283003101d6170806b00021a34276960500ea156409d406b850a0042000c011050a1a34000801100d63a9c08c954f1f7d04660b1810b870e0062035c68d084500063468ea708461a34ae7954f1f7e10b40b1868d2032446c08584f9137a3d343f5868b0002067c05395bf1ebd0046008846302321a340ac84ed02d201ac08c868d0ab21c6a0acc06b00221a347af927b084501ae00884630d1a0564753842308a2440c03591230bd612acaa781792a09056600884630d1a046427696070b3e109408c868d09da02840ac842702dd05c62288ea282df1a3408c84ed0022118c0b4d6070b3d056600884630d1a094c4bc413b8d1a3fec77d411980220b847fd838b0f421a3408c879f0956448c71087b525d60ad41599053006613744d48525069a05ba08cc4b50d1a0b941708ffb0f4204642cf84ab00320e2c3d081b300d6188c22384a70dba056408e813b02d213cc01789a905de21440b08e6e82d3190485d8efa827708e40d1820d075e3d1208cc2e11ff60464098c6690d1a1e8471087b5026204e44d984a90552581440841318346451a08cc68d05c20b947fd838b0f4206cc0358623088e24fc11386dd2b7e047408c8d95017d04661d28640822f00a42a984a5138606c40434113a24652ec16d41118222044c07f8fd52bd22dc2089c27f01fd044697180ff81fe39e4088842d1ca50446125815e81ff107c0ce8e7f08aa39e207cc9570a99034e3c688e8807f0e1c01f40958b8a11aa01fc13b2a9e00fc4518231024e46540bd87cb047e12b404a966106de47a48f2851923de1d8c3b380bd01f2158c0698e7d08ae425a07cc92b0232403a05ec027017a167c4ef8119234e0eca05ed5fd0d0e03e204ac03f024e1814aa788a3012a12ac2218112812b00fc118813b095a044405e823f0f9605ecaa788a3024e16fc130809501fe45244cf8d390b3e076457c849f13721bd438986a7201a045c0c480271e2d045e2349131022d03fe13080950b7e00fc118813b095a049c302817b2a9e228c2d3846f210a04c40ec8cf908520a341258543201a191407f413188de08fc807914d0b4a0a342a182e8812b00fc118813b095a044405e81270c0a228cafe938d177202542d3900f08de1db42744095824e1814451938d046204ec2569149012a19cc1744095812a16e205ed195114608c43cd80bd0df243349b486cd0d1a0984254847109710446118803f027612b409386052a9e228c088879b017a1afc2d3813104c217ac17641318686403a088c327065200fc09381a3006a08fc3e58231051a17fc48182cd19b500fe1188171007e01dc08889010772139c130411182e201e4088807704c205a401f823104ee0704174411182e204448f28201024e0b1c0cc91490b4d0446088820102e21d9c098817509520c7c0034175807e01840ca81710262064c24f85bf0f461e543bd817f0342048c093954f01a6229423d8005226220049d5912e826301dc1304117925a553c3b940ffa262082c0c480ff070e1ea432e91a707ca24b207fc393017b197430c861f0df5007e2cd9074800b12c4134879b000a0054486812704620e4c07f801f0cba02f4170847b045e068c05281171ff20a24a1040bd84d22434002839304621e6c00f865d024e11ec07f822f034602942b38ff8803f18bc36786fa800b09a41178005003e0dfc00a94810c9e0df400c8ded171630aca188965018a0a2413982cb15d5007e00286dd04d208bc616801f26160dec7ff825522462e2c25580c52ad630aa00fcc2d0a820062002c269030a08bc00f8b8b179e09a423d81ad18561e7c34684ab1842198c0c484bf185e11fc2c78545185a49e436485390efa02f400c8bf70462053c002818d02ea066c21488610db252ec09844bf897e06220d6c189035a12fe00a84be835b06b423d447f8312169c8f2847e8a8b09a40c4855708ff14dc00c41ad803e2e2c330822f018a181a00fc01f04d21e6c258401f85c2007c11781ad08f6200423f95a3184111fe0d6847f096330b429a818888ff19cc36883a708fe309c1c4858888ff08bc00a8c2f08f60b8495e8c2a835b09a40c2c283025d007e1348189003e14dc097401f83121ef43e8826908f606146138537003208c44cf8c2f0b1e06b41348231133e30bc0a7880110c216d40cd8199000e2fdc00f8c7e835b037423f418588f606243de87d1045e15dc0c284b1003202940d644b183121eec43584b120be12fe29a8c2c896309a4118854508f630bc2d3854b0b8612fc498438b8f420bb2134c0f3045e183c00a8c2f185209a4258847a84d3183c11780650f321a347fd808f0b2601cc00c838b072608943188cdf0ebe0a346cf82688b27183c0478ffb05c230a4032835511da42ec2c985230da23092307cc290a7630b2303d2fb185d18060d18ebe8bfb04e40de81788bb70ad421140158d7e005480041f3802e1804564401587121a341448667047a) (ReplayFast.packedGroup 6 0x3cd207dc08f030a00dc7fd86890d1e1e0c68e83fd041e086c1b0846304aa46fcab2880310ae06441cb8139295a03ec0a4951b04910646937842f0d1a049c097845f0cae06bc710859b032258fa0c6c3c1077e3474093821b0761061e1ed8401024e347410d835e830b00047fd80bb08a600dc066926f02322164147880519b646fc12a846306c20ff48ef878302e105d601b801d05c23fec00083cb07821004066813b02e7113c08c413b855a0a940854041803a12d201bc01d05c23fec172868d000a00dc1ce80a9008230dc029813b00ea3cd4b02809509360faa09dc037003a0b940208c3705c22e341ce80c5000a02a461984af0f76465c09d81bf17f20a441648755086a15fc618413b85ca001400e8037073a02a41708b8d018a30cc25787bd0fa2010461b8b330b0e510c21a8bf90f0e144461a404185ca00741708037171a0e74062800501520104619848b0191010617280050cae007401b839d01521a3403a80410346391c71e4041803a00dc17285bb000a195c1708b8d073a031405481a7158e07b4618403785ca00141708001006e1eec3de8853109604ec1f880a9018e01dc5c980411722117c24c844b091e124458b86571a662e5a020c2e105ca04ec03b8b9300ea00dc3de87f9000a3fec347868d00823cd45f181a280830a3c020859b0b322c5c84e8b96827700dc3dd8853232e007433180cd059246fc937828f04aa12d408fcffb00021a3403a846308a63cd40de8e68806f0b9400282e1000201dc01b80a9018e097496680e70432047c09d845300de3fec3468131023104ee54a81a7162d0466331811924dd047e03b803705ca001405492cd0432039c170800100a6068c0d38a9515aa195c229926f10aa212ca2d8ac8806f0b941708ffb0d1a0fc415f8075023e0b9c01b80650a820ac201bc07505c20b941f880cd0cc63fec000868d1e6a0a3c01b82c8823f033433182bf034e00fc0d18c7f1e6a0b8c14789530233373c1644077803a16ec25a40378f8a200a00ec119006e007434684ab05c23fec172808f023e3cd40b982bf03c205d40df803b060602bc2c3807723f2573c09d4175ac0a35cc04a41738d1a3fec04782e505c212ac00e80370232047c79a80a902e635cc49d417385c20464172868d095605d45c980c51ff6007401b808f023e05cc0548f35051e06fc01d929d0f76465c16282550bda118a0bac2e50d1a3fec17084ab003a00dc08c808f023e05cc00a963882e702a45cb8c4f018a088425787bb0f82465c440817307da1d549238f3482e715a459d8571008207c4476807315a9047e0298065189e14ec62a4119806e007425582e10232047c0ba8173177e2da405480c5030a019465f8541087a2c341b0836501f62fc20c2c1190d1a12ac00e811f02e62da401b817505c22efc3588c19031e02a40478ffb0d1e000422d8f35075a0fac38c83552176089457c417382ea047c08c803709560b841728001002a05cc58e80a916ce0314375843c82e705d402980370956023c0b980a9075905d608f8119003a12ac0fa82f5011e08f40ba417380a60b8434783870272089407d8cdf0406118c0b9873d211105d61ca83770a820d0208fc1190d1a12ac08f853d0a4614ec0ba818505ee0c5c0478376830b1afc11e8a911f2e2a120bac01d05320e64184808f23fd05c602980650611047e01b8ffb0002023c054845b023d05be0758ece82d30d84029806503462f14552836501f62dea08fc78f0446039c3e08829225e11541dd8345023e0d520a0c78f0281046601b8bb5033e068c01b801d0d1a12ac1708ffb000204640fa808f015e04ec22d8f3506aa0f646b9413b811e068c346893a8233067c0d1801d0d1a12ac1708ffb05ca17d408c9341177e023c09d41198d1a12ac0cf85f503460b847fd82e5002a04643c48bbd011e0f2409dc72502630a3c79a4119879212ac0cf85f505ca12f401b82e1225e497c4158595231100de00e84ab05c20b940008005027611ec01b803b02320dac5cf8c850f8202941e480151052497c64186e907f500de17284ab003a00dc0b481df02620e4c29d836882d30b94002878f044604ec23d801d05c200040b48131002a0d84201853b1056116c20b8ba2826304ec17282e10d1a12ac00e8037011e3fec34484630f4204c467c81b30c4624fc36e811d017e1bf43049131062650620b4d305174904ee17282e10956007401b808f1ff60e1c07d8463277204c201bc0190a7a321400a9462803b12ac17082e5003a001401b82a30032347441587c30a7a0dac0f48b9e806f007401b83870f4100de1c3801d011e0b9400287210d1a12ac1708ffb08c604c467c81b30dba03ec1b981a308f64a641e683c713b90076000845b0cae023c34684230cae023c2558ffb05ca007405480e71c7a1f0403281a325ca20a473485fd139653f200ec08f0e4212ac1708ffb05ca00dc00e82bf0ad2071412283cb0322010405d81c911d9007625582e5006e0afc1e58657011e3fec09d8ea501764c9c4768e3d051e007417c81cd03a64cfc219413b88b60002085c45b1cbd00de32b808f1ff6000434686770a76116c2118e5f2b9e553c2ee8e4b006e26f4233818680ef0eec08587d110fa01da085c3bb2506487c1ec843080ef4a0c2dd83ed0f0e11d435f868d2b720b8c28d854680eb0a1403b406b8792)) (q (ReplayFast.packedGroup 6 0x26c15880a9078a1084399417f81462ffc0bf81831672166c6998c55185a30fc2c58191013608acb1f842121e9028e0518191056230b46998b39014e068c32a85991eb6163461f40a3985a1c74158819118aa026c05482690456166c91f8253012645bc02280a284d3064462a877f05622ce452c82618b22097642e88a7118a48b2129c59b1eb6162c61f424f97b62acc5fa4249825a02940ba4245925a3c940c441dda7720772084c361068e136a03ac109218a0b3403a423d8e561ca42ee42398732194c0d3422f95ee194c00b41338266005a113c7a32b0d045e2dd80f28003000408b40f5800203d2112c0010bf107ce00081f2817b000405e402b800200aa00bc001002d088e0008514842b00042c1420f80021602105c00110850176000805c840700042d641f580021aca0f8c0011d9107b6000855a83d3000416a41e1800215420efc0010a910776000852683b3000416941cd8002142a0e4c0010a09071e0008500838b000496f41c1800213f20dfc0012bf906ee00093d2836700044e141b1800250220d6c00105d1069e00084448343000455f419f8002306a0cec0011541066e0008ae883330004587419580022c220c8c00118a106360008afa830f0004558418580022a2a0c0c001178105d600082f282e70004178417180022e120b4c001196905660008bba82830004581413b80022b42097c00116d904b60008b6a82570004130411f8002321a08ec001162104660008c1c821f00045e1410b8002330207dc001086e13f4aa2850081f31d1407995490002023c07c80f30b32580421b82db05d103ce00080f281f3000439f87390c3a161407d810f1a66093c238826f01f209d4a6c40f9abee071c07c40fb84de1d1439f87390c3a023c49184ef0fbe47b40d18cda811f000425090e50b32093a03bd2ab061101d605f864b08310196243835680a73d241f2404381520e0a020c2e70836423c18b403b82ae13fca5540378d2e48fc095401d8dc62bd2008c45b022100063468011008201d400083eb0002010403a8011007600dc00e82e11ff61a3405480a5256a1e8423d8361025e01cc0214001808201d401b803b043e007417080a10346049c00080530f761f048cb882913960fec8978361011e1d54976846280a7087c07380e9274e01cc0638a98800301040d1812700ca014c0508075007600dc1708ffb00020f2c09d80fb00ee2f142a08aa481f700047fd804100ea04ec01b83cb014200ec170836108c6095404780c50d3a4e9a047c06500a62f142a0816880ef03149d386df065d010e10f835507760fec41587c322da13245cc4011811e00dc01d821f003a3fec000868d2246118c1b08011005e0eec1fd882b0f86116c9cf8f34805f116c7344011811e0074891846306c201dc01d803705c23fec34780010d1a44ec2a7801100ca26a415d92e5023a247436d861b13721424a55863d122e0e1c115802f164a010ca0c830d02820f2c2718ca880230074170808f1ff61a3c000868d019a42ec36d800900260a7c2e791430021033622d8354815b3b4c0758f2480ef014c7fd868d00ee3cd400e82e10d1e44ec38986db0012004c6b7829e80ef014c7fd868d0023004449d4043818e03145d58ba90a7e2a6201dc01d05c23fec347868d01f600ec03a81a31e6a581403b80ad019a44ec38986db001202548a08042819b1a347fd803b00ea03ec0d180011cb20fac22d844f056a3a72056c68d1ff600ec03a80fb03463cd4147801d05c200041fa836d019a05ca03bc0fb0076068c03a801d1ff61a3403b8463224602b43d0914e815b00ec00e807500ee118c891868d01f6068c1f58077023e03ec17284c30d1a3fec01d807503463cd4147801d05c2000433b80ad015e0a9c2068299019a353492b865702321ffc241810b0c1a222c2e98734823f00ec00e807508c6448c170868d1ff603ec0d18f352c0a00040af890708a61e848518f15090a427a03bc0fb05ca130c01b836100ee0ff48ef84bb0f060e4c18440778d1a3fec01d807501f6068c79a828f003a0b844118825232e1fe40ac8389070a42741538d4d081900ee07d8077006e007417082e50d1a0efc1ed82f5019a00ec6a6828f023e07d40ba828502e20e1c1b8875706820d8c09681ba82eb01dc00e83bf05c20f6c07d80370d1a0b9401d91bf04aa023c231411f80ee00741df82e107b61a34172803701f600ec6a6828f2a1210cc7fd805307b2336a01dc2f5079200ec8cb8823248244bc1fd81f50f120d846e4839481f701dc01b801d05c203ec0df8d3308660efc1ed83bd2ace542422e87ff28ae206c2d440fb811e0b840ba80fb1056208c42b91970302061408f81df08024abc956950903ba11744b7842a830b0604047817501f605c4411919700ee0b841ed950907ae10ca08fc181011e05d407d882b10ae05c44119197006e00741708ffb0d1a08ac0c28187023e195c4a58fcf1e6a0a3cb0290bb1a9a539c20a411f803a0b841fa81590f4249bc1478275023d061e71092eb0cae0a3c0ac4185803a0b847fd868f0d1a448c8aa8463037a3cd20c0c08f02ea01dc01b801d0d1e0f041df812706da0ec432b821b267a2f8c1da4171800205d422d80ba81f7007401b8077031a0b840c3808f1ff61a2434782e50d1a061407d81f5024e0e6410d83ff07f605c418481812252) (q (ReplayFast.packedGroup 6 0x548e1828d0df2077484480092282167a00ac38f019e03dc01a93690d9a00548ec81f6802b47bc1c787a3006a04ac00686330ad646d46c580f70056074c00286050b4e1f6c4d5400d846e0e3c14491ef236a1be49719327064e0f4406782dd01ee11cc6a882de800b003400a82090b321e54699800500961cf43a28041009a0144144806b099e445c69c91e129be228c8b1899d126652947f083df0aa60aba035cf3b08ae38f2028cdc926aa15d479d84551ebd0136025831b0029012e00a804d0642012c00680150412013401a86411ef6199c0028d3306ea15d422a8f3a809b003400a82090096336c3ca8d330bb211843a481a5099a1c3c1d794a5111e1a141bd86a680971e540068599002a01ac0258667000a0824699842d065209f41408543048a17649aa91f2800b00140068133002a08242cc85c10f2a1cf43a283230082119469c91e1126601340a7870700fe13d4120404d801a166400a91e10bbe34e410485c10ad234cca52831b07be0f6487582a1014e026c05582ae8083553c00a4005801a04cc00a82090b321e54025806b008200140288641006a0132035d1e127021c343a44005809604cc00a804100a20134190800d002a0824025804100a234cc23d86270cce16642b48375236a0da408f8c7d000a19e42e5404d801a00541048cdb0b821e5469985d90e9211940d283af25c60134342823f0d4d0146025800d002a0824699842d065209f42a182450bb244c2025c00d002a08242cc85c11a6610dcb008cdb07ee00fc025813e80830034099801504120104aa7846880833dec1948ed305663c9200ac00d0b3234cc00a827d008203e418e8287080a01d410280510c8201ac22a80ac80a30c74ae781891f6e09f4270838700a20acc20940758082573c00680751a66005402085990b82062418e86bf011e104c4ae80512abe0a149b6408fa262302c8a482aa80eb0054020800d080a0a1c07c806b050a0252035d5cf008300546998795001a1664035804108c20ccc2ec94df0e921c3413d866707021dcc8f985390a3e0e1c29083c91509010613e83610ad20eec0de83df07b20e241c3809b00ea0a3c29b804105ce2b3409d8ab50152195440e404180520fec4118819008229f49278a86808302bc12b804080eb16ac27c807e80d7552c0d6806b0ce604aa035c0152a9601d4006806b070e0dc40d68d8b1a66133c1ec92e30b821bd4047809901ba04aa04cc1bd038e44dc150820d1baa143c1f5408f8b9e109203ac00d00d600542e087951a660ccc2ec83e700ea4f8c05b834b128d01d600a8371002a1e543a4870f0bb20ccc13e920d00360a8466d406b802a0e04699800d0b32005403a806b013217640c481a30b2e023c79240998312020c0de828513b6023eb0080fa80eb005413e800d0b32230434883ab29be0ccc0de83df006253cc3f187ef050a0a1c13a81ad01de02649db8f7680d70e1c00ac00d0b821e542be806b00ea00541dc903902f2262c13f8289066a53641168dc907b2251c0c48027264e023c78b40158f2a00342e0857d00d601d42cc85691a66005405388c10312028c3338333066a0bec13f859710da11b455c8a8315924ccc57a40a7a9be458c495924d09a500563ca800d0b8215f403580750b3215a405388c11f26537c19983d90d220054055899d083a134a055c6550365029e3ca800d0b8215f403580751a6606240518667066a009c0d1827f0a26421c07f85d902c6038a051c00d031201ac2be8d3307764c9c26780831c523d3c1448dc90b622d641c18225187d020e00b846d1506030c5644075a5c610b46c5833529b20f6414681d903d2077c691406b8afa00340358d8b00e901ae035800d01f21afc2be85c11a6604ac05884ef210a05dc0288afd0dba020c0d18f16810734cc00685690366009c3f084a5024a15b43c6808080d700342be803500d601d621692e30d761b0c07c828d00ea06b2035c00d0e8a104c0358d3301f2068c75d406b8afa34cc035400d8f2a4794006866715fa04ac006874f0d861e543a680bf0d764ae447b843b289501ae035847a801b003413a800d070e0e241078795063a47d48cc87470e1a1c3c1ec883d0f2a170c0fc81fb05b60a8400d84d922b900363ca91e5001a020c05580d3001a1e5469983df07b2068c2fd80a7286203848fa91990146062445291cb03c102ae069800d1a660f7c193831123ea0d6405580a681c30c4c9b040d3801a1e5469980d303463c64041cd8b25c6020a069c18900a2144c19387772a9e1b1a053c1a3004e1f840d989b70aa6163423b400d81a603843ca87470e1a00341ef8279014e05fa006c42d084e553c006921281c3573c11d80d301c21e5439d861d1a6609b416681a3055d03863ca873b0c3a034c11d826d05ba1afc01387951a6647944db87e101c2094a11dc26507be06b20bfc79509ee09bc30440d384c647bc0d640a784ce06b2051c74716c6138a00acd33002a026e0c4801908f6049400291310a72047c1b48c1501a501c607980a3013647cc04d8b39185a30fc2c680a317fe0644158823b18aa1664053817f26ea1f4c3e080710c0204948f48ad284a7068c79b4071967230b461f858d18aa0ac405391e915a65294af18f2906220c9c1918f0b1eba3b5c653869500e245ea04dcd3301462ffc61f8c55185a162c38281910efe) (ReplayFast.packedGroup 6 0x4e41f481b7026a47543b2876305ba00dc103808d09ce122425180d100c603b473d80510bbe1744354850d269100de9cb81b702720114106803708fa4d2201bc1d1201a024c01b8ff0809b1dfc329918c803f007c1e981a2803f0e040d1818f0bc21d8c1db88d50346063c2f08763076e02442f382dd1b62177cb028765236a1d2c114801f03a2009491f85b323ed007e0d182dd031e17843b183b71b621d2c00f8bc70669007e3cb83d50e26168c3a440198032005e00f804d032a020408e80170afe023c0c281b10cce0eec03a408f802e065426d88b502760f843338531033101d600f806b009a0654815813b0102047405483d50342060c03a8740810301ac00f804d032a0884054821d019204ec03ac0c505ba0672026c06b003e02a4002811d0cae01340cc877d00ea06140d182130b22494483d83cf1e5a06840a08017131a1abc4618f630ff60c4c3c9909c80eb007c0268199000a047432b806b015201d470681410af21c0c0f286af18922314427945880eb007c0268199000a047432b806b03ea04ec68e83cb104a222ca1e8016809b007c002811d0cae01ac054800d035a07d409d8d1d07964cf4413882b104a050440987c30ff2222c96682bd03360a3c33980dd25fe071c99a825501ee061c0c681470d960d2417590c1034225142c58016803f01ac08b801f0caa01d40268a7f159e020c0028ad4809b045c026865500d6007c0408b0b1512020c0a98b0c81071dfc2c883cf04b9020608b804d0caa007c0d1806b015200140068a8d25ee029c109877f079e4d6c1e88f2c80eb195400f81a300d602a41fc821f0f1a01d400284412ada03f441587c301ce01bc41287f90c4e087c91382bd049604c203ac78d00d6007c08b8a8901021634578404d8caa01ac00f8117009a01d400280c3151101d632a804d07f2007c0d1806b01521104796809507c901363c2806b003e045c03a804d151255dc04d404d800a1e14035801f01062a3cabb804c81070794035801f0152068c3578f63006a3d7c37583811e3901d600f806b022e29fc567800515aa110442e88c5131a020a00fc11700d602a432a801f0f0a01d4047809f0132025456a86291e222b2444f888b114e213c2c586af2b2e124c566845d12dd02563c286e100d60254414888d0c5219fa04ad56d1396250c1dd8361012a093a04cc65505462b3c58683cb0131023e03a801f0caa045c047809f800a136c1518acf0c521a92047c117003e01d4978808f00d6027c56786291701027e03a801f25e21954095806b0c52027c1ad85291595023e32a806b15aa087c31480fc80eb007c3c2865500d601d4047800501462b0c026937f0ffa4c0a051c481011f01d408b9337161901d608b80751c1a023c04dc2dd153d023e035920511762af444e9297136901d608b807516020b7454e920509022aea03ac01f0f0a195403580a9022e15e438182dd00ea04347ce902280eb1c0c3c28655153e0fbc330920501b62af4364833d155d007e08b801f00ea023c1f18b0c811f045c03a80a700d6007c05183bb0caa02a40028ad515ee087c3c6928b2ada54c407e80c103de209c41588250eba196c43387c30ff2039c15e8453051e071c07b80ab15fe2c1c260850680eb01ac08b801f01460eec0478117003e028c04d83890efe0eec32a806b015203dc0558075159a2b2456585792046130446289a70f8607ac0f180e881571e6c5f1409b822e007c05183bb0caa026a051c2dd07c20f4c2ae800d161a040454f401f822e007c3a595491615023e569821f014501d632a806b043e4cf42b78aee803f195403580a9022e01d4053866707122c3407b8aff15ee023c97893ef003e134c58384c10ae644447aa81d1089a3eda047c08f1e59029e5898005161501d6035807515a6087c1e580a38ade2bd203ac65500d602a408b80751e5a023c04dc2a3159e02662af84fa811f0e2484681ad04561e6c07b844d217e023c13581df0da60bfc2f288e102d613c40ff8207069d023e11584dd10c604f40ad95e10826137c26a8047007a433c7fa8129020901d61c48721035a195403580a9022e0f2c9788acf04d64fbc3cd80f709e22b24565801f1a322b342608f55089a04f47db406b811e01d4002839900d60bf400c859104720f3c0d382e7005213ea047c075000a0e6403582fd003216440d18239015e0f3c79683d105ba088a03ac06b05fa069c1a08019202e2ed433082e705ba0d7a035c08f01325524047801908da00141cc82e7079601d4035841a8133023c1eb841b07ba0eec00c846d00eb00141cc8705035a0b9c0d3865500ea162c7ab82f9216e231c147865b0cbe20b41d88d4501ba070499a80f70949023e00c834108da15fc0478399043a0b9cac68531062d023e26d88b5266e0b9a03ac51d067d01ae035858b003101ae1738075011e069c329809900d603dc1b082871e3e06a2035c2e700ea06b404780990f3608ac19f806b035e166c91a84d726d6192490882d1023501ae0d38653098201aa04cc1a70ca601d417383170d5e06a41b084a507ae02560ef867a811f1a0c1a0407587960b9a035c1a70efe12741734051817240340e7832c809b0b74552404b842646d41dd91bc80830fe40d6402b8a6a005a00ac78b242a37c4054913f10fa212c22c8494801b0e3c2a187a3071e0b748da80cf001a)))) (q (q (ReplayFast.packedGroup 6 0x97c19b8611094a01ccab98ad280cb116c001405b885a0332021c033283215540664003809a000a018c1c312ea01a4488400383e2002401880ff004602ec0338a59035a04ac06e86730022399402182811d4e016c03283290bba17bc18a8e75085a000c19c905107964c045ec4065a012006202dc1ad0022235497f404381fe02ec0d6801106aa03b4138833503a225d40228ea5090e08f4127403180460024033812b050e09f41aa81ad00224bfc0f892e50845008e09580310046002403381ad0582125c021850300b603cc00281f080b7004474e8e6500b6184c41f404380ce06b4011806500e2010c1454065802244e497f40438086006429581688087087c01883bb245e20ac3e180e701521fd2018c1ed00ce0eec04382b100d6086c29e8395000a0c241b4856f0061008e033802300ca0c6c02181ed051e0d841dd8077010f01cc00c4077856201ac10d83fb104a1fe429e8395000a017c18482bd01420da42ba8879020e06aa021c023050e00240219505000a07c42114043aa0a0194004800525ca00640f883530a6e010c71e406580ce06b4030c011010100c657a80730705008e0118031001203fc0f68281009a017c216941680bf194c10580730611013600295048063008c0088031061e4c02018c023049610bc1dd8067094a00c405489b6806312940d981ad002200c4073807315a61e3410f9261225e021c41292ff0ff23cba018c4a5036606b400887bb0f7a214c3fc920f0572203c04340238012019c0d6801101da0a342e4839f0026008c993804d03ae00c2026c0112bce579497f913c806300240af802300220a341cf932701da144c7c5816315e9008e03381ad0012004414685c900260e7c011802982be115c7ea4013802250c437987db00262f340aa4023885e06cc252801900e608644508087093e1ebc4db400980ce06b4160801104fe0a1404983bb0012008cb0482430052013414782d1059e017c04c83e507460a5403280610a2e14cc018857503e23c747758f0f1db609647614065895215d423c81f100e20af4912820280bf017c00284b480bf019c0498023048600241dd828500224c84144828504fe01bc000809e809b024c011824300120eec1448067050a09fc0d6801125fe3bec76584b5000a0f940268197089609042ce805f0e16000600084a5018e021a011c00903460a2413f806505be019c03c8285035a0b3c01180650012024c1448067050a004405183a323fa01da051c0090126019c0514077835a0b3c03d815d050a09fc1d183a905263d240038231020617cc1ec81ad05a217dc0c583a712aa3fe44728121049201dc268821722ad029e11880f280cb0024049806700ca028e1f28099800a03ca032c1ad002202040c9828504fe0b3c1d1890127260cc2004c009003b049c07940098126019c00e800907ae090cb0493e705120a1413f806f00ca026404fc11108aa2ca204cc1ad0022136c02692ff0542175c2e785df225a50c418286c503cd013621793110366093c252804d010d019600881c90255007604982432c124f9c1dd828900ce0a1413f806f035a00449c580d900c2017c0dc8cfd01320cc403286ad01be4c541f183d70392472c91f809f0366093c043865f0039027e088841f214102669c5809301320f5c0308093048658249f383bb00ce0a1400883050392361c2ef86a328260a8408a82af03661294930808681334e2c02f809300ce06b49f380d919fa0184142801106ba1d943b882db074607249b184b48127019c14281ad0126026c04c84dd2be1026e13f86f106560cd434f803d002245c49f194ab0ac258243b8876d2492232a04cc1270389024e049827f19b60a243208067050a06b40088455012a29648f9800505260a5425a9505108e189403c85850a59025613f92e300ad024e033828504fe243c0848347035a0044a828afd25b650c474281b3049e129429b865315a62c141e5821f16e5015e02b8f21056a42fa033c38100cd023e066864080cf0b740334083803e25aa033c0f3044e019c0c08249025a05d410980c5253a1eec1cd84c7033d019e11380670ca6024c04780830cc222ec06288a725f61f0c5758a8c811f024c113806706a201ac263808e8127089c03391b50776261c32980050376024c45d835101072c7c0418ba28127229c44f888b012648144b4858f163d024e5978439014a163c8c44067800a042c2638066811f481421c807304324c32046c27122dd020697f812a80eb0c9437c4067978a2dbc60f8dad0611007697a801c802309d4079806704ee004413782791e69019e1668067236a06b2033c2cd035a0f4416c406382de3c8200ec0b324410046008803504de09dc13a801d059a03d400f9396803b09dc137801100c609d4193801d006a10440bc8423055217a400c406384ea018c00f8dc500c600441378277034608a401b82ef10a2007c7348161003226cc2f183791012019a031c27700c600840d1406384ee06b4166826f1cd221440b38018803b4dcc008c26f04ea09dc0088335006e06b416688511cd2059c0d181390031004613b827904ea09bc02881ad03be0b340d181cf03aa05e40088fbd003900460bc841f00321a6c2f482a920120044852401d8df2009c482851302ca42940b1801c80a30f740d1403783460114806801f045202e41ee89811cc2) (ReplayFast.packedGroup 6 0x2c7a021c02f06a201ac01fc07d002600d43d6403d83061c140088213014a46f48c4806f103e231402683a112d20a3c0098180807747bc0d18569001a00440178017154a10045e28b21071a150c0c180a5236a012c03e806f009a004a017c8310005005e0198b8704662e0c00b8b15024e20c45494017887e05c401d8b89002e00bc5be401780662e1c01d823317062e240b8843f021a005c5bf403b80662e1c0028233170500ce3708002805f34bc5bf40298466000a013c7850efa043a012c58f01c9008e0b387b0803b00fc079401b800206b200ac0150669005e3bf865104c10056aa9832a801f084c108806a8013395c15a8e968003000413e800304fe00cc000827d050209fc00480ff08ae116c216909880130004004830f05ba000413e828104fe002400186e100220c8c128804d02f2003c9aa85b1005e154a000c0010017000c2a0838700310006005800100220a34037809f0006000400587ad00220b7414685350a82002437586e7008a005461c801710720c4c00d4017859e002c00882dd051a0004004940b08d6005c07987450b82027403d84c500a5006e00180110a6a1b844729301004d005600186eb0dce4e4c022400b8002000c14380350016004e03f86e71d95002e001853500020b7414382890016002400186e10622364c0148011004e47f4990400b8012000c37085c9006a06fc1448287000200440bc833107460a84005801b060a50c40099145045a5014a1080f3056a0014714822e8003002400186e1002a0a1c2e480350002579c0da91a48003005481a80150d7a00d4144828700120eec008801d000209c416d95e5040207ec7ca940528420aa499385e91f7a07cc0354001802a007416e86bd006a0a24143800905ae008c0008bd300761bca000c76707762fbc99384b526c64664000402381ae002200ec03505ba0a241438009002205e43e5919505b61d9c3b693270e8e173200ac009002200540de828c802b002499380110af6090c138876723ca0712004c003002a002413f828506ea00f400e84dd2715007600482850006005413f8375003a026a004c0150006008c0129419001209f4019d00d02f2150400c40098012108a017c1b309b6194c1274025802a00949b980238046016c2168640804b0054012828504fa023c012827d050a00540238033008602440174047804a0a1400a8047084600449728080808f009413e8285002a0acc20892e5005e1d42012c015000637a49aa82ad05660adc7f385b104fe009407f845708b641149729098804b000c00a8de926aa0adc2d882b31fce09fc02382510dce450c754401580060a1c1408035002a243c37383f2802b000c16e828705020a2402782cf006a0cd437080911b86009400a84b7016a070c0db808902ae3d4481a80bd17dd013e66d8e6908ae40d43fb400180061b848768000809b0c7419280ec808b4b0c80d400f82a208d414b84ea80130acc20840038006002402281ad01e600143cd805d07ca0e240078145009d003e008804500b2013400180f3000a002402e8389051a03dc1f2879b035a1bcc0a2800f09961bec06f85f10965017602281ad00c203cc02c80030f3601140d68009059e4d8c5f18cfd025610dc84285c680b3000c079879b009a01140d68009006a0a1c319805d00b20b3c168804f04561e6c9b180cf03a6348c1984059808a016202ec0f300060114319879b000a06b400483e5009e01662dc812a809f016414a84b2809b0a04004827d00ea000a022c003001a03ca010c01105190026004827d001210b400480030042003409b8981008a12d40ed94ab0f3a102c0fd85a109523d1c37d40458006008409b800904fe008a010c02100120a0413f80030046013c77e40239276506415b84228043002414081ad000600440239527011900260048289004219040018455012a0a1437c9393006100860048289000600f4af58021001a0e3ca43952700b900861448011035a0a1404d80d52a4e007416d87c92be10026004802100460d5422b803181d6018c15b90028047000c0088023035a00c407690cd066a09c4022916e80630e24001402380061d2c0d14021a4f6033401186408013002401092e5019a00cc011c035050e180c803402199b600bc04b40098176000c00894190c1600d409b82870c32433419a81ad0012005497f8112802b0b3c0188dc28013115c02b40038132000c1c3800900060054053817a802b0054001800900ce008c0bc814f029605340fc81ff0042013405e85d4809b00449d44023800600240bc814f029605240a681f903fe005403380212a9e1754305859f004e0c8c19381bf264e091a010c7db1a1610b41919418802b000c0048067070e00540108a58802b000c004802100ce00540c88005189a1e2c15880710776000c00481ad002247cc59c8c47014a16bc4d6915b086a048c01180c723ce30d48eb951306020a4c02680ed2c7901365e8816d00d90056001800900ce0f2400a80050012000c1c3802116ce14bc5ac40238e260e1c0ff81490296475c8d99515119500561c383cb0776296408583090bc6049c2b48cbf03e20054645400380ce000c026802300be01cc15883cb0611017e56983cb1625008e00181ed009a017c0118067035a0b04008902f00aa01940198281006a0a1c7fa90db211a19bc3f187ef04b6)) (q (ReplayFast.packedGroup 5 0x2414882c3198a10aa010c011051a090cb0483911df500763308299151e03147ed40198036190477d83d1002b0b0403e400b85820a72000c0011c9d00260008e50800f3fa4000c24b0016001c00a800100160024125832d20ae0cc2000c24b0016009c003800101e6006c16e84c70f4608dc01288ec800300740138279006a0004004800b005a092c0be824d0fd2205c22b909b20ee40cc01090fc8003007400c8023004e00d400080090016092c1968007035a085401b840907a203c470e9154804f002c0134023803a00b4a7987e30fde002c00480070b3e00a4160827908ae11440114029803a001c2cf8019001600241258035035a0cb401b840708120f44a0f80259c3a0a7425a800d0b91008e818909120e6015419c825a80431b9c0b3808a803b092c00580208033002c003817900460062004c009003a00bc125802906160e1c0248007003245e4012402f803a00246c58007049600a4185830d04ea0e0488e81ad0b7a0b043f187ef000e092c3208355101a3b8a014c24b001200866c58020803b092c0048d8b060e0082004c00100120e040d64009803a00240d68037000e092c1aa84570062015a013c24b0043001c010401d8012092c19a8007002b0044076400986220c4c004805100350026183800908ae092c003803902fa09343f5883701de20e42b287af010a508420784491c69002600381790012468400c40098496001c0048e32800f001c00e80f3050a001c00d85b72369001e14292e301e6005400384e508e5001e07980150462049c002824b035a01ec13b812b01ba4bfc323805306561a7c0fe8006802b5824144824b01e6139400d84c705ba0a6c16f4007865609dc03c807b035a001c013801511961db496e4027835a05340e5897312f50096734816305dd005e16e8016803f029410980c5253a0e6c3dd4017803e06b400b83d12a91007e019801f0466009a00fc04117260394014801f00660094013892f2219007e01480e500822e4c00b81590ca6007c1e78b1d0e96020c1c0833d004e04e40a18b770d5e2a7c18c83672165007e01480e500822e4c00b83db02b2194c00f8f2d014a2c743a58083004e04e4886402980822e4c1e88016804f00a45de402580522efa00bc02f002e00948a48027000a01ac0ce8a9f14f2032c1e19193071e15a42fd4027800a073447380cb153d0096017801700760094013838d07ba18d2013c06b033a2a7c55282210ca6039438283c51fb90096001803b002e08cc0138bbf07b6056458e8213014a194c0129250807700bc01d8127003100ee1c0803b021a47bc0d18569001a00bc00b91b50a86010c01e8a79007e) (q (ReplayFast.packedGroup 2 0x6401a80128003006c00380f30a86005c8da83dd098e003400280090001001e00d80f323de15a48da8543002e0eec001802b1176194c44f800711161b9c9a74009803600142638009000646d41ee800d003a36b41c24009958601cc21540018036000c00880170cc218a400e800f00420a242e480010016) (ReplayFast.packedGroup 1 0x6c1c0801b01e646d41ee84c7000a005c003800102e6046400f812e8003006c0798003236a4ca42a18017098e00343148001002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33472 : (runProg 6 (evenMask 217) (s33472,get4 s33472 0) p33472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h84 h86 h88 h90 h102 h104 h106 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u100 := (R u36 Z1818 36)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33472 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,Z7254,(R u1 Z5 1)⟩,⟨(R u79 Z748 79),Z4757,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1630 u24 24),(R Z5672 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2569 113),Z6607,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z194,Z3761,Z7622,Z194⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z4912 u102 102),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1932,(R Z5811 u102 102),Z1932,Z1932⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6827 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4086 u102 102),(R Z7792 u118 118),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u90 Z1267 90),Z5047,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2156,Z6038,Z2156,Z2156⟩,⟨(R u63 Z3126 63),Z6959,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4536,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5447 u106 106),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2360,Z6231,Z2360,Z2360⟩,⟨(R u63 Z3267 63),(R Z7080 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,Z7295,(R u65 Z31 65)⟩,⟨(R u15 Z767 15),(R Z4831 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1723 36),(R Z5717 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2635 113),Z6706,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z247,Z3828,Z7657,Z247⟩,⟨(R Z1074 u86 86),Z4963,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2006 104),(R Z5845 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2952 113),(R Z6861 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z455,Z4158,Z455,Z455⟩,⟨(R u90 Z1330 90),Z5101,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 Z2246 44),Z6087,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3177,Z6982,Z3177,Z3177⟩⟩,⟨⟨Z677,(R Z4616 u102 102),Z677,Z677⟩,⟨Z1471,(R Z5478 u102 102),Z1471,Z1471⟩,⟨(R (R Z2395 u102 102) u106 106),Z6311,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3299 127),Z7129,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,Z7423,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4868 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5737 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2738 113),Z6731,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z300,Z3875,Z7696,Z300⟩,⟨Z1129,Z5000,Z1129,Z1129⟩,⟨Z2084,Z5872,Z2084,Z2084⟩,⟨(R u90 Z3006 90),Z6898,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z512,Z4346,Z512,Z512⟩,⟨Z1355,(R Z5159 u102 102),Z1355,Z1355⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6135,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3216,Z7003,Z3216,Z3216⟩⟩,⟨⟨Z707,(R Z4672 u106 106),Z707,Z707⟩,⟨Z1504,Z5506,Z1504,Z1504⟩,⟨(R u104 Z2495 104),Z6470,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3395,Z7171,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3703,(R Z7484 u118 118),(R u65 Z118 65)⟩,⟨(R Z941 u20 20),(R Z4888 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1881,(R Z5794 u102 102),Z1881,Z1881⟩,⟨(R u63 Z2815 63),Z6763,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z353,Z4008,(R Z7739 u118 118),Z353⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5026 u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u44 Z2140 44),Z5995,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3071,Z6919,Z3071,Z3071⟩⟩,⟨⟨Z579,(R Z4488 u106 106),Z579,Z579⟩,⟨Z1394,Z5183,Z1394,Z1394⟩,⟨Z2343,Z6190,Z2343,Z2343⟩,⟨(R u63 Z3247 63),Z7035,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z723,Z4733,Z723,Z723⟩,⟨Z1542,(R Z5623 u102 102),Z1542,Z1542⟩,⟨(R u113 Z2535 113),Z6546,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,Z7227,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3555,(R Z7263 u118 118),(R u65 Z19 65)⟩,⟨(R u79 Z752 79),Z4764,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u88 Z1647 88),(R Z5676 u102 102),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2593 u118 118),(R Z6622 u118 118),(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u1 Z213 1),Z3765,Z7634,(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4917,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1942,(R Z5815 u102 102),Z1942,Z1942⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6836,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z420 1),Z4100,Z7812,(R u1 Z420 1)⟩,⟨(R u90 Z1316 90),Z5051,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2229,Z6050,Z2229,Z2229⟩,⟨(R u63 Z3139 63),Z6965,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4544,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5453,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2364,Z6246,Z2364,Z2364⟩,⟨(R u63 Z3271 63),Z7101,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,Z7343,(R u1 Z36 1)⟩,⟨(R u79 Z787 79),Z4838,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5721 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u36 Z2664 36),Z6713,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u22 Z263 22),Z3832,Z7674,(R u22 Z263 22)⟩,⟨(R u22 Z1083 22),(R Z4982 u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2029,(R Z5849 u106 106),Z2029,Z2029⟩,⟨(R u113 Z2958 113),Z6882,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z482 u26 26),Z4170,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1334 90),Z5125,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6095 u118 118),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3196,Z6988,Z3196,Z3196⟩⟩,⟨⟨Z690,Z4628,Z690,Z690⟩,⟨Z1482,Z5484,Z1482,Z1482⟩,⟨(R (R Z2400 u102 102) u106 106),Z6347,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3318,(R Z7135 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3671,Z7433,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4873 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5746,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2745 113),Z6738,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3880,Z7708,(R u15 Z314 15)⟩,⟨(R Z1153 u24 24),(R Z5005 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2107,Z5955,Z2107,Z2107⟩,⟨(R u63 Z3025 63),Z6902,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4366,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1367,(R Z5163 u102 102),Z1367,Z1367⟩,⟨Z2304,Z6154,Z2304,Z2304⟩,⟨(R Z3225 u118 118),Z7010,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z711,Z4684,Z711,Z711⟩,⟨(R u22 Z1514 22),(R Z5591 u106 106),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2515 49),Z6494,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3417,Z7190,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3732,Z7569,(R u65 Z129 65)⟩,⟨(R u84 Z951 84),Z4894,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1896,(R (R Z5798 u102 102) u106 106),Z1896,Z1896⟩,⟨(R u127 Z2840 127),Z6782,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4024 u106 106),(R Z7746 u118 118),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5033,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2144,Z6007,Z2144,Z2144⟩,⟨Z3089,Z6929,Z3089,Z3089⟩⟩,⟨⟨Z593,Z4506,Z593,Z593⟩,⟨Z1413,Z5189,Z1413,Z1413⟩,⟨Z2348,Z6199,Z2348,Z2348⟩,⟨(R u127 Z3252 127),Z7041,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4740,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5636 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),Z6558,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3493,(R Z7236 u118 118),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R Z7281 u118 118),(R u65 Z23 65)⟩,⟨(R u15 Z759 15),Z4802,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5691 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2607 49),(R Z6666 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3793,Z7643,(R u65 Z226 65)⟩,⟨(R u22 Z1025 22),Z4953,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1947 u40 40),(R Z5820 u106 106),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2912,Z6840,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),Z4118,(R Z7838 u118 118),(R u65 Z437 65)⟩,⟨(R u90 Z1320 90),Z5055,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2236 u108 108),Z6062,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3153 127),Z6971,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4590 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1439,Z5459,Z1439,Z1439⟩,⟨Z2368,(R Z6286 u118 118),Z2368,Z2368⟩,⟨(R u127 Z3291 127),(R Z7116 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,Z7353,(R u1 Z40 1)⟩,⟨(R u79 Z791 79),Z4848,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u36 Z1770 36),(R Z5725 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2684,Z6720,Z2684,Z2684⟩⟩,⟨⟨Z275,Z3848,(R Z7685 u118 118),Z275⟩,⟨(R u22 Z1093 22),Z4988,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u104 Z2076 104),Z5857,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2987 u26 26),Z6886,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z486,Z4184,Z486,Z486⟩,⟨(R u90 Z1338 90),(R Z5139 u102 102),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u44 Z2254 44),Z6103,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3200,Z6992,Z3200,Z3200⟩⟩,⟨⟨Z695,(R Z4652 u106 106),Z695,Z695⟩,⟨Z1494,(R Z5490 u106 106),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6438,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3327,Z7148,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z87,Z3679,(R Z7442 u118 118),Z87⟩,⟨(R u90 (R u84 Z905 84) 90),Z4878,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5750,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2767,Z6749,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z331 79),Z3930,Z7722,(R u79 Z331 79)⟩,⟨(R u88 Z1159 88),Z5009,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2122,Z5966,Z2122,Z2122⟩,⟨(R u127 Z3050 127),Z6908,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4436 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1382,(R Z5172 u106 106),Z1382,Z1382⟩,⟨Z2327,(R Z6162 u118 118),Z2327,Z2327⟩,⟨(R Z3229 u118 118),Z7015,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z715,Z4694,Z715,Z715⟩,⟨(R u90 Z1527 90),Z5600,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2527 113),Z6510,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,Z7196,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z152,Z3742,Z7585,Z152⟩,⟨(R u84 Z999 84),Z4900,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1913,(R Z5802 u102 102),Z1913,Z1913⟩,⟨(R u127 Z2850 127),(R Z6791 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4034,Z7758,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1254,(R Z5038 u106 106),Z1254,Z1254⟩,⟨(R u44 Z2148 44),(R Z6022 u118 118),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3112,Z6934,Z3112,Z3112⟩⟩,⟨⟨Z605,(R Z4520 u102 102),Z605,Z605⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5431,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2352,Z6211,Z2352,Z2352⟩,⟨(R u127 Z3257 127),Z7050,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4745,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5649,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2544 49),Z6566,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3500,Z7244,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R Z7290 u118 118),(R u65 Z27 65)⟩,⟨(R u15 Z763 15),Z4809,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5704,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z6691,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3813,Z7649,(R u65 Z237 65)⟩,⟨Z1069,Z4958,Z1069,Z1069⟩,⟨(R Z1999 u40 40),(R Z5840 u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2940 113),Z6847,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4146,(R Z7849 u118 118),(R u65 Z447 65)⟩,⟨(R u90 Z1324 90),(R Z5093 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2241,Z6070,Z2241,Z2241⟩,⟨(R u127 Z3164 127),Z6978,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4600 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1464,(R Z5473 u102 102),Z1464,Z1464⟩,⟨Z2377,Z6302,Z2377,Z2377⟩,⟨(R u127 Z3295 127),Z7122,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,Z7387,(R u1 Z44 1)⟩,⟨Z810,Z4853,Z810,Z810⟩,⟨Z1791,(R Z5732 u106 106),Z1791,Z1791⟩,⟨Z2700,Z6727,Z2700,Z2700⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3866,Z7691,(R (R Z296 u86 86) u102 102)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z4995 u106 106),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5865,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u90 Z2995 90),Z6891,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z497 90),Z4326,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1343,Z5146,Z1343,Z1343⟩,⟨(R u44 Z2258 44),Z6122,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3209,Z6998,Z3209,Z3209⟩⟩,⟨⟨Z703,(R Z4660 u106 106),Z703,Z703⟩,⟨Z1499,Z5495,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6454,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3366,Z7162,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3688,Z7458,(R u1 Z100 1)⟩,⟨Z935,(R Z4884 u106 106),Z935,Z935⟩,⟨(R u36 Z1834 36),(R Z5790 u102 102),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2774,Z6755,Z2774,Z2774⟩⟩,⟨⟨(R u79 Z343 79),Z3990,Z7731,(R u79 Z343 79)⟩,⟨Z1167,(R (R Z5022 u102 102) u106 106),Z1167,Z1167⟩,⟨(R Z2134 u106 106),Z5987,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3061 127),Z6914,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4466,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1389,(R Z5176 u106 106),Z1389,Z1389⟩,⟨Z2338,Z6174,Z2338,Z2338⟩,⟨(R u63 Z3238 63),Z7031,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z719,Z4716,Z719,Z719⟩,⟨(R u90 Z1533 90),Z5606,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2531 113),Z6534,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,Z7201,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3756,Z7596,(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4906,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1922 u102 102),(R Z5806 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2870,Z6819,Z2870,Z2870⟩⟩,⟨⟨(R u88 Z393 88),Z4062,(R Z7766 u118 118),(R u88 Z393 88)⟩,⟨(R Z1260 u26 26),Z5043,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2152 44),Z6030,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3121 u108 108),Z6938,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4528 u106 106),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1426,Z5441,Z1426,Z1426⟩,⟨Z2356,Z6223,Z2356,Z2356⟩,⟨(R u127 Z3263 127),(R Z7066 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4749,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1606,Z5655,Z1606,Z1606⟩,⟨(R u49 Z2548 49),Z6590,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3528,Z7248,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3542,(R Z7255 u118 118),(R u1 Z9 1)⟩,⟨(R u79 Z749 79),(R Z4759 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1631 u24 24),(R (R Z5673 u102 102) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2570 113),Z6615,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3762,(R Z7630 u118 118),(R u1 Z200 1)⟩,⟨(R u84 Z1012 84),(R Z4914 u106 106),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1933,(R Z5812 u102 102),Z1933,Z1933⟩,⟨(R (R Z2884 u24 24) u40 40),Z6829,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z406,(R Z4088 u102 102),(R Z7794 u118 118),Z406⟩,⟨(R u90 Z1268 90),Z5048,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2189,Z6039,Z2189,Z2189⟩,⟨(R u63 Z3127 63),Z6960,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4538,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1432 90),Z5450,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2361,Z6234,Z2361,Z2361⟩,⟨(R u63 Z3268 63),Z7081,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,Z7296,(R u65 Z32 65)⟩,⟨(R u15 Z768 15),Z4834,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1737,(R (R Z5718 u102 102) u106 106),Z1737,Z1737⟩,⟨(R u113 Z2636 113),Z6707,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z256,Z3829,(R Z7658 u118 118),Z256⟩,⟨Z1075,Z4964,Z1075,Z1075⟩,⟨(R u104 Z2007 104),(R Z5846 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2953 113),Z6878,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z459,(R Z4162 u106 106),Z459,Z459⟩,⟨(R u90 Z1331 90),Z5116,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6090,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3184,Z6983,Z3184,Z3184⟩⟩,⟨⟨Z683,(R Z4618 u102 102),Z683,Z683⟩,⟨Z1478,(R Z5479 u102 102),Z1478,Z1478⟩,⟨(R (R Z2396 u102 102) u106 106),Z6315,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3300 127),Z7131,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,Z7424,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4869 u102 102) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1813 u100 100),Z5739,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2739 113),Z6733,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3877,Z7697,(R u15 Z302 15)⟩,⟨Z1141,Z5001,Z1141,Z1141⟩,⟨Z2089,Z5887,Z2089,Z2089⟩,⟨(R u90 Z3009 90),(R Z6899 u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z518 15),Z4354,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1361,(R Z5160 u102 102),Z1361,Z1361⟩,⟨(R u44 Z2265 44),Z6139,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3219,Z7006,Z3219,Z3219⟩⟩,⟨⟨Z708,Z4676,Z708,Z708⟩,⟨(R u22 Z1508 22),Z5507,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R Z2503 u108 108),Z6482,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3397,(R Z7172 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3704,(R Z7486 u118 118),(R u65 Z126 65)⟩,⟨(R u84 Z948 84),Z4889,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1892,(R Z5795 u102 102),Z1892,Z1892⟩,⟨(R u63 Z2826 63),Z6768,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4014 u102 102),Z7742,(R Z374 u24 24)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5027 u102 102),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2141,Z5998,Z2141,Z2141⟩,⟨(R u44 Z3085 44),Z6921,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u44 Z580 44),Z4492,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1400,Z5186,Z1400,Z1400⟩,⟨Z2344,Z6191,Z2344,Z2344⟩,⟨(R u127 Z3248 127),(R Z7036 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4736,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u90 Z1545 90),Z5630,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2536 113),Z6547,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3488,Z7228,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3559,Z7268,(R u65 Z20 65)⟩,⟨(R u79 Z754 79),Z4766,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1655,(R Z5678 u102 102),Z1655,Z1655⟩,⟨Z2594,(R Z6623 u118 118),Z2594,Z2594⟩⟩,⟨⟨Z218,Z3767,Z7640,Z218⟩,⟨(R u84 Z1016 84),Z4918,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1943,(R Z5816 u102 102),Z1943,Z1943⟩,⟨(R u88 Z2903 88),(R Z6837 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z423 1),Z4106,(R Z7813 u118 118),(R u1 Z423 1)⟩,⟨(R u90 Z1317 90),Z5052,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2230,Z6054,Z2230,Z2230⟩,⟨(R u63 Z3140 63),Z6967,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4546,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1436 90),(R Z5455 u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2365,Z6250,Z2365,Z2365⟩,⟨(R u63 Z3272 63),Z7107,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,Z7344,(R u1 Z37 1)⟩,⟨(R u79 Z788 79),(R Z4842 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5722 u102 102),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2669 u20 20),Z6714,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z265,Z3842,Z7677,Z265⟩,⟨(R u22 Z1084 22),Z4983,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u104 Z2064 104),(R Z5850 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2961,(R Z6883 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R Z483 u26 26),Z4174,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1335 90),(R Z5129 u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6098,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3197,Z6989,Z3197,Z3197⟩⟩,⟨⟨Z692,Z4634,Z692,Z692⟩,⟨Z1490,Z5486,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6406,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3320,Z7136,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,Z7434,(R u65 Z69 65)⟩,⟨Z864,(R Z4874 u102 102),Z864,Z864⟩,⟨(R u36 Z1821 36),Z5747,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2750 u118 118),(R Z6746 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z317 15),Z3881,Z7709,(R u15 Z317 15)⟩,⟨(R Z1154 u24 24),Z5006,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2108,Z5959,Z2108,Z2108⟩,⟨(R u63 Z3037 63),Z6905,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4423,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1370,(R Z5164 u102 102),Z1370,Z1370⟩,⟨Z2318,Z6155,Z2318,Z2318⟩,⟨Z3226,Z7012,Z3226,Z3226⟩⟩,⟨⟨Z712,Z4688,Z712,Z712⟩,⟨(R u22 Z1515 22),Z5596,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2524 49),Z6495,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,Z7191,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,Z7578,(R u65 Z130 65)⟩,⟨(R u84 Z952 84),Z4896,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1897,(R (R Z5799 u102 102) u106 106),Z1897,Z1897⟩,⟨(R u127 Z2846 127),Z6783,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4026,Z7747,(R (R Z378 u24 24) u40 40)⟩,⟨Z1235,Z5034,Z1235,Z1235⟩,⟨Z2145,Z6015,Z2145,Z2145⟩,⟨(R u44 Z3091 44),(R Z6930 u118 118),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z594,Z4510,Z594,Z594⟩,⟨(R (R Z1418 u20 20) u26 26),Z5190,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2349,Z6202,Z2349,Z2349⟩,⟨(R u127 Z3253 127),Z7042,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4742 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5637 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,Z6559,Z2541,Z2541⟩,⟨Z3495,Z7237,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,Z7282,(R u65 Z24 65)⟩,⟨(R u15 Z760 15),(R Z4804 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5692 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6667 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3794,Z7644,(R u65 Z227 65)⟩,⟨Z1063,Z4954,Z1063,Z1063⟩,⟨(R Z1948 u40 40),(R Z5822 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2920 49),Z6844,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4130,Z7839,(R u65 Z440 65)⟩,⟨(R u90 Z1321 90),Z5056,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2237 u108 108),Z6063,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3154 127),Z6972,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4593 u102 102) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u84 Z1440 84),Z5460,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2369,Z6290,Z2369,Z2369⟩,⟨(R u127 Z3292 127),Z7117,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R Z7360 u118 118),(R u1 Z41 1)⟩,⟨(R u79 Z792 79),(R Z4850 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1771 36),Z5728,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u84 Z2688 84),Z6721,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z284,Z3849,(R Z7687 u118 118),Z284⟩,⟨(R u22 Z1094 22),Z4990,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z5858,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R Z2989 u26 26),Z6888,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z488 90),Z4186,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1339 90),Z5140,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u44 Z2255 44),Z6106,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3201,Z6993,Z3201,Z3201⟩⟩,⟨⟨Z696,(R Z4654 u106 106),Z696,Z696⟩,⟨Z1495,(R Z5491 u106 106),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6442 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3328,(R Z7150 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z7444,Z88⟩,⟨(R u84 Z906 84),Z4879,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1828 36),Z5751,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u22 Z2768 22),Z6752,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3971,Z7727,(R u79 Z335 79)⟩,⟨(R u88 Z1161 88),Z5010,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2130 u106 106),Z5970,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3051 127),Z6909,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4444 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1383,(R Z5173 u106 106),Z1383,Z1383⟩,⟨Z2328,(R Z6163 u118 118),Z2328,Z2328⟩,⟨(R u63 Z3232 63),Z7024,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z716,Z4698,Z716,Z716⟩,⟨Z1529,(R Z5601 u106 106),Z1529,Z1529⟩,⟨(R u113 Z2528 113),Z6522,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3455,Z7198,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3745,Z7588,(R u36 Z159 36)⟩,⟨(R u84 Z1000 84),Z4901,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1918 u102 102),(R Z5803 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),Z6807,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z390,Z4038,Z7763,Z390⟩,⟨(R Z1256 u26 26),(R Z5039 u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 Z2149 44),(R Z6023 u118 118),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z3118 u108 108),Z6935,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z612,Z4522,Z612,Z612⟩,⟨(R u90 Z1423 90),Z5432,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2353,Z6218,Z2353,Z2353⟩,⟨(R u127 Z3259 127),(R Z7051 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4746,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5650,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2545 49),Z6567,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3503,Z7245,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,Z7291,(R u65 Z28 65)⟩,⟨(R u15 Z764 15),Z4811,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5705,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6695 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3823,(R Z7650 u118 118),(R u65 Z238 65)⟩,⟨(R Z1070 u86 86),(R Z4959 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2001 u40 40),(R Z5841 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2943 113),Z6853,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4148,(R Z7852 u118 118),(R u65 Z449 65)⟩,⟨(R u90 Z1326 90),(R Z5095 u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 Z2243 44),Z6071,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3165 127),Z6979,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4606 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1468,(R (R Z5474 u102 102) u106 106),Z1468,Z1468⟩,⟨Z2378,Z6303,Z2378,Z2378⟩,⟨(R u127 Z3296 127),Z7125,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R Z7395 u118 118),(R u1 Z45 1)⟩,⟨Z811,Z4855,Z811,Z811⟩,⟨Z1808,(R Z5734 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2706 49),Z6728,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3868,Z7693,(R (R Z297 u86 86) u102 102)⟩,⟨(R (R u22 Z1098 22) u24 24),Z4997,(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5869,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u90 Z2998 90),Z6893,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z499 90),Z4328,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1344,Z5147,Z1344,Z1344⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6126,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3210,(R Z6999 u118 118),Z3210,Z3210⟩⟩,⟨⟨Z704,(R Z4662 u106 106),Z704,Z704⟩,⟨Z1500,Z5503,Z1500,Z1500⟩,⟨Z2454,Z6455,Z2454,Z2454⟩,⟨Z3392,(R Z7168 u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,(R Z7459 u118 118),(R u1 Z104 1)⟩,⟨(R Z938 u20 20),(R Z4885 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5791 u102 102),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2806,Z6756,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z344 79),Z3998,(R Z7732 u118 118),(R u79 Z344 79)⟩,⟨Z1181,(R Z5023 u102 102),Z1181,Z1181⟩,⟨(R u44 Z2137 44),Z5990,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3062 127),(R Z6915 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z562,Z4470,Z562,Z562⟩,⟨Z1390,(R Z5177 u106 106),Z1390,Z1390⟩,⟨Z2339,Z6175,Z2339,Z2339⟩,⟨(R u63 Z3239 63),(R Z7032 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z720,Z4718,Z720,Z720⟩,⟨Z1536,Z5607,Z1536,Z1536⟩,⟨(R u113 Z2532 113),Z6535,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3462,Z7217,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3758,Z7597,(R u84 Z181 84)⟩,⟨(R u84 Z1006 84),Z4908,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1929,(R Z5807 u102 102),Z1929,Z1929⟩,⟨(R Z2880 u40 40),Z6820,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u104 Z394 104),Z4074,Z7767,(R u104 Z394 104)⟩,⟨(R u90 Z1262 90),Z5044,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2153,Z6031,Z2153,Z2153⟩,⟨(R Z3122 u108 108),Z6943,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z616 u108 108),Z4530,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u84 Z1428 84),Z5442,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2357,(R Z6226 u118 118),Z2357,Z2357⟩,⟨Z3264,Z7067,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z744 79),Z4750,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1627 u24 24),(R Z5656 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2549 49),Z6591,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3531,Z7249,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3543,Z7256,(R u1 Z12 1)⟩,⟨(R u79 Z750 79),Z4760,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u88 Z1643 88),(R Z5674 u102 102),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2575 113),Z6618,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3763,(R Z7632 u118 118),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4915,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1934,(R Z5813 u102 102),Z1934,Z1934⟩,⟨(R (R Z2885 u24 24) u40 40),Z6830,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4096 u106 106),(R Z7806 u118 118),(R u1 Z414 1)⟩,⟨Z1287,Z5049,Z1287,Z1287⟩,⟨(R u44 Z2191 44),Z6042,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3128 63),Z6961,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4540,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1433 90),Z5451,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2362,Z6235,Z2362,Z2362⟩,⟨(R u63 Z3269 63),Z7097,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R Z7305 u118 118),(R u65 Z34 65)⟩,⟨(R u79 Z785 79),Z4836,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5719 u102 102),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z2645,(R Z6710 u118 118),Z2645,Z2645⟩⟩,⟨⟨(R u22 Z261 22),Z3830,Z7663,(R u22 Z261 22)⟩,⟨(R u22 Z1081 22),Z4965,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u104 Z2009 104),(R Z5847 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2955 113),(R Z6879 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z472,(R Z4164 u106 106),Z472,Z472⟩,⟨(R u90 Z1332 90),(R Z5118 u102 102),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u44 Z2248 44),Z6091,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3194,Z6984,Z3194,Z3194⟩⟩,⟨⟨Z688,(R Z4620 u102 102),Z688,Z688⟩,⟨Z1480,(R Z5480 u102 102),Z1480,Z1480⟩,⟨(R Z2398 u102 102),Z6326,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3316,Z7133,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3666,Z7431,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4870 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1814 u100 100),Z5741,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2743 113),Z6736,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3878,Z7702,(R u15 Z308 15)⟩,⟨(R Z1150 u24 24),(R Z5003 u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2090,Z5895,Z2090,Z2090⟩,⟨(R Z3012 u106 106),Z6900,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z519 15),Z4358,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1364,(R Z5161 u102 102),Z1364,Z1364⟩,⟨Z2295,Z6146,Z2295,Z2295⟩,⟨Z3222,(R Z7007 u118 118),Z3222,Z3222⟩⟩,⟨⟨Z709,Z4678,Z709,Z709⟩,⟨(R u22 Z1509 22),Z5508,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2509 49),(R Z6486 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3399,Z7173,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3706,(R Z7488 u118 118),(R u65 Z127 65)⟩,⟨(R u84 Z949 84),Z4890,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1893,(R (R Z5796 u102 102) u106 106),Z1893,Z1893⟩,⟨(R u127 Z2834 127),(R Z6777 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4018,Z7744,(R Z375 u40 40)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5028 u102 102),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2142,Z5999,Z2142,Z2142⟩,⟨Z3086,Z6922,Z3086,Z3086⟩⟩,⟨⟨(R u44 Z581 44),Z4498,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1401,Z5187,Z1401,Z1401⟩,⟨Z2345,Z6194,Z2345,Z2345⟩,⟨(R u127 Z3249 127),Z7038,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4738,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1550 u86 86),(R Z5634 u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2537 113),Z6554,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,Z7229,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3560,Z7269,(R u65 Z21 65)⟩,⟨(R u79 Z757 79),Z4767,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1659,(R Z5689 u106 106),Z1659,Z1659⟩,⟨(R u49 Z2597 49),Z6662,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3771,(R Z7641 u118 118),(R u65 Z221 65)⟩,⟨(R u84 Z1020 84),Z4919,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1944,(R Z5818 u106 106),Z1944,Z1944⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6838,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u1 Z426 1),Z4108,(R Z7815 u118 118),(R u1 Z426 1)⟩,⟨(R u90 Z1318 90),Z5053,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2231,Z6055,Z2231,Z2231⟩,⟨(R u127 Z3151 127),Z6968,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4550,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u84 Z1437 84),Z5456,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2366,Z6255,Z2366,Z2366⟩,⟨(R u63 Z3273 63),Z7108,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,Z7350,(R u1 Z38 1)⟩,⟨(R u79 Z789 79),Z4845,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5723 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2678,Z6716,Z2678,Z2678⟩⟩,⟨⟨(R u22 Z266 22),Z3843,(R Z7683 u118 118),(R u22 Z266 22)⟩,⟨(R u22 Z1085 22),(R Z4984 u106 106),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u104 Z2065 104),(R Z5851 u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2965,Z6884,Z2965,Z2965⟩⟩,⟨⟨(R Z484 u26 26),Z4178,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1336 90),(R Z5131 u106 106),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u44 Z2252 44),Z6099,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3198,(R Z6990 u118 118),Z3198,Z3198⟩⟩,⟨⟨Z693,Z4638,Z693,Z693⟩,⟨Z1491,(R Z5488 u106 106),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6410,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,Z7142,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,Z7440,(R u65 Z70 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4875 u102 102),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u36 Z1822 36),Z5748,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2756,Z6747,Z2756,Z2756⟩⟩,⟨⟨(R u15 Z320 15),Z3895,(R Z7710 u118 118),(R u15 Z320 15)⟩,⟨(R u88 Z1156 88),Z5007,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2109,Z5962,Z2109,Z2109⟩,⟨(R u127 Z3045 127),Z6906,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4426,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1377,(R Z5165 u106 106),Z1377,Z1377⟩,⟨Z2319,Z6158,Z2319,Z2319⟩,⟨(R Z3227 u118 118),Z7013,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z713,Z4692,Z713,Z713⟩,⟨Z1516,Z5597,Z1516,Z1516⟩,⟨(R u113 Z2525 113),Z6499,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,Z7192,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z139,Z3735,Z7579,Z139⟩,⟨Z969,Z4897,Z969,Z969⟩,⟨Z1911,(R (R Z5800 u102 102) u106 106),Z1911,Z1911⟩,⟨(R u127 Z2847 127),Z6784,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4028,Z7755,(R (R Z379 u24 24) u40 40)⟩,⟨Z1247,(R Z5036 u106 106),Z1247,Z1247⟩,⟨Z2146,Z6018,Z2146,Z2146⟩,⟨Z3099,Z6931,Z3099,Z3099⟩⟩,⟨⟨Z602,Z4512,Z602,Z602⟩,⟨(R (R Z1420 u20 20) u26 26),Z5191,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2350,Z6203,Z2350,Z2350⟩,⟨(R u127 Z3254 127),Z7043,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4743,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5647,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6562 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3496,Z7238,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,Z7287,(R u65 Z25 65)⟩,⟨(R u15 Z761 15),(R Z4806 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5700,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z6670,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3797,Z7646,(R u65 Z232 65)⟩,⟨Z1064,Z4955,Z1064,Z1064⟩,⟨(R Z1950 u40 40),(R Z5838 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2921 49),Z6845,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4138,(R Z7840 u118 118),(R u65 Z441 65)⟩,⟨(R u90 Z1322 90),Z5090,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2238 u108 108),Z6066,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3162 127),Z6973,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4594 u102 102) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1447,Z5462,Z1447,Z1447⟩,⟨Z2370,Z6298,Z2370,Z2370⟩,⟨(R u127 Z3293 127),Z7118,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,Z7361,(R u1 Z42 1)⟩,⟨(R u79 Z793 79),Z4851,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 Z1772 36),Z5730,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u84 Z2691 84),Z6722,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R Z294 u86 86),Z3854,Z7688,(R Z294 u86 86)⟩,⟨(R u22 Z1095 22),Z4991,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z5860,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R Z2990 u26 26),Z6889,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z491 90),Z4318,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1340 90),(R Z5141 u106 106),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6107,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3202,Z6995,Z3202,Z3202⟩⟩,⟨⟨Z697,(R Z4656 u106 106),Z697,Z697⟩,⟨Z1496,(R Z5492 u106 106),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6450,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3352,Z7159,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,Z7450,(R u1 Z91 1)⟩,⟨Z917,Z4882,Z917,Z917⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5752,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u22 Z2769 22),Z6753,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u79 Z340 79),Z3974,(R Z7728 u118 118),(R u79 Z340 79)⟩,⟨(R u88 Z1162 88),Z5011,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2131 u106 106),Z5983,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3056 127),Z6911,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4454,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1387,(R Z5174 u106 106),Z1387,Z1387⟩,⟨Z2329,Z6166,Z2329,Z2329⟩,⟨(R u63 Z3234 63),(R Z7025 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z717,Z4706,Z717,Z717⟩,⟨Z1530,Z5604,Z1530,Z1530⟩,⟨(R u113 Z2529 113),(R Z6526 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,Z7199,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3746,Z7591,(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4902,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1919 u102 102),(R Z5804 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2855,(R Z6816 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u88 Z391 88),Z4046,(R Z7764 u118 118),(R u88 Z391 88)⟩,⟨(R Z1257 u26 26),(R Z5040 u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 Z2150 44),Z6026,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3119,Z6936,Z3119,Z3119⟩⟩,⟨⟨(R Z613 u108 108),Z4524,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u90 Z1424 90),(R Z5436 u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2354,Z6219,Z2354,Z2354⟩,⟨(R u127 Z3260 127),Z7052,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4747,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5652,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),Z6579,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3505,(R Z7246 u118 118),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3594,(R Z7292 u118 118),(R u65 Z29 65)⟩,⟨(R u15 Z765 15),Z4812,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5706,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6702 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3826,Z7651,(R u65 Z239 65)⟩,⟨(R Z1071 u86 86),Z4961,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2002 u40 40),(R Z5843 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2946 113),(R Z6854 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4154 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1327 90),Z5098,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6078,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3166 127),(R Z6980 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z669,(R Z4610 u102 102),Z669,Z669⟩,⟨Z1469,(R Z5475 u102 102),Z1469,Z1469⟩,⟨Z2384,Z6307,Z2384,Z2384⟩,⟨(R u127 Z3297 127),(R Z7126 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,Z7411,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4857,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,(R Z5735 u106 106),Z1809,Z1809⟩,⟨(R u49 Z2707 49),(R Z6729 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3873,Z7694,(R (R Z298 u86 86) u102 102)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4998,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z5870,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨Z3002,Z6895,Z3002,Z3002⟩⟩,⟨⟨(R u90 Z502 90),(R Z4334 u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1349,(R Z5157 u102 102),Z1349,Z1349⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6130,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3213,Z7000,Z3213,Z3213⟩⟩,⟨⟨Z705,(R Z4668 u106 106),Z705,Z705⟩,⟨(R u22 Z1502 22),Z5504,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2478 u40 40),Z6458,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3393,Z7169,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3699,(R Z7466 u118 118),(R u65 Z115 65)⟩,⟨(R Z939 u20 20),(R Z4886 u106 106),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1871,(R Z5792 u102 102),Z1871,Z1871⟩,⟨(R u63 Z2808 63),Z6761,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4002,Z7733,(R u79 Z346 79)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5024 u102 102),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u44 Z2138 44),Z5991,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3063 127),Z6916,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z565,Z4472,Z565,Z565⟩,⟨Z1392,Z5178,Z1392,Z1392⟩,⟨Z2340,Z6182,Z2340,Z2340⟩,⟨(R u63 Z3241 63),Z7033,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z721,Z4726,Z721,Z721⟩,⟨(R u90 Z1538 90),(R Z5617 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2533 113),Z6538,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3464,Z7218,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3759,Z7599,(R u84 Z184 84)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z4909,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1930,(R Z5809 u102 102),Z1930,Z1930⟩,⟨(R Z2881 u24 24),Z6825,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4078,(R Z7768 u118 118),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u90 Z1264 90),Z5045,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2154,Z6034,Z2154,Z2154⟩,⟨(R Z3123 u108 108),(R Z6944 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z617 u108 108),Z4532,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u84 Z1429 84),Z5443,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2358,(R Z6227 u118 118),Z2358,Z2358⟩,⟨(R u63 Z3265 63),Z7070,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4753,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1628 u24 24),Z5659,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2550 49),(R Z6594 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3536,Z7251,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3553,Z7262,(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R Z4761 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u88 Z1646 88),(R Z5675 u102 102),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2577 113),Z6619,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3764,Z7633,(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4916,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1941,(R Z5814 u102 102),Z1941,Z1941⟩,⟨(R u88 Z2892 88),Z6831,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z415 1),Z4098,Z7807,(R u1 Z415 1)⟩,⟨(R u90 Z1315 90),Z5050,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2215,Z6043,Z2215,Z2215⟩,⟨(R u63 Z3137 63),Z6962,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4542,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u90 (R u84 Z1434 84) 90),Z5452,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2363,Z6242,Z2363,Z2363⟩,⟨(R u63 Z3270 63),Z7098,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z35,Z3616,(R Z7330 u118 118),Z35⟩,⟨(R u79 Z786 79),Z4837,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5720 u102 102),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2647,(R Z6711 u118 118),Z2647,Z2647⟩⟩,⟨⟨Z262,Z3831,(R Z7665 u118 118),Z262⟩,⟨(R u22 Z1082 22),Z4979,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u104 Z2010 104),(R Z5848 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2956 113),(R Z6881 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z480 u26 26),Z4168,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1333 90),(R Z5120 u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 Z2249 44),(R Z6094 u118 118),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3195,Z6986,Z3195,Z3195⟩⟩,⟨⟨Z689,(R Z4622 u106 106),Z689,Z689⟩,⟨Z1481,(R Z5481 u106 106),Z1481,Z1481⟩,⟨(R (R Z2399 u102 102) u106 106),Z6338,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3317,Z7134,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,(R Z7432 u118 118),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4872 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1815 u100 100),Z5745,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2744 113),Z6737,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3879,Z7706,(R u15 Z309 15)⟩,⟨(R Z1151 u24 24),Z5004,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2104,Z5954,Z2104,Z2104⟩,⟨Z3018,Z6901,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z531 15),Z4362,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1366,(R Z5162 u102 102),Z1366,Z1366⟩,⟨Z2300,Z6147,Z2300,Z2300⟩,⟨(R Z3224 u118 118),Z7008,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z710,Z4680,Z710,Z710⟩,⟨Z1510,(R Z5589 u102 102),Z1510,Z1510⟩,⟨(R u49 Z2511 49),Z6490,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3412,(R Z7186 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,Z7568,(R u65 Z128 65)⟩,⟨(R u84 Z950 84),Z4892,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1894,(R (R Z5797 u102 102) u106 106),Z1894,Z1894⟩,⟨(R u127 Z2837 127),Z6781,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4022 u106 106),Z7745,(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5029 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2143,Z6006,Z2143,Z2143⟩,⟨(R u44 Z3087 44),Z6926,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u44 Z585 44),Z4502,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1404,Z5188,Z1404,Z1404⟩,⟨Z2347,Z6195,Z2347,Z2347⟩,⟨(R u127 Z3250 127),Z7040,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4739,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1553,(R Z5635 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2538 113),Z6555,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3491,Z7235,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3561,(R Z7270 u118 118),(R u65 Z22 65)⟩,⟨Z758,Z4801,Z758,Z758⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5690 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z6663,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3773,Z7642,(R u65 Z225 65)⟩,⟨Z1023,Z4920,Z1023,Z1023⟩,⟨(R Z1946 u40 40),(R Z5819 u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6839,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z434 65),Z4116,(R Z7817 u118 118),(R u65 Z434 65)⟩,⟨(R u90 Z1319 90),Z5054,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2235,Z6058,Z2235,Z2235⟩,⟨(R u127 Z3152 127),(R Z6969 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4552,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u84 Z1438 84),(R Z5457 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2367,Z6282,Z2367,Z2367⟩,⟨(R u63 Z3274 63),Z7115,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R Z7351 u118 118),(R u1 Z39 1)⟩,⟨(R u79 Z790 79),Z4847,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1765,(R Z5724 u102 102),Z1765,Z1765⟩,⟨(R u84 Z2682 84),Z6719,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u22 Z267 22),Z3847,Z7684,(R u22 Z267 22)⟩,⟨(R u22 Z1086 22),Z4987,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u104 Z2066 104),(R Z5852 u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2977,Z6885,Z2977,Z2977⟩⟩,⟨⟨(R Z485 u26 26),Z4182,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1337 90),Z5136,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6102,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3199,Z6991,Z3199,Z3199⟩⟩,⟨⟨Z694,Z4646,Z694,Z694⟩,⟨Z1493,(R Z5489 u106 106),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6411,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,Z7146,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,Z7441,(R u65 Z71 65)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z4876 u106 106),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5749,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2765,Z6748,Z2765,Z2765⟩⟩,⟨⟨(R u79 Z328 79),Z3903,(R Z7721 u118 118),(R u79 Z328 79)⟩,⟨(R u88 Z1158 88),Z5008,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2121,Z5963,Z2121,Z2121⟩,⟨(R u127 Z3049 127),Z6907,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4434 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1381,Z5167,Z1381,Z1381⟩,⟨Z2326,Z6159,Z2326,Z2326⟩,⟨(R Z3228 u118 118),(R Z7014 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z714,Z4693,Z714,Z714⟩,⟨(R u22 Z1520 22),(R Z5599 u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2526 113),Z6502,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3451,Z7193,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3739,Z7582,Z141⟩,⟨(R u88 (R u84 Z997 84) 88),Z4899,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1912,(R (R Z5801 u102 102) u106 106),Z1912,Z1912⟩,⟨(R u127 Z2849 127),Z6790,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4030,(R Z7757 u118 118),(R u88 Z382 88)⟩,⟨Z1248,(R Z5037 u106 106),Z1248,Z1248⟩,⟨(R u44 Z2147 44),Z6019,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3108,Z6933,Z3108,Z3108⟩⟩,⟨⟨Z603,(R Z4518 u102 102),Z603,Z603⟩,⟨(R u90 Z1421 90),Z5192,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2351,Z6210,Z2351,Z2351⟩,⟨(R u127 Z3256 127),Z7047,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4744 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5648,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6563 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,Z7239,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,(R Z7288 u118 118),(R u65 Z26 65)⟩,⟨(R u15 Z762 15),Z4808,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5702,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z6690,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,Z7648,(R u65 Z233 65)⟩,⟨Z1065,(R Z4957 u102 102),Z1065,Z1065⟩,⟨Z1977,(R Z5839 u106 106),Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R Z6846 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4142,(R Z7842 u118 118),(R u65 Z446 65)⟩,⟨(R u90 Z1323 90),Z5091,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2240 u108 108),Z6067,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3163 127),Z6974,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4596 u102 102) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1452,Z5463,Z1452,Z1452⟩,⟨Z2371,Z6299,Z2371,Z2371⟩,⟨(R u127 Z3294 127),Z7119,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R Z7386 u118 118),(R u1 Z43 1)⟩,⟨(R u79 Z794 79),(R Z4852 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1774 36),Z5731,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R Z2694 u100 100),Z6723,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z295 u102 102),Z3861,Z7689,(R Z295 u102 102)⟩,⟨(R u22 Z1096 22),(R Z4993 u102 102),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z5864,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨Z2992,Z6890,Z2992,Z2992⟩⟩,⟨⟨Z496,Z4322,Z496,Z496⟩,⟨Z1341,Z5144,Z1341,Z1341⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6110,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3203,Z6997,Z3203,Z3203⟩⟩,⟨⟨Z702,(R Z4658 u106 106),Z702,Z702⟩,⟨Z1497,(R Z5493 u106 106),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6451,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3357,(R Z7161 u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,(R Z7451 u118 118),(R u1 Z92 1)⟩,⟨Z934,(R Z4883 u106 106),Z934,Z934⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R Z5789 u102 102) u106 106),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u22 Z2773 22),Z6754,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u79 Z341 79),Z3978,(R Z7730 u118 118),(R u79 Z341 79)⟩,⟨(R u88 Z1165 88),(R Z5021 u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2133 u106 106),Z5986,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3057 127),Z6913,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4458,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1388,(R Z5175 u106 106),Z1388,Z1388⟩,⟨Z2330,Z6170,Z2330,Z2330⟩,⟨(R u63 Z3235 63),Z7026,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z718,Z4710,Z718,Z718⟩,⟨(R u90 Z1532 90),Z5605,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2530 113),(R Z6527 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R Z7200 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z172,Z3747,(R Z7595 u118 118),Z172⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4903,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1920 u102 102),(R Z5805 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2859,Z6818,Z2859,Z2859⟩⟩,⟨⟨(R u104 Z392 104),Z4050,Z7765,(R u104 Z392 104)⟩,⟨(R Z1259 u26 26),(R Z5041 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2151 44),Z6027,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3120 u108 108),Z6937,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4526 u106 106),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u84 Z1425 84),Z5439,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2355,Z6222,Z2355,Z2355⟩,⟨(R u127 Z3261 127),Z7058,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4748,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5654 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z6587,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3506,Z7247,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3595,Z7294,(R u65 Z30 65)⟩,⟨(R u15 Z766 15),Z4827,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1712,Z5707,Z1712,Z1712⟩,⟨(R u113 Z2634 113),(R Z6703 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z244,Z3827,Z7652,Z244⟩,⟨(R Z1072 u86 86),Z4962,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2004 104),(R Z5844 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2947 113),Z6860,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4156 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1328 90),Z5100,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 Z2245 44),Z6079,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3175,Z6981,Z3175,Z3175⟩⟩,⟨⟨Z671,(R Z4614 u102 102),Z671,Z671⟩,⟨Z1470,(R Z5477 u102 102),Z1470,Z1470⟩,⟨Z2390,Z6310,Z2390,Z2390⟩,⟨(R u127 Z3298 127),Z7128,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,Z7412,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4858,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1810,(R Z5736 u106 106),Z1810,Z1810⟩,⟨(R u49 Z2719 49),Z6730,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3874,(R Z7695 u118 118),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R u22 Z1102 22) u24 24),Z4999,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2083,Z5871,Z2083,Z2083⟩,⟨(R u90 Z3004 90),Z6897,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4342 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1350,(R (R Z5158 u102 102) u106 106),Z1350,Z1350⟩,⟨(R u44 Z2261 44),Z6131,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3215,Z7001,Z3215,Z3215⟩⟩,⟨⟨Z706,(R Z4670 u106 106),Z706,Z706⟩,⟨Z1503,Z5505,Z1503,Z1503⟩,⟨(R u104 Z2494 104),Z6462,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3394,(R Z7170 u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3701,Z7483,(R u65 Z116 65)⟩,⟨(R Z940 u20 20),(R Z4887 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1873,(R Z5793 u102 102),Z1873,Z1873⟩,⟨(R u63 Z2814 63),(R Z6762 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z349,Z4006,Z7738,Z349⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5025 u102 102),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 Z2139 44),Z5994,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3068,Z6917,Z3068,Z3068⟩⟩,⟨⟨Z567,(R Z4478 u102 102),Z567,Z567⟩,⟨Z1393,Z5179,Z1393,Z1393⟩,⟨Z2342,Z6186,Z2342,Z2342⟩,⟨(R u63 Z3244 63),(R Z7034 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z722,Z4730,Z722,Z722⟩,⟨(R u90 Z1539 90),(R (R Z5618 u102 102) u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2534 113),Z6539,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,Z7224,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3760,Z7604,(R Z189 u100 100)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4910,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1931,(R Z5810 u102 102),Z1931,Z1931⟩,⟨(R (R Z2882 u24 24) u40 40),Z6826,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4080,(R Z7774 u118 118),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u90 Z1265 90),Z5046,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2155,Z6035,Z2155,Z2155⟩,⟨Z3124,Z6945,Z3124,Z3124⟩⟩,⟨⟨Z618,Z4534,Z618,Z618⟩,⟨Z1430,(R Z5445 u102 102),Z1430,Z1430⟩,⟨Z2359,Z6230,Z2359,Z2359⟩,⟨(R u63 Z3266 63),Z7071,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4755,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1629,Z5661,Z1629,Z1629⟩,⟨(R u49 Z2551 49),(R Z6595 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3538,Z7253,Z3538,Z3538⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33472 ok33472)
