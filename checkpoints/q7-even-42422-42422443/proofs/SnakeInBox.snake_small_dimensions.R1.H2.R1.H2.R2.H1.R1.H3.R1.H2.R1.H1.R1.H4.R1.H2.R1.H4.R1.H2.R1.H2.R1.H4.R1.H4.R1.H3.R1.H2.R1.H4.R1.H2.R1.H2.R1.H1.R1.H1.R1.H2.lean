import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s31416 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359007) (lf 118759872987196) (lf 90117)) (node (lf 1335331) (lf 138549404860460) (lf 1335331) (lf 1335331)) (node (lf 12175328519692063694914) (lf 1116978477548437532) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68726792478765) (lf 12819300408) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2885787659) (lf 3359055) (lf 8560172056890246201400) (lf 2885787659)) (node (lf 16107552912) (lf 131952334995520) (lf 16107552912) (lf 16107552912)) (node (lf 16443400341) (lf 1135030259721961512) (lf 16443400341) (lf 16443400341)) (node (lf 2007157) (lf 1062972122102333528) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 3473789) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 8043708236831480463376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 9298167918430513791028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812360888) (lf 7969876220142187741192) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1286173) (lf 107212853051420) (lf 1286173) (lf 1286173)) (node (lf 68723839311901) (lf 131948912050200) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 9298167937122211463254) (lf 1925315) (lf 1925315)) (node (lf 2105583) (lf 120956211920916) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597575) (lf 3457325) (lf 129755660517446) (lf 1597575)) (node (lf 819750800901554310) (lf 1080971124630487086) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1613965) (lf 9298275991627431346204) (lf 1613965) (lf 1613965)) (node (lf 7584210991) (lf 15570108511) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887652997285959254020) (lf 3391835) (lf 7305793462074738245692) (lf 9887652997285959254020)) (node (lf 1482805) (lf 1135024766928781398) (lf 1482805) (lf 1482805)) (node (lf 1098999269854576788) (lf 927843783054671916) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16712114405) (lf 81372987424776) (lf 16712114405) (lf 16712114405))) (node (node (lf 99516339626131) (lf 107212047712272) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279119913) (lf 1008892084880637976) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853149) (lf 927843783054721082) (lf 14832853149) (lf 14832853149)) (node (lf 16846250171) (lf 9002983960264349253640) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682637) (lf 1008913529384468508) (lf 121506840682637) (lf 121506840682637)) (node (lf 516151) (lf 1080987063388209176) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 747672311309844488) (lf 15906676933) (lf 15906676933)) (node (lf 8658067553) (lf 93469628776486) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 134156257230956) (lf 10000375941)) (node (lf 102816082649227) (lf 837769597188259894) (lf 102816082649227) (lf 102816082649227)) (node (lf 13893165199) (lf 1116991671687872552) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132323242088) (lf 1004411580903374904) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892722831) (lf 3260771) (lf 8707836083671761879100) (lf 13892722831)) (node (lf 101716973740181) (lf 702640708586242064) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 1080981565829988396) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880279) (lf 115457848393736) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 1008913528579162128) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 100059182366744) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 1117005965339246656) (lf 778331) (lf 778331)) (node (lf 139105067245789) (lf 108861046964236) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 778267) (lf 13086752808) (lf 778267) (lf 778267)) (node (lf 1630403) (lf 810733698323677212) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 666609717040283660) (lf 15503777959) (lf 15503777959)) (node (lf 3195139) (lf 108863060230186) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 7305757423382114566186) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 981886984287633466) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512451469747699730) (lf 123151745286184) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7852679251) (lf 1004421477447696454) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940489) (lf 3178869) (lf 8560199086184591867974) (lf 9731940489)) (node (lf 31339772796967) (lf 79169132494864) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272279) (lf 9297978767246163886132) (lf 15101272279) (lf 15101272279)) (node (lf 136905775554777) (lf 6936804508817045258248) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 84628054252200188107194376) (lf 107214866432024) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548349) (lf 1135006070465789976) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 8265105228598277226574) (lf 843877) (lf 843877)) (node (lf 9335178535360133824700) (lf 7305793435686459179020) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1826959) (lf 100066497314860) (lf 1826959) (lf 1826959)) (node (lf 1035945575395639430) (lf 8855247889082935050268) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549880550) (lf 14966489108) (lf 136355549880550) (lf 136355549880550)) (node (lf 3457297) (lf 129754318340146) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 155655) (lf 3162407) (lf 134153036005436) (lf 155655)) (node (lf 1368227) (lf 819750800632234030) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 8265069172313467502620) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429734148749317144620) (lf 14966882372) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10403029131) (lf 3539279) (lf 8117459206319666413624) (lf 10403029131)) (node (lf 92487031301390908245950482) (lf 138549404860480) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443449541) (lf 819754091852234796) (lf 16443449541) (lf 16443449541)) (node (lf 13724936103172250681396) (lf 5460866824533992112136) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813337) (lf 9298140877041540218896) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057755) (lf 927841584031465526) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854496202495295672) (lf 9002893888271801679880) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 51131384569869) (lf 819744752848519196) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 981897974504865816) (lf 68723570745373) (lf 68723570745373)) (node (lf 8929278100447367282850) (lf 9298239996915272777818) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056431) (lf 6789149498030877360148) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1335443) (lf 3457327) (lf 127556905664586) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1135014320159031342) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906414733) (lf 4295327784) (lf 15906414733) (lf 15906414733)) (node (lf 16175194343) (lf 16375513183) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537279629) (lf 3277149) (lf 8707746011679214305340) (lf 10537279629)) (node (lf 33538661834773) (lf 1117012562409111587) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106587159) (lf 1135009369000722476) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664461493) (lf 7969660047360073564168) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537312389) (lf 878300893047848976) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023577) (lf 2953117720) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843421) (lf 1135009369000771642) (lf 1843421) (lf 1843421)) (node (lf 68727732084829) (lf 8707908112678497615880) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 6936696433977169445004) (lf 1135014318951071772) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564847) (lf 1135039055815114776) (lf 1564847) (lf 1564847)) (node (lf 7986815079) (lf 882780300131205128) (lf 7986815079) (lf 7986815079)) (node (lf 8658034753) (lf 107763280150566) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2617319431) (lf 3473723) (lf 7969822193439333613606) (lf 2617319431)) (node (lf 1053944579064422562) (lf 981884785264377910) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1695889) (lf 1008906378532012072) (lf 1695889) (lf 1695889)) (node (lf 1657395039200706664) (lf 1099000916973879352) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13892706439) (lf 3178861) (lf 7748524331441874059332) (lf 13892706439)) (node (lf 134702322573461) (lf 79169132363792) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798001593970114710) (lf 1080987063388209196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 129751499767816) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945346069) (lf 1135014318145765392) (lf 48929945346069) (lf 48929945346069)) (node (lf 138001394393267) (lf 123151745122328) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827035) (lf 1117010363385823296) (lf 1827035) (lf 1827035)) (node (lf 141304224719085) (lf 120955675049996) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778255) (lf 119857706909736) (lf 778255) (lf 778255)) (node (lf 1459221259480481796) (lf 927827290380140572) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8121032805) (lf 801717705861644300) (lf 8121032805) (lf 8121032805)) (node (lf 3293443) (lf 120957688315946) (lf 3293443) (lf 3293443)))) (node (node (node (lf 22541666230281) (lf 3162439) (lf 7305793452179133595690) (lf 22541666230281)) (node (lf 11142328850567594819598) (lf 1080966176089964602) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430134419) (lf 1008919572671741992) (lf 14430134419) (lf 14430134419)) (node (lf 8255332403) (lf 972888576562495562) (lf 8255332403) (lf 8255332403))) (node (node (lf 1187981) (lf 3252619) (lf 8707854103567829532742) (lf 1187981)) (node (lf 93696104730989123407757334) (lf 79169132527632) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136354476007638) (lf 927840484519837748) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775325369) (lf 8117396129536604045320) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3959644171) (lf 117658683621400) (lf 3959644171) (lf 3959644171)) (node (lf 68723839311931) (lf 1008906378532012056) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 8265123242996786741326) (lf 942187) (lf 942187)) (node (lf 1056879) (lf 8560181039900245147660) (lf 1056879) (lf 1056879))) (node (node (lf 4362346525) (lf 13086752812) (lf 4362346525) (lf 4362346525)) (node (lf 4765294601) (lf 8043600157037493141532) (lf 4765294601) (lf 4765294601)) (node (lf 7315742763) (lf 1004411578487455764) (lf 7315742763) (lf 7315742763)) (node (lf 3277077) (lf 108863999754296) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 120959433146436) (lf 1106053)) (node (lf 30239724216359) (lf 107214061174830) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 9298122869240100470812) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091627) (lf 13556768842) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624369291) (lf 3277139) (lf 9002920936257845018680) (lf 13624369291)) (node (lf 133602945179827) (lf 1008919579315667022) (lf 133602945179827) (lf 133602945179827)) (node (lf 14832672917) (lf 1080962874132037676) (lf 14832672917) (lf 14832672917)) (node (lf 139104933028083) (lf 6789032397843495747592) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29138736029715) (lf 3539327) (lf 29138736029715) (lf 29138736029715)) (node (lf 66524816023607) (lf 85764859985944) (lf 66524816023607) (lf 66524816023607)) (node (lf 1567320846489067610) (lf 1080963973643763766) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8255135803) (lf 8117459179931387346952) (lf 8255135803) (lf 8255135803))) (node (node (lf 86322065875085) (lf 89620667170844) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100905971869) (lf 1008923970718318616) (lf 139100905971869) (lf 139100905971869)) (node (lf 7047258181) (lf 122610042732607) (lf 7047258181) (lf 7047258181)) (node (lf 2023647) (lf 7748515297854340235284) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409359877) (lf 3326259) (lf 127557845188696) (lf 1409359877)) (node (lf 57728185999369) (lf 98966985769012) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028197556295) (lf 123151745122344) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 972868785353195558) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 3408225) (lf 8560181066288524214332) (lf 3154255887)) (node (lf 64325524332597) (lf 1080987068958376032) (lf 64325524332597) (lf 64325524332597)) (node (lf 103366625961301253300994070) (lf 123151745286188) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 91268592222216) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 89619861864464) (lf 1237015) (lf 1237015)) (node (lf 136351858475188) (lf 113254932480024) (lf 136351858475188) (lf 136351858475188)) (node (lf 15101304989) (lf 8855419042361449857082) (lf 15101304989) (lf 15101304989)) (node (lf 68727329235005) (lf 8559955859918876213260) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414155484147122316) (lf 107214061027368) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11806492703664705601568) (lf 85766202261532) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040927463) (lf 1004413776705437704) (lf 16040927463) (lf 16040927463)) (node (lf 17249050873) (lf 120957419880486) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 7305793449980110340134) (lf 10134560903)) (node (lf 33538124898317) (lf 1116999922186387510) (lf 33538124898317) (lf 33538124898317)) (node (lf 1974497) (lf 102258876825640) (lf 1974497) (lf 1974497)) (node (lf 16175177961) (lf 1004418178778546244) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224988445433233416) (lf 3285391) (lf 8707755023276515573828) (lf 1224988445433233416)) (node (lf 134702859460757) (lf 702640709660016656) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287348761) (lf 1135039055815114796) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528305946681) (lf 8560036922513145774088) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 48932092846101) (lf 10939105304) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001260109995) (lf 819754091852234776) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695256) (lf 1135026961187029056) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 139104664527069) (lf 6789149493632830849036) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319055) (lf 131952334995496) (lf 1319055) (lf 1319055)) (node (lf 5839118407) (lf 1080949679992438812) (lf 5839118407) (lf 5839118407)) (node (lf 8121032745) (lf 882782499154460684) (lf 8121032745) (lf 8121032745)) (node (lf 3178765) (lf 101167015591986) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79790579942186610048679940) (lf 3424585) (lf 8117396152626348228658) (lf 79790579942186610048679940)) (node (lf 11745419407) (lf 1135014320964337722) (lf 11745419407) (lf 11745419407)) (node (lf 14564352197) (lf 1117010363385823272) (lf 14564352197) (lf 14564352197)) (node (lf 16443662547) (lf 1062960569982378058) (lf 16443662547) (lf 16443662547))) (node (node (lf 1812111379) (lf 3473785) (lf 8707854113463434182744) (lf 1812111379)) (node (lf 101717107859607) (lf 810727102059282448) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 1116991671687970868) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238745) (lf 7231970428395444469768) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10537361547) (lf 123158389325848) (lf 10537361547) (lf 10537361547)) (node (lf 33539064438813) (lf 102258876825624) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990885) (lf 8855446074954330406990) (lf 1990885) (lf 1990885)) (node (lf 1007711) (lf 8707908114877520871436) (lf 1007711) (lf 1007711))) (node (node (lf 6509830169) (lf 117660831105068) (lf 6509830169) (lf 6509830169)) (node (lf 7047159877) (lf 8855274910680699322396) (lf 7047159877) (lf 7047159877)) (node (lf 15906726059) (lf 990873288258060308) (lf 15906726059) (lf 15906726059)) (node (lf 3424537) (lf 120958627840056) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 111063962566726) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 981880387217866798) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663117) (lf 9298140883638609985564) (lf 1663117) (lf 1663117)) (node (lf 16980484325) (lf 14967046232) (lf 16980484325) (lf 16980484325))) (node (node (lf 24740957921293) (lf 3424599) (lf 8560262128882793775160) (lf 24740957921293)) (node (lf 8929061901273753084066) (lf 981902379597906006) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 990910679371776148) (lf 1008906378532012076) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 139104664576181) (lf 7969624018563054534664) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182836931263069331474) (lf 107212047581200) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 35737953542185) (lf 85766202163224) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103322218715) (lf 8265069186607118663734) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980598971) (lf 8560199052099731406856) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223348365) (lf 963877533110681628) (lf 88521223348365) (lf 88521223348365)) (node (lf 138551150198940) (lf 1008926169741606936) (lf 138551150198940) (lf 138551150198940)) (node (lf 15906709733) (lf 1004384089891045384) (lf 15906709733) (lf 15906709733)) (node (lf 1827007) (lf 8707754996888236507156) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4630683653) (lf 3473717) (lf 129757136912476) (lf 4630683653)) (node (lf 32438747504683) (lf 981891933230809140) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322920488879339913230) (lf 819754091852234792) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8855513644349823500462) (lf 990885382885965866) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301985295) (lf 3514795) (lf 9002920938456868274236) (lf 5301985295)) (node (lf 11363716799950966136882) (lf 1117024662070427760) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804250415303) (lf 1008919572671741996) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130803) (lf 103363220307976) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838659603) (lf 963859940119330832) (lf 5838659603) (lf 5838659603)) (node (lf 1531963) (lf 131948911853592) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 963883575726948416) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672658288700) (lf 97865930522636) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270351) (lf 107214597963816) (lf 270351) (lf 270351)) (node (lf 581699) (lf 1008892084880736284) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 1044909887320743944) (lf 16040911047) (lf 16040911047)) (node (lf 17249018081) (lf 97867943788586) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355835527) (lf 3506497) (lf 7969939287029645459494) (lf 13355835527)) (node (lf 1351112876580225036) (lf 107214866481210) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 131956429406352) (lf 1135009369000722472) (lf 131956429406352) (lf 131956429406352)) (node (lf 17248952553) (lf 1062957271447494724) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956877) (lf 3457393) (lf 8560280149878373056580) (lf 9731956877)) (node (lf 1098979476296319124) (lf 9297861653864642740240) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8120967257) (lf 7896026217641687826484) (lf 8120967257) (lf 8120967257)) (node (lf 113643491687329514818043960) (lf 7305676339897124077576) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84628054144109948558278664) (lf 107214463729688) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9224227824150620029098) (lf 981883680853491736) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450662432) (lf 1117024657037197376) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9445872513900345131228) (lf 7231952416195958210572) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564827) (lf 138551552344104) (lf 1564827) (lf 1564827)) (node (lf 127008023044231) (lf 6862999529118679597084) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117024664621465828) (lf 990868890211549196) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326221) (lf 115460666966066) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9195012228) (lf 3195211) (lf 8560136028093227171896) (lf 9195012228)) (node (lf 16174669969) (lf 117660831105088) (lf 16174669969) (lf 16174669969)) (node (lf 16443482323) (lf 1117012562409111592) (lf 16443482323) (lf 16443482323)) (node (lf 16846315731) (lf 1099000918718709842) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 3219847) (lf 9003074085033454960744) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 8264961079325340647440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855771) (lf 9298086853637220974644) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956185273) (lf 8560136001704948105224) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627467) (lf 138551552344088) (lf 12550627467) (lf 12550627467)) (node (lf 35738221977629) (lf 113254932676632) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990887) (lf 9150566962934502342742) (lf 1990887) (lf 1990887)) (node (lf 909407) (lf 101165002326036) (lf 909407) (lf 909407))) (node (node (lf 10805813393) (lf 123158389325868) (lf 10805813393) (lf 10805813393)) (node (lf 1477237858288320580) (lf 963856087936139292) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 16846250155) (lf 11140849702) (lf 16846250155) (lf 16846250155)) (node (lf 3391773) (lf 107764756545596) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155653) (lf 3473695) (lf 120958896275516) (lf 155653)) (node (lf 319523) (lf 138551552344108) (lf 319523) (lf 319523)) (node (lf 12175256455500754599946) (lf 1134992876326354972) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930605) (lf 14966784056) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033271307) (lf 3440975) (lf 8707746009480191049784) (lf 5033271307)) (node (lf 1966224) (lf 131954482479168) (lf 1966224) (lf 1966224)) (node (lf 14832836805) (lf 1117024657037197352) (lf 14832836805) (lf 14832836805)) (node (lf 68727597867123) (lf 1099000919121363032) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 8265069165716397735952) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 9150666023434607001652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812229816) (lf 8117450172732132589576) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 33537050976269) (lf 783715955829489692) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661785629) (lf 136347495432216) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925283) (lf 8855446081551400173658) (lf 1925283) (lf 1925283)) (node (lf 2105567) (lf 127553281785876) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1204363) (lf 3359023) (lf 134153707094086) (lf 1204363)) (node (lf 1035927981531652258) (lf 1116988376039227438) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1941725) (lf 98959536521256) (lf 1941725) (lf 1941725)) (node (lf 7449960495) (lf 15571083368) (lf 7449960495) (lf 7449960495))) (node (node (lf 86321394720907) (lf 3490139) (lf 7969876248729490063420) (lf 86321394720907)) (node (lf 33538930286643) (lf 1008926174237950042) (lf 33538930286643) (lf 33538930286643)) (node (lf 1761367) (lf 1008908577555300396) (lf 1761367) (lf 1761367)) (node (lf 136905641205941) (lf 6936642379230459625480) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10537312403) (lf 89619861700624) (lf 10537312403) (lf 10537312403)) (node (lf 66524279119897) (lf 1080949679992307736) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980353243) (lf 1008908577555349562) (lf 16980353243) (lf 16980353243)) (node (lf 16846119099) (lf 8560280116893024223240) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386137229) (lf 1080953531236483100) (lf 103914386137229) (lf 103914386137229)) (node (lf 516143) (lf 1117015860944044056) (lf 516143) (lf 516143)) (node (lf 1099008067021611204) (lf 765686709819359240) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8658067521) (lf 97867675353126) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 6936804525309719674918) (lf 13221666949)) (node (lf 129205167055019) (lf 100066497396790) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 1135006070465789992) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657386792662171752) (lf 972882535221231672) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745222795) (lf 3309923) (lf 8560280145480326545468) (lf 11745222795)) (node (lf 134702591025331) (lf 79167521751056) (lf 134702591025331) (lf 134702591025331)) (node (lf 8191327264458147414166) (lf 1008926169741606956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880247) (lf 118756383326216) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 1080971122617221136) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 4295327768) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 1135020364117164096) (lf 778327) (lf 778327)) (node (lf 139105067245757) (lf 111060070252556) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 188431) (lf 113262784528424) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 819740897712635932) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 9396019212) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3219847) (lf 111062083518506) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3260741) (lf 8117414162626811232298) (lf 1122313)) (node (lf 61026049810471) (lf 981891933633462330) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512453668770955282) (lf 131948912050216) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7852679219) (lf 1062958370959122502) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940489) (lf 3277173) (lf 8560235114981610897478) (lf 9731940489)) (node (lf 30239992635415) (lf 1008885487810969616) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885015) (lf 837768491032854580) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554745) (lf 7231952413996934955016) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269787) (lf 10939269144) (lf 1269787) (lf 1269787)) (node (lf 35738222026805) (lf 100059853537304) (lf 35738222026805) (lf 35738222026805)) (node (lf 876645) (lf 8855401038958056620110) (lf 876645) (lf 876645)) (node (lf 9445872510601273245884) (lf 7969876222341210996748) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191210140627507527822) (lf 107214597963820) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 9150395794262824747036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355549880548) (lf 747678908379611156) (lf 136355549880548) (lf 136355549880548)) (node (lf 3490065) (lf 134152364916786) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 108864805060676) (lf 155659)) (node (lf 1400995) (lf 878301994572759086) (lf 1400995) (lf 1400995)) (node (lf 14698537163) (lf 9298086840443081441308) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314407980) (lf 13289119814) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11476770955) (lf 3162451) (lf 8560181064089500958776) (lf 11476770955)) (node (lf 92487031319405306755432466) (lf 138551552344128) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14564237461) (lf 837768490630152236) (lf 14564237461) (lf 14564237461)) (node (lf 13724918087124272316468) (lf 76974940848136) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161436819) (lf 3408255) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136309) (lf 8855446040869469945872) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 963870381587300406) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056315) (lf 7453376393276635529224) (lf 2056315) (lf 2056315))) (node (node (lf 85835946946058649289785356) (lf 878301993364799516) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399665309) (lf 1008919572671741976) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876069) (lf 9150666047623862812768) (lf 1876069) (lf 1876069)) (node (lf 2056415) (lf 6789203541226405904404) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1597587) (lf 3506479) (lf 118761349382226) (lf 1597587)) (node (lf 31338833174537) (lf 878301994975412276) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906611341) (lf 113254932512808) (lf 15906611341) (lf 15906611341)) (node (lf 16175194319) (lf 16376389748) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537246853) (lf 3342685) (lf 7453376421863937851452) (lf 10537246853)) (node (lf 64325524299827) (lf 1117012567442522202) (lf 64325524299827) (lf 64325524299827)) (node (lf 48934106488855) (lf 113254932676652) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549813) (lf 8117233999950018412552) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147990677) (lf 819744752043212816) (lf 12147990677) (lf 12147990677)) (node (lf 66524279021593) (lf 98959536488472) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980386013) (lf 7896134307331279798330) (lf 16980386013) (lf 16980386013)) (node (lf 70926889558109) (lf 9003056017858387312648) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8117288054694580748428) (lf 10939105320) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11806208975238779568160) (lf 85764860084252) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274567) (lf 1004410478170505224) (lf 7047274567) (lf 7047274567)) (node (lf 8657969249) (lf 111061815083046) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 8117396146029278461990) (lf 4764803079)) (node (lf 1053937981793255562) (lf 981891933365026870) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16175079631) (lf 1080963973643681832) (lf 16175079631) (lf 16175079631)) (node (lf 132507192107241) (lf 1004411581708681284) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892968591) (lf 3244397) (lf 7969885260326791331908) (lf 13892968591)) (node (lf 103916265447573) (lf 1008885487810838544) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 1117015860944044076) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 134149546344456) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 107212852920344) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916399583387) (lf 131948911886360) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 1008926169741606976) (lf 1827031) (lf 1827031)) (node (lf 141304224719037) (lf 127552744914956) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86441664369572614215221262) (lf 119859854393384) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1876165) (lf 963856087935975452) (lf 1876165) (lf 1876165)) (node (lf 8121098345) (lf 1004400582834143244) (lf 8121098345) (lf 8121098345)) (node (lf 3318163) (lf 127554758180906) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1677860873) (lf 3211591) (lf 8560172049193664806954) (lf 1677860873)) (node (lf 11745452199) (lf 1116994973108994106) (lf 11745452199) (lf 11745452199)) (node (lf 133605361377491) (lf 1117005965339246632) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 1004421477716131914) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187977) (lf 3375481) (lf 9003002008747719229510) (lf 1187977)) (node (lf 101717107957927) (lf 1008885487811002384) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 963869282075672628) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 8560117987306438590472) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107127819) (lf 117660831105048) (lf 6107127819) (lf 6107127819)) (node (lf 33539064504365) (lf 1080963973643681816) (lf 33539064504365) (lf 33539064504365)) (node (lf 106994141370981130044981282) (lf 8855419053356566134862) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056863) (lf 8707754992490189996044) (lf 1056863) (lf 1056863))) (node (node (lf 6509830173) (lf 113260637044780) (lf 6509830173) (lf 6509830173)) (node (lf 7047159879) (lf 837755296893321244) (lf 7047159879) (lf 7047159879)) (node (lf 7181262891) (lf 909808494965243924) (lf 7181262891) (lf 7181262891)) (node (lf 3293461) (lf 111063023042616) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138821) (lf 3424553) (lf 127556503011396) (lf 1138821)) (node (lf 30239321546759) (lf 927837191689322542) (lf 30239321546759) (lf 30239321546759)) (node (lf 1663173) (lf 8265123215508996046876) (lf 1663173) (lf 1663173)) (node (lf 16980484331) (lf 14966931530) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624500363) (lf 3293523) (lf 8117513249515194957880) (lf 13624500363)) (node (lf 102816485367955) (lf 1080977173353726030) (lf 102816485367955) (lf 102816485367955)) (node (lf 16443482261) (lf 1116991671687872556) (lf 16443482261) (lf 16443482261)) (node (lf 16712114419) (lf 6936606350433440595976) (lf 16712114419) (lf 16712114419))) (node (node (lf 15944596496389) (lf 107212852977692) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339772715033) (lf 810733698323546136) (lf 31339772715033) (lf 31339772715033)) (node (lf 1567305453124927516) (lf 1116992771199598646) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16980599027) (lf 8560181037701221892104) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386186389) (lf 107212853215260) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916332548252) (lf 1080981565829988376) (lf 103916332548252) (lf 103916332548252)) (node (lf 7852630117) (lf 630578720997998600) (lf 7852630117) (lf 7852630117)) (node (lf 2023615) (lf 8560172037099036901396) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630585349) (lf 3375413) (lf 129756868477016) (lf 4630585349)) (node (lf 1333122668064743462) (lf 107214463828020) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 43435743043599) (lf 131948911886376) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 1004421475300212774) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 3440993) (lf 8707755018878469062716) (lf 5301739535)) (node (lf 64325255864341) (lf 1117015863829921888) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 131948912050220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 93467615510536) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910035) (lf 107212047908880) (lf 1677910035) (lf 1677910035)) (node (lf 136351858475188) (lf 117653515862040) (lf 136351858475188) (lf 136351858475188)) (node (lf 139103322218653) (lf 9298140900131284402234) (lf 139103322218653) (lf 139103322218653)) (node (lf 68726792364093) (lf 8707529812508821061644) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615890572) (lf 98966985670696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11806492703664705568800) (lf 927827290380107804) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577798375) (lf 1004418174752014344) (lf 16577798375) (lf 16577798375)) (node (lf 17249050865) (lf 127554489745446) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 8560172046994641551398) (lf 11208302727)) (node (lf 59927477723179) (lf 1135007172595253302) (lf 59927477723179) (lf 59927477723179)) (node (lf 1843345) (lf 1008908577555300392) (lf 1843345) (lf 1843345)) (node (lf 16175177961) (lf 972885278027612228) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224996691971784716) (lf 3375473) (lf 9002902928456405270596) (lf 1224996691971784716)) (node (lf 846777897163571348) (lf 702640711002193936) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 8120901719) (lf 8265105211006091182126) (lf 8120901719) (lf 8120901719)) (node (lf 66527500640313) (lf 8707610875103090622472) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 48930482233353) (lf 13086588952) (lf 48930482233353) (lf 48930482233353)) (node (lf 138001260109979) (lf 98960341893144) (lf 138001260109979) (lf 138001260109979)) (node (lf 12986944728738600517664) (lf 1080987063388209216) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 139104664527037) (lf 8560036924712169029644) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1826977) (lf 131954482479144) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768159698950) (lf 1116978477548273692) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751488355205487820840) (lf 909804096918732812) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3244301) (lf 103366038880306) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79174032212100) (lf 3457353) (lf 8707691962986127622194) (lf 79174032212100)) (node (lf 16040452263) (lf 113260637044800) (lf 16040452263) (lf 16040452263)) (node (lf 16443449555) (lf 1135024762163740712) (lf 16443449555) (lf 16443449555)) (node (lf 16443662515) (lf 1004421478253002834) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 3506553) (lf 8707908156658962727000) (lf 3422724115)) (node (lf 135802102669479) (lf 8264952072126085890064) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 1135006070465888308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238713) (lf 7305757404690416893960) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550643867) (lf 131954482479128) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860077) (lf 1008908577555300376) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876163) (lf 9150593980134220103758) (lf 1876163) (lf 1876163)) (node (lf 1007679) (lf 91269397528596) (lf 1007679) (lf 1007679))) (node (node (lf 4362346513) (lf 119857706909740) (lf 4362346513) (lf 4362346513)) (node (lf 5973254153) (lf 9150422815860589019164) (lf 5973254153) (lf 5973254153)) (node (lf 16040943819) (lf 1044916484390510612) (lf 16040943819) (lf 16040943819)) (node (lf 3473689) (lf 127555697705016) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 115462009143366) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 1008901984982138926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13624713357) (lf 8855446047466539712540) (lf 13624713357) (lf 13624713357)) (node (lf 1135039063399416036) (lf 14764728412) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 24740957888517) (lf 3473751) (lf 8560280143281303289912) (lf 24740957888517)) (node (lf 8929043885775664726162) (lf 1008923977362178134) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269854691476) (lf 1080963973643681836) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 139104933028069) (lf 8117197971152999383048) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182836929063844724740) (lf 734172510832263184) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953542169) (lf 927827290380009496) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709890977949) (lf 9150512902146787754038) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846315739) (lf 8560235080896750436360) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914654638229) (lf 981874339434151964) (lf 103914654638229) (lf 103914654638229)) (node (lf 138551150149788) (lf 1080983764853276696) (lf 138551150149788) (lf 138551150149788)) (node (lf 16443580645) (lf 12818907144) (lf 16443580645) (lf 16443580645)) (node (lf 9445859000902036996286) (lf 8707836061681529323540) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 134155183489116) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 1008913530995081268) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 98960341893160) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 1004403883919212594) (lf 1974385) (lf 1974385))) (node (node (lf 9731956875) (lf 3539297) (lf 9002956967253887303740) (lf 9731956875)) (node (lf 93091568025198314593337364) (lf 1135039058432458864) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 1080977167783411756) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 107761266884616) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 963877532305375248) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 136347495235608) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353181) (lf 981897974504865856) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672121417788) (lf 101164465455116) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778273) (lf 102265520603176) (lf 778273) (lf 778273)) (node (lf 614467) (lf 1080949679992406044) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 1062924286098661384) (lf 16040911015) (lf 16040911015)) (node (lf 1157563659344281824) (lf 101166478721066) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 8560262118987189125158) (lf 11208417415)) (node (lf 1351139265865949226) (lf 927843788759089210) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1728595) (lf 113254932676648) (lf 1728595) (lf 1728595)) (node (lf 1974505) (lf 909835982755938374) (lf 1974505) (lf 1974505))) (node (node (lf 9731956877) (lf 3482023) (lf 8707908145663846449220) (lf 9731956877)) (node (lf 1098981675319574676) (lf 79167790317584) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510288921) (lf 8264961099116549947444) (lf 6510288921) (lf 6510288921)) (node (lf 113643749955258445145505848) (lf 7453250292487068925960) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107210772) (lf 100066497314840) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150620029082) (lf 1008905279020367896) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305049) (lf 1135039055815114816) (lf 15101305049) (lf 15101305049)) (node (lf 9445872513900345131196) (lf 8560117989505461846028) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1826971) (lf 95668450738220) (lf 1826971) (lf 1826971)) (node (lf 1035945575865442498) (lf 810733699129049116) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621465828) (lf 1044912086343999500) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375377) (lf 118759201898546) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9664798854) (lf 3244363) (lf 7305793459875714990136) (lf 9664798854)) (node (lf 1425552) (lf 119859854393408) (lf 1425552) (lf 1425552)) (node (lf 14832787605) (lf 1135026961187029032) (lf 14832787605) (lf 14832787605)) (node (lf 16846315699) (lf 990910671653404760) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 981863889644290064) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407790235) (lf 8265105214304626065460) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956054201) (lf 8707709954294892953608) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14698111115) (lf 89620666974236) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311925) (lf 117653516058648) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892547) (lf 9298140915524447191126) (lf 1892547) (lf 1892547)) (node (lf 115457138689183988937637950) (lf 103364025614356) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15100813469) (lf 131952334995500) (lf 15100813469) (lf 15100813469)) (node (lf 1477237858288320520) (lf 981870486714056732) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 15772246187) (lf 14966636582) (lf 15772246187) (lf 15772246187)) (node (lf 3440925) (lf 108864268189756) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 286725) (lf 3490079) (lf 127555966140476) (lf 286725)) (node (lf 352291) (lf 810743601377476654) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 7896134290838605381660) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68726792429613) (lf 14966816828) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5033517067) (lf 3457359) (lf 9002893914660080746552) (lf 5033517067)) (node (lf 1466419) (lf 136350381572160) (lf 1466419) (lf 1466419)) (node (lf 16443482329) (lf 1135039055815114792) (lf 16443482329) (lf 16443482329)) (node (lf 68727597867061) (lf 1062970465587028060) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 8265105194513416765456) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956382669815962) (lf 9298239976024551850036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9187586568371679461560) (lf 8560172030501967134728) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 51129237020685) (lf 878297595318222876) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810925) (lf 138546787123224) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990851) (lf 9150593986731289870426) (lf 1990851) (lf 1990851)) (node (lf 2105535) (lf 129752305074196) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1335435) (lf 3408175) (lf 118760812511306) (lf 1335435)) (node (lf 1035923583015338118) (lf 1116999921649516590) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1810573) (lf 100059182366760) (lf 1810573) (lf 1810573)) (node (lf 7449731119) (lf 15838576735) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246859) (lf 3178845) (lf 8117450201319434911804) (lf 10537246859)) (node (lf 31339638579221) (lf 1008926176385433690) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587207) (lf 1080966172666970156) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712114357) (lf 7231790284410349322248) (lf 16712114357) (lf 16712114357))) (node (node (lf 12147925139) (lf 783715955024183312) (lf 12147925139) (lf 12147925139)) (node (lf 35737953443865) (lf 1116978477548142616) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832853149) (lf 1080966172667019322) (lf 14832853149) (lf 14832853149)) (node (lf 9298289549712696230074) (lf 8707854069482969071624) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572181645) (lf 1116999920441557020) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564859) (lf 1135030259721961496) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 1004400582565707784) (lf 1892455) (lf 1892455)) (node (lf 8658034801) (lf 101166210285606) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 882786900221427845) (lf 3359035) (lf 7453313359374526644262) (lf 882786900221427845)) (node (lf 129204361715851) (lf 107214598045750) (lf 129204361715851) (lf 129204361715851)) (node (lf 1843407) (lf 100059853537320) (lf 1843407) (lf 1843407)) (node (lf 1657395039200723052) (lf 1004421476508172344) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892706443) (lf 3342691) (lf 8707854098070271393852) (lf 13892706443)) (node (lf 103915996995733) (lf 79167790186512) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571222) (lf 1080983764853276716) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 120955406614536) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 1116982327450206224) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648939) (lf 113254932512792) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 1008923970718318656) (lf 778319) (lf 778319)) (node (lf 139105067180221) (lf 115458116829196) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 516119) (lf 117658683621416) (lf 516119) (lf 516119)) (node (lf 1728707) (lf 837755296490553372) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 14966423564) (lf 1908841) (lf 1908841)) (node (lf 3260675) (lf 115460130095146) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1677795335) (lf 3293509) (lf 8560136020396645777450) (lf 1677795335)) (node (lf 61026049777679) (lf 1008908582051905594) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698602707) (lf 136347495432232) (lf 14698602707) (lf 14698602707)) (node (lf 7986896979) (lf 1099000917913403462) (lf 7986896979) (lf 7986896979))) (node (node (lf 10805715085) (lf 3309941) (lf 8560262136579375169606) (lf 10805715085)) (node (lf 65424633258023) (lf 1116971880478474256) (lf 65424633258023) (lf 65424633258023)) (node (lf 136904298930391) (lf 9150422829054728552500) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775456473) (lf 7305739390291907379208) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3959660571) (lf 13086752792) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026797) (lf 927841584031383576) (lf 35738222026797) (lf 35738222026797)) (node (lf 942181) (lf 9150548944137946316878) (lf 942181) (lf 942181)) (node (lf 1056891) (lf 8560172032700990390284) (lf 1056891) (lf 1056891))) (node (node (lf 2214830105) (lf 102265520603180) (lf 2214830105) (lf 2214830105)) (node (lf 5973270597) (lf 9297969746852769595420) (lf 5973270597) (lf 5973270597)) (node (lf 1925227) (lf 1004410478975811604) (lf 1925227) (lf 1925227)) (node (lf 3522833) (lf 103366441533496) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 286739) (lf 3227943) (lf 115461874925636) (lf 286739)) (node (lf 1466531) (lf 837765199141748782) (lf 1466531) (lf 1466531)) (node (lf 15772377291) (lf 8043744272225569259548) (lf 15772377291) (lf 15772377291)) (node (lf 13429788191944845590572) (lf 13288333382) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476787339) (lf 3195219) (lf 8707755016679445807160) (lf 11476787339)) (node (lf 102816619602099) (lf 963883583041880142) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443449493) (lf 98960341893164) (lf 16443449493) (lf 16443449493)) (node (lf 13724936101522781798452) (lf 6124949611188743929864) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 9298167898639304491024) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605853) (lf 981884780365217846) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615707) (lf 7748524298456525225992) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280084) (lf 837759151358033948) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021045) (lf 1117005965339246616) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315726437) (lf 9298240000213807661152) (lf 7315726437) (lf 7315726437)) (node (lf 2056383) (lf 8707709960891962720276) (lf 2056383) (lf 2056383)))) (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 129756465823826) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 837768497676632116) (lf 57728185999399) (lf 57728185999399)) (node (lf 1062970471896088716) (lf 117653515894824) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194287) (lf 1004400584578973734) (lf 16175194287) (lf 16175194287))) (node (node (lf 702640716170477700) (lf 3318163) (lf 7748524327043827548220) (lf 702640716170477700)) (node (lf 64324987412501) (lf 1135026965952036954) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003847) (lf 117653516058668) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443547829) (lf 8559955857719852957704) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147925125) (lf 878301992559493136) (lf 12147925125) (lf 12147925125)) (node (lf 136901614297269) (lf 100059182333976) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101304989) (lf 8265069188806141919290) (lf 15101304989) (lf 15101304989)) (node (lf 68727329366109) (lf 81373255860236) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414157133615939732) (lf 13086588968) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11806492703664705601592) (lf 810733698323644444) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274535) (lf 1004411577682149384) (lf 7047274535) (lf 7047274535)) (node (lf 8657969217) (lf 115459861659686) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4765048839) (lf 3522875) (lf 8707691956389057855526) (lf 4765048839)) (node (lf 1053944578863022218) (lf 1008913531129298998) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101190289) (lf 1116992771199516712) (lf 15101190289) (lf 15101190289)) (node (lf 16175194345) (lf 909834883244310596) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187857) (lf 3260781) (lf 8117459212916736180292) (lf 1187857)) (node (lf 134702859493557) (lf 1116971880478343184) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510288983) (lf 1135030259721961516) (lf 6510288983) (lf 6510288983)) (node (lf 66528306077785) (lf 6936723444023752441864) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 31337759285257) (lf 10939072536) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393259) (lf 136347495268376) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 1080983764853276736) (lf 1827023) (lf 1827023)) (node (lf 141304224653501) (lf 129751768203276) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1319067) (lf 123156241842216) (lf 1319067) (lf 1319067)) (node (lf 1613957) (lf 981870486713892892) (lf 1613957) (lf 1613957)) (node (lf 66528037642281) (lf 1004403881369075724) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 129753781469226) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2751602697) (lf 3227975) (lf 8560181056392919564330) (lf 2751602697)) (node (lf 11745452175) (lf 1116999922454822970) (lf 11745452175) (lf 11745452175)) (node (lf 8929206034056095482002) (lf 1008923970718318632) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 990902975072010314) (lf 16577896691) (lf 16577896691))) (node (node (lf 1319057) (lf 3424633) (lf 8707908146763358076998) (lf 1319057)) (node (lf 101717107957911) (lf 1080943082922672144) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 1008905279020466228) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283609) (lf 8707691939896383438856) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 6107389979) (lf 119859854393368) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504349) (lf 1116992771199516696) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 9150566958536455831630) (lf 1892581) (lf 1892581)) (node (lf 1007735) (lf 8560262104693537964044) (lf 1007735) (lf 1007735))) (node (node (lf 2214797329) (lf 113262784528428) (lf 2214797329) (lf 2214797329)) (node (lf 5973270537) (lf 7600896313666168111132) (lf 5973270537) (lf 5973270537)) (node (lf 16040960235) (lf 972858889748545556) (lf 16040960235) (lf 16040960235)) (node (lf 3326229) (lf 115461069619256) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204357) (lf 3457321) (lf 129755526299716) (lf 1204357)) (node (lf 56628540153895) (lf 927848737299611694) (lf 56628540153895) (lf 56628540153895)) (node (lf 1810635) (lf 8855419025868775440412) (lf 1810635) (lf 1810635)) (node (lf 139104396091621) (lf 14093639762) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7453250302387237781643) (lf 3342675) (lf 8707809059874974351416) (lf 7453250302387237781643)) (node (lf 133603213615283) (lf 1117005970372755534) (lf 133603213615283) (lf 133603213615283)) (node (lf 16443285653) (lf 1135006070465789996) (lf 16443285653) (lf 16443285653)) (node (lf 136905641320629) (lf 7231754255613330292744) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 29139004497941) (lf 107214597963811) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136297) (lf 819740897712504856) (lf 66524279136297) (lf 66524279136297)) (node (lf 1567320846287716380) (lf 1135007169977516086) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980599019) (lf 8707754990291166740488) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230805) (lf 927831143905607708) (lf 121506572230805) (lf 121506572230805)) (node (lf 138551150198964) (lf 1117010363385823256) (lf 138551150198964) (lf 138551150198964)) (node (lf 7315693637) (lf 1004379691844468744) (lf 7315693637) (lf 7315693637)) (node (lf 1958111) (lf 7748524305053594992660) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409392645) (lf 3391797) (lf 134154915053656) (lf 1409392645)) (node (lf 1333122668064743432) (lf 927848737702264884) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 12322920488879339946054) (lf 136347495268392) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040911023) (lf 1044926379995160614) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301723147) (lf 3473761) (lf 7748542341442337062972) (lf 5301723147)) (node (lf 64325524299797) (lf 1117015865977405536) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215052822) (lf 136347495432236) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147447) (lf 97865662087176) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 927831143100301328) (lf 3691192343) (lf 3691192343)) (node (lf 16644513974) (lf 119852807553048) (lf 16644513974) (lf 16644513974)) (node (lf 2072797) (lf 9298167921729048674362) (lf 2072797) (lf 2072797)) (node (lf 114852675792889672658419804) (lf 91268860657676) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270363) (lf 107214463729704) (lf 270363) (lf 270363)) (node (lf 1597507) (lf 963856087935942684) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 972852292678778888) (lf 15638257863) (lf 15638257863)) (node (lf 17249050849) (lf 129753513033766) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 7969885243834116915238) (lf 13355786375)) (node (lf 59926403964941) (lf 1135014320695902262) (lf 59926403964941) (lf 59926403964941)) (node (lf 1974417) (lf 1080966172666970152) (lf 1974417) (lf 1974417)) (node (lf 1974509) (lf 1004421477313478724) (lf 1974509) (lf 1974509))) (node (node (lf 1224996691971784712) (lf 3408241) (lf 8560262135479863541828) (lf 1224996691971784712)) (node (lf 1098981675520925874) (lf 8043483056850111528976) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 5973401625) (lf 8265123225404600696878) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445950943320) (lf 6789167505832317108232) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 48932092846089) (lf 95668450738200) (lf 48932092846089) (lf 48932092846089)) (node (lf 138001260044443) (lf 927840484519739416) (lf 138001260044443) (lf 138001260044443)) (node (lf 106390194929471084095537184) (lf 1117015860944044096) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139104664395965) (lf 7305676342096147333132) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269911) (lf 136350381572136) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 1134992876326191132) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 945832893937762316) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260685) (lf 107764085456946) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79174032212100) (lf 3539273) (lf 9002839868166017318962) (lf 79174032212100)) (node (lf 131403384971431) (lf 113262784528448) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564352149) (lf 1008926169741606952) (lf 14564352149) (lf 14564352149)) (node (lf 16577880275) (lf 990907373118521426) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 3539321) (lf 8707908158857985982556) (lf 5570207763)) (node (lf 100617327796375) (lf 9150395787665754980368) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 8265069185507607035956) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641107641) (lf 7969840191345168711688) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14698127515) (lf 136350381572120) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 1116994970222805016) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 9298167932724164952142) (lf 1876131) (lf 1876131)) (node (lf 974959) (lf 93468420816916) (lf 974959) (lf 974959))) (node (node (lf 6509830161) (lf 119859854393388) (lf 6509830161) (lf 6509830161)) (node (lf 7046995977) (lf 9297996768450533867548) (lf 7046995977) (lf 7046995977)) (node (lf 16040943787) (lf 1062930883168428052) (lf 16040943787) (lf 16040943787)) (node (lf 3490073) (lf 129754720993336) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 118760544075846) (lf 1204359)) (node (lf 100617059360903) (lf 1008913530592428078) (lf 100617059360903) (lf 100617059360903)) (node (lf 1810629) (lf 9298167905236374257692) (lf 1810629) (lf 1810629)) (node (lf 1957999) (lf 14967079004) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 3490135) (lf 9003002001051137835064) (lf 9887580933094851559428)) (node (lf 8929061900174174208146) (lf 1080981571400237142) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1098997070428668052) (lf 1116992771199516716) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16980582645) (lf 8559919828922833928200) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182836931262867980292) (lf 878287698908119056) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023605) (lf 963856087935844376) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810651) (lf 8265123229802647207990) (lf 1810651) (lf 1810651)) (node (lf 16846315707) (lf 8560262102494514708488) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682645) (lf 981891931620196380) (lf 121506840682645) (lf 121506840682645)) (node (lf 532543) (lf 1117012562409111576) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 9127583752) (lf 15638241477) (lf 15638241477)) (node (lf 8658067577) (lf 8707854076080038838292) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000343173) (lf 3408183) (lf 129757942218856) (lf 10000343173)) (node (lf 90068884532266470469812234) (lf 1080971125033140276) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040714443) (lf 1008905279020367912) (lf 16040714443) (lf 16040714443)) (node (lf 70926084186217) (lf 1004421476105519154) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731956871) (lf 3162467) (lf 8117540273311982485564) (lf 9731956871)) (node (lf 11363716799950966136852) (lf 1135039060579942512) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 135804250415255) (lf 1135020364117164076) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130775) (lf 108860778528776) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 981891930814890000) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 138546786926616) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 1008919572671742016) (lf 1826911) (lf 1826911)) (node (lf 114852675792886373586534460) (lf 103363488743436) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 221207) (lf 107214866432040) (lf 221207) (lf 221207)) (node (lf 680003) (lf 1116978477548240924) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 1062972116733624328) (lf 16577781959) (lf 16577781959)) (node (lf 3162371) (lf 103365502009386) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 8707908129171172032550) (lf 13355901063)) (node (lf 11068532865973856059404) (lf 963872585778118714) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12470512453668972421186) (lf 117653516058664) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2105585) (lf 1004413780866187334) (lf 2105585) (lf 2105585))) (node (node (lf 1187983) (lf 3506545) (lf 9003056050843736145988) (lf 1187983)) (node (lf 1098981675520925844) (lf 810727101253877776) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 66526963769369) (lf 8855256909476329340980) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955257345633878072) (lf 8560054936911655288840) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054252196339615170568) (lf 107214597963800) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224227824150619963546) (lf 1080962874132037656) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101272225) (lf 1135043453861691456) (lf 15101272225) (lf 15101272225)) (node (lf 9445872513900345000124) (lf 8560136003903971360780) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237135) (lf 98966985670700) (lf 1237135) (lf 1237135)) (node (lf 963883583311200390) (lf 8043591149838238384156) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131957033582820) (lf 1062926485121916940) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408145) (lf 120958225186866) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9664798852) (lf 3260747) (lf 7969876246530466807864) (lf 9664798852)) (node (lf 1966254) (lf 123156241842240) (lf 1966254) (lf 1966254)) (node (lf 16443400389) (lf 1080987063388209192) (lf 16443400389) (lf 16443400389)) (node (lf 16309182643) (lf 1004423677678944344) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 3391869) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 1008885487811166224) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 8855446060660679245876) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136904835801273) (lf 9002857859474782650376) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14698373275) (lf 107212853018652) (lf 14698373275) (lf 14698373275)) (node (lf 35738221912093) (lf 119852807749656) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892515) (lf 8855446079352376918102) (lf 1892515) (lf 1892515)) (node (lf 2105595) (lf 108861583835156) (lf 2105595) (lf 2105595))) (node (node (lf 15100813457) (lf 136350381572140) (lf 15100813457) (lf 15100813457)) (node (lf 1477237858288304136) (lf 1008892084880932892) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 9224444023324234301610) (lf 14966669354) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490077) (lf 111063291478076) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90119) (lf 3522847) (lf 129754989428796) (lf 90119)) (node (lf 417827) (lf 878300895061114926) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 8043708243428550230044) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314408036) (lf 13154115652) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9597722763) (lf 3490127) (lf 7969885253729721565240) (lf 9597722763)) (node (lf 32439284441139) (lf 136352529055808) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832836757) (lf 1135043453861691432) (lf 14832836757) (lf 14832836757)) (node (lf 13724936103172250681444) (lf 1062977062656868447) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013756563) (lf 3359103) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813353) (lf 8265123208911926280208) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810525) (lf 9298276004821570879540) (lf 1810525) (lf 1810525)) (node (lf 9445854497302006923448) (lf 8707745983091911983112) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 51131384569877) (lf 878300893853155356) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 963883575726948376) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990819) (lf 9298167939321234718810) (lf 1990819) (lf 1990819)) (node (lf 2056439) (lf 134150351650836) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597579) (lf 3440943) (lf 120959835799626) (lf 1597579)) (node (lf 1035927981061849222) (lf 1135002774548742190) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1941645) (lf 102258474057768) (lf 1941645) (lf 1941645)) (node (lf 16175194347) (lf 15839518828) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720901) (lf 3244381) (lf 8560172059089269456956) (lf 86321394720901)) (node (lf 64325255864371) (lf 1080983770423492698) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254355) (lf 1116994970222805036) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980549861) (lf 7305577260705321746440) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516339626117) (lf 878297594512916496) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524816023593) (lf 1134992876326060056) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053766813) (lf 1116994970222854202) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 9003001974662858768392) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730837) (lf 1134996726765027356) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564855) (lf 1117024657037197336) (lf 1564855) (lf 1564855)) (node (lf 7449944167) (lf 1004403881100640264) (lf 7449944167) (lf 7449944167)) (node (lf 8658034785) (lf 103365233573926) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 7748461264554416341030) (lf 1006706695)) (node (lf 837765199679471754) (lf 927848737836482614) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1974479) (lf 927841584031383592) (lf 1974479) (lf 1974479)) (node (lf 1657395039200723048) (lf 1062972119954849848) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11745222791) (lf 3309929) (lf 7453376426261984362564) (lf 11745222791)) (node (lf 134702859460787) (lf 810727101253746704) (lf 134702859460787) (lf 134702859460787)) (node (lf 9076798002144061472918) (lf 1135026961187029036) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781943) (lf 127552476479496) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 1116999919636250640) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399648923) (lf 117653515894808) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843423) (lf 1080981565829988416) (lf 1843423) (lf 1843423)) (node (lf 139105067049149) (lf 118756651761676) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 778263) (lf 117660831105064) (lf 778263) (lf 778263)) (node (lf 1613893) (lf 85766202294300) (lf 1613893) (lf 1613893)) (node (lf 62129454243881) (lf 765688908842614796) (lf 62129454243881) (lf 62129454243881)) (node (lf 3285391) (lf 118758665027626) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2751537159) (lf 3342661) (lf 8707709972986590625834) (lf 2751537159)) (node (lf 11142328850567594852366) (lf 1008913531397734458) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309215443) (lf 138546787123240) (lf 16309215443) (lf 16309215443)) (node (lf 7986896947) (lf 945866978798223434) (lf 7986896947) (lf 7986896947))) (node (node (lf 10805715085) (lf 3342709) (lf 8560280150977884684358) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 810727101253910544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950553) (lf 9297996781644673400884) (lf 16711950553) (lf 16711950553)) (node (lf 136905775456441) (lf 7969822176946659196936) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107144219) (lf 113262784528408) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 963870381587218456) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 9298122896727891165262) (lf 876647) (lf 876647)) (node (lf 1056887) (lf 7969885229540465754124) (lf 1056887) (lf 1056887))) (node (node (lf 2214830097) (lf 10939269164) (lf 2214830097) (lf 2214830097)) (node (lf 7047012421) (lf 819740898383806492) (lf 7047012421) (lf 7047012421)) (node (lf 7315742795) (lf 891794096455729172) (lf 7315742795) (lf 7315742795)) (node (lf 3178773) (lf 107764488110136) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 118760409858116) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 95668450885678) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 8265105201110486532124) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314358828) (lf 14966898758) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11476885643) (lf 3227987) (lf 9002902921859335503928) (lf 11476885643)) (node (lf 100617462112403) (lf 1008919577168183374) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443482309) (lf 1008905279020367916) (lf 16443482309) (lf 16443482309)) (node (lf 13724936103172250566708) (lf 6272523563778688778248) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 15944596496403) (lf 3506559) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953558553) (lf 85764591550488) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057693) (lf 1008906378532094006) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615675) (lf 7969885227341442498568) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280076) (lf 878304192388087836) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 1135020364117164056) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852597349) (lf 1826879) (lf 7852597349) (lf 7852597349)) (node (lf 2023663) (lf 7305793440084505690132) (lf 2023663) (lf 2023663)))) (node (node (node (lf 872488965) (lf 3309875) (lf 120960775323736) (lf 872488965)) (node (lf 57727112241161) (lf 878304193998700596) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 119852807585832) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 882796792805621798) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 3375457) (lf 7969885255928744820796) (lf 1171471)) (node (lf 33538930286613) (lf 1080987066810892384) (lf 33538930286613) (lf 33538930286613)) (node (lf 47834326425623) (lf 119852807749676) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298276040563618513076) (lf 8707529810309797806088) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 810733704834072708) (lf 837759150552727568) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416630964) (lf 4295295000) (lf 12416630964) (lf 12416630964)) (node (lf 16980386013) (lf 8265105217603160948794) (lf 16980386013) (lf 16980386013)) (node (lf 68727329366077) (lf 7969660049559096819724) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414157133615939724) (lf 95668450738216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788228421268288241696) (lf 837755296490520604) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 909801897895477256) (lf 6912794663) (lf 6912794663)) (node (lf 8657838145) (lf 118758396592166) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 8560136018197622521894) (lf 9597689991)) (node (lf 8633913991695749628042) (lf 1080971125167358006) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16174932113) (lf 1135007169977434152) (lf 16174932113) (lf 16174932113)) (node (lf 1974511) (lf 1004413780731969604) (lf 1974511) (lf 1974511))) (node (node (lf 10035172900632860393480) (lf 3342701) (lf 8560181070686570725444) (lf 10035172900632860393480)) (node (lf 134702591025301) (lf 1134986279256260624) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769431) (lf 1117024657037197356) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077753) (lf 7969741112153366380552) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48929945329673) (lf 13086556184) (lf 48929945329673) (lf 48929945329673)) (node (lf 102816351084699) (lf 138546786959384) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 1117012562409111616) (lf 1843297) (lf 1843297)) (node (lf 141304224522429) (lf 134149814779916) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319063) (lf 123158389325864) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 1008892084880769052) (lf 1630279) (lf 1630279)) (node (lf 7584161833) (lf 846753702135431180) (lf 7584161833) (lf 7584161833)) (node (lf 3178761) (lf 134151828045866) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2751668233) (lf 3375433) (lf 7748461271151486107698) (lf 2751668233)) (node (lf 16040452267) (lf 1135009371618508858) (lf 16040452267) (lf 16040452267)) (node (lf 14832836819) (lf 1080981565829988392) (lf 14832836819) (lf 14832836819)) (node (lf 16846332147) (lf 1044946171204460618) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 3449251) (lf 9003056051943247773766) (lf 1204243)) (node (lf 135802102669491) (lf 6715425569931664982032) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626206978123) (lf 1080962874132135988) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956283577) (lf 9002839845076273135624) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361555) (lf 123156241842200) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860085) (lf 1135007169977434136) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 9298140911126400680014) (lf 1925349) (lf 1925349)) (node (lf 1007727) (lf 8707854071681992327180) (lf 1007727) (lf 1007727))) (node (node (lf 4362346521) (lf 117658683621420) (lf 4362346521) (lf 4362346521)) (node (lf 7047012361) (lf 8264979100320919928860) (lf 7047012361) (lf 7047012361)) (node (lf 16846266603) (lf 1004421474092253204) (lf 16846266603) (lf 16846266603)) (node (lf 3375385) (lf 118759604551736) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 134153572876356) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 963865988708352046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1941707) (lf 9150566931048665137180) (lf 1941707) (lf 1941707)) (node (lf 16980517101) (lf 14966997074) (lf 16980517101) (lf 16980517101))) (node (node (lf 1155085) (lf 3359063) (lf 9002956965054864048184) (lf 1155085)) (node (lf 6863008549520194945170) (lf 1135020368882270286) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098999269854691524) (lf 100059853537324) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16980549875) (lf 7305541231908302716936) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182728842672787832836) (lf 123158389325859) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136281) (lf 837755296490422296) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305051) (lf 8043708257722201391158) (lf 15101305051) (lf 15101305051)) (node (lf 16980599003) (lf 9002902895471056437256) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386186381) (lf 927848736091652124) (lf 103914386186381) (lf 103914386186381)) (node (lf 1135011022429913244) (lf 1135024762163740696) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7852564549) (lf 666607518017028104) (lf 7852564549) (lf 7852564549)) (node (lf 1958079) (lf 8560181044298291658772) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 127558113624156) (lf 4630618117)) (node (lf 1400875) (lf 963877534721294388) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339945998) (lf 138546786959400) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040714415) (lf 1062940778773078054) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723143) (lf 3490145) (lf 8707773033276978577468) (lf 5301723143)) (node (lf 11363464596172608782356) (lf 1135030264486920288) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 119311441748167) (lf 138546787123244) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 101164197019656) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838675991) (lf 927848735286345744) (lf 5838675991) (lf 5838675991)) (node (lf 16644513972) (lf 123151745089560) (lf 16644513972) (lf 16644513972)) (node (lf 1810589) (lf 9298276008120105762874) (lf 1810589) (lf 1810589)) (node (lf 114852675792889672658419772) (lf 93467883945996) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270359) (lf 100066497314856) (lf 270359) (lf 270359)) (node (lf 565315) (lf 981870486713860124) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 1004421473286946824) (lf 15638257831) (lf 15638257831)) (node (lf 17249018097) (lf 134151559610406) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208351879) (lf 3473729) (lf 8560181054193896308774) (lf 11208351879)) (node (lf 59927477723149) (lf 102265520652346) (lf 59927477723149) (lf 59927477723149)) (node (lf 16175079569) (lf 1116994970222805032) (lf 16175079569) (lf 16175079569)) (node (lf 17248952553) (lf 990899676537126980) (lf 17248952553) (lf 17248952553))) (node (node (lf 1224996691971768328) (lf 3441009) (lf 8707836088069808390212) (lf 1224996691971768328)) (node (lf 9002857885867424759956) (lf 8264843985735028801552) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882073) (lf 819754092523339828) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950812216) (lf 7231889363602151653384) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84626873552489231146975240) (lf 107214061027352) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 7010609527555859234970) (lf 963869282075574296) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450695200) (lf 1135030259721961536) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139104127525053) (lf 8560054939110678544396) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1269903) (lf 138549404860456) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 6715425576528734748700) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803301) (lf 1004421473555382284) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293453) (lf 108863597101106) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79174032212100) (lf 3162443) (lf 7231970454783723536440) (lf 79174032212100)) (node (lf 8781505959233624260750) (lf 117658683621440) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832787653) (lf 1080983764853276712) (lf 14832787653) (lf 14832787653)) (node (lf 16577880243) (lf 1062964968028889170) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570256915) (lf 3187075) (lf 9003056064037875679324) (lf 5570256915)) (node (lf 135801968418983) (lf 819734301314039824) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 9150512901047276126260) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956185305) (lf 8117414143935113560072) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12550627475) (lf 136352529055768) (lf 12550627475) (lf 12550627475)) (node (lf 35738221977645) (lf 1135009369000722456) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925351) (lf 8265123247394833252438) (lf 1925351) (lf 1925351)) (node (lf 974943) (lf 97866467393556) (lf 974943) (lf 974943))) (node (node (lf 6510092321) (lf 123156241842220) (lf 6510092321) (lf 6510092321)) (node (lf 7047159817) (lf 927827290380304412) (lf 7047159817) (lf 7047159817)) (node (lf 16846250187) (lf 12819152934) (lf 16846250187) (lf 16846250187)) (node (lf 3375389) (lf 134152767569976) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3440941) (lf 127556637229126) (lf 1335431)) (node (lf 127005875364007) (lf 1080959579020197934) (lf 127005875364007) (lf 127005875364007)) (node (lf 1941701) (lf 9298239962830412316700) (lf 1941701) (lf 1941701)) (node (lf 7584211023) (lf 15570821224) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652990688889487364) (lf 3359067) (lf 8707908139066776682552) (lf 9887652990688889487364)) (node (lf 8929061901273685835922) (lf 1117010368419266646) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098999269451923604) (lf 102258876825644) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 139104933028021) (lf 8707493781512778776584) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10182836931263069331460) (lf 89619861667856) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339638497305) (lf 981870486713761816) (lf 31339638497305) (lf 31339638497305)) (node (lf 16980353243) (lf 8855446061760190873654) (lf 16980353243) (lf 16980353243)) (node (lf 16846250203) (lf 8707836055084459556872) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638221) (lf 1008895937198424092) (lf 103914654638221) (lf 103914654638221)) (node (lf 516155) (lf 1135026961187029016) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 14966390792) (lf 16443613413) (lf 16443613413)) (node (lf 8658067569) (lf 8707908119275567382548) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 134155988795496) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 1135014320561684532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 1080962874132037672) (lf 16040714439) (lf 16040714439)) (node (lf 13577380161132323242088) (lf 1099000916571226162) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745239183) (lf 3228003) (lf 8560262131081817030716) (lf 11745239183)) (node (lf 103916265447603) (lf 1135043458626453624) (lf 103916265447603) (lf 103916265447603)) (node (lf 118211661586583) (lf 1008923970718318636) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 111059801817096) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 1008895936393117712) (lf 14429642899) (lf 14429642899)) (node (lf 67623924949035) (lf 98959536521240) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 1080977167783411776) (lf 794719) (lf 794719)) (node (lf 139105067245805) (lf 107761535320076) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 221199) (lf 10939269160) (lf 221199) (lf 221199)) (node (lf 1614019) (lf 1134992876326158364) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 1099000913752653832) (lf 16577781927) (lf 16577781927)) (node (lf 3187075) (lf 107763548586026) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 7231970447087142141994) (lf 13356032135)) (node (lf 1433647) (lf 963877535123947578) (lf 1433647) (lf 1433647)) (node (lf 12470404365078690807826) (lf 119852807749672) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1990771) (lf 1004418178912763974) (lf 1990771) (lf 1990771))) (node (node (lf 88520417976457) (lf 3539313) (lf 9003074065242245660740) (lf 88520417976457)) (node (lf 1499191) (lf 819734300642836496) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 9150404814656219037748) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554793) (lf 7305712368694143107080) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84628054252200188107210760) (lf 102265520603160) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9224227823600260169882) (lf 1116991671687872536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9445746397716005191840) (lf 8043744299713359953998) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9445872513899808129212) (lf 8707709956493916209164) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1826967) (lf 107214463729708) (lf 1826967) (lf 1826967)) (node (lf 1035941177349128326) (lf 8264952078723155656732) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355080093924) (lf 9932890132) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440913) (lf 127555295051826) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1138699) (lf 3293515) (lf 8117450199120411656248) (lf 1138699)) (node (lf 16107552912) (lf 123158389325888) (lf 16107552912) (lf 16107552912)) (node (lf 14161584277) (lf 1117015860944044072) (lf 14161584277) (lf 14161584277)) (node (lf 9224480056519836713138) (lf 1062968266563772504) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 7896134284241535614992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 9150593965840568942644) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445854497302812360920) (lf 7305793433487435923464) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8043618171440365453450) (lf 89620667007004) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311917) (lf 123151745286168) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990891) (lf 9150593984532266614870) (lf 1990891) (lf 1990891)) (node (lf 2105591) (lf 118757188632596) (lf 2105591) (lf 2105591))) (node (node (lf 123156108116112) (lf 136352529055788) (lf 123156108116112) (lf 123156108116112)) (node (lf 1663051) (lf 1080949679992602652) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 14966734898) (lf 1941613) (lf 1941613)) (node (lf 3522845) (lf 115461338054716) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p31416 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10e62a2843888070eec20144078776101a200c3bb0801118e1de84628aab14fc2aa45518a7e15422a9c53f0aa5475610591d4a39b07dc8e651c5874a4712894c549225146d610491b4a35f0e948d751a78152469a8c5c1f52315458e3d79162a2ff19f48bf513d876e44f289dc20d227545861cf9160a233149c88c4277875209da221c54d0885091e10582468497082c12542498416092227ec54909f910461e18410a21b083488642fb874e0bea17fc3a705fd0c061d3830086bf0e941af4359874a0d621abc3a506ad089e1048226844708241114229841208a2126c20b0499443e105910e852f083414b429b841a0a6a236c3c508d90886104822087c30f041f044c98a961322263c54b098d13162a584c485f30e9c17c42fd874e0bf214fc20d053d0a661068298853b083414e424f8416093a1efc3c107bd0f6e1e083da87bb0f041ee44c18a961302261c54b0985157e2a3855e8a0b152428245018a92140227fc54909fd140e2a4850287c70f041f150e58416439289bc54b226d06ce10681b2a28b0e9c8a2460f8412183a8edc59b0d5d47660ad91d791661fc647787f0902723bc409489d9172227241fc8ef107d4756136808d0495474e3f588e48c2b184430a858887c7017c2e083e2a3a3083438c8713053d031e06380c30059473e2bd80210449473629f87af0aa9472e0f48367239305940c651c783d622ec0c687ff90ba1ffa8dcc1f72371471638c83588ab314fc2ac51c38b6e177a8e0c6290c4e16228dfc8b311db23bc4764eab9d5646fc5978311165946fe194831718893aae1958315064e2d8a751cef91d3a060c7564e9b9d463a6c0c381891d113a6e75581831d353a8e7518e93030a3bda5bacb2516ea0dc45a651bd84e6193413e4c4d8efe1e1c3ac4b6d989a2db28ddc3c5077e1272653cca718022fcc1b28bd2a37314fc3d78555236345948884ca7a36232d41b38ca69a27010403e435b874a0d6a40cc84f103131366898325061e3132689cc650626344a5b6cb6d16760c345c151b78032008403951b580a6089a8d9c5bf0b761e6a144c207051146c61b8837d1a4d46be38c835aa35b17a41028253229d46ae4e18967064a29d2891c2090b6e088a411d123104546a60588268a34f07e41c7853b23450d761d2835ca34b0e9438c835ca34705cc0d750e58bf6024c12650d58406012410d46318c6a18c42c450cba1ca43541f790ca847b095411e50e587ea0fa4872443d887a1042885c8910fa1337e88591a3234a335c1948cdea34b0c3c18b8cf0a347442c5af8b5106222d4a8d0c7870efa1c1a8cfc037079316541e4423d8b2a17a41db8205010200dc11e4865915a21923f5c8ad0fd5467632c864d0f35466e195868aa3330edc0c2913d22b2219c3f6c84f0fd944562e09114a32f16642db9172a32b1e343c48787043e0c040ee8276a327142459a51918c420e8c0588266a31f23f447f88d487631e841ce81f706fe0ec28c6c7a3075d462e29f87ab0aad462641687e6a30f45cc3d8879aa30b1b9c37c879aa307053c08d5181810a08ea416c8f7105945fe085846c85cf0e841735163873a458a8bec3c100b2032c1f1517b9212208a8bcc8b122ef23fc3fc51758c8e448c44051738e2a1c4c2c442258412089288ac209222945c62cd86f30bb545be0df80d2a2db1c5c293875ea2d7059c27951698c42191a8b3c53f03ee458c2ab916590b222de45c88b6a2c707dc1d951618e2205b41a0515f874a1c84313879aa2bb15241d287230f35456e34e875c836719f4085829a836306c40e681b2a29f15ac8a7860ca2b30ab4079811ca2af097c8aac0cd04fd1c2638c879a8e0b1c243bf8704a2a71ecc3ac51518e5a18328a7c8c911ee22f28a6c72d0d19452e2f38608a2930edc1e451478bd2095430448cb815a06440cc81e2902f21843e3c8e91195037e0cf80df01591efe3e388e30d1908f611e88170f7e217c1e451458d92051417e514381d601da8a0c01b002644fe0718074a27b165c01c83c8a27719ec391829ca27303d408e51378d920514262513583d6072c2aa8801121222ba899c3bd0cc203d423147e991a21fa2898c6df0dd61e6a897c1370d66057c896c6db22571fd445c88f2a2531c5c280407d811602b203dc07d002201ea893c6e50dee1e6a307c5b705e2016c113460b8c1e158c30551258bce183207ec12f004603ec07280ac81f703f407d81e2a21320b447b88e08ec7153431b84428ec31d843be87629023083416491088f9b1f3440848f991f2205a891c90911a521de47b887690d31efc43451218bd2179c7e1489191ee205a435c7c711211f0e3e1886a91f323dc464480b91f2202a80bc59b0b3a405a43fc65b0bb91f2e3e5887e901323dc404511f916a1f8646d87e0a23b04fc0a1802ca237050409e802ca2331c5c0ba8500a22f02c406a511580be089a889c845121223ea888c39d0761443e046826d049d443616080ff0535442e885910d06460c2c5b1510da216344c1848b82a2170c74182831b16d9442607f86730535441e0e781d5035d44163c28783032a06740f1510383a2075c0d74f0f87ce0fd41f88f0ea2030a8c881910520110a8e88082b105463f8a882c2a71fa5440e7f291019fee0aac7e850ff86360c744bb50fda1fa43fc0178f2ca1ff3a8487ec031006a3a2a87dc1f7075d) (ReplayFast.packedGroup 6 0x4a763ff818ea5371ff44255299908e2092911c60324454a5e02080ac8ff3143c3fc5295873e21143e4834102620a1417e529388ca44da93ec7d910cd48ae01e9182a4430df467f51fb8fe247b642a83b29a0f1c5c9154d03909e059c38681cb095213c267fd111031e33c63fe885899cb02cc0694be3912e22bc2ac4af595ea115457a845317c531060b28c409047208c3224c9382de05c40164be399fe2f8c0fb8cf097c72f8c67f4c4186ea49f25f1caf51a061eac91091ed17c607e40548c4119e2324c8fd8d0711be468c42d8ce506ca486a8f6caf51a061eac6208cf1192647ec1be88df10b6486a5afc13502bd2bd65af845115e9200e3f0880299ef234c3224af59a062bd43d68cf095eb2bd467b81f319e133de57a8b5f088a33dc0598d030c3e31048d2c5cf00da47b28adc17323492d7e1418af519fe07d46788c410f5e456c3f088b50ab2136c5af529182de048c0d6528f8ab2475c0b0528d892a10b28cbc77f0f0e1d7a467c7d9119d341e283853b232e0dfc683528b8d821e6a21bc625086d19de33b879aa5131894133528790b222dc2ac5285806e028228cc7170a321d7a91dc38124754a0e459887107f54a0628787a10aad49fe0b2927d8e1e0d0a93dc5f1049149e63d19277a2221cec93ac8e310a549ce4619271913212d2937c06b01a949b63ec8806a4d707dc8cb5203a4061912934c1f500d6136c933c55923ae057a932c0ab025206aa924c7ad2491498e3f887dea4c3447c2ac525f875e4976900815ea4b7446c17f5259817210e292bc50f242949560f4850f232d494e3918504a42b07ac04c918b242a22d40df87e101a5494626683d10d6e04ec25a524f816610e41f78646a49b02c4925d111243e034a924d227248f481432247ff8ffe2412922c16d0e220d0a921c06d22994906125835ea47f108424c51e1a3c2155a91ec5b7044948ee3d19110a47305d4281523788ca13f291ac61f086d48ce03680d4a46317041f0522f82e60e52916c1670a1a13ce38684f2a457102c281521583d6485290cd219086d488e3cf9223231548a6205864982fa1c8c28146438c921da4321522783d24892911c8b1116a238c46c9222a44b1eb488852238e761dbc322522198820d84678922119fe1ebc0fb911110b21f8c9118af5244a456e036915aa44b0a0c911ccf106c231049108cff08aa33c41b081f718821ebc888885711b2340c8fdc44923f548862298451088a2bd46818cf700da07cc3d680b32222035490fc7e310b148762a584652231456e06a80b322b5486e3d79110a4330ffc21652178c321a9c3ac5215a316484e8bc818ea32f1ebc8cb52118fc20352907c7ab0c3e480c323520d8b36177a905c8d90c8d48260b2818ea3fb1ebc8fe52078c3e0f4421c520590b6237a901d1f50ab148063fa8858a3ff0f441fd5183a30601da8fec32510b947ee67b91f98b9e187c32351f78aae47d645b88dca2a3454406a51f391021f6a8f8c0eb00f547be3128268a36b16dc8da51ed81aa454432351eb90d6218a8f4c70d09e1479e8c7873aa3cb18ec14151e38aaa478639d91df91c622c28eed11f01a9465e8cb9110a35302a40d55199875e465e42c88b70aad206640c8806a31b1f244575183809e01440f15181801e20128b5c5990bb5459e8b7818ea2b7111c67b5159839623128a8c7e511bd236e38688daa29b02cc06a51358a1e1552897c1371d55213642688baa22f21141a050fb821619f414e40fd808203f2465c041119510f61e1843c9d5714fc89a4b6d89ae44ba488c0312305243e2c9914c921b164c8a8490b873a459a484c3a3235123fe7558b6c91fb08248cb48f7873a46321e4c3b7079123be01c919891d317ac8c048db8a8245aa06fc03b01bd22e601c9158915b1ec48ad43b3873a0eca133c3a304cd08fe102823e8477081411d440987761022451c1f3222d155e29f855685d30e8417442198406086210bc203042d086e101821a84d30e8c134440587761012145c207051521761ce90fa875f0e741d743ad873a0eb21d5c39d075511861de846087a70ee41e9445d877a117222fc3bd08bd13ce2a084f2886f151421b480190ba200242dc85d10b5213642e884c9087217442147e590ba1f920e5c8b903951ff645c87fc910f22e4443484f9172228a3f1c8b90fc51fd645c87f48fb3213c3ec4831909e20c2007c8ad001d1f5e45687d6912722b444948d991b62362442c8db110921ce46d88729053236c414482191b6208240ac8db102920de4778836913323bc44c487191de21c2471c8ff11f9228647f88a0908f23fc423483591fe20d240ec8ff1039230648488c08f9324243e4489f9212227a44bc909112d22064848880908b2424422483b921220ea468c8d111c522a646888a8914f23a4453487b91d221ea3e9c8e90fa522f647b88bc8f7b23dc3de488b91ee222a3bdc9110ef5241e485877a918b243c3bd48c3921a1dea460c9070ef515ae460856a917f22fc2b548bd917a15aa403c8c50ad52016461856a839720140e548039006072a400c80703951f2640081ca801f1f2400747c58f8a003a3e0c7c1001d1ef63de800e8ff307ac29f8557116223fc3fc8165031a23f43878739115e242442282ad06830e7c1a04343873e0d0a278c54109e112ce2a184b28963150c25844b58a8612d221ac5450869)) (q (ReplayFast.packedGroup 6 0x16a627686610b1e0eec70f887d0f96234443588050d0e117423185a70b5216ac394872b027249ca3e2c3bb274a03e43e24e339c124ea471143e38a96153471983e31cc14ed601e93b380a601e29d8c5ad0b564ebe2a5854d1bf60f8c7074b9d9af236142688b9ca75b152c2a4937aa75703fc14e53a987e238629d3c5f10c352f765ee8de0a74b13b49ab4bdd9c3a388c24a848117ba37f47098e090bd616449d1c0372292217c43b93a2859319cc07f82c905394e8e70f8e1697bb120424a80971c46074c0ed85491c12387470b8e130b2200dc8a484ed0106217c433886311161f6445493571bfe19cc07f82c9053a0d140d78e050312028428a838517b94e8612a932924fa0f229cfc03b227d303636a88ed1185301e2768c0707a230323e2c86b0f894e768df86daa3b304dc0f884d10f4247642aa539b80921ef29ccc54b0a9a4de23dfc7bf10c54cbe19c932e921b095448653978afe11b29afd35f10cd17ee2a4854d095f024c2fd8410895b19cc14e4431895e12b4219843122b102de00d80ac816b02d405b87bca72b195430d53238a8e152499153938a9615248bf53918a9615242a683db07ba15dc00d8410a71f0d141c9538d8d561d728e9c11b173f474c3464b1f963e4e345cc850f173d4e36285850d17494e2e09581aca51302e4944538983d64e1e9c18556a70b482c1d95383a3ea191a9c0c0e90505482e9058856a6ff07dc3d7870d0a120dec98c9275a4ea1ce29bec4d309b231b29bdc10108d945fe1e2917ea6f301541ee45338f6a14cc97b53778d6604dc3d48329076621543f8889911da057c9bac4b507de1b6a9b9c72302fa0d725b8c38106ea2dc293bc7a30e1a49da9a2c595268948c602f9230a5d30e348d74b1f963e4ba459053718f6e1c1a384c7b30e1146260798663055a046c8c4828aa6df1a2c36585dea6db09ac1124e1f8106387a9b5ceb5055a3a829b4c56908c54d9e2da83dea6cb15fc126482f912620ba9b1c71709f94d86041809e9017020c2f384048f83202c3e0535f8fda046a354c7870efe1aa43ad535d8d924baa9add1eb22914d663d483af230323d436b42138406084c10a918099ff07a467f535781f219ac2315355a66a23129a9c369191923d642d88f49a6734cc69a850b17e9233646888cca6a30a2c4188806a69f07bc1d9534d90b60eca9a5c7a907654d261c08ca88fd31fa408e534789da118a3f4c7e910c64522304c5e90c114d168a488170c1101c6024814d00e14c6e32d85d8a2871b3c3455123802a00748a1490d8bd2243270fc4ed080d382e23987069bef014c95b42299bee448c70f82291c164c6c1f78d9aa6871bc42ec534181fe0a7a99fc0e3256d4cf6895815aa6771e143c9931d8d4a1c0261cd31d18714ce62468706a247448c6fb53378bd6101299ac5450172072a114c3a70752170402f8228a2470e9c1d49122a66702142f58406a6630dd464f467d821619f414f532f8e4e0e62996c3a5075249ea8cdc66301e64cb4144882f105a1fac470919b02354cb618983150236474c345532b919e0282994c08101414c9e5ed8bd906d22f92992c5b507c14c8e5ad8b5996b214245b0532191a21a2a98fc6630d154c7698e830d06262d4a98ecb2b061e30ea98dc3a70752014c11052f389ae4bca98cc37b11ed4c5e1cf870f11814c563d6924b83e6492a33bc67b0ced1cee387873aa6271a5c3538630a6231acc26986d4886f02e421b530f815207e40d748858166226c44b8885115e10e43b492f4a61b07c4985c15b0fe222cc2ac530982fa1c8c28053078f621a7438152ab8f424aaa982c1f100d64a3a981c52d26031ee497b52ffa43e0eca97ec1650e1e0d0297dc6c706014be63d085090aad4bde0fd855e99cb07d467252f583ea1562174c6b702760ba293fc389047249fa979c1370d6612ca978d11b005a0a3c17e52ef8c3e1912909c1eb02ce142c9098554a5db0c5c09a86b505d135fe2e58c7c972335fc5d184d3172135fe26a84df1afd331e66584df16912f365e68cc70a162f525e6c5090a1e2f325cac4db17291cf6301873ca5d70514264526783e2499a974c509164d4b9e0f8815e972b13642668b94a5cb1acc36b4105821204140f143fb8b9e0fea971c46509814b8609581a8a5bf06bc8d1817104994b763d381f109ba499a698c70f0e1a34c296dc173071606a296cc1ef06f61e8c18d83aea5af0e940b981e2a5ab05cc1ae52d382ea103428152d180d62d7a967c7ab0c061c34284873aa59b0d9411c9244a5930d0c9649110a5970d0c964c84710a5486e04585f10495456e1c7915a903707dc90d425d84720d9412e881b104245ec42b82670ed2444267bc173235d178e4608cf68bc317842b685e2a2cf079c3f187fd22cd4a06940911fa23e034a401c80301a505260fa853f01aa1f6c3f087c9116a05242ac52c7807602b2962c4650989463629f84d1026e46342ac52c380920862960c06b02bd4afe2fc824ca57b04540f2818ca57707ac94052b98e1a1cea94dd29b03194ade01e8074a56b221445a52b382de048c0d552b1826e072a957c28722c14ab60a284c6a55715548ef8738a5530f3402252a788da127a8f0c7a123c14a968ef8556a5470f141e184fea53308e48c8929906854a860e180d4a53f103c0bd8502a4e300740974883a4e2220a8f9d1f301a9) (ReplayFast.packedGroup 6 0x1ea492f546597020c8c6ac546386562e02a30c05b044d517e59c8c63061e312aa2ecfe71d6e0fd47f9525f83de497aa2dc2ad1ee950e60449438901b1e9c40654598a461d62a2bc17d06bd515602f8224a86b016ca1a512d8d6a44b4968536ba6d63b2aa29ccef286633f2a28cf1d1e1e3c02784cf171e560f9c784544f80ba12ec1f0544d868e0a723fdc8370ff551260f884dd0d6a04d43d39448a83b31f4a0e8c62a89714742328496a893156445987f1107e23b49f8815b055a1b5aa23c06f1d6d51163ce86850dad510e35a813522b1510637a85a2a87f07bc26d941ca87b1e9c0f884dd0ab102de00880b6a8770c6c614542f9fce50bc75b5439832e02b2a0cc041283150de26d9266a86b0bc41135431a86250d475d83e51d7950d61f683f3201550ce0fb941ca823004ca0854319d86403c1f4901ca3ff0f448ff84b5112e21baa17c3e91fd150b6238935ca8570d2c126542383de508aa14c6b7284f0f4425a542583ee1364a0e542389ba5072a10c0ff0535507e07d812ea1a30fbc1fa90d090bb47348b2885ca83b1ebc943885ca837139c22c5419834604bc01180aca73b0414236480d89b24e742ac47d38fa62032a0bc05526cd505626d8b28a37f46fc2ac541391da235a31fc8b511b218fa13ac2750c7132a6a09837b06c632a2a09cc9f06de32da613cc29186e0da46135411803601d2a07c1f903515036633837318a1502e02a83dea81332141bf8c62a80f198c079828aa80b319c1c48bb0a80703cc1445401986e2eac1c08c28877b006c12540f7877a03da3e2c2070f89466e159919aa51f07c4947518d83e2463221ec5f30879450e2c79142a7d7136c9f54bdd8b262f729ffc039229101c61158070a6ef134c9bb530589b64c1239ec79f0e794b460f692d0a49b07cc92647f986de1fe29f1c5b127c54f0e28593c2a58f03849634be3899e2f8a72ec59f1cb91c261d28708a7fb00dc8a4533587464cd2932c53724c9485e29a9216a4af0e2492b53f584aa4fd24b5c6c912d54fee1be9226a5fb0dd497e52d38a4a4b4a91dc1e92475341e2918d06a33f0edc8cf48e9840a23a242ec7af10b94c0e2739302a233152488c53f9872a0e6c9fbc17306bd4fd604085e904754ab636492aca387166c37891c2a7e716c42d9879aa6db16dc9b653ef8a424fba9f8c6b505cd4fbe23293ed82ea14029f5c06f06264b9a9f4c57b0ae617629f3c05d07b94f960ea81cf03554f8e2f685990b114f862dc83dea7bf01640f153dd9efe0aa47ed53db865a088a9ecc5ad042d415e1fa83e920ad4f5e33b829ca5d707bc0ad496ba5d6051423984c692d325a44b58588958307a40f981ef15814b9626792e4a7ab229c44753d3850e0aea927c61f0166216442b87e3110e236492780d48c5f18bc2c4522183d61ebc910490b8f5e242a9e8c6030f3e19129e7c0b30c3e10e29e6c08b04994f2e3c087890eb14f263d886fea78f1c64146838d06b6075417c53c58d4a1c129e1c16727714f060f5818ca77f07d497c53b983d6063a972c7a725c949ce42d91628513198c1444be38f4e07c45f192f29cfb0ab46ff4c07a75e074c0ed85c524e64ee423e93bf2782375c73980a1021a123c0d585c5014239f40c2854b0a9215342098c071cd54f061f593aea77f10849dc534781ea4d1a9dec88b08c11dce27887730f914eee338846ca77349cc48693aea76f19cc3575273a4e64ea62448e08a74737140c28e1ca6d3167c9abc5f11cb94d4670e81871c0944fe01d8053227d49ce1f393aea4c313b49b48e1e9d03179c0064e79804600540564e5f871e1d7272ec7530c3500fe01f93b29c671a741cd47cf90121f3a6c8c65504fd363e0d185aa9af312946bc4d89884e3712554c2eb053124361f583e71ca9205e18d86cd82b648041d7460d9552307a07bc0f90cd64d42050c0f7082e02846f042c988261262050ce2701ee17ec7118dfd082a38740508e0908fe385c1648e190c1a1254715460d8b1a1b34330890d119a2f72164ce230bf637f420a8e1d0142122c70440a18bd20954040858d076e00dc40b8e2b07e2386423a8e17233e08f442f886710c20ce444587d90f8e0b24050860d1bfe14349ab4bdd8e5a1a1a40bc3b7121a205c8cf4b9d804604ba554cd890a163632395c0ff025d03de07b8de11c46124424393a91c111ca69cc8e0e8b570b2c1cd45a98be2093229ec1f70f5e0ecc8b291cc87c7026465c40f79bc22f7470e80f70e520f8c245847f1c461e0c3c886ff0a7a11fc2d484ed07ee0fac6d993991cbd16a62a3854b0a922e7229ec53d0a9236447418e7309da2aa46c785a887c738745ee80f70e5211fc711848b0e56163c3668e730cc2388c2d583e30b5a38ca2d5c5ab1c6700346c7c5e7083e3a02395c5470a9615247418e7909da13642698d768e53388c394848b1cd51ca61fb83eb1b624e6472e40f79c3a38cc70480f71c26388c2c88475274503de71980f708ea385a07bce1317ba03dc7154569816607d409cd26101a903de2b48e1d1c66382401b8e230b22452442f888b09da118c07b845d027203bc43b80830806218c45488d110ce1f64265853d0e5200f493986870d161cac150812f0302027428980b303ea15644578d8f0f9149ce2a3854b0d9613a2394ce091c460fd46cf400d89da0eec70f887d0f9621ac402800d08c5))) (q (q (ReplayFast.packedGroup 6 0x4e0a905c7ad2416489a691cd2306e232c2a89c16519fd342618b8d08a97b52f4274533d862e4cf2652d5232a251b663d486d907652fc66528bd106ca2fc2aaed4950b964e0aaadc5cb0c8d55663c785b929a2546aaabc1f7289b07bc4b74797a89a1e5aaaac1670a164f0234cc7890f1e1a62aa9c7ad07655136a2694fb865253eaa54c3910f121e04a5451f5a92647d432155519a3e0c3c5d0554fa50e458aaa6c3e91ed1552e09582dcaa931eac901516583ee328e3d7855922ca206a5f7cca317de0d945e755478f021e3caa2c69f0e01550e34f8702a9eb136c5a646418f5a19049029224994b0df41b38ca499470df41b38ca2a35f4714a7a91aeaa831eb43224d3789b2331a69ad52303de07a45904c4198820da41c08bee988334d41b38c1c88d311a42744c218e1a059c28684f0909b4aec4268c408f2f1e5c4bb4bf398420da41c08bf2984330841b38d36a37f1e9c26791bf25c954fe9f881bd06811b6647a86d8aa7b137c968518d82ce4632a9dd0fb26b908660268218aa7304ac0d855378256537a89ac79d09ba44d28ffc06b0b961acc09b91fe8d9b135c36655358a861acc8ac5113a2263102a99c1cf0abd54c61b6836f18052fee2848bfaa10b07dc2ac4eef9dde0fa48425507851a541c1ad512b809a44aaa97c101092d3d9e7b383ef1ed9520e0d7848703515136a7d831112b9421e843909907ce41f23cbca87061e29423cac7970f2a1e3c18081e3289a1e5c3ca810329052ace55984db12e954b63d483aeaa572ff469183751aad3f867c282ad1fc154a63d387a91aa5549e05e8060a0ab012c0249054aa4b11a4262552383ee07ac0f88b18aa4354841f883f71de1548685383f31df1547e85f90a307ea3bd2a8ed2ad17215196a328ceeaa3716e41ed551983fa157aa8bc0bd028201826a8cc030a1635425cad01d1d860fbc8184b91972a2e4236ed4cf0db943fea8b90ff15ea0ca44ac551794662a1c1918964aa2b0d8c1bc837b17e9544e5bf81e517f91b3609b86ccaa235444a898ab4aa231364a885513899a2a7aa88c4d31535439e2e58f2321b3439c1f490d8aa1f022404381e2a8a301641ef44b58d660f44a2884b4aa1b17d41254c7198fe1334638550b811e078aa84c28d25d2541e0ea82fcaa0b116c9845503878a0efc24b550187ea3a62a7fc51d09f923de19488f6a227444c39d54fd82620c02755c50b02ce3aaa473d4130db11f363e688e68d331a6433f54fb92ca0c5c52254f98a0e127a8ebd1d70aa54ad61e892b50ab14dd62d885dca56b4ad492c525f803e0f7a8efc11506f2477a47bc1370d66137c0f787a9070223dc92f8855113223b49ba51df83ca0ebc42a88590fe21ff48ef533d826a1ad499e54f786362bd2a54c6ab29512f165e28bc106ce322a5e2c37906c62f12a78c69729e1089617e82fb02820892a7ac179049553c63c4878129e153ce3d081150a1e5362a78c61729df14d43ac54ed86524b643429180a9d7119c262512983aa44a2a74c4e52559539e020812ea9cb17b430d54e382e60e2c146835aa9c302a4a6fc53703615376104820d05f5536e3c487810a6a1d72a6cc1e50aaa22cc45887f122ee477e8ef815aa5374bf41ba8165253518be319862ea9af2f441c08cd0a9ab215441b82baa9a70e1c5e348eb91d6525a366c1ef0d99278e1e283c113e24d744f146cd822a0de436654d1898a13040a183dea99f0f141e084c0a99b25444a98588a99727f44ff858893f327dc4fc8588a99344dc19754c7855a3f6aa62d01f07d2404a475c6b3112e23ac36d50e18b96174461946dda23a131a36cc6dd0ece1b62863cf0b21c20fd486354c38a46140a8bcd1790aa553061c7875aa7d7023412546b7826a4faa09dc0b902761ada3ffc70d02ce1ce43ff818ca8470dfc19488f691070ca4a1146b787a21adc44154b9a97213a2829d05720a552fe09a84db0f42499aa5ec471099152ee1c08bcea97311949ae4f9f8f021e3c2718f9e8a4f149c91c533da67a1b5aa5bc345049152d63d38558a9670a348a254b1828a0c028e3d1c70aad52be0f881ed15c54ee63d38c82a2f345e49dc54ad839a1402441c883087152ae26d84df1b152176287838110b952a629c875ca94f14ac250463f83e218faa52c10d093d528e09a9266a92f137c09b9496a9430a34974549f851a4ba4a4ec1d50601526e09a93f0a41307ac1b89208a9330ddca1951998f5e4662a4bc3d10d6612d2a4ac7ab0ab1524e3d58550a917172ca4554918a56157aa28c1c30871432e8659450a91f0e0c5ff5011a06e0fd4808548d87ea0fbc805548b89b218faa44c0fb028d521e35a83170db518fe3d5863f0ab11ab635685a2a86f1ebca1b54858d5a0f2c2d15483820e078aa40c7ab286d51fe18d830f191151f623284e8a25716bc1e94f5782be44ac36b4f55828a0bfa747ce8f1eaa0fbc7ab547b8fe24b427b8c3991df510d61ff84349ed73dc474f83ef1ed551e626d92f4a1db3ca486d83e921d9486645b88870aa2156428381b9243151de083944ca8eb07a4a39c38111ed3e7e35086fe914322844294f999f320fbc7cf54418dfa510294ec167253a4ae2a38c6fd0bc151be08a815682c30d1416c415d82c206dc0ae51df837a063239ec50f2576477c39e47f98f421fe2a36c537085951ae1a28398a8d313a423784c8a8cf) (ReplayFast.packedGroup 6 0x2292affc1cf098557f62f384069033081440c519983ee4662afdc3a70d7e1e6aafcc4df225957d626f94868b83017c2e054c587221d822eac5d70baa1622835c6bd0e0141a6834906b07de3b5aa46d5f5291a5312afbcadd00d62caa2e0c5c107bd57d67638ebb07ce3af2af9c06f00da2b1aaf8c6c5098d4afe1a692beabdf15dc2b785deabdb19dc14c467987a2302a33ac6790cea1e6aaf5c5b7044d19be337866d0f3557a60f383890132063aaf3c71906bd57960f9837f222148ce0f99232a3df02e48f74e4587025552721ce451c86078aaf1c7af2a9d4bd642c88b725e957862e588f509be1dd436d55df8f5a553e0fb954eabbb1aec35c858887670ecc0e188550fe24b0230ac7b70c2a1ae43488700a5ff07cc97f55db8d7a138c37f52ffa5fe0352960c1ed258148069009552a90301bca4055d98f564bd2aebc7b10eb157563ba8646aba70ca48b155d19e5a0ab479c545ba8b63ee2a07c1f9281e1d5c0d555cf8d7a131aae6c127015606c2ae5c3db2a3657262de879aa11f4fcc2ec400d8cc20032777ceef211d12d626984b4ab8f172c61f55c5841209da473c5cb11ce23d2ae1c4512b83114c14153bb89424eec24c555b80b20f729a9c1f322214c462e5862126a64c4247ac7a52ab512d630f87a50b96191c46b88dd1132221c25a43ad91ea0eb292fc57d24bd56fe30f9546ab7b1acc2699426ab77187c08f54138ada15dc30d5353a826191a645cc8b26a63252adcc05500ed49d61bd87a324ea4b62adbc5ef0c3556d629c8760ab6707c4a4a555d8f4a5572ad8c6ab0ec14b2634e93c8a48f1ea40fb916309b24a1a412c5d70baa45ca1a1c36504721eb4310834304ce06e40df92c8868720948bd884710a20d0c0da9224980f301c711411f8f5a491c1d64119823e000c08c53898f564e229a1c5b126852ebe1b48baeaa570c941868b6898a32ec4633837518a13106620952aab5f1eac3d08d5a9a97355c2868d4aab5b360c6c6850d183556ae2e7864280e300c403842758bea09d2a94c7a52a51526e18b949aa4b3189492c45278e2e149a7aac6c91ea951562e09454a5a71c7c9694cf7871e33da218c5450861340e2a08d02aabf18dc315827ca7c3557ca4a443f887e4f82ab8c64b2ae156a626484e8ab4f3cdc80355a58b6216742ee55a39e7e09547df4f37ab46095c1298f36ab4753ac79e46398b6218e2ad0c15f2b3f48041d5559d83aa140234cc0eb0d31229e4538860ab373cd41288fa0ab33121c16d5597830a0474005809c8437013410d46998c9e1a62a0ed41d206556561938ba2ab23536c808557faafe3b12abec4d11a8d53be687831316fd23a66888313170120662f5881911d147de3d591f70c894d36ac895528b771eb40f7934d11bd09d62dd8274a9b7410ca6d95648d331a64a77557780de2e02ab4ce9d045a3a32188cc29186a0c44612505d98522ca41948c349da74174794822d1da54176118822b20b9559e776908307ea427aa8ccff51d9208ac7da54eb84aa095c7de54db84aa5602821d0431d1550767e382551e8d410e12a8eb2a02355f476446998d324042691cee1208608bc83c46999a461e3cab886992ad21e043ab95192ace5074a54cfa52ad550763c795710d32107c2f690cb078210fca8d93e1283a186400f805d29d618c2691c6990f02348c29595189a471e3cab886992ad252a4691541d8b7210fc31c4d238d3255c4a0e94db2aee329c2e8903109b22fbe5f78d22aaef1e3cab3949f06695586a90951ea9b7536ca0e95712ace55caa6dc41f0d3255daa0ec41f06061a64ab885ff0c3a55dca0e956129b65654a458c35177a0df4632559598c6562e5dd837d18655076a90941caaef1d5c3a99576a83b1874a0e556198c22ee41be8c308d331a64808c7890f02404234cc4530d31551eac892249eb33a441fa8f588d330e441b095710d32551cab384cb0bfe55847d2861d2b123294ac554db83ee536aac4cc8318c60ca459c55618bfe55c426595670d320e441b0861d1f4a5076a0e956118c207a45dc5561a866536e0f58bb0a71b01bc0af501188464e3234cc6990d56536a34cd5710bda03a43ab8753057e0b2c30c827d0c6a18dc34c841f20225582a0ed58b28391a661e093e107b6007c25b86990b11561e74b83e71d395586ac48ec4a0235584808948d2b0d564e1fa83e921dd4dde0f7937691d7172c3d288eaab234814aa05337810a4cdaac7cbf1196556367df82511e7d562eac595491771562eaa4924918c156267658ebb1d163a844778eb4ab0f40fc8098f8311de3f7aac2ce8b2b07094475955819e9608bc79a557fa06e08bc7d84fb39f660cd2814d029045e3eaaabecfb5045e40f218ac327062a325aabdc2dd1f670bac16d4fa59f4a3b1c758822d1d6d3e967d2823104563eca7d2cfa5045e3fcaabcc5950b2240f2abbc2cb09413ea68098fa9045e3aeaabac6610d1955ce75c9005045e3e9a8bcc1eb22f155c62d895138b321772a0ac3672a254e1ea0a8c30a6fb1eac9c34c71a6fa31c2ab7cc7d2372318aab6c335057e52c2824d049213208bc773556baad6136426d8b3aaad72cdc26f8c7eaad31a7c9e4556784e609f2ab2cfcb045e3e825b2c31116c9558e7bf814d1fdd558679f83e91e81348e6918bfca9df1e243c086ab29dd34d69358b42994b34d4652555f8f56)) (q (ReplayFast.packedGroup 6 0x13c427988870ef65b744008a45086229e2522c3c1078a4d74522813512c95b8eb6d8a7f2dc3111453a53bf87860f1438793beadb75b7c3fc8a870f3a5ab42978a1107460f0c1e2853f03d6143cb6d8555115e22dc4629317277d5b7e2978a110c421894541844714e95b6e26e89648ff35b74b6d8a7f0f421fe453d955d2d8629e42978a1107463aac09b8964adbb14bc50880b1017224cc897c44914e91fe6b618a792db629fc28787a10a5e28441d183bf07820f0c1e292530a3a296427e92a302ca1e240eb844314ea02e43fc86a5092e2594265912e8ff329643fc8a32adb70604b6cc4e70a525af2b5cd6b12d7226a2b6bd6a714f514be2978573077e15ec1e0827901d61774a4656d5877e0f0c054853b08595b4e26e84d1152a5b0c5465267826e134493356d192da494c4b056cf8f56059c08a968aad9b0f041e28135026e5b2e52696c9a6ba2a6a39dc6030e755b1eb638ab50f562ae2b63c7a50f4e2ac2b62cabd152e2afc4bc91ff15415b0e27196aead834044abf87332ae5462e2c28573077e0f1424c918b092d5afe30d842cad735ae455b56bd80560efc00c83c50932125c352812ead77262c9ae8998ad73142c55656b789a2252ab5ac3c3078a4d8ab59c61f2a911ffe5528a6706ea1ffab58d6b10a1a143c55256b1934214244ce56af8d7a533ab56c3c1078a1ad43598a4526ba29e2b55c12b093d5aa6b4c8a7aad4b14dc4c9569f84ae3392aaec4db12c914be297925180420efc00c83c10cb601dca46518b82561aba4e0c51b2d31222654387e589b25572297c52f1381139635e84e5299d14beb508a75150624cc2978a8b2d3e4944ae18a7e8a5f0f0c1e2852f2d4a29ea297d1b712665a7c54196a114ea187c059918b14fe14bc91a88890fca03540f689648a5f2a0c2b9857b078a14bc2ee85cf1e46540e2768f1aa31707d43d580d50fc21f8c45a88dd2bb2462c32384cb0a0e1734543869d2a055a9e1e183c52d4b1c5c29184fcad471494b4c56a18c6e5a829dfca590e1a494c53d5251816607d406a87e1116a462c9df92bb0a0e29ecb4c8992910b0f4492884cd11095a861e083c30196110ab4fc93312ca01a44e0569d87820f0c3158442ad370efc1e1842cad3305d495150cd87de43323b1c0cb0ec554ee146964689631384a9d443587a2509c25885590eea116c45784ff110210d2b38d05d2ce105860b082dcad2f0cb4a5942a985523e1c1558f7685530aa415a8fe2ad2b30f426d8b2aad27136c59f569189be13645ad511386ea444ab47c1f103ee2e02b46c4b7093d5a2e0f5850b238d5a2624f917f05ad5a1e28781eb23c15a160488410ad070c6c1848c44ad0317b42f7879aacff137409a831725cd59f61918c3aacf71afc98356798f621c1ab38cb29186230a45d58c35186e137442e557d970255f46a94cdd99ba59c4187830919dd549635e9524acef1e3c3c08706aaf355e480a858d202559d6348869b0b1159ce81886cf206959c65ae8305170159be1d480c30122078a66eccdd16d60c6c688566d8d7a1312417c82f051559ae331828aacd33d2c0c28f8288630e8c2189258accf07ac2858556a5074a0ca4a43fba92a22cc43883faa96b07d4a5a5665acca2b6c0378ac4accb01b40358b28a9631b24a58553b8a561ed42af55318bae5772a82c65b0bc104663f5811889675414259529d8a1a4a72a8ad53b22892d7e1878b5ea64f4c9ca8a953117d5598e2bc85710bbd4a2e2a5928aacc319dc14f565f866e451206bc347053d034606881b901ad57563d2885510ae23b446c95d50db559761d081351001596e0ea835aacb31e8c0b3850d19fd4c560599314a3e707cc05991f3279d595e1488336a5970d9c913816525950ef6a09916a86df088c110857707790ae61b782b8acab14eca62550b848e0234a8556538d3e1c12b28c4db0ab147ee0ae81ef23f5593e57a8a35292e28daa44d48903c549f693e809cac9b095c79d50f98b2a16442cb90f8a8c70c9ca31564b974e0c946ac45db8aee15bc2ed55c584165712b24d2ad28aa3d52b23c6bf05f9568ead190148f831f0410b56458752590e13e845504f5590621d9416ac7f0c3c5a5563d874a0e9c1608296a41b1bc4906563b83de07cc565413b8c4a04ea467c8cf265145c632d9170aa7f15e42ee48338b32194c30d430b8cc2118a15cc30b050e1c3c342953f10660ae2a9fc83b108a54fab1cd45501961702b1bc50f03d64aaaa48c4e7292158d635e84c0ac671a843498588ac630ea431a879aac5f0b1c8a2562d8b6a0f6ab15c46509fd0f8e1f18b02aaa305f4391835a88d755446a9440d8e3611ac2c4840d09f911ae23586c129a153fe20694feabf30c5cafc562999e20eba929c17d24a51c6e38d871f0b11589e2cb93fcac4b16cc3608588ac47061443e96219152144a237c46f1d09102644988e4810b15142a080850bd61022b0fc5430a7e34bc65f83731b0158761599142ac035834b00960eac371edc35e86feac331ee4aed560b8a8a1504b05561788f63752b0ac1a5252d584e12f827eac2319842a0854308b94f562a085430cc2583c9ea845cac1f150429f960ea3d715042a1866123d60f22b07c72d0a2147ae8f5845cac1b15142a085e70801582e0418402ac130614b0293d50a25581e0c28512ac0b15042a180f508bd580e201960190ee) (ReplayFast.packedGroup 6 0x14b45508a9b0866155c51b81b506f649aa219ca9b0b0a15cc2c0857b086508f6282823d0eaa3f62219c433153d1dce29b853513511d5611e85290a6e5adc4d0455782561a948dd44ab8b0a15cc2c0857b095314a454d843389ba25a211ec5290a0a141c26583c3078a08f42198a9b153207ac929851f14be2a8438792fd0f420dd494d8845021a23ec8dd86810e7110ce11e84cd0a3a2a9211ec505047a141c21984ab15362a440da8755088e2ac40f496a1143a0e8c0b387ad222212a40588449128112ae2828507036a12ac4f8926a8957141421981b509a2544425589672d42255a255c4d10a0e132c2558557150e259c3b980c112311dce1e083c308861e3c98383031215155e283926a895315041e083c510b221440e58773095242b2255c0b10f5e0e740f581670a8212ac3e488af2ccd12ae25484ab1fa910ce282823d0a0e14d421981b50996340c55083810f5e07ac0b391c70aae043445891bb11c61a043fd4d0389a249ac543c38112f110ce1e08a9b156e06d41ce81e907022a1c7c58d0308663fea7c5c85924751d562c285730b0215ec3aa4a8787820f0c1e290ab094a42d24f8c37d13e1141626583c107860f149ae94cf09865abc35887870f1e04c40ea81dd0a0a110c3cb8a8705ce210441d88511f1625dc5558a951f8a26940f28167266a289429794750a6a2afa7e2c4cb2d5e0f041e284c30786533c0ea87870a0a2aac4bb86b102622a1c1738841116e3f142988ab49f8b07c429c92f9157d3e2e1e083c526ba132cb5787971f8a13747c5853712953e2e26584dd07820f1426181dd0786533c3c7844312ce07543c3850512da1ac40988a8705ce20ec428884103d6059c99a8f8b12ad3f1629484cb299e1ac41e083c526ba5abc261879702622a1c173883b10a221040ee83c30f1e110c0ea87870a0a25c45528a910a6e26840f281671f164cd450e4f8ba69614ba543c4cb07820f14b57935d12ba294426e8529149929e6a96875586fa27e211ec4cb077e0f1454382a1047a5abc80d8a790eaa127253cc5850ae60efc1e286af093908f654382a1099616142b9823d0d9629e48dd87550d5d29e654382a1203508f654382a10056006453c823c85770f0c1e291cb031a297c9298a98831b07a40b3818c847b2a1c11e84cb23761a043aa82ba8ff71c343d1873885770c0c15083610a0e06d44ce8757057614b454187fb12f2134455b4a8392da1344552499d87860f149298521072d1fee28384eb26fe1c3415d92750a5a25c215dc99d135225e4556811502ce0aec3fd92bc933b2a0c386899d12da0454a6a947495071e8c93a87391296241442d94748eaf16142b985810af625a454c8aa10e1a49d211eca870542132c2c2802b0a6e2a0c14d823d153e59ec1cd423d8b0a0a84015829d068a0ce41508f8b077e0f048058fc11e8208f4810875707353e2e1df83c5094a40347a28fc5047a108c8164a83950616042bd8f8b0ae616144b44f8b950e0a8426585850ae6406c8dd86810eaa1abc26a8f8aa03700ac00c8a789f172a1c15085070996161401583c3078a3e2c14d829d2cf6494c5508a990e1a49d40da4f8b950e3e2c7ecc53713313e2e150802b0032060408a812f1f160c7c4e34a87950e069c7ec901b0b0215ec2b9858512d2136c2948a9aa0372a1c0d3901b05960b1426596af07820f149ae87971fa1406e0158019025d3f6600c8a83058a1caa7eac3c1078a406a3b9c89f0a861294255877295070f0454184a51fad2a1e54384cb23752a2e04c8cfe950f16142b98755150e1abc26596af146e13544ac4a87858e0efc7ea83e507823f5a541c3c51fb129fe0ed879a94f716142b985350d5d29e60d3812e94eb19541414a598d7e0bea522c87710be4ff2519c17306ad284607591b693d342bc1f390be93271f4443b8e1e92cb241c07591b7120d24ce1df83c50a5a125a483c573077e15ec1e0887f21950be614682fb05f21e1cb2d4903845e3eba444c4930859211eb508a2490031e1c3be87028ff31ec4aa147358f56576430f9382894f13b499942198b5e0862218ca5526ba2a820dac1b515165b5c2978a110ff229d405c8625094e29fc39a899303d6557429f843107460f041e281670a16154c457888124b21f241e8813114f211542648a830d7a22223fcc44908611cd6218912f036a2a2c297873509e6296239ac52f142202e431281b51516129c53f843108aa5b5454185ff0f5627a411c882304cd13ce01385810496456a253c453086314bc9288280836b06d4ae18a7f0862264c28385092d5106d621889930a6e06d42ff95c314fe1e842978a112d36025c25387f91265129e21880a9132506d6ae18a7f0f4210c44c993bf0a5e28441d196df09e65a6453d850910025ab454396c314f2211c39a8903116e213c2ab8551036a129c27848478a5e28441d193bf2b8629fcb6f84f30862264cb4c8a7b0a122004b568a872d8629e41df83c50d02127c086812b12ca28cc0f891d905624782400c7a10a7e0efc1e288c5118222dc47d85510e6a132c34084968ff302c40fa911f0aad13ceb528431a77e14bc50883a30ff22a1cb56879d2dbe5b6c53f843109e6241c423927f13d113ce2a296e0886310c40f2896488635b8c9df83c5078629649298a7b0a1a059c3fc8a870f3a5ab42978a1107465b7c2a088c5109e)))) (q (q (q (ReplayFast.packedGroup 6 0x5a61df83c5131603c60958537093d019633286830dad011e41f823d03e20a841df83c1078a011c0ad8135131604ac7c883e91f29011e11e81f10f4214fc1da83bf078a0434018849f0a0e155445788bb008e03c408e87e7105a05a41d0816d02d6099448a80650f79099635a949b2cd61b5a0b4c3b507860f149298521131e244c4c5816927364bb2023c89f0a0e00c411e83c3078a47a41d092530a42263c2a8898b262e1b6ca4d965d25da09942d380f3008e08bc10b811d0fd6203a1d0c23d077e0f041e28a4b290e0fbc1fa90c885af135c3b983c3078a0b5c0b38165155a494c53842d7847a25e40f88abf0f4e135c2838555116623b441f87f105ce0a841df83c1078a0b5c086810f23761374251935d14aa0c5ca4d967f2bea17241d0866307de0fd434690c9277a238226ec54f09d10b5e11e81f10f4e141c2aa88b122ee22cc3f8843102b605649e08303062e018c1b08a55120e121c16b828d14060dc453844d792f210c455f81f105ce153c11e83bf07820f1424b849f021a50f445987f102b60c5c52a935d09d110c61e083c5026e04d421842e785ce2afc4bc868109ae23cc1d0832b13b1135e45b943c87431e9c11e83c1078a1b5c97286b508610b9e34083a109ae1374299852f1022260411e83c3078a0e0442e850f05ce0ca4385870d09fa25b2408c3c3078a26941c0850f05ce1c2c38684fd155514ce1d084d709ba1e84340854f047a0f0c1e2853309fa5ae40da9523239a22cc45888bb11da238c42d8811134a2aac1c087fa902308f4408894b0aa20ca436b4811870251cc3fd832912d914ce2a7853325465ae4340870b05ce27c44c047ff8d661ad44f1475787820f144e3935d137115461e083c50d661ad4b5d45338f121c2c3c387a10a7e0f041e183c502c607540eb84c908861544287894b134a26144cc899703e20e8c09b86b30a6515461e08787078a0754264870b0d0208f417381b5239a0e04459894b134a2664476832925c9137634084dd0f42153c29f823d07820f0c1e2850f2d62252c4d29253254613f40f8898f02c607540eb87870e161e241cf84430992265c4cc81370d6614cc4c2852f28460ca48c045338c4a4d5226ec1b5047a0f0c1e281f706fe473495588b111761c2c38688e310b613f4299896c89af08f4242896487431a0429b96990742142426b8aab12da06d41bf888287431e8411e84dd0aa25a643d088b11176238c42d83a103e206d4299c37f28461fec55543a1ad3225b438683a10e7113763d0823d0b0a15cc2c0857b299a27fc0f885551176216cae981b489af5a6428489f489a70ca40da43a186fe06d2173c23d2c6e4aac0f8894a847b00ac1df801907820f0c1e284cb047a134c9ae94cf09865abc3bf8787039e157c27e849709320434173812f0d560b3cb5c87971fe10b9e1e284cb047a0efc26984992d5e04ac8c584cb09a65abc1e083c526ba08f42c2802b077e0a6c24b8cf70d02337c26b84cb07820f1426984c3039e08f4a67877f0abe1e3c1e181dd088633c43c384fd02621ac4b57935d074225dc5288aab15ea29b40f8816d050e0b9c420883d266a20d451293d306c614ba1d0c4d709960f041e284d30986073c11e94cf0efe157c3c783c303ba110c67885450f0e13f409886b126ba13743d3895d12da25644b083a10e220a1c9f8883d107e20d446193d30c4a0d8c297895689af132c1e083c509a6130c0e7823d299e1dfc2af81312d5e4d742c2802b0ae616041df857b003225c455a8a4d062e125c24c8681021a204426b8ab70d5604bc51d8cf714ce0a1c9f8883d106a4f4c1b589f889af08f41e283bf0996134c1e084c3039e533c3bf855f12e25abc55a849726ba1264408810d0d020f0c3c384fd03aa16142b987270f3a462cb5c86af13420b440f2835b0ffd134e11e84cb0eae134c54d84d70a664c048c544d7847a132c3ab84d3036a16042bd85730b0a25a401583bf00320f144cc849709325af40978a9f0d560b3c168832915420e047f244d3847a132c26b96bd09aa134c4bb44d7847a132c52f84d70a66462a52fd30314bd1d5e11e84cb077e0f142a784970d021d5c2688d032d7a1a74352969912f2256454185090f4206d40fb837b254a1fea3abc23d078a0efc26584970d0216142b985810af625a426e8a9f2d7a1a743529699154228dc54c85090eae06d226bc97109ae2ad2681c4cf09a225da678ca912da6259a543c0b3249508f6212823c818303042214a638f464bfa255c70f0e1a298a11ec529047a12ac52fc4d512e127c61c081b4933b0e741d1852f14391d563d686468aaf187c310850595225a8450e44ab899a08f2254c5730af6177211ec23d0a52132cb5784a909b6137c55a44a989965abc4b884d912ed10ce29689a4857745dc429881a847b16142b985810af608f42548a9e847b08f454d852d2db108f6265823d086614d41b085070b0a15cc2c083bf0af60f140da84ab0d4a155c24e8999021a0aec4b4917710a647f44e344ab836a07dc55083610a0e0efc1e28a37133a2a643ab8681054e0ab424e9319034e21644cc87fd2aa910ce21984ab153d10ce2198999047a141c26581b50a0a14d45504505850a16142b985810af60e042828a3712d2045496c8cf1057514161c083bf078a1a9424e82d5021a0c0c15d8cf128e910ce28384cb0a72) (ReplayFast.packedGroup 6 0x14e4251823d095628ec26e92c11252115c2268a3d11d628d226ec7ef0fe61fd444b88d911e6593c2258a3d0f4a5782255c137047a0efc1e287a703e246fc9858681294910ce29c83bf078a1aacb5543af85420ebc219897121fe06d411e85850ae616042bd9499299910ce21983af0946011c0b5d6b500420064229845100ea4fa40b584aa886714d402343af826e0c8c3598047047a06d43d481ef0d9a0eb41d791ec88631ecc38c86170ebd0ebe19187f111da056c15a86d6875b07bc3d48323047a0efc1e283af102e215442c810d11da22dc36b8681093e141c29c852b239a26820c7c7a52621011e0c78a03008e063c51f8abf12f20c8c21885850ae61abc11e83bf078a06d43d4855103de0ddc4d483af102e216408688b7093e141c29691cd156d063e2c28573008e1abc0158019036a43fc26e818f15ea25640f7942310aa21643f888b7075a28ec219812f130e46ec27088f7146d10ce11e83bf078a14b4499849f09c204342998a36875b08f48e6850910ba28e4b518986831f011c0da87a321fe063c2b985850d5e08f41d6897725b2215442c87f1116e15444d284332d462ad455585092399154611e802b077e00641e2818123be04bca7c4433847a0efc1e289a5086624cc24f84e1021a2a7c299c13725d50eb63d1823d0a6615441d694448aa316142b985810af60f041e286b30d6a25a49ae895c8a671a143d1823d077e0f1496c94ed10aa1db441b92750a0e127c08682bc89bb1e8c11e85850ae616042bd89df12a6532c3ff94ec87430c7c1958af4831f06d41bd837f13bd033e3d092f52bc902d63d092870761019631292b4808f011c0328ab5016a26840678ab102562adc3ce83bf078a14dc8c5849f0d022ad408789712d9a08f41e083c508aa250427481ed00d64d747ab83171499033e31d80ce821f0f041e286b30d6a5b2a067c04700ca02d44d0812b1562155c55b8ab50f3a267411e83bf07820f142e5853723165a6424f84e9154a1a049ae85410e1a303435a8a4c80cb114c05a823d0042006403a890709c2063c032894b123a26640898445132d019611e8021003201d448384e1021e114406783bf078a2704095852d0742127c03284ab03da111449b44ab888a259a0c7c23d0042006403a890709c2043c05a8451019e0efc1e2843312ee26944a3812b03da019424f40cf8f3e1e7455c406593820e841e083c300ca13740eb80cf0c3a110c5498967126e2a3454a86210b9601ac50a8b6d065214ba067c9c100ca14cc25583a10d0208f40678505031e30342a885cb1285154605885512d4214bc4b39377151915462e58a208a0b251c54a80b1108d033e4e083a100ca13740b18533095614142a881b1012e063c4bb8a9f128e04dc03587c90fb6033a0c7c021003201d49f485850ae616042bd83c30d6625a449d8a9d05ce063a2a8c5730b020efc1e181972d7d137634081fb035a13741b0885311c61cdc2228a930c0627b2299c39d036912ae2a185411531019611e870b0e1e1c3425594e300ca24f45538aab1496172c18b912c8a0b27041d081fb1182214426e816322b211144b38137151913760d681b506c244421d0c021003201d49f4816b877e0f041e2816b05ce0f441d084d70a0a01ac4a184dd128d14161df83c1078a25dc4b984dd8b96439c27690e289af0f041e28f1109da3c321d0c23d127a2a9c4b691ff15550b9e2c285730b020efc2bd83c1078a25a454f893b153a2a6403585cb2a06439a0b5c5850ae616042bd83c302d60f444b48a9f12762a740c7c06b0b963c620b5c3bf07820f0c863411380d602cc0f681372b7a484444d410f816a0efc1e28979157e26a4095852d093e462c34084e11542043c2288abc821f1acc11e87a50b961b5447988f1113a2364a4b8a972d4245a451440b5808e02d455b823d08a62524228844504ca1384b6240b5808e05ac4b88ab509ae250405a8a1d08922a4405c862505cd02d626b89410f3a0794b668917047a0ed41e083c3078a5a842978a9107020ca41d0854510aa216442888530fe21ff442788e325d6043c08982791562155c17381bf016a1f440c78aa524a6147427e8a6725461e1c98b81d509921acc54d418f8a1a236c95c818f0c064d8226bd6cd047a0b5c17385571562111c5488625143a14bc1c0832900d6519a1d0c32928e90b9e3ce81e52d9a26741e083c3078a0b9c552851d254613f40b181d50f0e1c2c264953515350b9e3ce81e52d9a26741e083c50a821c340b381cb2886231452686b32d910b5e05980b10a09099611e896482d70604013801902d6114c056416b8ae616040b584510c3505ae1df83c30a5210b2032c3c3078a5b42023c2d700ca011a078c3752391019611e850f0f4207ac2aa88bb10b648ec0da404785ce0efc1e2804701e2252a023c2e7077e0f1402380f11349011e02387f1116650f2023c2d705ce0efc1e083c5008e4d7403280f10a9e08f44cc813725ce018c0b4c4e9120d0196173832b12fa0efc1e280f0808f53ec0f887a1047a0efc1e28065093e141c2aa88b311da011cb3f85371315019611e810d0256056c09a898a808f07c43d0853f054208f41da83bf078a20fc023806502d204d435a949b290e4bb40ad86d7040e03cc2c7822f0b5a012408680312272127c3f38507101220b445e855527b209944578623262d)) (q (ReplayFast.packedGroup 6 0xed4794865514425a84a0d43b5878a3c6c33083c31e32165c11e8907008e1b2c1da85e7117a217c470913d17ba3ab42438f228a5b04ec00c8021019a01dc2bd80270ae60efc1e08ee31dca0f9c43f8eea89bb04ec01589d313721374490894f004e08f409a92c103da1fcc3f080d5229a02bcb4e89c289bb115c4a78135004e273ca1b81b4875b009c11e95e282770eb409d845509b904ee1d6823d00c6241c02386fd004200ac2bd8227077e0f04296844f04f214bc2a889c3137226c409d84e3138d1546037895704222572297d05320ae0fbc828452d92e601bc4e943ad8a5a0eb44a7452d80de01ac490402b8056011c11e8019004201e448386fd0a570efc1e0948c805700ac26ec9d312e6009c0108573077e15ec00c83c100f2177403783af82723b8a1d6c06d1231099601383bf07823b8c77283e70cb63baa015c0470d7e1edc132802b0032008403c83c1008e0efc378948c873b139c4a04225804e50da09ccee507ce3baa05ac3e907ea422a015c65b0e01009e0138047005625c411e8019004201e41d7402b804e04e44a981b5004e0df41bb836500560c344a7402b8056009c4b0871912962564a71895c8057009c0158979036a07dc11e80b4827306d411e916480cb1ec40fe94908057254c013c0270a5a1372013c39d0606011c2c2802b0af6009c14e83ad0d7e0194297822480cb0e7401381ef063628ec517823d0a66277a013c139004e18ec11e839d0606011c2b9857b0d7e06d40f78325139e17744de84f30a562762013c1b5004e0c944e7402783e204e416f8027047a06d419287af13a61d5c22791ab00ca09e44d84139827206d2299c365194514b607580268a570da465144f38f62551209cc30f064a26e203ac0b30271009e013839d0b0213cc1278021003201d41df83c104fe14ac4de8921136226b403582391db23b5c1f3865b1db914ae279827f239e008400c80750606141632d8fa489e7008400c80752d4214bc187832523561d5c49083d100d60f0475e44dd847a241c273804689af410c76444d38f121d72254c3f520d910ce3db8280873b06d41878325137206d418d8325136a06d40f78325086612a40238303051a54ec09886bf2a120f141ce83c324a608f44e5892113b21e8c3868453139e3aac284897d071626b416a837f0d024aaa254c0470d7e06d418d8325060608f406689b52a1246dc4ec89070952139c4e744a9847a033c4d64433836a0c6c192830f08665a8425480b3138512a60da830f064a12a44dc44ab8e320e3429a88ac895306d418781ef064a0c6c2198303008e1afc255950913b224843d18279078a011c1e1925313961afca8489d913a612a422989cf2ca21a94458870111c61df4a838361259e26b2255c1b5064a0c6c4da4433860610cc25580af008e009c2c083c1078602c40598a07142a54ec14684d6895710cc0578303008e009c2c083c10786134c49389292a760a3425584d783aa110c3c4924089a711244d884ab8172270a219ca0b016202e44968449148d10c635f82fe875f139c48343ad875a28ac18f89b8875b0c4c18489b485cf187ca4542d78f0e1d72143c7a50b9657e2089c1ef2aa5043e7818f1107ce3c8a023c1b5021e16142b985810af6011c08994ca808f043c4bb82d7128e07b40238a952d4228941438ab508962ae4912806b10b21f8c451428785ae043c023850505cd011e08782d7128e02cc02382e71569011e08782d7128e25dc02396a71556008400c83c107861ed42958287153e01d403583d109ae3c2a173c39d021e25dc02396a7155608f41e083c50f5e50cc3cb90ff26ba10cc54f918d13490b5e0878453156a043c2c285730b0215eca65810f12ee07c411e81b50f5e421408991b082d30454aaa4113821e011c1bb837d15ea10cc4d2410f87820f140b4935d0226043c3d3823d036a1e5caa741699422044c11e8168822711442c0857b0226011c2b985850f6a14ac1438969153a172c16b80210032114c03a42d7808e1ed4295828727d25a9c22983c312760b9c0358f18850f0f041e284e12bfe157a087c113008e08f41e083c5021e2a6c9ae8a4d12e20c5c16b83ad2d8e2ac42ab828713420ebc3fa88f30db617344e743af92e207941e083c526ba293409a8047047a0efc0ad810d022a28ec355812e850f2934b538aa50a8226740878585005610cc51d829b19ee299c38882870ef6210ca4d43ad875a07bc0da43ad889e2a4418b81352d4e2a942a0899d075a09e450e80b90f92059c0b689a109e6299a1d6c10f10a20ebc5338431134210cc51d81b506c60eb2218c1b506ce54b21d7c5850ae616042bd83af134229e40da43af8a720e3c21842d792e20f041e2935d149a0c5c09a96a7154a25040f682d70fde54f216bc94105ae15044ce883b0f9212ac9f8816d050a33dc533416b8a72127a089c4a3008e0ebc08989590d5605ac02383bf078a14d4274849682d7128c08980470a5605aa255c9a1133a25040b382d70f91044e08987f110aa134c0da87a9269d044e11e804702261aac09b83bf078a134c0da92eb021a04ba0c7c45309d104be29a849e82270ebc2558019005604bc08984a309d20efc1e291bb14f61262089c047077e0f14295849f0d02044c22989288227044c51a96a10896281c0c78a3c89570ebc023843312b243fc09b80470866) (ReplayFast.packedGroup 6 0xd944d540af815e136c4b140af815e0a0a333c5c50c8d171e06a820d0412082c30f93cf25de48d432383b90b8a16342e3822f2aca3e8c40c86670cd22302057c81b10b21f8c0fb84cb01e203dc104820b0c5a195432d8277015e077434286b30d5e0354341925f2b9e13644ea46838412082c078862d04ee02bc34146af8412082c078862d04ee02bc00f8017123e248c34186ae8d67083410494b1041603c4316827703ba02bc3d780f7012e492c48f892b24be0c34ae7942512891a16104820b01e218b413b80af0f5e1a1404b924b099a24e2342c0f10412082c3168277015e1a1432d8655103621643f181f701ee1acc49a89eb01aa018cac846b381e20824105862d04ee02bc342865b0caa206c42c87e303ee007c00b8683229a248c357c0730a551a1626689c48d07018c104820b2022536c91989228b9309941e185c913920d844bd850b24d51996af383928c4702cc97f46018c3e4d322abca810f5e2aec53489fb0aea160c30d820b0732268cad3850f0aad175609581aa8b93083410593f68b0b07bc1928214804f07cc3d680268af7172c905457386c20f0c2aa89e713220dc452b45558aaa25fc1b389e48aab0d941be898c8a57082c26b44e583e6554a26ec451050511364f38a8906e6295a1e1c20d04160d5c1ac81d70f125712100c2090317560474540f7819618dcae240f181ee03c44c184dd13b6283c22a8451088e249450d8a1301321ebc54340f781ee03c44c1818b13b6283c1058a1f0f5a4fec42b88d922aa08044928a130c3e550432383f701d6410a100d1550892249207bc0f71436114c140852b01ef172426e8ca3141d03c64aa857301e20e44502855509ba283c2e483ab01ee287c3d682011436114c4928445249e284a100c0f7143e15cc0788391140a155450784db2bbd03de07884511436283c2b98391140a155426e943e81e3080450d8a2701ee28641328573072a03c42928175141e1e8c26e85c92222216445b818b025625540d581f928f22492100c5d5144d03de0788a2713b615d42c1857d01ee142450d84512606287c30d8a230bb2180c2e5903c81ef289c50784dd0b92276c93b8603143e114422640f1944e15cc4c1839904ca03c450d89db141e13743d18a1902ce14345458453124903c64c18a270ae60e641328a1906720e6c4ed8a0f09ba1e8c0b3850d1516249415085c9041a0804104820b247615ec93b91b910aa2164429885b04aa026c300860510261ff442788e309ca3ee47d080f123d2154418180f7231226bc2d6814f0469062e2e485730c46062c2c282650731062e00b80250c4602b426e8a0f08a6286c15d8017004a188c05684531436260c21380970b9215cc26e8a0f041a4f0c50c871704ca148c506839302ca062c08686ab0eb20b6418183c28c47025c26e8a0f015224943118a1b08a2287c22293151425188e50780a9124a13742e485730c460e4450285550756214442288590fc622dc1068cf7141a065c04b820919ca284c6838a19255e2824a588a17088e287c26695d88c47276c50780a9124a025c51387a32bca21643f185d5143633945098447050117562e484dd13b6283c2288445143e284c30195be8b93283c0fb95c3143516165138a1913b616143018a1f1432283c26e8451143616ee284926a8b0b283c3d1809709ba4a744c180a924ee142450d8451050115ce2c285730bfe13745078655143e11242298a131436169e30f81f72a8d16166c8857389ba276c507820b2b4e025c2c285730501161626e820b13b603a4ad3458181d202b22bdc4dd141e1e8cb2c8a1904ca2834a0a84530a1e286a2b9c92508a2286c40d88590fc633942238a1289bb276c507836506fe0ddc5068a2709ba28122abc09728291556507831b12a9154628687fa8a5f1e7c30187368a5b1e7c39d452b88a2286a272c50f0f4224141068381247621643fe80f1021a0b6434087fb0e7228643878a0d04cb05f413240f18702143c0f580f11c8a4f045068a1902c609921e1c45314361ecc50f83c3135d1376106820b071a47121e1c7b114460f0c2248a12889b49ac50d43c38b9a0f0a21cc3d11102225c21c8775284d0f1625b9230878707dc30f82148783138cae743bf84d609f2071cb5d0c062d82028c6e10dda1e6a027d33f01c64504028804f119506b61c781ac876b1e3c3c086fe875b1aec2e1439d8a1e242a174c0190e3a1c842ea4265841a082c391835e847b051436494692559089656083aa842b1eb49c241b5836a3bc41f790a6836b0fa41f38ef8804f493caa9402183de480497540198032008403c85730af6009c31d85dd0a5504ee2dd8754808f1eac986402b87de41ea013c225042a137409d80210056011c11e8019036a009c03b8907075a0e72013c44f04f2115c01383ad1499009e1328211004d09961d68a1c804f0eb450e8027008e08f41e083c5152247bc41387f1107e0ba454d86bd099225c409881ef02bd089610a89430056293c09d8027008e08f44b98135036a08940f78ab102be139422687ef153a2a4c44b9428842b033409d80210056006403b8215149e0efc1e0823d120e011c13286fd2919085611e80190042033403b89070276011c1df83c10a5a1bd437e8f09076a085475e43b5877e3aea10ac13b047a241c26e8021005615ec113804707ce3b4410182150422))) (q (q (ReplayFast.packedGroup 6 0x279c4fb827b04fa15543d7853310a245ec2e34077841a082c07891c500e601dc5328a570aaa03dc40d885122f64a242248a5a80ef08441b88076842308444cf807306c6083410580f1238a01cc4c88555103621448bd928904c9084610580f100e6009400b80ad1e6e07cc4cf891b0422268c30b844d84163f321a1c0f104160a0630b95a6842318843d58823232107ce078807304be082c1b895a70c2e09fa07bc017004a02b4106820b01e24714039825f0aaa3644ad340f180e6097c13d84530502084407880f703e601cc226852b04720d0c227452b931a143c532444d9322143c53e434381ee0a04078844d068607ca227c28101e2113407b81f30aea160c105861b20ce180c2ab8aae868701cc3d1853310a245ec4229289088e296c93f8994850315d42c193950416113403981f3068608e412f95a701520a04223865b0842497c8328357a0be0f9c83043438aea160c9ca81f300e603c452b80f70f46113410595a7012e02a4926892e842303c422680f703e60d0c52b82110c0629a4228926b14c90846078834314ae084422680f70aea160c1ab939521890d5e298852514ca29840fb92768687084422681f300e6082c11c90630686108c833434380e6097c13d820b03e602a479b42118422113480142118a3a07cc07b844d01e208440398991133626343868239259a0d0c4248845134620a442892890a5609962278994842303c422681f300e6082c108866714c10846078844d01ee07cc03981670422295c11c927f1096212442287fd105223ecaf4852d12622a04227928914e508460b3844d01ee07cc10587a303d21a0c67f40f1889a03dc0f9820d041609941ab80f102e619a41088a49131207a428696590d0753ac93b42118d6a0834105835702e6099407b821108a61abc287868284230834105835702e61acc04b80730cd203dc3d18163089a082467f821112f51ace0f9820b089a15d42c186b28d6b07cc106820b06ae05cc2268575004a160c00b80ad0d674e54ad346af933614244cf46838a1a2a8a334c0f1148611340398209137e08461088fa6889b03dc0f9820d04160dfc1c4844d1466264207bc1f3041a082c54480f706ca0df45378a33134d03de0f980730416275c07b821114a603c4537866784723ef22e4c50d257914ae3d193532476246a22bd55714fa07c44b1433d80e6097c13d41f388ae07cc039825f13ce28044d589e513ee0da40fb881b10b221448bd83c304f60cf48f7852a867b45ec039833d0b8f4a24295c44f13d50cf6106852b067a3f4a2b9c6b129f914ce888881b2899115e039825f0786115c13d452b80e60e8c1068209042209844f094b113de25442a192b0878701cc1b1c25f04f907ce500820d04160d5c0b9897f03e60e044f341f380e607cc07b8279842226aa0f9c0f113c103de1048fa681e30834104820b06b20d5c3c3949c81a708e44fe407784163ef203ac88724b101ceae1807314fa01d4ae180f101ee01cc547801f0412005c1e182790cb624fc4e680b303e60d8c04b80d30fc201dc42b8fa506060eaa1b1c52b2b8601cc10480f1078609e44e6865b06c6007c105801700ee536a295d5c300e6082407883c304f2273432d8655003e005c03b90108787570c0398aaf050603ac07489cd289a1eb4ae180f101ee01cc547861f06c601d4104820b244a551c42b94db11b2199a1b1d5c300e627da03ac0732b8603c41b083c314ca29f41b289f680e703c403980bf2b8a01d41b083c306c6279c52b844d06d61a64518436386c60d941bf837714de1a64516436393ca0da41b18a010d32277203ac07501e201cc05f95c50c3a09e429589fb13ce1eac40d885711b2173c323452b8a564594295807501e201cc05f95c50c3a082410580e901d609e42ba857d15021774a6d85cf0c7e258a295c4cb01e201cc07480eb01ee14cc295841f24be50c2299c0f100e609e407b85750afa0fdc92f85dd015f0fb480f407581e201cc05f95c50f12187410580e901d609e44e889ab137e17243d581f7137614cc1b2881b2a8e215c82188d907ee191a039c0730cd201cc48f81f5015e328c4df4073815e03c407b820d003e082400b807500e615cc7d28303286624c4539896303ea01a48a687df0fe2057c09a8137148652c453b4573815e01d42e2865b22ca02bc07880f7126229cc39a8a80873f08ac7d74075815e1a0c0788361078601d4057853f01ee24c45398a5703ea02cc1cf857315021eacaec861f115e22d490188810fc22364b4f85c68ae703c41b083c314ae0ea410680250412082c316865504ee196c4f3844d03ae07440f0836b14621a7c16d8761245658541004075815e03c407b820904161acc35786690d6a24c45398a8503ea1e9ca5a88b50fc2279c03a857319c91ad63578669015e1a0e0fb87af0ab222ec42d868322c519a60788361078619a44df46af8d661abc4df89d511062532359c5750afa4c6a357c0af01e203dc10486af1f4a0c0ca19893114e62a140fa87a700da01d2357c01f002e01ca100c20904160804ac2857384a25592057c57301e202bc1b083c30b0e15d42c1857d09b6257c1b294cc8d0b1a94b0d4683841a08241818325064e0c344ad8a5912e915ce8f280f1015e0d841e18a571502279c2b9844d06d628c4104820b01e218b413b81d103ae14ec9c546699376) (ReplayFast.packedGroup 6 0x2044283810d093e21249c9885f10ce218c6ff8825105a1fb446880f30cc622e4145868d03024cbc9a847299c46141c0e981db110e37140508185021a06ac39491f1107d1ca671585070f161e0c2a487291b3e0fdc70c8471083e104c41a87591c4e1cb460c47298a9615343948bb307a22ed2443c5071c5638246e280a1021a23bc24f8881a72637fa425cad915aa142456b48498b224ffa423d13d00724d7a421c653077921067218db7029a37ba41fc22f1b3d20f61fa8e2290774e8c6f048378dfa0cda41ace1309da385a415ce6b09da39ca414c1372619209e0f88323237d20966f088239cfa38aa40cc54b0a9213b46bc48118b1e38aa401c5350d3a31323ffc7a124d11fd65b88b1706d22c623e4c2cd2c5d1efe2a486990d3e1ec438b87590f361e7630986190b111a8e01d91828d2b1a8c34a84c88f2f5154956477b8b2e1cb43df83c88d631ac409f84c28ee7026494047698d7a1c0a3abc255208117260b385c88eab1eac32346b38a1a1aca39ed1772bd11bb629281750dd91cee2cc861a8e6b01749ef47218132492a38dc1f9015214dc388c615035506b60b981ac8ddb07e48d446e1a372317236dc8bb10b6574a36bc20f236616dc60346d5a0120ab47e940c9819200b2366c37d24d51b0629a87608d6b15242919131189a1e6a28fc465258a147c89446b382ce47a445094748d63130495686c105351abe2be85b70b6a01840164683aa2a17047aa46698f1e1e0438046678a2e13842af81cf258919160f6806b22a223d22dcc5b92b91006600c96748c7f0064a984631803258ca206c019081918be00c871a8c4b0064b1246158032324a2f1c0191049171e00c86148b130064aee45838032496a2c0c0190c5d15ce00c93e28aaf0064989455580324bc22a8c0190c6114ce00c91c08a63006447e452d8032461a295c01922e5146600c911a89df006488e402d803200b2264c0190b11113eae88f4e889b1cb430544379e6a09547d0427b8a1648820f3c07304be079c13d43c3aaca3aca1d1c1ef2b410aee15d955486c752c419a43578d4a0b621a1c1d914fd0cf63658d3685cb0e042a842e386e614b2140c1f12ca109f638b945884f302cc91942678b364d0a132c4e32a49098e3d7908481af041c06b42618e2e530a12ec1f72c7508e63d795ae8423022c95f420181fe58f2063c01904be01cc06341f3806a565a0e5c1eb238d03c61c394f281a7187c31f40b987121cf2058c1e5226901de1919448802f082c03981cb002e08e405c83c30cb6195483295a7088e108492f8356802f0f0c0e580b9002e03c403983a3041a082429d861701a601dc8cb854102da079c49180b103ea07cc04b820113d6189467288030fb604c48bd8845060224248b082e313c1080622383c283e703c400b83c30f66185c8b680250b0607cc223841083e70f0c07886170401079e22a83c28397079c0e5821083cf03c432a81cb041608348e289e50172569c2288a65012e24bc0398a570f5e49320e5c20d041603c48e289e5041a082c07891c508a629940e58a690f5601cc3108017015202e479b864511be216c40d8a568397005c05480b9041a082c07891c5039502e60f381f3041a082c07891c513ca005c19e853b261e05d44f9871108a627dc3d5853f015206c488380730c420e8c0128583089227ac92f8411017208042ff86450bc623743588887240e27bc2648475098d080600b80f10a7606c4946876083e707cc0398239067a005c10580a91e6e113420f958d0892497c1058fc101d60fa475941f380e6079c310833d002e083410580f1238a0e8c10480a908a614ec9878f372b3629940ba84490a7e1eac5308a5b0c8a02e446e88d3110e45ec21b92072512297412894b11e723d2452084ef05ca178a0f3c33d01d2079c4e884550679079e19e85750afa03ac22a89fb0bba0802069c0f10f66005c30b916d13e501de22889f6802f01dc22981e700e6097c13f80d3004a005c4bf80ad0685079e106820b01e2471406985551321034e03b845301a6083410580f1238a009400b8923125e02b40f940d384c20334106820b01e24714012801704ca02b406981cb85022792069c26704c6098412e81670a8201cc0f380b1041a082c07891c5074609e43e481cb01a62144415884b13c24d4c1d591610ed20b844844279841a082413c89e1296227bc09b895084f304d44a8425d819a009400b80ad04b9099e1328263019a01dc0128017015a03c413c825d04ce27ca12ec1e700e602c410580991e6e097213cc0f1041a082c8e28a6104cf195413c40d380e602c41d1820d04121f240e5885110564d4c1d587690f520c0c1338a5901a629aa13cc7b50a3109968ab807284c70334106820b01e2471452b8025002e02b40f989e684c309841b3837113cd0986106820b01e247142aa8a5681ef1a7419b407781ee01dc106820b01e247142aa89e680ef03dc4fb897f03d6083410580f1238a27940b28077041a082c07891c513ca3f4c19f807304123e9c130826304ca27844f3853f00e60e8c10682090f5e206c42c8851039615cc460426584f201ca108d61300e503de03b80f700e608e40128209002e3e9c1318581041a082c07891c5131a3cdcad3861714d2492452b40f7841a082c07891c500e608e44c6837d14ad01de03b820d041603c48e2807304be)) (q (ReplayFast.packedGroup 6 0xcee2838499272638f208dc11b1bc207842a3854b09d20cea1dccaf50d9e38aa19dc11b1bc20b260f085470a9619e20f0c0ef007e1e0c3c893390e01046e077803f0f061e4408682c90676046c705870082370434164833b2726074c0ef803f006203bc71181e10a8e152c0ed84e9172238f472180f3054a046c1fa87eb1caa239423e8e830cc6450a19dc03f01de1e0c2a3854b0f220a2c41e8e5109121c1c5c88e72859300fc08680ef1c461e0c3c8845b0516301c117833b09da0ee4164870707ea4ea2164c5070a8e152c27482c8877303bc01f87830a8e152c3c8883d1c9e12243838b9110550cee2a48b34851703bc01f85070f06151c2a587910e0213a424d40ef902203bc2388e1706760ee4145881101de12243c1878b0a0e17fc3ac848b0e6200fc2a585490a9a13b46b78d7b07a239047328de9056619849a38409121d0a2e40880ef09121e0c3c58507077217fc3ac833b102203bc24587310a0e074c0ed8e0f1c26106c0d5883b05150cee19d872d077303bc20f8e268677204407784891c550bf643b888b24c103be70480ef0ef600f49d980ef104a0bf439485971022151c2a584e90d9620d401f81df0f220bfc6fd833b0d161a1c5ee82a1054e1c9c7138dff01fe221c14d433b8b5e080c39485970772238447288bd10ca0cecb138d891c4d0bf617e88108ef7367c32fc3e910690bf62468e2a81df20d401f8507107e127c9c98e091082378401c882301de392471d866311de1dec6e684271c8d03be6f08e2b03be00fc3c8939305fa46d41dc854b0a92165c89e886311a2211c716804d0f7a03bc23685790cbe15c49b747bd908e38b4101913d10ce1fb442f80390f7a047403f8181030a4b1c6e54847a27a217c41680f3110121067048507107e127c41a8841108e0fa46cc48878afe20ca423c03f108e0fa46d34847a726211c15982a51c7d211e9c9884701e60fa46d24847908e221c3f3885f023644f40a68dbe908f369471f814d108d221e41688871103198c4409402910f0fa46df48818b2e44f44238863062e4c82420c841007200cc6cc48419bca00c46d5483f90221bc42a3854b09d1209601f8e02902300fc701803f0f221e0c70c8825106a54144088702906b1cc470748259c3220940a8815523e23662412c791007e1e0c2a585471c32074c5c887030d4a4c1c28381db0a922c7c99181ab1bc20a946ff917f247d206620f84a090230f9424a8e088f330c2468746d783c2077c0e981db108119e65c88e188bbf16dc2ee428b8a96153433c8c10807f2064704841f0bbe1b5c40c8e09051600fc70c88251bc2141c24d93931bfe03cc7158729079a389c48788e527661fac4888d9e8daf0a2c10787990f161e0c40845df8516083c3cc878b0f06206441a86810dae301c80b85de906b00fc28388250936116c1854825807e3864145820f275e4ed41f68d9e903300fc145820f275e0f9470c48118dae45c460345df8de6177a252d397082101e6329916a807f0a2c28385470a96074c0ed8549094a20147118811007e014c03d93b509d201e4891939f1bc2127c932846d08b611542bc830b044e0cb46e2818517c2173c5d648118516083c4028e23275e1294408847107de4ec46df8db30b1e19842108d95083e104c6de8e811b61204614588051c46083c9d783ef07ce36aa402c65b28e1129610787990f161e0c36b920d180d0a2e2a3854b0516201440893991c1e386425283e51c11129640893991c1e0a2c23e8e1707d6388c20986f3094a384a408c28b0a8e152c6cf88111c322e4437983f71c45204614585470a96201637a84e88d1b1bcca8244a58a8e152c2a484a509da206426c8d768c0f24342a5854d1caa392c1fb93791b5517ee2848bb6851717ec14588050c0e141c0ef854b0f221524346830122fe0b0441b84968d1b141c408868d092d204632985992a7e4eb2402c79103be181c283849f27260c0414584a10d1b1bf419a4607883e17ea185c5490a9620948bf8e16801757f4005830a8bf7181c3c1878b0a0e1d64145854b0a9238ac6fd8e271bc2164c41f82030e5a0cec2fd8e130d1a0eec45e88e117ba1b2c3988e0f100a382423f848b1c2e20d470c84a51af520162a3854b07ca13a470c47318a961534b1645fb9c56389c396883f0b261e0c3c585070eb217ec6fe87312722383a398c33b04060ee42d791ad229e381412a8d8f1b89181e7158dfb1c4e164c101872d06761ca43038e130bf637f49c88e0f077216bc402914f10ca095489e8dc508363822303ce2b0e52080c713868d0c0d1ca633086631102385a346c54b0a9a16942d783db1c1d181e1dd833b1c56164c40288bd112623849a3890f1c2e4e4c411433b8bce17a470985fb1bf90a2e6fd87290406388c40893b11c56108470483b70516378441f833b0346381439884271c4e46b46fe85fb1c26179c45e88c911c2181c2e586868677388c6fd872908420a2c6f0820310224ec419d8e05059601040ef87910e560c04197433b9c561a34283878b0f060d843ae833a907f197c33093ad1c2d0cee0208e09076e38ac41f8e17067637fc160872a86771984702878b0a8e076c2a4828505560d6caba8d3311c20cec45e8dfd0bca4f3241fce050f16151c0ed854927264eb46ff835b0afe34cc9e6833b1bf91a3639387310b563812145ce091c56) (q (ReplayFast.packedGroup 6 0x1334599466f8cbe19ba4cbc023048d26562fe84c893170e6c4c583989127023c12643bd91260ef24c8cb2f09a231724c7c5991305224e449916a921f166c3a18676912b17c49d393570b121d34381482f84860e6238ec28d07311836306850f0a123052335c78f0f021c0a185c3a505c20c2c38e4125824a00b2230c46120ea424484e909701e64e94335882e88c3263c07a866108c22254445883111c259ac839890f20e1263e84a906f212603cc331890f221259aa490d0831dda0fa484646cf92421b3a4c6c5890dfd262e15f835e9313143c5fd435785ea0d5a4c3c2c512d20e624c2c7530b3e260e384861a92ef17e44bb4981a9562e9c26c8ba092ff19f424f497d8e46515a4bdc6190c261b0a0a3c01b028d12e625c84e892f345149184977869a09224bac6ed0e49034e30180d292e7136c0784971807e0f824b6c057044125a60fc81aa92cf1e1c1a483008e9f1d1c3a749658d860b824b1c3990d320e4a4b0cff71fa20ab47bc494f929e561c1fa954c92bf3c7c86b83f521e5257635f832d09e5256e3d8854a92af255c56149598c5a097c03983a90f6e16241704957861e2b7a4aac30f189d254e265951c92a31024113494f9ec23d941f78e94929b0bcc17046b183661ac23cccced0f322dfa4a5c5ef0e3b1c742644949a5161b1426449479efe531c81a494595e22b1c1878aee9287250c80583eb2025250e1f883e5203d25067b38e98927f01ac5bf493d83e22b22337c66f093d23ee47d8eaf02a23c7a3a7c74f05c124ee29a842c927317048654937926e3e4c75683e91f2d24de49b83f507ce3a9a49bcea507de3e3a361c6c70d86132249ac24d126715fc14f4931859a0e6a497c6e30dde0b82496d031201e0f9c80e492b9d8640c4494c3f5201d249e1fb83eb1d2d24962f884c8828f008c0a3492389064432490c34b03c5247e3a2874d05c1247637486fb05c1246e22385c092330e245c249178d32539248acf5509d1244e5ff83711a49244648890a707d64282488c3e507e242c20d0c1a103f65a34274490d973e0472484d0ed21a23c1c1f38f14895341a448484a91db124261f383e91db911a623495a891d7162438041b5836a23ac85049079eda54047b149059eb23d6a47bc8f70f0e13ca47ec0890159236e46d861a91f705540a68f9a91ef1a7c47ac7b10eb523ce3c3877d0e0123c67d9833691db50141be837f177d23ae85883f51de5236e2c4833a91a71d2432f48cb89760f72464d00507ea3ae2462c2b32011039607280d903c5230e0fc81730355230642384cd16b517662568299027a176245fc7b1117314ac3ac48ad8c3e482a451c6a51c6522861cd889da8d60b6244dd69115e9224e3a28548910f0acc81a48819a820c3c68d45d988620bfc2d985d8908f33ac5ab830f19b11efe3c987850e05175635e94d08957120c14d417f872a17541cc401f83b2007400f801b09561efc0bf44fb89f61042420c4d51b0120fe3269374882317dc20844f989f20d0a1aac355049918be401833a8a0718bc281444d8b261cb422688cd0d1d0ba61d282e905c10bf607a8185006a0bf43f3811c8ad743ec324917e8017164c2f383bb09da198445f856b10f621ac005452d872614b41cd483d9e763fc40c28f789077103c27f48359e82408412a8fc090573f247a4825520711b6e36d943c904b07e420d43fb83e201bc1fd46d58daa3dea272c06903da0c9492e84e48c4b189436e482388ca53fa408c4650a3a4c223dec2e1007e10fa3cdc55100b7031c13b405780b6015c0f14791a5f604f4236478b8322078a3c1c08f03c507a60f4831b28dd14c62cc85312b6d1cd639a878302aa053c7bc47839d6e05447504735aac63b0a01fc03f0e691a8e01f86a28b7300fc2dc404f807e013a028c03f00a11dee01f95ec8e6300fca0f4729807e59ba384c03f2d011c1e01f94888daf00fc89346cf807e542a345c03f2cc11a1e01f96308cf300fc9eb4677807e423a33ac03f2a1d19be01f86748cbf00fc3374607807e572a2a6c03f2305152e01f95fa8a9300fc9f94547807e4672296c03f0e11120e01f8676883700fc96b4105807e0412204c03f23650ee601f9184867700fc2964317807e44c2185c03f22bd03ee01f80fa81fb00fc07e42e1807e1e6a0f1c03f03c50b260f483672c52472a145c03f0cea4e7210cc3910d56552a0f0cfdb05c23eba0efc03f0e6a0f7a0edc0351ef100fe8f8803e823315e42b885dc807f04646cf803f1c3a120c70481db0cbe388a0edc3f51c11046670c81191b3d074e0b3968a8237187c9c44119807e38741f6841d0232388c3988dad07e6392a08cc3f10c0d03be011824c81430044938403f807e07842a3854b09d20b2401fc0a105164e4c22d80ef0f2200fc3c18701104a388c18582d9077102860508de1104a053408c84891b3e4e6470480ef0812388a08cc82501de388c603822d1bc202840a8803f0a96153436b81191caa0cec42482e110be202410c93791cc10466077803f0f22077c603820f05fe11f401f80ef0f061e443838de1014220940a8850703a6076c2a48421082606ac6eb882b030a305c18b8be88143046c0778e23007e380c704841b1c5610843948dc501420614b0e82b30232239220dc0ef007e1e0c2a3854b0f2212243838678823703bc711811b1b3e4e64204c3e71c1d) (ReplayFast.packedGroup 6 0x3fc24d4ad58cb61c12563d6651d6d2b061df949e955f2abc69383751ab92afeaf18cb2957b26948024a6d8afe29b255dcd7f18fd2ace8198ab31e8d2ae630b8282956f355c3018cb0956b1acc63a4ab384ae40024edcf3713b52ac61a683948dab0bb41a381e285530aa436a4aaf97e630021d3c7490e7e0e9a556c7bb13052aae1898d0a877b176c2cc83bd0e9a186a4fdc6bf13f52a9e35284a08f0b1e4c3c286fe936f067c0cb81e29287040c4db491397e2244cac746298c52170a496c94312592a5654a8b2e954b2cb41828b2e951b1e4c3c28700950b516c7e74631951a18c2535ca6b15092a26544908695470c7cb4147098b3e1c2439f861a875b087c1d64aa19876578c61e4a9f991a2cfc1928c2293cf041c08189e705312a7657a85d12b8d2a6e18f831916852a6618f8319060e2d8a54ad433166d275e4eb8cec8bef04540ae45f38be617dc48e49b9a8762ca230ac61513722a5454bc32929ed2a56b3e8c6495271d0c53b4a918a962542547c38906fa33ca546c5f90bea24ba545c54b065d29863778a6095132a2484083e521152a261f583f120f52a1e7cf846c94d717445358d58950b29ac6314a838ede49e2475c7b111d52a062c487f88ebb1ec43ae496583a2110a1d3c3a712c928ce192830d16dd25564aa89f48d2b28cc34a4a7fab12518cb254a7d8aee15bc2ee4a339466325c1898b428e3b0b7438e82d8949317e495f8a490499093e0b9824e94f7528c64b4a798c920e6247bc8f7168529de3c3877d0dfd29ce8729551095d29c65988c47061e316a537c2c1094129b62b8861a94d7173c2e58c6494d31b0c2c14a6792f61a6448f4a658f46188a530c6e30e1218c2306c54f0c190ba63db82e890531344414472186fa1c824fec9fd1789286e4d08a1a93fb0ddc4fe43fb89b60fea48bc455122d20ee3d691f8904700dc9d042658e3e208a0bdc17b107504fe09f82648813083c2044435899a10d23e0c2030f81205e0f7881694b70df45454555a9ba1552193c32720b926560f389948cfb0b6433e849c81af0b6406b82dc937f26fc52d837b07022f7a52fc9d716fe33b418f8c6094bb0c6418f8b8493af275c18d8319166d275e5ad832518790cae52e89d7064a0cac6aa4a5d98c231fc1948b3694b733b41c38bfc937f30746ab83791a01160ea6e858292df41fc84483e91dd1136655984df09b225ba3ccc799137e2d6c1828b68937f0c3c18d8cda8033006438149b7820e078a4d9c9b3136e0c144df4a578f6e1c0252ad0791dc2294e1fa907694a3294c52849f593ea2e124aac9551679294e628838106ce3162528cbbf175e2ec2527d3dd200129365bf84d51a89292e59084d5181d25fe4bf82da94930d4416d4a4789de13124cac5331329267626d899c849f023c1274a438d7a59e2520c5c10b6a3d541ed4a3f8a660b824a4c94905c128f62f183b8945b32545168c8c947732a4645485d90ba2d2250dca1b29a632da42ecb43169e21745884a1f943e32c2053c2d9071a0a7a051c0a3014e00b251cc4e908ea4d7251bc349057e19e250eca1d168520961cd8825072928d626592ad1431288eb498c8e943328645118b4894670c941868b40946322dc3d7c7af050128be1b39348945b0e045e04a2bac8a0c5a514c4db144f0c94af14a25abc6332a511ca1909aa32fa510c6bf263923deaf18b488b8f171c47b4a1fa9763332481cec3120640c250ecb4f07022c4250dc37b06f22f5250cc4cd09b62d1a50bceb904563e9a50acfe5200a08c475c435786ae3be4115904e86af08c41168ecc85a30b4416383572c8d1996332839a942708a4700822b1b350c5618a8cb5061a3272508c4e90d9252f2193c327196a0c945a64327864e0cac5a1433d867a53d4663469598522ca41878c248b8f171c35d84f28c4f189c31486950cd1283e1078223081308a42044a0d991e578c6464a0b968601bc6144a0991860e523cbc7972961281eaed84e308fa59b2502c1d5012a1462501c9a117b60dfc5f24a0186e22f6a4ffd5852aca0944ac049fd86ca0df45ec49fb874e146401681e3020e0c024fcd0011e8e09447e349f78516125a4facc67062634524f9c7a123c527c609a83a293df0a6c9fc49ed966e31841878c489323264463049eb8f42528a4bac975073118561d0861506320c845c146158c2a2bd2362c6c50b851856195832716a505e604a861502f20e624f3c3a503c5279600b80190eb5278e34e95d693c33acc1298eb893bf40a475f49dd858e4eda4edd5a71e9a09447e649d9aada0cda4d4c39b07320afc4be49a5934a26a45f58373180510de4d884d7045610dca8c49d7ab2a2dfa4e2c7b70dfe1e4c4e249d58462274e81e8f4b04aa3f2a4e8cc8122ca319a4e7c3511239232e01f88cb03c52736479906b0c0d27163db86ff2c3627124e5c3a5068a0c5c1dc82d8922b0cdc48a49c9929e12a412a8908938f253c4848257036927163c38606938717041ed93e725f52706a5885c1255926f65c8895313771704a5849b996562cbc18e8b3a936b40c41188ec293633fd479d82551f7526beab9901104ae062a4d6c9a5264d26ae0a286c9051a0c024d4c36506fe2fd24d3c7f5164d26961be838906e234a24d1c4b708d90186030861493430ddc1c183851805267e5bf84df1aa9267626c8b829337023ca154999966e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5182534c1b32a09288e59484db1fdd16ee54f8fee836706cc7f781b305eb2a7c5348fee836706cc17a85bb132314bc4c88b9e93af196c78e499193ae1edc4c88fa52cee4684204854b222a088c865826b0caa1084a0e49918cb6275a2ddc1b305ea14bc0f388470b361bac36f8adf1432288c2dd8990908f59dc8d08b4d05061edc4239370969b0c1c18f831905062d8c35f937084871af41214b2d962e2d6c26a8cfa962f133426d8b5695bf06cc17a8ac38a5e196c2cd937514fa177456f85b70b6a17fca1884590842104c21b876327d6110a297c4550a5e275e7618231045640c47d7859b0bbd14be4dc84550a5e2b0c4eb84db16ba2d4c34e95ab16c2237c577c85b07612b7e509859b0dd61b7c9ba85dd05c216dc384951895872b0c67e86030d3a3402561c4db0d3a038a297c307063e0c64297967723422d8c5bf895b099a0c6418f830714ba2d8cb218b7b070a02fc0a28825142914be18c831f08aa284c2e2859b26ea177418b85b50e1650c45bf831f0d02133434e847d2c6a2e4c5778b9685eb2d3456f82f516560d7456e42f5969a2b7c0d98b6f2cee46844dc8baf166e2b0c2978b390f6e4dc42a586bd165a2ccc17a8ac28a5f1a04aec88b1116a238c46c8b17070a14bc9e84bafa34259dc34094af0636318434e8aa3168e1edc2a54b4798ce0e145a34b6f969a2b7c5b78b9facca3b0a5b7c1b3169a2b7c5b3cb6f16cd2dc6301864296df3b0c5b7806b15c52dbe340831b0d3a52bc63383850cb62d1a5a6c45515be06cc5a68c23187a2cac61f81f1292a22ec42d8b6d0d3a310a5b6c3b118752d3656f81b313722d345b3cb37162e0e148b28b2e969b1a0418d8c610d3a2d341c28c66969b0c6c22a81f1168f318c63394950c0622c4aa488e30a5f1dbc29745d988aa591434085c50b361bac36f937505c21c2c4dc85d916722bbc58bc69d16792bbe1c286030a5e463c32145d9ac8a1b7c37584550b364dd417087090d3a0c6c2cd85dd0b6e591436f86eb26ea0b8408c8aa318c6319c52c8603070a17641a490c095bf06cc05c969515be468456b89b9166e2b0c2668b330d3a1af459e9371070a2ce492b9223161e14249f78b3495bf079cb4a8ad9166e2b0c594869d167a133459986df0b360e1432d85dd167216d491192e323252b6636f86eb0b36135426d830918da31242ddc693027e59248a28f55043e1544256830b0bb902e69c384552d2a1a0456c91a115be0d8456b8b3716721334599869d167a02e45878b2f27de16ec59a4adf95ae2cdc59784cd060a0ddc5998b2d2a4211f489b4ad988aa5a542cd85dd0b6a2b5c59b8b2f099a0c14599896b16592b5e18d8ac789b631820d9c1b31fde06cc4cfceb7133e2a7e75b83f71fe52a76a558a9b80de173c77543a1aad63fba190ca9b07420c84761806d159906ce0d9861495370e8422a85e106422e9c2e79030836706cc7f781b30e0a29a675b899f8cb60fcc1f68fe71fd218fe2ce85478b6a17721aec06b1d850bd64428447166106ce33587bf0e0a0d740d986530b6506ce17a81b306b9090e18f830716ce13345b441b39002575c0f387050f7e0e5414185472c861edc31f81b304864fe217ac8010cd626e43df870506ba115417a85b32bae19024c8c991063e0c1c5a0499196520c2461246418cd61c143df84550b660d8432089912066038c1928cf30c0633ba4c8cc3d22ca30ea320c7050b8a1904819439f873e3b0a4accc4b0c06313a320c45507360e54320831f063229743018b808c8311541b080a9089250742eb8345077e296455142f5937220041ae866b0e0a1efc22a85b32bae190422a969505ea038c4a2c4db064a33b217ac395073605cc0fc84552a3216dc02b8227247a02fc41282f5077e4fe22d9ca7d0b32186c2ee85b3123d190640095d70e0a19041ae475d817e4faa320c4550b8a0d84b2180bf104a1124320831f06320c1c5bf8b63099a05145bd46418bae2a8c18d81451321175e59e8b39166e2cc4597860303ee187c320435d8bae0d743ae889b1fdd1d763ae85d7158e0d7454e45d786ba1d742eb889b15ea1dec32d96728ef72bd444d85e12ce5175e520956b07420c84566806d1d960ac475c435d8eba25141ae8eb71fde57ccb4a435d8e0a20043df866b22020a0cb2187b70bae25642a584830ef60a6c121810706b925163ae899f0cd6200453482830f6e152c4a28c3900da3b0a534c66b10020a0c3db8703108f152c35e8846933f44043ae81b30f6e0a0a0d9c7bf0cd620042a581b28ebb11543ae85e10c2a2a6c7f7899f0679290680082b120691d760748a690eba3adc5208b3f00de308a520c4550e0a04648808fef143204fc14d89a1946a1124520475d94d211543828a7d10021d7439d81190f7e2acc4ed8fe523aa0efc07689a12d2a3cec12b9518934344044d0829d069e4c3a534c0e9137211543828a7d10021d7439d8ab313b629a41df96952a32285c12b80e302aa3a2a534c705220226e4400875d08aa29f408c87bf153e16742ee861b0b6e276cb2191d501da005c4a1829d053609041e68a68953f112488084550e0a04643df80dd01da250c14d8a4128612a767f7899d06ee3f9254dc5e111362a7484c499f933e55aa14ec943053926e654f8a9b1371230632d8282908f211c26a88c0933f28541bb899d933a267a0d9c4ab0366) (ReplayFast.packedGroup 6 0xf6a23ccf5503ba45f436382fe85231a3cab4823104563d4a147c5370256128207ec28f172203f432a828f052211e4a5484cf2c9209ac183956a899f11e407e828f052252a41b7956b0caa0c1e18389b088f3108423c84cf01fa246c95644cf88f20a3c148911511fe2a2223cc291051e52a2169c26b2c850a4632d80fc851f02e43528ad501f905564cc84db09aa31b207ec7bf01720a4435586a50c82173407e81e7133e05547d287350f922854169828d051e133c36892ad153e017c23c81b101460a0a368c6d10171133e5ba86d3099e21fc54f929308f22c7c81b487f963a0e245cb47c98f7e02e414886a50f922e423dfc99f01720a4435288fe8da31a945c846418b9a03f41488fa501721a94320429181720a4416e85cd0e0a0a4407e8a150f7e02e416a828d133e1b440958ca68da31b44369903e8f7f267c2e6870511fd0dbe135836e8523173407e8fa5050603a44cf85cd0e0a23fc07e964304e60a0c05c9645077e1efc16c82f705220a34183891f155a1eec2b7897505c11efe47f82c5228a2e422e6c5cd0bc11dee36182fa8b9b4e0407e899f0b9a1dec4ed83bf2a32285c12b8e8b04563cd23bdc0fd02aa267c3df96450ef629f44cd8851a86216d41418847889203b40ef477b81721a942ce820b01721dec162834514fa2a04126801300360a0c38d83988ef720042ce80b9077e082c16c8a5914fa17744cd8a810b6a11fc248812b2c6a14043bd8b1f0b663b123dfc7bf0b9a568c1f984d68f7f173407e859d0bbe10da3abcf4f0eae3f3a2d9c22b1f610ef62cc83bd0b651dee268832515551bae2cc85b3802e1d021dec0b92c8a0ef42d986df8b361b7c375869f13051d062f08a7d15021cea354c20b11291a3e7ad8e91045e3d42171c2e31fe916ce33585b28d13439449d464d84a23eea2e6c16d0bc1090e14186892c8505b612180b90b321fe435d85dc82ab055419580fd0c9a2e840aa8ba30b9a05b47f9468981ba09da320c4810c81193607e815502da2a72320ca9f17210ec629a84a085c759347f2412580820492164d461098d05b62f0815581724f141d8816d02aa2e945d086030b8a03f405c86a50592193432c8aa70a0e190c46a88e305c62dcc16e838b0c8119662ce85df2a31193605c8ba10c0617140958b210712190c46f885b244e2dfa320cb7f0e3a54aa1d8c16d02aa2e945d0860305923bb41f983ed210618fc84642c982da090e53e873a82db03f405c87f90d3e1e1c35d86bf02aa2e845b485dd0b32167435495d707220e342838b2116e62dfc33e830d0f5a0434164415581fa02e40b6899f064a354c4cf83251aae055453e873b0c063b220b6c6a510021fe43d886bb242e17720a8c68f0aca1a2207ed56b01724f1405c80fd02a205b42e284cd04862ccc35e87f9167a2dc446f8aef165d090e26d815082db2ce42688c6f0d7a1fe4642945f18c65024b4b9293228a0ec462a8d3118ee0a14428816d222d054605c93c501fa2cdc0a8815518fa02e453e84d518da1af43fc8c810e76180c75789ed18c204acb4b837f1ee103f605c93c50172171407e84cd09b62ce459986bd0ff22cf45b888df24e62cba07ec5c501722cdc63e84d518da1af43fc8c810486318206cc0d901f9176657a8c3d16561b6c61d45bb95462a92297c26f2a19090e0f782432aa513661bd943287432a641d08b53061a2d421d0c3250626335a190cfc704a6400218cc61f19710c1e4ea84d685eb4454a3095ce8487215c46c8b708367143458340b9817206cc61889b9144506ce05c81b30a0e26e4a238b4912162d0a05cc0b90c2a02e41d0824301720bd444d8af51fde17443bd84552be6275a17ac0b905ea0c847f742f5817218544cf42438172090cab586151fdd090e05c8615142602e40d98fef1722136423c8a9f1f4a1784af7966323b6166c32c864d0e82252205cc1b301721c142e2824305ea5a5461e83070cb630fa183c50723ea180c29a8c4285eb090c17a81b30a0e0c1c42380b905ea06cc2838243060e3b0c035831b148219ac4008aa315c2256c320430795ae2cdc2668b330d7a4c1c59e8b2f070a49aa121c0b90e0a19ac40082f50366141c1218307062e2d6c32d85c50a0e2d7476191f50456038c7d7895b083a4454a18431780de3b0a183c94516b62c5c35e930716c22d4c1bf926a848702e438287bf0cd6200417a81b30a0e090c4438ec31efe08ac23d84911f5e16eca184243863e0c6412187b716fe13343d88a5d070a0c7c18c8b81060e488c564424385c2152c121430794fa0c7c183831917022d8c5bd895b1eaa4ab40a28a5d0e7658e41c28603104a401a05cc2f503660c5cb3b91a10a5e02e4b4a8c3d0bb21edc2a58c388bb3141c61f94931176216c5b68c4312b630e205cc2f5062e14bc0d9850701721764423cb3715b22cba2ecd1a12cee17643db854b1545176618d8c61234259dc34081f106362a8c4ad8b46817314bc05c8ad7166e133459986bd26e20a0a297c9910a5e211a18bc1b30a0e17142cd8ac30bb25a5461e8b2b06ba591456e845526ea30fc18b91f50e82180c62145d995860bd443f85d916cd2b661bb91b890ff166c0d981e715b22cdc2668b3308f258d42da887e95872b0c17a45bb953e48c217ac2f51fdd06ce0d986150b7529a62e78f828b7729a42dd4a9fa26e445426084c30b7e)) (q (ReplayFast.packedGroup 6 0xb5a1eac3d50d8908be7ef8fa3045e3ad20cec5990a8d06560ce819503c513be04a84ee92e315248b5467b8cf64b521a9c1e306a60a724afc51906012566aea811292af3bdc85283f52185246648c955292731dfc49c495583e25aca4a2cc49166e31f4630813500411e6e149879a92731e1c3c7894892373b2c81f822f1f6d0aae76582ab1d69246690286428f271e1c3c7879312910a6e4f3829a920f400c7bd81851e7923e674582311e95235657a8b55065233a2442cf092b26434c1f790dc86ab023c1aa40ef8bf20d44077868a818f031cb214851943e21446ab838917f921461bf837d18391dce0fa87728f07590c3278276888311040ef46419df60fa4859462787320b144be454b811a1e0a282c0ff0cf104e609c891b163104e61be8918816b241c05a8e9d07e23a5205ac3f307ee3d92015c02b016a04e205cc451017101868839483220601820b6c8f9228d04f627183dc817302e428286bf0f6e296432d870102da10c409e84ad03ba1edcb21864f04ee0d442a545c7935a28ea282c16d0b762142242c48503610ebe09a87fe82db196c05c87b71442196c05c933b0172196c0b683af11aa1edc83583610da214144f69165188a317422a8895088e221453843af82da02e432d88d508aa1edc1b086d1088e27347d28887152a01ac1d7416d8caa190446a816c86af01ac0fa91dd05010a46588830f178505b632d80b90c4e0a4422a81e70f6e41ac2e38447139a54dc0b681b485230d5c14846418cb602e446a86270c811aa665b95e31999190632d80b908aa079c3db906b0b8e1b4422395370d5205b452a462783ce189c3db87010d761ae4479906b084a1064320812b24725a220b6c8ed02d9246e1bf8b268b7b0d442de48df969245945a1412d8d7604b21abc6951da6095c1ab46a99a461aa450e8a1f10fe578c0348c9713d632da320c4550d5a0b743238d130c81235635280b891372784764489592ae2b82444c06b165d19be271866f254d221e570943315c521fe57495e315d500ae840802b1dc5188e03586228173214405c84e91eaa23fa428c65b28b920fe29b93e48ff3077450247bf9902578c63346eb8dd6319c1bb8c428e831efc3fc874116fd1fe6191831b1aa91fd638c83928f93170c18546a99a461aa412b82908f7f2bd4676832916b51d0618e8ba28e6b048c0c8803f00591bae1c2837f18751b7e614916518611b6e243848505b917ee28785fa8da3132c1de46c3949a136c2668b7a814f029c16e46978d2e1a9c26446a99dda4134117909e8cfb142c485464785aa4d0416e42c9a55a0b222ddc3a10b7630e2320c1e7074a0c2c3c3899509060d6231bc7f5134e2e141b38b76862b2fcc5574311862a0c422ebc5cf199d175632a93808b9b27d451989548b7b17e439243bd8172570422880b8873f17042de432b92860a6a17cc3f71dfd0bd613b9642848b1254444422d843a590a0b6cc31184a30b456d8885185504b63c386b9132904962da897081fb091413b40d39862578c61440b9817203f49e2812501fa17340698c31165230d436d8c28824b03f405c93c501a60cf207ec0fd0172194c1de40fd81fa1714069865b024a0f1c2ce85dd0b6e08b46188b29186607c43d58559025a22cc43883fd08925992092c0fd02da112407e816d01d2196c06985c5024a0c5c09641e1851a0bea0b6c0d3173d04b66188c33185607c4907412596922d2c5a287ab0c3e191c90c88dc81fb034c05c81e7024a167450c833d107e1af435287f90e061edc53e85dd0b6e16d4af882432c6a07540e7814301fa11fc23b82dd02c205fa092c65b01a602e4a828a19050604942db89a105e9049635286bd050603a4b2180bf0cd6079c7aa8277024a58d40b6812d08f61b74049842c82db1a94335880105ba272c33e41258d4a590c14180bf0cd609dc7aa81192c8a16d407486a50892512c42385d5095e035c23d842c81fb022c9e6812502c1034e19580b9278a034c19582f902d9034e19580b9278a0be407e80d305a64e04a0e40d383c216742e2832b05f203f405c822d0c823fbca0e8ab3041629f44cd8a8105060d8420e84490bae034c52c828d130d034ea2f89ed12aa034c538435d8a921322116c39f1fdd078619580b9278a078405c82f9045a16641048740845b02e417c832b03c2591436f866b0b321bac354824283c3078416980fd0c8250720f0c32b05f203f405c86370c821c1434f835d045a2acc163895f14b207844ac463781fa0be43208ab3283a29f44cd964510a10cae31b841f06551a3e36182fe8c6f1a3c07e86d10c6e432c369c4490b811b4634780fd06ba18dc86588ff089216f67aa83db27ce16f417f46c7ad662eca1aecee721320fd483e422da09208b41ae8ece86571a3c17c80fd0b9a1904a0e8ab31fde0b4c1b0863714fe23fc1958f5522ca11246328c5b096a3172347c2f90bc11906074863785f20a0a23cc63708f10be605c82f90cb64f12116c22d04563c721aec2310456416a17cc0fd05f20b4c1ae8655283917364da8fee86bb0be432d80fd0842111c49c4321864240ca17cc45501fa0be432d89031fde0cac32a8ab306c24594597835d15c1133e76183ef20390be621082f888f3032c13b42f9ac8618b407e80b90cb619747f788ff21963d5423c8277099e15dc2de8687279a084417c44cf888e) (ReplayFast.packedGroup 6 0x11545e885cb178e0ca44ac4b7b978e0ece0f6806b09be1ea419483b325fd10e6059914d08721f6a3d2c7a50f564ee23d2cc7d0f4a31fa5bbc455165230cc6128c31026a011e26d80468497092c170433389b62d3a14cca3906650a5e14b829900464d924f3d2bf13cd00663d8879d0c2600625baccfd06362e82235c45508d52dc65b88cb296e70a8415891010e5614dc9874b7188aa58fc64d4b6f83fe1c1a4a2c9ed12892db65b68bb9190231b42328a1296db2db4287850b18e6119463d4b6d976a2efc23285fa96d301ec1de46578df2195c2f046678a2e1194333855f0f0e52b2156c2ad280d2d8e29d81b0968f0fcc5a349cf866a273c14f4b4d80d623da5a3c3e51e25088e1798222940b28147454abd968e33224ddcb4d07d60fdc78b45d78e5a05444669124862b03a419a89bb08a60c0c16d957b051a54dc36085d72ad60c54ab945d788aa0ad455e85d72ce126ee224845306060afc19a89bb140252c45b14a018b8252324ddc44908a626f450089bb16c52d9e872842c9403115422982b516c650b481845d788aa175c19e88f714022894aea806f02263a8c5e34b65897613a213ac2f304e92d8e22a84e917222d5e15a903096a34ddc6374b4da1de0fb47954b47a86632ca555c8f7155628025a2c48b14ed039e956863681b7010405480db01ce1cc256ecadd16b607bc6764b35890e122c2164b33802e048a125c5f904952cae48985032d662fba406c50f196d1dd63ba880c963b005c9e48a770f3a23d2577c74d0e8a184c4a44adf9d8e053c7c1429380460a4c2d44add83e207dc5a94aab902e011c65848178f5a205a552c2ed154a078a512ca25196927f6a6b8cb2918b323464796932bc5140e555850317da0d945fb450386e20df4690426184c2504c281456b88aa55f21b6c4a1093e12dc2b5436b93fa0dac1b688c495b70a7418044b9923a12e256cd0c3217a0fdc77b45bd890616f41704ad7a66232da006c5e70019104649d827d08221d623adc7810f121d6a56ac89304ed2b0e2dc83e0957f0fcc1f88ec69447288c5de4a4babc6340215aca6b056a292a2bec57d0aea177255dc4ab055247144624aad85aa44045564aaf84ae3ae2556ccdf15412aae6558bc906ce3282553c4d72b460fd44e949f58956323c4fa91b9191924d60478943069e24d24a6c27312992a96047834f26ca0a7250dccef237233f213ac27505c1163687c858d21ba164c86d458d8b1a163c86f44ab943612aa520c69d0d8125be4908eef0e5a25ba516c9cb274d12ae2558a2c906b135cad183e91069175e52090e10bad0db664f836d178d2a8e75d83f72025200e2e395728e13200c9644109a46209dc23c951a8123042404844a58f0e1df4384436b86d62312048c09109ee129254ec0af17292a664e984d7152b0fbc41a4933868a24cca5b4a8fac8a078a546ca8d207a164c81f4a8d8b1e163482040af899e02bc7634a8999de242c67e4a81953e55fa52ec3b90bc11c7e98490e5049a1c7c27e4a4d8b96575249ed5e312790ad62e885cf0569292eaf18aba935f276c1b789ae9483438461a44cf899e0fdc1f58ebc946f0e6c1c985350e32575a519c78d0eb52886104824284bb2f3451041f584ba07d24e6c25d139a07b457e4a138a1a143c63a45218a4206c2501d15d05de55424e6c25d03ea2dfa4d3c36506fe31624c4cc2f1862142461b493d9312354229ecc970a7a32622f4c5e9268a3ea2358d2ad0d6112ae5478a0283eb07d449e43a5874a12aa440cb6516f1198629f85430a8a358231ac4ef2b9d04a688181288b871dfc2e14633934e2bd22b3c58914ad13eea9594ee88c7284c44043ad8c6a0eb21eac77d14650e161c28ca881fb18cc1ea40c3818603f2203c09109f5000601780331e7e018c87e84951e9e11fc7a286610006104c7a184911e9213b4231886b0002001420f8f4d0016159c43e8406924b082c4924179803605e2168c32d05a1007e29a801e8d6b1ec435a490f951a27323a5c74b121d28ce3c48a3693cb1ec44f249f1861e27c2511cc790a1631fa510cccd198614345e747d38fa6027250fc6490e2e4a7c2d44a1386523422363cbb90d8e2eea277c1d503ba13ba3cdc4d329c90a5614a879a84770204994910b04752816ac18eb894032afc664436b870627f41b58bea93eb32545e0850f191d27ae0098b9c93d305c4a4149e78a5e0b821c2c37706d60e146944129812a048e09481230059278673c94e693af275c1c183791961275e5e7837717f92756a478cb28cf703fca10867b052d19363268fe4939717c48d7927a84ff1d8c13f49b581de0b82195c5f124f64fac19591ae918b27f46718a0119190ad66c595e31ab10ac615a82b1118a3dea158c2b1055e3e1a15acfe51fee0ad47bc47938efe1e4a4d6c77f2a65269e5ed8329162502560b88094934351dc0d5499f88b61aca488c91113d2428a3e0c0830f810e961d282969333045426d94d88c6f125c4cc846c862b18dc26f83148e6b066439a46778e7e1d2433b4999aa5e12824c8cc8718fe143c5de47c5a1f6127a3c8c52909410e9e1d3833486a715e48bf87908097012c3e2434783aa0d1c180434385da0bbc1a9834303c5261e52584db099a2c724c1c2c314dd032659e8b350a122cda062c0c50191018603081290361134e3c084d28b871e042e142d78efe))) (q (q (ReplayFast.packedGroup 6 0x356c2878bfe87c30e9c22993a70b42162c2f888332c8609ac0bf84cb019a0f8403e8b1f0a06109c20b818b21fa173c0378f191e0a3ab404193fd030a49f21f0c42302fe590c2298ca50be220cc13584cb0bfe0f8422484170c920e642b343e1874e108c0bf964308a632949d385a1282617c441984cb031e17fc24f846507c216a49148807097a459463e95bf18d10f8600d8241073229441f081b4874f108c22985f11066590c135817f09960e9c284847502f61c7a2b3cb2b2ae514262818fa5060616acab9893d10a1140e4c488ed13a217ec26eca1317710e9e22485f11066108cb21826b2afe05fc2298ca5274e168426585ff100e105c25e895714f20e9a25ec8ed004e0e0461b43a7a372274493b8c7486f30b7416d8293051a273a127c70f18ce310c1bc8bbe83c71e4c2c484e882ff17c40fc817f03c6486c127927b281e0e3c24391a283c705fc29c83a7017e05fc99695c303f217c426e87451336078c0a284e904de256a1d3c17f017e4cb40fc85f1074e13744cd838f03c616a40a384bd04de247a26ec1f90be203a496f43a78a7205fe2f885ff2c860e9c4cd873b282614dc1d481f9017e078c05484cb041625a4075844908a60efca2784dd2a2e048c120817e89bb25a4086836103f213747d2880722ca251226ec129065d0e9e0fc85f1015214dc96f432bad6633a20c7c0eb0b3e17c410593a70d3a063c195826f074d0cae2f891d5031e4da42cf93a7265a28b433982c301da0caa0c7c4790b3e4e9c34e87490e7e4cb42f8820b1292063c1de447984de590a128cf4b1f96094480241e983de0de4acf81e8887f2d3443f4433a43e4d4a17ac2e70e9a1d141c8838d0506258c36b897085cf1b3c421403b807656e214cc6d707720ef213fd669206d06ce29484e882131c3428489f2818f48c423c955b021103166528ca70a062fbc173891280fb1834ad6404f883201f4b2280c509ba13a402780c703fe19d40a28334818f59140cc812b0cea05141984089888e02e42e080878cb65232027d645018a106423a807d009e122c063801b0112021c1418451088e02e427481ff11960fec47f95eb0055031e05280c589ba59140f39297024606440cc80570256010439a841900fa013c2458283053202e203ec4e32c8a079c020807d0cb6506c062801b016e1cd413f40c5a64a09fa045c50f036501f6213848700fa50644f0819925220644b22804f091a122c0f380410b460bd4063866911e6022c33b85fd018a159a045c1e7011600b402b856e818f01f424389e1283206649488041018e01f44f08199032259140f3804103c6029428c832e85eb27840cc819109c659140f380410e6a00fc918843f0116021c17a407d89c6139cb22848d0916010409588fd00fa4a5c05b8427010e168c3c188f30cee04242198ac28f070cb45b7467783ce19a447984430bfa159e2b3941a8a431e0c1414385aaa214842e3437380721fa21aec59f06ba19da0d4d3cd112606a21b2c38506e633cc64a836519cd0dce3938a3b06e60dfc6714939a296020c99546cf8dee1b944c7463984de18e20ecc1d503b21b3a418c32f0779201e22a8939165d152e22a824301da17c42a5824c8537120c14d428988ea3fb2109c663040e084c4038831051125564d38c269273318c630895518b5030e26485510185051e0a3854a84471e1c3bf840904450bbe3bf82ef0749012e017804a8a9b24e426040d981b22782220c45516e1067e0cf8441136d037e01d94392822037c2a6470f8e1e0e1c1c08c3a8e1f2eb41bd8bb0875f322464a8c8f15ce0ebc59f43758e1e0dd4b4341958ec206548828a328d5f0cdca50833482df075c0b786ae934326840d8476382121d8a4acc59d0bbd24369e6890c925b101c20c81aa8d2f17f434b490d933606aa469c06f167d229e22284ae8f0b229c8a441af835e05c4599457591e61d622b7c0b905050fee1cf935c879f195414180e781d60ef42b685990b421954073857501d618644699643017e0cb42cf83b50f0a109c181856f016a243413b8959125a009c22983cf108e266cab08a1d10a227f40c183fb16ed2566229948d108e266cab088510272136c495490da22a5232469c4530892108c07585750b42167c2cc8335125629bc4de464baafe0624013432b86562a944e5457581d615d41de45d586f20ddc013457581ce16842cf80eb0b320cdc1978a77076a256c1cd857189565582073ca750c2216842cf828f01cd04a60d582cb035d039e53a86190892105c2ea84230b42167c2cc85750ae215bc2b6964503f20cdc1978a77247204a40ef80e682531afc0fc81d503ae05cc449882504f2590c0d8821d0251184607583bc824f049c022434383ae05cc56a429b86860a6a1aec7b30b361cfc308864b11a60d72174c1e70dce28f417483948fff42dc39690b88fe71d8495f95d684f3106c56d40279622009c13c8bce82931e843ff8149260909e626d827889cb22d40e1921084f32eac5138bc6838b198c079890c8293070c0de81c50291009e4ac8ad1178e009c5e5813717560c9426a92c109ca1fcc5e887e104f22e524accbc703de009c5e5845517a22eac192811310aa1fc4148c13709aa4e32013c02708a62b42013c95917a61144035844517a22f245e391f3004e0f3ca74829092b325645bd8ad0972b112c5e4495989be) (ReplayFast.packedGroup 6 0x591401f4317ac8a1a8a174d6450b710146b22805085c3591439842bdac8a1b5a15bd6450d150a66b22867884f7591433a4259ac8a197a125d6450c0d0926b228548846f59142414105ac8a0412119d645077103eeb2280fa842f5914170420782ce09ea100c3971ef5077e96284652b39048602a939e81ff59142168835080e16d40ef40f9a79a2d9a060c1ed24dd019e4d28066811f07bc5af4067804e28bc56b400b829a3dea002d6450531000616583372c8a590c12f82cb106e47c4169836101fe043411b820b0606171437986e70df20ee417489e7069a0844060828300fe023c0498393072a033419781810336570c29381a70e4e1c4c16f94b106024dec31b81210262167419d85a50002286455588c4800303e41008067000a00047648ec51d96002c76042019d7e40941f6901881f303e4596831716ba2d6caef8b5281f30554550406780ce05548178ec31e8e415404e87d10faa202445482170a2a13b482c406780ce20e440a8821046a08cc12c87d321a9019e1dd8201056e207c1038813046a08cc03390d5101e1f5c007809d01f23d12100c3bb04b60af415b82590bce164c103866324da027207fd64501fe0b0412485d70df211e412589b50772141410082ed12cd0806b2286f905820ee428287192c8a0b0407f82490402141450185bc8baf0b0419b45ab8fca172c3ba44b189c61af496241fd83fa12c206fd64501bd162e20e849a849759149b6826b0036088c125458989b645921f1c3e3181115ce021872a8adf3d3c80482572081159e2b9866888c7138cb1a412588c622045c641218f1a2004a648124805300a400e81210e21094e12990148a973c9487a83f721e114263c98a4687530ea47c68f3303123e72281c1851e49139622a8b38862b11542f083148063053c018829487530ea40c381831edd0ea67af81852189071639681c4806b00d41d444bb8b2603cc10944b39dea3c843978f1e88cf1cbc30588cd02a1113e2c985d687ab10b422384ae875300c401c8e94874f0bc44b642539f7e094c7fc4379a7a2180c3cf91e6869f2a143ab844f04aa3f82177ce8b155e3b22164cc8109b62cf214fc41f29190a56079866323a5080610089228187009406141d983ae0762149c5f50c71036eb2280da8197032c3b142498f1e0bba114c4e10ccd07d64e6854f03e9083e3c683d480cb115403240ad83ce083c11487b3147d010602080ad033259143c540d9ac8a03620d0c66f0941018600b806082f3004c0bc419d833206820c7c20d052905fe0208734820f189c1cd40fd8e2e1ad2077c1391439039e1cf92ac818b139496e40c18506019622980eb00ca039c21193a70182063c16b80fd011e4c3c2f893a700ca063c06080ef163a041c16b80fd011e1abc1248335089205fcab58b91018a55cc10f85c1059103f6032818f274e03040778b1d020e067407e417fa74e063c06082d7020e01940778b1d01fa05fc062819d8b522b0419a40c580ca063c9d380c101de2c7408385ff011e112435780c482ff0194060900081df4cb40c78107274e03f448b80c10be21d7403285e1065a0ee43d8819d0e3203bc44985a900360b6c0bf963508fe50c20bfc0ed0e0d041e03283bc818301942f8899b01fa041c93d94b725d20302083c0650be203f4996820b04de0ef408393a7123e299c2c48334820f019407340fda65a019407e964304de0ef419783370d7e247c06040fd81fa019441840fd8416063c07e861912f6041c20b85f123aa073c2118a1f0f36107c0a2932d00ca0ef419b87b113ed041eb21932d0be2082c137826b0d1e0c0419b87b112b61c642d480230cf103f603280c181ce4e9a032c17f00ca0de4b21826b04de0ea4265818f0416114c30c84e915de12cc7aa8aad2c8609ac1bc845302fe13a42598f5508ce0e9c13786c501fa15e410583a90c322bbc032818f01820054083829316e61762060c0bf07520a7c1a780c08967114c0bf84e92c8609ac1d3826f08ce1b1425d83a9066a0cdc97d828d0a95119e10585f106f2114c30c81e302fe13a40c7852b124a119c33f84b32cae0cd2259c3790c3224940c7820b0a5617c422981e302fe13a4233867f074e590c13580bf07523d5447f841f01d603b42248935119600aa1d3c5e102ff01941bc964304de0ea40bf84cb046e082c2ff87b108a61e7465282e10e161c642248b2b100e45945dc8c7d2596314a060c0ed119501961bc964304d609bc1d4817f099617fc07584b301820e9c3a285030dfa55cc0328ca508922caa281c3792c860ea4137826b01d603041d38745096605fc26585ff08a632942248b2b07c3285c7f240c1ac8603ac13583e108a6590c265817f096617fc65283a904de09ac87280c1165603ac1bc820b066a0cdc2f08a672ae503060608b650a9512ce0c79643075209bc135837901d61c641d384b3066a0cdc146838d293e566416b44b3ac860ea4137826b06f203ac38c83a707c317847d243a78dae24747d2437981d6108c0bf964308a629b42f8883304d609bc1d484cb031e08dc2ff83a707c255fc28183790966159c2848ca523721eb46408bb924ee444c63a881118a5159e3708c6c86f30d84255837914a112ce65284b30a13112440344b3a3721eb49128c8117722cdc42a9277222649e409b889918ea314c3b684b28a0730cca04956e897b)) (q (ReplayFast.packedGroup 6 0xae497b8c05170e0d9c90583f101810ae62a185450a82357c9848d2b0ef21df43da87b927da359c6b28c0506d215ea132c5410a8614fc330840b1aed00f601e844b08a2102c330403d88a2079c02a848d090202142a285410a7e111c6b48265007a166c20685b50a9900f629f8545088e015424080850a8235a49848d2d081e099424691371a32115458181e70c76105c0c38dc308f616548cf88610f8e451c15c8509171600f403590e51b450ae602a85450a7e521435086a719ea35cc15c8d74889715142a085430a7e35dc2258d5e88f7061c73f83f11d0d061e6e18e0700aa1254247841308fa061c2a0853f1cda37acb048e66830f582c43e886b1bbe061cb028e7488ef386c0c38e10880729f472e44018efa077a0fdc51b02ea07ec0d542ad891a0152042c49300ab100420180851bba015471482ad1baa11dc6ec96010826374a156c40108060ab46e08e290a8244cc447887b080202142018ddd00aa104cb068dd2855b100404284031bba015471482ad1baa12449ea8dd88807108402a42ad88fe015602a840308f600cc0428e29055a386a23dce29080237440428e59080611ea02ac4030802021471480551ba2396423dce572c02106472640558806386c02a80851c5200e4156c47b1c49015615680851c5238946ef8d9d2c1e4adc6fb88a500aa37e4434846f1c190ab628880e908020ab2288c403080214442a3447b8b2e11ea288c0330a21151e0748dd08a2303a47148597080202146ee8dd908f71e14b074403880202147148425082a37746e88dd32c1a21f443b886b10be44f46e096112c2d100671484010b26100c01b91eb2292144443188a92c1e11ec73384151ce911ee2018e290802164c288855b0a8e105423d8dea8a8f00dc2c991490a8e218a2adce290802100c01b85932292218c454960f1c36100c08683c70a3a163c2ad87908b1f1de42a28541037607243b5853f1ad2111c22485679b062c1c8d28c748807100c70384131c21100e71484010a8a202c43e88a92c1e159c72b83ff012e02142a0853f127614dc28e85291b0e304c6b484470892100c6614567883a1514405887d0a8f22a4b078e1a88df15142a1912a8807180c04c8b0a830f020c2a285412c06061a200c085080239642098e71010602142008e591c5215142a0840310fa21ac45496111cee11fc6fa818708ee3a12200c0851c52165c2008e7f07e214447438e7101230f94731964107e636ea01fc4b708760f7433080910aba00fa200c0371c52165c04284011cee4d6cb084401810a11bc0428e290a8214fcb1388631152144c0c284751be90c362328660855b03ac6c94085810a107c2138e291c0e165c2888dc2810b021420f8417084e38a46e98e4d1bd60ab472d83e923e236ba156d62710be222cb088e6708ea0f3c73483f11cde19442a34085883e105c2138e290a8214fc04285cd1c52109c20b841f061a163c04285110da9061e2a0853f2c0d02162a285410a7e37446e98423227a376442f8863105a21dc4548085080610042898dc700fe17940c3824d1b9e0ce41a282ad1b910c362b38dd11ba6376c2cc8651084644f46ec885f10c621dc4548085061a371c39393a68acf150429f85670b9b3934211913d1cda173443145678ace1b562a0853f0846582cb118e568b9b0614b1045678b2e1446522960a87431e4c971430d8a8214fc28843078cb618fa060c06b0182498c0ac406181d60c0c1868fa501d2018434a836f222a0c341818306861b018407484550d2a0c341df85df222a25642cc8834861b115418183bd0232018447f86f103ce0c34032856704850c3618183bd01d2018447f86f70de21b94b218695061a0e8421b826f0c4e546416a860307221732367c08101063f0a030c0612c86087c10e81f901d2079c22a84490b821b3c29b812b25521c42367c3bf060626e4183951312b220d2183c29f060d018607481f908aa0c0c7aa8449077a0374229839f09d214dc2188a5927ca01840958fa51372046414e838f068a0b9c21b430d88aa23a422a8325061a2daa362d0cb05f30be41f88b4685f30be41f683eb1e090be617c90ce8d6b00fc1ee415f80d607b445988b50fe21f840af81c301811abe22d8c208d4700fc9b346978c3e4922347c53b2795039617680e480af015c293468b88aa178233cc60323ed102620486968ceb19d43b046779e5a09547ba44ed9fd63fb42768ff085fb411c7a88f89208a0bf482546758fea1d62006cfb51e6a3ec47db8fab1f5a164c00646739d163a840c28ec48a073abc2818e9e82cb05941a0466f98ca578c63f43a7ac8a0e9a0a3d645028d0b9eb2282e685eb591417a435dac8a0d720cfd645033d09e6b2282788a9b59142a64669ac8a279a333d6451585197eb228aa48537591414d4639ac8a1b5213ad64504e912e6b2284b88b7b59142de4631ac8a18c231bd645129918beb228a5c8c4f59144da417fac8a05fa282d6450a090686b2281a0853b591414e460dac8a211a305d645128517ceb2285f2894b59142524607ac8a26da2fed645152117eeb2289848beb591451e45f1ac8a247a2ecd64514c1175eb2288ca8b7359143a74549ac8a1d2a293d64512a11456b22892e8907591448e4479ac8a18ba1dcd64511b5015eb228056867759143de40e5ac8a0392145d645051503f6b2280fc807f) (q (ReplayFast.packedGroup 6 0xec05c86e30f6e1094379869d0c9e085c26581e72c860abc01c832e855f12ac1cd9520855b0ab41f983f11e510ab686d83f71e0d0a1e55f8aa284db0ccc66642698f0e1af4333425984b219c4315955884cb249c7b483ed1d3909864de833084b754e409582cd0935094e15f83628493162c24e408b9096022c584850b1619091e2cb914881ff1a6c348855112b503062f0869d0ec20a0c075844901da03a41b093cb0f621d640608a7d048e03e4208824301fe006c9b395eb146a1b7a123c28301da03a40758a7d08262564121890d00022cd41de40f7858603da122c6f3066d089e4f184e883f715740ff41c981da037430541c7964a2c6418e8b128383166c12485dc837709b4123419f85ee16fc113801d056d065e39f8749030e085c3a980170aae590a0c3ca750ea21d4c21381b10cda005c2cf873f0d3a570c30982870f260d7424a84e901d61b1202dc24300b6590a0c1c25f00e6154208ec32111360fcc129410b865e087c121400380064a5206ac3b31961030638c8e5e81231c64a60405b8c6e0cd202ac8f30bf900fe2748b68807b1c840df8a5a807302ac052817f12be126487d810b06a2016a004c6070731001e0cb819e8007000c00385b500aa166c2ee865b000f01540038e2107ea00e2003c0070912381a003c009000e1084729400980120fcc01ccd9d000e0484001c0031c19002601f8e068007000c01f80070012394c06088790f8611bc01c8e2e8013001c20c803d00060024436887b07ca39fcb068e688013000c1f4846f07ca0022001c00301223852065c6f12a090306003842708323964b068e4c812311cc02a4003800e10840018e06807f1084003403987da44fc6d4400387ca000c42f886911160fa42379605007d000e2a085430072117c22e80030aca452201cc88d0f860fa42378039007f00241f3846f00aa00fc04891c3091a378a048c007227e38d201fc3e9055a365a01cc88d0f8611bc1f4805507ce002401c8db92386368201cc039111a1f0c2378007227e00f41e48e36807b109c0034009800e36d489f8e30800f032c20a80cb007a061c00380091bda0fc41f283f31be6379cb208d96801303040038009045200f4060800903f611442228007030e370c3bc85450a86301469c80911ac500260608451088a002400380cb030e370c3bc85450a82229c69d8d6b007e02460c1818524160fc473d403f830e370c8cf88631152150429f8513104638e2004c0cb0012105c003847a8013001c0658187082e024473f40078196370c0c385410a7e09940038009030a144c45288a91116218cb02919f082e032c731803f1ced002606080cb007a061c6f3843b0572365c1fa8df309c258b2003cdc3030e132c065803d00aa09140038df3082e37d48cf826110bd001e6e18187006e1de43b885450a8207040dd81c70392150c29f81850a26229445588a9112221a43f687d910c60fa4237919f27fa158c2b083d3000e0024942809d023a045c06a87df0fb61f743f8917b108a20749608269054a0abc1a0823f04b50ae606080cb087613849bc4265807a37c406581871b8601542398e752c0a21ac431919f082e3a12130c86908de470c6f1424587ce061a065cdc3019600f423b8dde819714a4060c5410a7e032c0608c130a8a35a46e18449160e026466140cb8a3a032c22a80c11b86151429f844707c5032e0c383c700aa099412292290816112421681e70b3e1294130929f09fa075c2d486710b02110c14384650ee207042a1853f1a5e587c5828d7d01964a6466942878b3e1d2430982e90991091613280c11b86151429f8c091ae20ae420b824504aa0c341438d3c8573061c1e38055085a129418684fc84cb09942a2853f089232e2143c5450a7e0304604877126124b2c6964265830e0f1c02a85430a7e1164205842d197e129491b4245807a370c6fa81851d09030601e80550182111c1228423036209949698e5c84cb0154122803d084606c43a983610bfe030422386810ef21dc42a0876b0a7e360c6c38737120223649e88cc2848b14dc0608449088e061c1e387790a8206ec0e4876b0a7e10b42058566818303042a0853f0a8a35a4330803d030e0f1c02a86810eee06ec20a81b106c22e2c69e84650932132c2718d7306524d62060c5410a7e15146b481750cc21494b15403d84ca030401e80550926120424684fd09fe1e1c0ea92c50cc2111c252824484cb03042a285410a7e35a422484471b0601542a0853f160e12042a18d77091a44dc68e85451ad22e6403582871b0a118c1eb92b71b390306222805509261234240810d04ca08a422880c084cb015424684810a8a15042a18b891abe34ec89b8265061e345a132c5450a82015469d803d0ef206ec12284510bfe4d346b540858b824d7201ec085021a0154340854103761dac29f8481091a00f4132913705720d9c21d84630982130c3c381d50a0234746c28b9909be4cf21b3c08500aa1204246803d021a099415c85450a7e35c489b8d19030e34f42a2853f17160c3c3bc81bb038e00841f88214857315142a082b9087608a46b58d3b08a62c041b3855f039e2e24b3683b31ad90d9e3bc85450a8207243dc8d6d0c8a2e22114c2290efe100215cc4c1135a130a132c2650183061c3bc85450a8206ec0e381c90a8611142298d5f1ac62bfc69c93091a56) (ReplayFast.packedGroup 6 0x2c9418d8c00845b25e452c420598c2205c63e41db89c61da20aec5770ada170c4c6403380663aec0178f3e82031ec43ce82168043008465840d78cea0e6a03cd1f121f9017e32982e680a34f142dd40378032035c17140199e7619344d8865500a2107c7f383b702ba3cec7dd8ff10102105c7f585eb006e3fb42408ff70b2e589c42f886310ee23442029333085e13ac0ed824700be15e42c38a6d003201e202fc48102023eec102937b00be3f448a28663117a169403c86cb0ed2200498f874d054227ba02fc2c5045a1ac47aa805f26cd091e7f783f11fe5076e79d8fbb1362105c7f5815d1fe21954028841f1fce0a2401bc037094e21dc42f9149048e16441998ff680a326c420f8fe7136219540ae81db094a167c72e87530aee15fc2f68321058e2774141947714560144075860d1e1e3fca190c83d1fce3de47e880f306760a84190433b86e61644199c4031fe5076e7f38f3b02ba3fc47dd8081107a076c7bc89b10caa3fdc12388ef10be219c7e888770fb2027406684171fd64ccc99b84eb09da10bc8bf84a109c21162190c753094a4fe20aec423136103c63d082a101e226e419040f1854226e426d854f066621fc26d81f1292a22cc3f895df01e2009c393833b1416057219dc0a90542043429b82b886671364659845515d10c8626d815f28f102ae0558044862f3264a198c96861b16d4a27430b99ea180467e42ff81d2013a17dc19303362a3a114c51704510bd63d8827c85ab2e5c2668ba4857328240d842afabe657da151c4550c7d0a760708316852752e447f42698c720a72133c6fb0f7509661788242848b07e4388422d858a508210dc8ed280108664b28458841b189436e86e70bb507b64aa940d184d078632982f482871314260814326cd07064678608835f107c7fa41a7868a2582019c03700663a2a0c3c3231a81030627d89ec8037030455c80c10c32184c30b801b0d3a0c0c032818711d655c42ef8242830f018400d83030412083400b8a59072226ca060c01b0a761a7418187b10aea061c03084552b8603020c3c7b10eb215d40f385e30505006e18181a70c2a14ec1c895cd030e006c2aa80a52a71061e8cb818705ad006e008801b045a160a051c1f92522005c05181af0361069e181821919bd050609b81ed00d610e208ec5e3057903ee3d484df23f5035e0328a74816f0cdc19786bf05e217c4412409f8b5e086a020c4530081017606686cf013d01062d88455008202dc074955f052601744fc87890f0203aca89950514fa07041de89e50606034c47b86a900de12ca02ed55f08aa0a4c8de80b7008203a406e80ed0b621e243c0878f01d6544ca82811914fa56940e083bd13b627940d38a19065e5344232814504f2017205bc041023a0d8407484550c3a171407d83032a0a1bccb2195a52abe09bc06b832d0d3205040d380b701a623dc354879f0b0a01bc53d8cb0834f1a640208a1928960a3c02ec25d00b9050607584d7283a0fccad1413d8cee3e1207dc0410c21035e22a8293237a047406e80ed0f12091419781190f2a0bb40ea93f90d1e199205bccc922ca32ca020d55f01d2201422980b7237a11541498267099616c430e80eb0b8a544c08c95a501f601041b080d7027a10dc4d88835073e517c9f089ec827b0d843c786df00ce1a5403082fb051a258a033d44711ed010622a81190b62544c13384cb01d617143ad89db024201041f086de80830b543c4861d08aa019c32392d526e6097402089fc80cf0a34a9b8066824326e446240fb8f12187415080d706c20a8c3ad82b127564b5425540d781d6171422a80d727c24594659843718c5035e22a8a5f1362034c47b8abd0b0a32c205bd1bd016e0474652880508aa099c26580e901ba03b43c487810f1e03ac22482930d1e04f406b848b034e064c19d80fb05f60b1409089b112de1aa2090c835137103ee07d812b13dd035e3c78121107e035c547413d88aa0462090c83f05fd035e06b8824823b16c422a9512816f3294402845504ce03a407691bd2a96329422b878f15ba0ac488089e90a5e19ec17f81410245017630e878f0b8a115422991bd008232cc5a58cc9121649ac18d830308822fc40f08c908083009c652937d19622d249058bef042a0c3c18d8851060632649e38c8e8077115403d400788aa01ec32d80070842523201cc6f50d89002638088f30d7e283a003c421088e00e401d813d0036079c004800702fe0282003c00709c6002401d80070dea10842128447083200e409e805d0b820f6c1b692fb065d002601d80070dea1bf42108425088e106401c813d00b2017400e801b0f6e0cb4aed824b2a3601040d087170c9200244bf404188aa0102003c2af0d4a108422385c105721a742128419007200ec09e805900ba007400d84550242079c00380b702fe181c9dd951f0c920d92003c4550076048421084470b8200e43db82590caa079c35085330d3a1b8c228813d00ba007400d801106060f64523830b0c62120425694b1016e001c08e8a4f075d04f609085c10f6e09a49b383df07ba169409e87b70dfe195431d86a50d960c3424094c8861b240cabc90310ba624a44638ea91e022194424403b888e17042108455007602e2157c447055d0bde327821685731bcca0b80b88073132c2238039055f196c4e240398d4a108422385c108aa))))) (q (q (q (ReplayFast.packedGroup 6 0x14422980650f124b5430e85ff08460114a7281ed079e047c0404045832e134a016c01500ca00440c0964304e655c412f91f12ae60f0c0548417083e27fc0c58033047617ac4ef4015802255c4b21827323e20054ab9806501d2108c4ff864b03150056aaf95710c3a00448f8806508aa0c0c2ff805108a6329400a80e9269a0944502802587ee201a00ac051269a30a2008c45501d2108c00891f100ca590c12180ed01ba571405b82cd0596105c20f8453093e01142508105002a504c0128267286a00b4547821d066a1ba427c81a0802b004403284550e9a1d1402d401188aa107c048964304e6097caaf801112c61e043c785fb2ae21e2430e836123e20c0c2ff801500a2047ca46824b13b258641da80818996201a00ac3392ae247c403283c3031602047d4891b2c4e217c448823f0bd6105c4ef401188aa02448f881f9084617b420f87810f1e17ec3c480652c86037412f827300e60044536861b082e0f3c0129239012a0cbc1658015024e09149f2849f1346549a04ac095057e049c4af409584d24fe2008c455012247c40fc964304be01cc13980dd0846107c3c0878f0bf601941c78391065e0cdc20b80950142004409180aa814301cc4fd87f912be02843e24091815210ac21484550f021e3c2fd957112c602440bb817d2c8609cc1a3832f066a1a64165891714da2a1c24f409192c61e24032898b06be1a64072832e80b7590c12f80730202016a03dc2830d3a079c32d86550a72454c53b8287298a1ec404880070c9e590c03d8505065e066c8ca90e51669066e34e88bf0916168a03dc6550d3a14e40cd865b22a60a1c03d83030e261c54a6287b10122001cae189a103520ca20cdc69d0cb6195429c9153050e01ec18187610e26531462687b10122001c32795c3039e07440cd832f04520c0416983298652231415784d686530d3cb32936a84530a645548023257e148210cc537035648bca6f416f8b6a05bc0d58969043107f62388f47079611f420f87b10e1222e48f885b51d160fb47a041d79d123cbc1fb8f30817b02f40aa8ab28333276c05ecc311652308c0788c3680a30a0c63180bd177613940eb833b037e29fc028819903fa08a42708c8518ee267c89b41d798fa0d1405e958b22c902f60eb8c8503f202a429b80bd06c20da48d18c5483af570c00d8c7d068a578a05ec0bd037e0ca419d84cb068102f627284df08a60d0205dc1f903ae02ec05e812303550d1626583288683459463e433b89ce0ca6194861080a30cd40df85e109be066427080508653114c2728c7d09b60c0caf18c7c85cb1ae433f42d791420b720bfc5f906a901460bf80511fdd07a622a8b8117fe045467740a185f602820f1c1e900ca11543c787870efe114c90b86131442078a163c01901a507a60f48c4d232e11542a4845309961154153c2b51fe507a6229861103d213a2152c53505ad07a636488fe831b11544c040b1816233045a581e9199213440c641e9969602c46608453088a2bb40a08cba816302c45a5418d9866289c65940b1816232cc6198a29199102c60588cb32606333c1d9845315d902c601381e919a232cc4fe80b119360c3c1ce8cc9054e48ec42988e310b2213c3fe850d05ca3084485818d0d02116c664810d09c20922058c1e919a2009c659923b10b2213c0a280b1199e138c25882a4816307a46688027196648ec42c88b701620ca466484e1045244dc4cf8cc4854f08a466242a5a26e1abc66241e9804e07a41528cb319221a7c3d882a7199206440ed8cc5060619f2153c1fd05050a9666782a5199207f465983b315d90a96667943d1176216cae98cb283d307a4664802719660c6c2ea890b0a1633140c88883199d07a601381e503fa32cc576831b0baa0eac035885903d21f8c950429d92c20a9c152417b88fa05ea0d2d1f10779068e1d98b36833311542728b5118c5064627182c682ff23fc19a8fee809f03a405281a3002e05fc210804f118206640c8829d0d89013e02781a3034a06449874331acbe0cc2096c65502590bd616582cd093d067e1c385c8828313540a040298efe067a00ac015005107660ea83a682df07540b741bb8d3a0bd2046c08d037507360e681d884531384114433386c22aea18ec361070905e64518a36804b00940bc41a9921a06a2159c78f097107a618d81e882df05c40b742878f6215d2057c4cb015d0996132894081c30a1c49540df81c2037a0d3c1a705610a9e15382b31eed0a967c38fe3054a2582103d231017107ae5419546837f07ac0df95c118fd07ae18e81bf986a0ccc2a781eb1322321c5de8207190611545728773257606fc39e88b0840f07ac6438333177a0b9c61a41eb986a0cec2a782070f4a320c1998bbd03d60d14511881118e215641a088ba868b0ccc5de86cd18c90d0642d93fb18c90cee1998bbd18ae30d41b88c651036216445b87af1675081e22a8ae506662ef461a8099067631e41038c64867711545728333177a30d404c844718d633943f088570c2e1ecc38b85230ebe0d8440d8c648667319461a854f0666321c1bf956b22c90cce2a7801b2ad619ba190c4cb0c210c762288c7e85cf0e240f5850f0c0619e43b79686858f1af428f421586fa459203ac62103de044c10a885907d601d20a6c185038104f626b89b1029a04f2144d465152e2d7418e8ba6848f) (ReplayFast.packedGroup 6 0x17742d28a7d0232009437c82a30dce08cc2298449083e104c210841d00260f3400780ed012a1b2c09f820d02860e8431a92ad00fe11fc1978079054201f439391d12c86097c05780fd1d7e3af47588ea11d6a01340bb40fd82160fb42c98f7d00623f5a057c01301d6104c05780fd02170fb481140fd819a054447287eb0fae07cc1f68f7c815f3afc7588ecb1d423ad41dd85e7097501f639285bd069a0b6a024c453083e104c20e8013004a003c07584550e1229dc02484a30d7a077c58f807d09b602bc262847f16da173c56f40af804a29dc20f87090c2203ac007845303aa051419780af097e092416082cb06b6310480283f71d71025622a85c10bbe025453b804900970f0431a826b03b101264c38153008a061427e872d08fe3e1a007c41d205e03b406e841f082610840098611004a003c020868d079a00047a386f90d96033402582e105360122025c0fd2069012620f84130842004c3088025001e0104346845512b200047a383cb0bba0a8c11986cb019a092481a80fd065e4ab41a98717063a0e6c800400f819a107c2098421083a004c308802502161c240b782450c221074209844901d60cbc00785c105d6012402541118bce264c9b0404ba05e4094761901d1fb640ac041804a809311fc23e8946801f184419782df00260c0c209845301d6115406689031d860144017902520623ebc1dd80830c7a080c02485ad2586064440787d70f96003c9b0809d2bfa04cc08886eb03a60812122c4211e8d05be81886110606112422980eb099e17044818aa082171b2c3529035205e3d1c07ec2a10e5a054447287d70fd607cc8128f7f089e0b2c55940258c220c0c2298455004a17845ab40258c2200942298b91226e0cd2012c41f01d611fc23e82288027009400983030892114c07e84e908e20fec47f40fd80260c0c308402581fa004c181841d0842107c22480eb004a1c1424a810b04a2004c18180fd004a1c1424a80eb0892107c210841d021646842098453092a23ec23e84fd163e152a085c3032cee468400d87b12ca6290c4ad824b02de042a012c48b0996009420e8421089209140d8836104c5042622a968f1ab604246a6426388a61154028880722ca2cdc63481ef2b7d0916012844908a6115465286c7004a1074210841f07520d84224845308aa014440391650d2e31a20b7cf6b0a0609140c28f9882a7261c0228b1f0a1e143426a8d7681fb1714009830301fa11542f080eb09c60ef207ec02508aa014432188dd116e235c4388449078e114c0aa880704c631a463683d107f100960098303083e03ac22a8659083e40f4075841f002608c47644013883e004c07e816f207a1154028844908a606440a98025035f4d34aa9861f10b228c46344191966e2cbc1fb95de82a707bc0a9880682df004c0d784530b8a0004652845500a211242298919100e2b1c59740fd883e03ac7644013883e03ac76480eb083e004c22490110b8240f41f7902080870b2c17040138842107c7a6841f01d63b240d78001083a107c07e90388003167422a85dd0afa046434586e712b2195c020841d0842104c22980eb0002010c0b781b1002604a63348242808707e409580bb04f20cba000c1f903aa4f948838129008600043fc832e81fb01040d7868b04661c2c20f8453032209cc0378b1916fe02dc28580fd16f909ce22a95768323114c65285c51232114c22a806f16462e840c281892bc65a1c15d84cd17522e6c0c88b9284d33dec559814f05dd094635282b882ef03cc0bb424785720e6a122d0f507de43a211fc5cb0b9e06fa114c315066d011e02384cb08aa178422982a6836f11540588453004206dc0ca421f899617841534209803207461a590e4808f0b2c19b402188aa02c447b80470041071e2458704812b3134964859d012900b6165802c83732224570419b88aa02c460f837d1ab5061e0c388d4832f2ff408a8cec832b28942d58cb12aa62934512417787761f02093c2c50ae5048e47c8f3a81031ec4040411f84de189a085c10b17b62c4c1878bd68217040458c83051629040618d830917cd039631981c70646091a06cc0e913b502de5c28b4305ce2c62056d1f101961a341de40ab8c3e028c0dc93e08147187c8ba92348143208c76a4095841216dc295931b0bbe17d4a7880ac81230bec0ca40818cd61c0c40081011899013e0f884db27c1011616a84db108100b602780d8802f2444a059560802b43dc79383ef21d5004653a842308aa019400a82430da6115403280150486011419a9643002200b410f801708a60c0c65289530102400451c84e912d623c2040c91317de16ac653401785d6005c032845506b2252c252845311e228e41e74045808a11540328015048647c41969115010218bc241841f0d89020622a8065002a090c29891f1008a0cb488a829e808b115403280152c86004400b8337021617640228819008a004422a8065002a090c19782eb005a0cccb21810b2a260cdc00b91f1090617bc1dc85a1093e0f140da404588aa0194b2180150216544c19b802d002247c402284830916138c06381b500b70dac38c84aa808b00b422a80652c860054085951304860cbc1798337002247c49e4841f0ae100b622a8065002a090cb218011084600b4197821d014500b60088423015254e200ac0110606557c00a802d08aa)) (q (ReplayFast.packedGroup 6 0x1084209841f0892114c0e6896912ee0124aeb8227094611c41fd804b271e0e4c66f829d067211847bc404b85b205844cb893280932274123400fac8600042298489001e1ba437d8025100a0c0c2658013083a108420f80eb04be02fc03980ed079a0124197804b04d6197c4af830104824f941b580d7055255cc550404b81d6107c210841d0026000401288050912003c0768049065e138c1e5825f00e63cdc0638179048e0eb4347847880931ba437d8489065a012416d811f1e6d01262718043018e2a62021c1470cd1009622a80b1004a0a8400084cb078e114c4dc80d311ee173c03783fd10ea21cc42d88b5022656cc658402588a600042658043004a0d8436f4043804a0d8422a80b10002132c229812100860c0c244800f065a23dc0188317026a27c4a408cb080870004265845301d6019c2298121004a107421080eb08aa0c9c34a80610d7e009c02180491f4a13cc168871c8093114c652802708aa590c0f380dd06c202c400084cb078e03ac2e280410b3a256453e800504ee1dec385834d050a0ff44378875108a216c0b29225193d010e118822b04fe25642d98f73030a3cd2012c00109961074210845301d606c40138e9b004a234c018830304620b74065827e806301bc47b402580021224210841d03620004265841f08a61d844fa82dd0606034a007c0eb083e08a2000c1e7083a10840188f49000200c400780250c221074210841301d6010c024868d0d4a1a7402586490b8e0e5c7ae83f71d25012e210845301d62c7c0eb84db029e26fc1cd8e928093010c0008031001e00940098421083e112422980eb04920124384804b09462db40c585c104c9012621080430c220924012804d0062003c1e6841d0826115411986e705461be408c8a7d00924ab42328635065e07f403e404988aa046437c86e712b2004c210841f08a63d3c39680450376290423680230251010e0008031001e00941e68611002610742108413083e112422980eb08aa125423f804312b21b9c0a18f4f0e5a01145208127059627ac4af832e80871c2453b804b09fa2a7c58f818b09b6137416440018062003c01286110026108420f84530086012424a847f02560cbc00091370e12012a024c0430c2203ac018800f004a004c20e8421083e1124229845527ca1bb402480010e12012c35e84c70b82062c02889890c06320426d80c8809701143968f4e809310840fc80250d4a0172021c41d08423d24018c031083a18440758043001e000481b83f71d89010e308803103f2107421092b3001e0094009841f08a6010c02486ed1186012c352825b2caa11b450c80450afe095439681a91f9d012e21080310092010c0fc80250096017634e82188097108420e86ed08a6184400780eb03f24acc0128013083e1124124800108da1c242bc804507b61cb44dd40498086184407580310842107405d800f004a0f2c1e680130826107c2248453019a125423f812b065e000438480450e661cb402487ff217615bc77e802f0221012653b82fb05e214649f382ed02ba0b940619642808700c4308804308fe04aca644043804a1af4224861101d600c40c0800f07960f34009841d0842107c229845527ca1c6c37681b121fa59b426383d908fa170415188bf151a0ae415082bf0086032448d822f0e5a0a545348ba880872b7c02183f71d41010e0a78ecb038a3ad2018c00f004a0f34308841d0842104c20f844908a603ac01884950d1a1b8c377847d0d4a1a740218049140e118ca688a4709de0ba40bd8ab1163e097402d82688093261c0a98189030a19241004043804a00c434e86930d4a11f430886ef0dc6003c346868107960f34181841d0842104c224845308aa012402186c3130e1e8c1c09475073a214c47187fb0e721c2c28a84fd030635a45cc8d8300ea3352024c02500621a74352847d0c221bbc371800f0d1a0f3420e84210826112422980450087281c23194d109de0ba4558805b200500c60078025079a184420f8453009a012402586f900ba00c402281bb14820374076828b008500c630880eb08aa29f408c80250df20a8c373804d0466003c1e583cd002610742108413089204fc0a183a10c6a4ab423f832f054201f48e88ec520763e047ee859300610176308845514fa046401286f905461b9c0268233001e0f2c1e6842108261124393805d02860e8431a92ad08fe01f4197405d8e4e184422a8a7d0232114c1e6841d0d86261c1c0900301ba03b402e80438086092202ec0ed01ba1074209847f051619244ba404b804a0134024861101d6003c1818013083a1084209841f08a629dc04a845b08fe43f4057804b0d86261c0aa86b32afe0b4c41586cf00ba1f4443b95fd204d012e0578025001e1844181841d08a61af40ef804b01fa136c587839d165d03f65dc8ab518c102be012841f0e12003c22980450592012e3088025079a10742108413089203acabf80ed0b82012a04ac02514ee107c38480eb001e0f3420e8453049202540228a8105910256308841d08a603ac06e80ed05c20b041658095153e59b4abf81d506b6294456c40958d86261c1c09002809b01041da40498c22003c01283cd0026107c22980dd01da012411986f9009a261c0c48185015e092417082cb1482025480440af88fe0a2c7c38717012b1cb4022404d8796184407584550092) (ReplayFast.packedGroup 6 0x13a402b82c5228a23fc02340578002002c28380eb00a20ef4009845309d2127c25b800b01d60ef400984550bc20004a4640518016141c018800101d60b2c18a8013094100c601880110d82002a018c2dd01d60ef423a800b0026114c274845508920fec47f821e804b112469f400b88aa00c4058802508a636340058c1b07122e840f28d530f46444442c884f10aa1fc40288325000203ac03782911afa015c0338d1f065a52cc1cc8ee080cf079409a808f02ae132c08686a5093a116c2328c211b05015e22984551742014403783250016306c0f280eb1b1606342f085d10db203ec7758681021a004418a4031804a002c006c45308aa21442248031001a187c02b85cf156e16149058b2080af30c43018c80801b003465c40318892114c4288ca500621eb4888954710ae187c46c95ab18d100c6229885101d611546308bfd19622dfc2e7806f00620194a0984232a263be47918399084e01c46a5403188a631845bf806f089234f430f85cf1aae32c45fe885101d6115477d8f29073201042f080050e161c8c6a58378804b015c005807500624aec457889f11661fc4173850f0d9a11540398d25004a01441c487a10002136c35b8d11051a112403385ff0c0a02546a6921303a648b43868c21012e026c08683ff2c6e116c2168681093a027c04289aa813f11542248d3f04e603ac6a381b324ce0f44196822d23363b7a04ac45500ea015c005803105ce143c3668051004a4aec45987f10d6e34442248d3f113201cc6928453194a1e840be807d051a25f4391914513565a5c3dd827480fb11546a381370a3a10d2033c45500a209cc075810912fa019428e8f24806311540188bff00bf180c033403188a63294224805f0062009202fc60300bd015e005807d00ae02545938a2918050256005807d08a6329403a809509b603bc5c2881b10ae112446c883b171d025622a82390ab222d445d88d910b64fec2e787550c3e11246a1407d84362cf42c48c6680eb01d461b8cb714522d3a03ac00b004e115405892bb0a1e22ec42d923b1852112465585cf023501ce1ba92bb116245dc287920904aa2132038c64926e6105c08389a90279017e02f8071004e0dfc2d3916509b62c6a02fc07300ea04e41be805f181501d62d3916509b62e3a039cb4f00be32f2038c50f070207aa033c0b708a63294224806700e20b9c02f8d4280e3017c655406797ee017e26d96b280af11540cd8ba90b12356a018c37f0b110096229845501de2c8c5d092551701002e02f805700160c0c018800108a61154028802500ce132c14740678f7e180c069402580160b3c012405f801600441c880e916c60b3cb2a405780ae0e4400580112b6a1aac02bc0570892002c181803108a6115402881ed00be019c63095bb18d1019e03384db165d019e22a805108a607dc2d381af1661017e0f682628017002c074953680170c84005403788a611241cf8a34801700dc00d80310892002a02ec6d122c9015e07481f9071605cc970404988a6237a01bc037006203a400c804880971714027813b1961012622980eb077a132c0694037806207e4000845301d61154032803701ba590c1de826f04d6132ca82805101a629f400983430f7e2a3c301830d124100de03280310002114c075845500a20ef426580e901a6559c30187bf072200da018c0e901d601241de84cb00c2114c22a812b0096019400c80b10062173c775805f03c22d8a025c0e901d601241de84cb00c20604000845300960064018804d9dda3b8c0508e90809704ac0fc80e925b60004872946c809304ac012c01103f200040758449015253843768537059a06ac250842d062a17ccb42401f88a61154058846b0031004e00f80110025007e3d8869f01da00944ae84f311e60a941c8838d0092149c00f8056809303a434c800108aa0122012c699057a1c64074800108aa0094024c24300ca1a22012c69909c60af42e280e90996000422980eb08aa48c429883bf004a0d841c88ca5089220d405880270092282c6558cad19620f44941404988a6482c8b28318804b1b6cad840138d32120c19686e90d3e138c0098761090e0b6c0e491d080271c5c19687b10d321a7c0008455059616e417a81a1004600745248243044202fc076828a80171154028845306c2098c02486de80030004245800a801f11540928d3f0b563502006cd710c0635d2005c0010912003c01280010996004c20e84210826107c224845301d611540058361001a26c409e882b0eae1cb4025801b009a2dfc5908ba1171622b42e285cb050e2e8a026c4cb22ca2c64285847126c62df2025cba522ca2e12005c00f004a004c20e8421083e03ac22a82e3056206c416e876105de038c255800a801b003c01280010996004c20e842108a603ac22a8361009600344b4817f133609ac0268a7d1f4a0144024c60313a1003607584210096097c105800f00021074209841f0892114c06680490e4e4f2c026877d257e1c4c06b807f00460a8423880a705be0e7c1fd84e9079611e436588f30b4a16dc02e800d1d96054447088e510121f5c0338e97013e3a32033d0fd0ce60272006c0671f0e003403887cf21a9019e0a888e110124354006405d9fee3adc17e81510f9a4352026c41d083e0004265844908a61154aeb822708e217841fd88ff054d012e0078001083a))) (q (q (ReplayFast.packedGroup 6 0x22cc44c80171a9a00840f488291a8e4a4c2328449010a2452010c45503f244640ba80dd08b62a3c97981451a8d005e22a80031ab2114ca94800b0512003c0028001001a005c6a3882710522f8c340810d08b605aa00bc00508a611546ac9529001a112400591a7066e1a0a006c00b08aa27545ff81e903a5000e26d800f001a07c4002800b08a6525445988b10fe245dc00b80030606006c19180e508920e0c08a8169073e05646a781372972039c6a44003802e07c4a4a88af108a22cc3f887ab001e001400585ab251e4b9c93385f7021a070c0de8d4918021b240fc8539243a06b407481b11a9e349c1b0924522c20cfc14283310005005e22481f1292a22c48bb800f001a0014005800108a603ac00b830300360c8c0c3839f01ca187c1c193e102d217146a794b90d89005e03781f10b5606fa007c1f108aa005c26d80210892003c30f8a6b27c100866ac80771a21005e005832f001a001400981bb002e002c22a801b0612040466e8d0d07065b3a00bc0050d3a1ec40ed801301d203b400c81470a6a1fca006c4db001626e422a80b103e2525445988131852282c2e78234800b002c2298005001a008400b8a5f089200dc030845518c6180c59784db08a6201a01bc06118cd005e010800d000a0c0c005800108a603ac22a8037061e0c6c0f780171a023414670844901520e7c67c84db0c3e5acc8b2804f04ae17144a74017800a002c2298a5f00420dfc00b8004806f0084005845308aa112401b8b6101c62d6c5ae8b5506fe169a01bc02106ee001418180eb0da2002c229916514bd00860028303001600840238b3f060a2d0401b8b4f06f60122023c453001600140108047001a07e4181947f015200dc02891648043002c2298056801b002c229800d0042015e6468cb1168603c465b4021801a002c22980050042011e647831b169100360058453000a003452f40418016114c22a8b74801b0034010c00b000a12ac00bc0eb06060172006c00b09560e6c00283030026000422980eb08aa00343cc8d571aa61124301839f0c8242a2006c00b0956114c65284550472003400b8b811ab612f40f48449050201cc0e581d31a7e22cc69281631a9a2264408807c802f0034005800505ce02dc679831f18cd003622a805e800b11540208005002e141c0108047001a015c02fcbff00be300a02bc4550472002c2558057170225cc6ad4057933202da006c45308aa00346a94047802e141c00580050956114c22a9199008e003460d404788a60014652800b09560eac42c87fd002e141c8cc8041001a114c22a8ba11b1a067c28e8d828043005c283800b000a12ac020845308aa02c40109199001900866588065196d005e224800b000a12ac1cd80e90082004c0008453085a005c0108027196232dc2878064804303b406e80e90026002c171832f01b2024c257871f21ca197c27b84f506b5005e000801301d210b4224800b000a0e6c00b82e300160e6c00980d900ae29ca00bc453000a002c25584550162009c0069165073a09b2002c0ed01d2002c10c80e900260004a36801707fe043407586d108aa0014058844900ce0374020800b0002114c47b86a9004203c43cf81c3026232c465c91fb014620945294017882a1124033800108a603ac22a8047261e101c0ba81712d0a10f42bb862f002e023c0da4047821a114c00280dd001620940988021008e2862002c0e90026002c0008537085a0ae40389107000a000400980e9085a11240758019012612bc38f8475077900160ea844901da03a4009800b000203acb218337065e1afc0a286b5106a024c558866904de001437d8a9c80e3002c07680dd0026209420d90e501b1019e07680e9001601461b083650a6e468a020c0e900ea002c22a807100ce038c224801308a603ac04a8805008218bc19780571382014405e806f05dd025606e800b08aa019c03880130002114c07580950136271c17c8361013d026e07680dd0892000407585d701c10256005845500ce01c4000845301d6075441280950996026c04fd4530c06292c679409b895605cc1b24095aac2095c05a408f88aa099c159821680eb002c033844900e2004c00080eb01d2006406e80ed00ea24140158257011e07544128a54811f03b406e844901d6175c1de407585c60e541a586a3285d019e038807501d2019a03ac00b08a62b7422a8449011e01d4544890b23ee187c674408f861633b203ac4490016114c56e8013000203ac22a80752bc60cac67740758996136c1568b1716b21a34a2540718016114c46240678032019c28380130002114c0758449085a12bc20790e50e4614bc38f83bd28fa0014ab340678002004c84180eb1dda002c2298add08aa2a241fa83f3123247d4676406581e234d202bc0ed01ba004c005832f05da197c41280d880a303740058455104a2ac412c4047828a0cba018c00b066d004e00984550b32177c02080650485004e03280110016000422980eb08aa03a4b2183bd0996004c00c88f7058e2a6c05840138c2a138c063948c8017002c3558031008e002c34c80eb002214d42f883bd0026078a023c031008e014407582cb062a002c00980010761014600580eb08aa0ef400985e100a229fc29a823f206d0146229800b01d60ef400984550bc2132c15a85352135011e005803108a603ac02883bd0026) (ReplayFast.packedGroup 6 0x257405b807b099600c41b084e30376010402380b1018201f442a87f1194a012c036806b0025012e047805d05220142023d165013e01bc03680488083329402080c1008e012c3ef87e10fe2215c1d58b7f25a2343a025cca501a2453404c84471811011e023805713e20142020d165014201c402580490082013428591d70d6d02868b280bd013202840688d0d18be2df43ef831328f502f65fc8b190282111c5fb40a18132028205dc01f00f602dc65284cb00620d8401396430c5a026c4ae81bb00ee1a5447b8317010627c40af8cb1195e142c2a940b78062290205ac655132902c649f8046806f232401b400b8a6a002a057c011288102b62ff8a8c80531e3c01440558f6e0152055c255038102a632a83d4814f01ac0a440a5872a590c13889668147197417b405f80be01b459e40a182ce142c8bc4037801e3fe2005c1e7006d0006000800a80430004010402f800200ba04fc0010371027600082ae80f7000403d408b8002022a04dc1e70239025e00081fa807f000401f409580021482049c1e70f9102460008894811f00044434083800221fa040c1e7131901f6000822480ef0004b32407580022bc2039c00115e501c60008ae080cf0004575406580022b12030c00115d1017e0008ace80bb0004582405b80022b8a02bc00115f101460008aca809f0004566404d80022bda025c00115a501260008ac8808f000457e404180022bea01bc69d010100d616193b68063195400f402d8cb6007a00dc03b040d005e29a865500361d8432d84470842037c00b8a010171005e3d9865503ce006c32d84210ec2454c2d188b901be111c1088c4d2c8600b45008629002e031a00dd6430036001c3558336803702b431684210832111c01d80b90b8209ac018801b005500c601d80b900621d0c38c86ab06d606d2018c7b303ce1954204402183ea0cf4512887f11ee10fc01080d4805f02940ff827a8007195431d858d126e000c48484a9129e272401a814c80430314a1e401f80020a0a00bc0170761006634e8930802f12dc097401396522c3c5978215166d003e009800f200247c475c83f7060e4012009cffb001e40048f883ed1d71003e00784211e79003e245841f200e104c7fe8083083a400c8f88eb9005e025c7bd890708e2003c7ff87d10fce03d404e806b022d003e2f388771c3e11c47ff400b849a1482002c16d27e9000e08790d907ea4332000c003000a002c2298449001e006418195e3003e001401091a70002004c007800300320c0c4858507015210b487295e30996002c22a8337279631349e486570486183c00b4021801e000c00c83031216141caf184cb000a004c0058021066e31349e486570ce90086001800f00320c0caf18449000a002c229801f81ee098434e80048033003c00180050026002c0758019003618542dd83bd2c861afc26594dd22ca0d8402d80ff11e900660758003001e1b44af1400f8892000c00280130002115400780b1008214d40108031073e03a4076801f12760b8c00c81d10d6900c600080eb285d008600285350026002c00080310f621a744f1832f002e4f2c38a87192c86077417880f904ed005e00980050892002c00086750eb207e405480dd085a0244496400f88920014009800b000214d400780310f621a744f193cb065e19d438a87192c8607e405480f9017e10b4208827705e21ca2007c0050a6a1124009800b0002114c52f800f002e3294010802501d200662168019006e20448724037885a12bc00c4025972213a47f74021867a065200bc00f08a6002c009800514be14d400080eb0302469c054842d21ca0064026833d032a2d240a581b6801f114c0058013000a297c29a844900021ec434e89e3050e19d438a8719015203e400c831900962d22001c0050026002c000845308aa000c6a9800f089214d400b80db13d610b40128a5f1a7a187c29a8cb1004200643f984af21ca355440884b51a89009622a84530006354c2248d3d0c3e001429a800f0026002c18180210ec205e419b40218d021a746aa899d11cd005e229800316fe002c007819719da275c0098f7b02f21d0419b8f78801f00140748539003607e422980031962004c00580010892469c21690e5001e006401281aa8007008422a8003170211245bc861f16860014009800b0002114c29a801700365384054893b12d20824012c40713c60cda010c45500062e042248b790c3e2d0c00280130016000422980db1276003c00bcca50fca00345c1400f8016036c22480050026000407581f9234e439441a8aa701b2064c351400d82f22902001c00501d21154005800319de1eac0098001089224ec67483ff09b602ac2e78c3a8007001400b85390026005c00280030d3a037400d81f9001a003c0f880012bae1c5c0108025292a22cc3f8849f021a0244098815a804b132c24b40178006001429a80050f62004c005869d0ce9003600781f108a6115400b8d4d004a27545ff800d02d2142c0b387650fee45dc44f88b109e2154c22d84cb226e15aa012c0050a72004c002800301ba07e400b800f00020084009869d01ba006c0f8800108aa05ac24b810d0122132c27181311a8e056c98687ef0ece225ca13802480431a749e587b1051604140a280910341005e009800303760012001c00f000a002c229845500060a246ac9529287a)) (q (ReplayFast.packedGroup 6 0x4415586f51d85004652580108003001400591f100f6017432d80570f6e11440038fa5001e0064017832f0f0e0004a588301008a07540e7948312050066002800b000e54da007c655202255cc7d2872f2d82246c20e86f501c1001632d91f100ba111c0038655000a40442e082d3153201dc76440058016003c1c591f100ba015c32d844708a200647d28005059a271454e40198cb6002c007964304be47c40c0805d088e001c32a85c105a6006454c841300ee006c091808700f23acc890823a8037001c32a8a99059a0b2c03c801a800b132cb21825f05420d84003863b1f4a062c18182cd057e0b2c2418041123602b403c800507864afc872807f045e3a8475f8eb11d8e03cc1dd85e70b5a084a00dc0070c7602b400d8e8f12723b6a00dc0070c7602ac7454019800e195431d9579006624244a780ab0951003e00591f100f6017432d80570f6e111c0078019001e590c2e080c7005a3e9404a86bd0d0e0cbc0ee80a4803347c432d80070caa2a64006400f85a62ac40178fa4801b47c42288047001a0cba005c019001e132c02e844708a2001c32a801b2c8609ac018800b0d3a0e6c4ed80268017010c00d865b0f6e590c018801900ae09ac02e805511e60074029821d074a285400593f88087006c00780570dd214b48f8801b0cb600c401b4027994a009c021806719723334658806d229a1e8c2194043a2ca20348b28553116a1f84655924300c1006e021800f08a20a8400d84470032170432d86a523e20224a464043801e1144150801b0996017432d80070caa0c0c8f8832d008626bc01b885101de1aa4053808280870cb402e800f23e20c0c22882a10036111c00c85c10996196c003865506c20b4c54c804110ba26a412e86a90a7a52fc027404180da01bc025943300a10066007805d0cb61edc02b84510caa00648f88fa50906010405b874700360a8433a40418cb61edc02b805d23e2003c7d284830dd2111c2718041065e019402c8093079602ba020c00f0cb601748f887b700ae00647d2848300d2138c374891b0caa4044003818b05420cb404b80412afe1074243804d0b7a010c16d404d800e00cc32a90110c760f0c55385e88083003c265805d0d96114431d844d009a095c0204069923619548088fa50f6e1b2c003863b04fa1c8c03282a1065a0e644d784672ae501961cb88028033003c02e865b0dea47c47d2400f8cb6003c8f880e0801f196c3db865508261074007801914ee1bfc3ac86b90d760f2c04080b5105e590a00cc00f00320692007c00f00621a9405b91f1034a196c20e8451082601743db865514ee1bfcb0d86b90d7601941e580b500d2240cb60804480d309ac9ed40658062003a02ec065034a0194005805d0cb601cc20e844708a2001c265808700e206c41b0806880e3093c034c06b13a2297c8b287a118b6027c2b4807080cb0174181800b00e6111c2288065091211f4197806900d5019602e865b00ae1edc0328a77005d0196181800b088e1144265806a80bb196c039841d08a21954150805d0d3a02dcaeb801b1525017632d8073083a111c22880070caa017403a807d06c2274404591f100ca1b7c035808715324f941698431012229c406080b3019e1e841ab8b2e811701742288073088e01d435280898cb6021c2098a5705ae0f2c0964087892a071a03ec451088e017403a80730d4a196c382848b05b901d6181806a80e700ec0448303001601cc32d844708a2523403584cb0d4a2712035c06b0f7d01ce8f880870f6e015c22385c123e202e4197802f00161afc02c94b1000201cc09f820e800316f41a885f9221e44ec011800080e711440038655033101662e083dd1386007402c829906a20252035c06b2bc61e8c6348b370c46016a035cc61165e029c0384069a26e0552032c65b0f6e111c352890e80bb196c22884cb0d0a055202bc62d2c85013e6588067197233340348a64807b1234242403186c200c2006c30300ee00f451a800d11ee283435480a71962298c1bd81c30745012e038806f009100d61938034808f26e401ac0771d6d00be5458336800f00ec32d8006802f01bc036804e800f001c2108017009610942238335066e1b144c189c11385005e2238057039e001c22884e90842012c18180170caa0cd419b8097005e1ab417f8021008e17040ce80352961015e003845105fe012c274842106060cd419b8145004209ec2128447008e170425b94b10586127a023c6c90caa011c4b58a4901450136036808a809710840444047a91a108454c403d80ce019426d8082806302dc255402d8b82514413b4013a3e23ada008c44719d211446768b5300ea136c0358ced002215a403a40118f4e1e8457a8cf30017002c273800b0022003405b869d294e0b2c0d2400b816e003400882a10d3a006c1d882cb00150046016800d0022139c00940118d3a1c1400893c9083a3132006c53500f60034008869d0f6219d2006c00b09ce00c400d82a100f6003200dc4cb016e0d8403d8013008e006c5ed916517bd006e3d880310d3a01ec33a8507194a02dc1b0803d1436005c32d804b00e633b404c916710b20eac181803b20d6107400d894e8097154c36688b500ea1f8404c916f22f100f601e86cd242a01d201ec07319da1eb401e40478026132c05b8361191e459464640138176590c00f862d0136) (q (ReplayFast.packedGroup 4 0x2544e984d7222a2a52001c0030012002c7aa800923e23adc003865500ee0b4c4d8400b8006002422880010049000e004800108a2001c8f88447073e002c0a28f55047a039c0428293142228e423980a90005002e004800108a200fa004c001066a47c4181800108a2001c32a800906c2002c177802080170034ab5800a801b01bc036801700a2491c024400b837e027caf181a300b5002632d91f1006e196c22391f10606000422880070caa002416985c115320082004c00523e200042238451057e196c12984e913862a72002c00505a6000419b91f1000e195430a89b100690016002800108a2001c32a91f1007e069405c8f5519be1224245801300ee02744d8829d034e0a5a002c3370003001400591f100f6017432d844708a2001c32a800113b600241818019001a1704007826d0d5100260028655000e00044ed800b23e254dc0234001800a002c8f8865b0f6e001c000826b00220ef401e80088023000432d826b002a111c2e091f10caa004448440158f6e015c1118217000a002c32d8007083a06c424a8b448023001400591f10cb600dc22380010b82001c008872f0e66006c20e81b1092a005200dc0391109004602e8005001647c432d8037000209ac03d845100320cbc175801b002201bc02f401b89961e5c02240118606) (ReplayFast.packedGroup 3 0x1f0cb600ecb21800d0826193c32e83cb079a002400283bd0916122416c82dd046e00041a48161014602d42df818e800300140068009077a122424582d90c9e1974001800108a20adc08180071f4a44540148468800f001c002800d00120ef4244848b05b2193c32e8003056e008c16e836109961074223800108a2195436f800b0cd2313447f806a800f00241de84cb2c86000c0008451000e09c404688ff1f4a0b1a006c0030012001c32a800d007602e488a836f139100360068009000602e488a8001062200aa006c0630006000418880090025002e00180070caa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31416 : (runProg 6 (evenMask 217) (s31416,get4 s31416 0) p31416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h76 h82 h84 h86 h88 h96 h102 h104 h106
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31416 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R (R Z7243 u18 18) u82 82),(R u1 Z4 1)⟩,⟨Z811,(R Z4310 u86 86),Z811,Z811⟩,⟨(R Z1892 u38 38),(R Z5146 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2762,(R (R Z6186 u18 18) u82 82),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z200 1),Z3680,Z7649,(R u1 Z200 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4542 u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2172 106),(R Z5309 u84 84),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2965,Z6684,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),Z3877,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,Z4878,Z1393,Z1393⟩,⟨Z2344,Z5583,Z2344,Z2344⟩,⟨Z3119,Z6843,Z3119,Z3119⟩⟩,⟨⟨Z671,(R Z4128 u86 86),Z671,Z671⟩,⟨Z1516,(R (R Z5009 u76 76) u96 96),Z1516,Z1516⟩,⟨(R u113 Z2535 113),Z5859,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3250 127),(R (R Z7049 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3531,(R (R Z7263 u18 18) u82 82),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),Z4360,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5192,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z2815 63),(R (R Z6223 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3735,Z7688,(R Z272 u38 38)⟩,⟨Z1288,Z4692,Z1288,Z1288⟩,⟨(R u106 Z2188 106),(R Z5355 u86 86),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u106 Z3005 106),(R (R Z6731 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z491,(R Z3984 u84 84),Z491,Z491⟩,⟨Z1409,(R Z4917 u76 76),Z1409,Z1409⟩,⟨(R u106 Z2381 106),(R Z5655 u96 96),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3165 127),Z6877,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z712,Z4176,Z712,Z712⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5051 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),Z5967,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3267 63),(R (R Z7173 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R (R Z7292 u18 18) u82 82),(R u65 Z66 65)⟩,⟨Z1063,Z4422,Z1063,Z1063⟩,⟨(R u104 Z2010 104),(R Z5233 u84 84),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2881 u24 24),Z6460,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),Z3771,Z7725,(R u79 Z335 79)⟩,⟨Z1317,(R Z4733 u76 76),Z1317,Z1317⟩,⟨Z2236,(R Z5405 u86 86),Z2236,Z2236⟩,⟨(R u127 Z3056 127),(R (R Z6758 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4036,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1470,(R (R Z4939 u76 76) u86 86),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5730 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3209,(R (R Z6908 u18 18) u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4212 u84 84) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5074 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z6031,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3319,(R (R Z7193 u18 18) u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3635,Z7435,Z139⟩,⟨Z1141,Z4494,Z1141,Z1141⟩,⟨(R Z2107 u42 42),(R (R Z5264 u84 84) u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2920 49),Z6584,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3842,Z7773,(R u88 Z391 88)⟩,⟨Z1343,(R (R Z4773 u84 84) u96 96),Z1343,Z1343⟩,⟨(R u106 Z2269 106),Z5520,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3100,Z6818,Z3100,Z3100⟩⟩,⟨⟨Z591,(R Z4076 u76 76),Z591,Z591⟩,⟨Z1500,(R Z4978 u76 76),Z1500,Z1500⟩,⟨(R u49 Z2509 49),Z5824,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3228,Z6992,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z755 79),(R Z4262 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1815 u100 100),Z5112,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z6104 u18 18) u82 82),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3395,(R (R Z7225 u18 18) u82 82),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R (R Z7247 u18 18) u82 82),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4318,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,Z5168,Z1897,Z1897⟩,⟨(R Z2776 u38 38),(R (R Z6196 u18 18) u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3688,Z7656,(R u65 Z225 65)⟩,⟨Z1259,(R Z4550 u96 96),Z1259,Z1259⟩,⟨(R u106 Z2176 106),(R Z5327 u86 86),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2988 u42 42),Z6713,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1397,Z4897,Z1397,Z1397⟩,⟨Z2351,(R Z5600 u96 96),Z2351,Z2351⟩,⟨Z3123,Z6847,Z3123,Z3123⟩⟩,⟨⟨Z691,Z4138,Z691,Z691⟩,⟨Z1520,(R Z5031 u76 76),Z1520,Z1520⟩,⟨(R u113 Z2540 113),Z5867,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3254 127),Z7056,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R (R Z7269 u18 18) u82 82),(R u65 Z31 65)⟩,⟨Z969,Z4368,Z969,Z969⟩,⟨(R u102 Z1969 102),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2837 127),(R (R Z6231 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3746,Z7695,(R u102 Z288 102)⟩,⟨Z1294,Z4701,Z1294,Z1294⟩,⟨Z2193,(R Z5362 u86 86),Z2193,Z2193⟩,⟨Z3009,Z6743,Z3009,Z3009⟩⟩,⟨⟨(R u106 Z503 106),Z3996,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1413,(R (R (R Z4921 u76 76) u84 84) u86 86),Z1413,Z1413⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z5662 u96 96),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3183,Z6881,Z3183,Z3183⟩⟩,⟨⟨Z718,Z4188,Z718,Z718⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5055 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2596 49),Z5991,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3271 63),(R (R Z7178 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3594,Z7338,(R u1 Z91 1)⟩,⟨(R Z1071 u86 86),Z4450,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5243 u84 84),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6492,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3810,Z7735,(R u79 Z344 79)⟩,⟨Z1324,(R (R Z4740 u76 76) u96 96),Z1324,Z1324⟩,⟨Z2241,(R Z5412 u86 86),Z2241,Z2241⟩,⟨(R u127 Z3063 127),(R (R Z6762 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z569,Z4048,Z569,Z569⟩,⟨Z1480,(R (R Z4948 u76 76) u86 86),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5741 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3214,(R (R Z6913 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z739 15),(R Z4234 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5080 u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u36 Z2661 36),Z6051,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3325,(R (R Z7198 u18 18) u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z158,Z3642,Z7444,Z158⟩,⟨(R Z1154 u24 24),Z4502,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2113 106),(R Z5288 u84 84),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2930 49),Z6611,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3854,Z7792,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1366,(R (R Z4788 u86 86) u96 96),Z1366,Z1366⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5534 u96 96),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3107,Z6825,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z632 15),(R Z4098 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1504,(R Z4987 u76 76),Z1504,Z1504⟩,⟨(R u49 Z2518 49),Z5828,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3234 63),Z7006,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4272 u86 86) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1822 36),Z5122,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2707 49),Z6136,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3417,(R (R Z7229 u18 18) u82 82),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R (R Z7253 u18 18) u82 82),(R u65 Z19 65)⟩,⟨Z922,(R Z4328 u96 96),Z922,Z922⟩,⟨Z1923,Z5182,Z1923,Z1923⟩,⟨Z2781,(R (R Z6203 u18 18) u82 82),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z238 65),Z3703,Z7666,(R u65 Z238 65)⟩,⟨Z1265,Z4636,Z1265,Z1265⟩,⟨(R u106 Z2180 106),(R Z5337 u86 86),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2992,Z6719,Z2992,Z2992⟩⟩,⟨⟨Z462,Z3886,Z462,Z462⟩,⟨Z1401,(R (R Z4905 u76 76) u86 86),Z1401,Z1401⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5605 u96 96),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3140 63),Z6852,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z702,(R Z4146 u96 96),Z702,Z702⟩,⟨Z1545,(R Z5043 u76 76),Z1545,Z1545⟩,⟨(R u49 Z2544 49),Z5934,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3258 127),Z7131,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3561,(R (R Z7284 u18 18) u82 82),(R u1 Z37 1)⟩,⟨Z990,(R Z4378 u96 96),Z990,Z990⟩,⟨Z1989,(R (R Z5204 u84 84) u86 86),Z1989,Z1989⟩,⟨(R u127 Z2847 127),Z6275,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3759,Z7702,(R u15 Z308 15)⟩,⟨Z1301,Z4712,Z1301,Z1301⟩,⟨Z2211,(R (R Z5369 u86 86) u96 96),Z2211,Z2211⟩,⟨Z3018,(R (R Z6748 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z512,(R Z4006 u96 96),Z512,Z512⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z4929 u76 76) u84 84),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u102 Z2389 102),Z5699,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3196,Z6898,Z3196,Z3196⟩⟩,⟨⟨Z722,(R Z4196 u84 84),Z722,Z722⟩,⟨(R Z1630 u24 24),(R (R Z5062 u84 84) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2621 113),Z6000,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3291 127),(R (R Z7184 u18 18) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,Z7353,(R u65 Z116 65)⟩,⟨Z1084,Z4464,Z1084,Z1084⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5247 u84 84) u96 96),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u104 Z2897 104),Z6548,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3823,Z7739,(R (R Z376 u24 24) u40 40)⟩,⟨Z1333,(R Z4752 u86 86),Z1333,Z1333⟩,⟨Z2249,(R Z5416 u86 86),Z2249,Z2249⟩,⟨Z3087,Z6776,Z3087,Z3087⟩⟩,⟨⟨Z581,(R (R Z4058 u76 76) u86 86),Z581,Z581⟩,⟨Z1491,(R Z4966 u76 76),Z1491,Z1491⟩,⟨(R Z2475 u40 40),(R Z5746 u96 96),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3220,Z6920,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z744 79),(R Z4242 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1770 36),(R Z5085 u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2667 36),Z6063,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3372,(R (R Z7215 u18 18) u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z162,Z3654,Z7574,Z162⟩,⟨(R u88 Z1161 88),Z4512,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2164 106),(R Z5301 u84 84),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u113 Z2946 113),Z6623,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3862,Z7844,(R u1 Z411 1)⟩,⟨Z1375,(R Z4815 u96 96),Z1375,Z1375⟩,⟨Z2318,(R Z5540 u96 96),Z2318,Z2318⟩,⟨Z3111,Z6829,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z646 79),(R Z4108 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1508,(R (R Z4991 u76 76) u96 96),Z1508,Z1508⟩,⟨(R u113 Z2527 113),Z5832,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3239 63),Z7034,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4292 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1832 36),Z5135,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2733 113),Z6155,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3434,(R (R Z7234 u18 18) u82 82),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R (R Z7257 u18 18) u82 82),(R u65 Z23 65)⟩,⟨Z941,Z4350,Z941,Z941⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5186,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u102 Z2796 102),(R (R Z6216 u18 18) u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z261,Z3719,Z7679,Z261⟩,⟨Z1283,Z4676,Z1283,Z1283⟩,⟨(R u106 Z2184 106),(R Z5348 u86 86),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2998,Z6726,Z2998,Z2998⟩⟩,⟨⟨(R Z482 u42 42),(R Z3976 u76 76),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1405,(R (R Z4910 u76 76) u96 96),Z1405,Z1405⟩,⟨Z2377,Z5628,Z2377,Z2377⟩,⟨(R u127 Z3154 127),Z6860,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z708,Z4168,Z708,Z708⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5047 u76 76),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2568 113),Z5960,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3262 127),Z7143,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3568,(R (R Z7288 u18 18) u82 82),(R u1 Z44 1)⟩,⟨Z1025,Z4404,Z1025,Z1025⟩,⟨(R Z2002 u40 40),(R Z5222 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2855,Z6335,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z320 15),Z3763,Z7711,(R u15 Z320 15)⟩,⟨(R Z1310 u18 18),Z4724,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2223,(R Z5393 u86 86),Z2223,Z2223⟩,⟨(R u127 Z3045 127),(R (R Z6753 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4026,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1447,(R (R Z4934 u76 76) u84 84),Z1447,Z1447⟩,⟨(R u106 Z2393 106),(R Z5726 u96 96),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3200,(R (R Z6904 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z728 15),(R Z4204 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5069 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6019,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3296 127),(R (R Z7189 u18 18) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,Z7383,(R u65 Z127 65)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z4472 u96 96),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5257 u84 84),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u88 Z2903 88),Z6563,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u88 Z382 88),Z3829,Z7763,(R u88 Z382 88)⟩,⟨(R Z1338 u82 82),Z4767,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u36 Z2259 36),Z5515,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3095,Z6784,Z3095,Z3095⟩⟩,⟨⟨Z587,(R Z4068 u76 76),Z587,Z587⟩,⟨Z1495,(R Z4974 u76 76),Z1495,Z1495⟩,⟨(R Z2479 u40 40),(R Z5750 u96 96),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3224,Z6972,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z749 79),(R Z4252 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1811,Z5103,Z1811,Z1811⟩,⟨(R Z2694 u100 100),Z6087,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3380,(R (R Z7221 u18 18) u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3663,Z7640,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u88 Z1218 88),(R Z4532 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2168 106),(R Z5305 u84 84),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2955 113),Z6672,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3868,Z7852,(R u1 Z426 1)⟩,⟨Z1388,Z4834,Z1388,Z1388⟩,⟨Z2340,Z5565,Z2340,Z2340⟩,⟨Z3115,Z6836,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z658 79),(R Z4120 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1512,(R (R Z5004 u76 76) u96 96),Z1512,Z1512⟩,⟨(R u113 Z2531 113),Z5855,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3244 63),(R (R Z7041 u18 18) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4300 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u36 Z1839 36) u40 40),(R Z5142 u96 96),(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R u113 Z2744 113),(R (R Z6171 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3452,(R (R Z7238 u18 18) u82 82),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3464,(R (R Z7244 u18 18) u82 82),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4312 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),(R Z5147 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2768,(R (R Z6188 u18 18) u82 82),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z201 1),Z3683,Z7650,(R u1 Z201 1)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4544 u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2173 106),(R Z5310 u84 84),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2966,Z6688,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z446 65),Z3878,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z4879,Z1394,Z1394⟩,⟨Z2345,Z5584,Z2345,Z2345⟩,⟨Z3120,Z6844,Z3120,Z3120⟩⟩,⟨⟨Z688,Z4130,Z688,Z688⟩,⟨Z1517,(R (R Z5010 u76 76) u96 96),Z1517,Z1517⟩,⟨(R u113 Z2536 113),Z5863,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3251 127),(R (R Z7050 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3536,(R (R Z7264 u18 18) u82 82),(R u65 Z28 65)⟩,⟨(R Z965 u84 84),Z4362,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5194 u84 84) u86 86),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z2821 63),(R (R Z6224 u18 18) u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z275,Z3739,Z7692,Z275⟩,⟨Z1289,Z4694,Z1289,Z1289⟩,⟨Z2189,(R Z5359 u86 86),Z2189,Z2189⟩,⟨Z3006,Z6737,Z3006,Z3006⟩⟩,⟨⟨(R u106 Z492 106),(R Z3986 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1410,(R Z4918 u76 76),Z1410,Z1410⟩,⟨(R u102 Z2382 102),(R Z5659 u96 96),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3166 127),Z6878,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z714,Z4178,Z714,Z714⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5052 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2593 u82 82),Z5971,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3268 63),(R (R Z7175 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,Z7332,(R u65 Z70 65)⟩,⟨Z1064,(R Z4426 u96 96),Z1064,Z1064⟩,⟨Z2029,(R Z5234 u84 84),Z2029,Z2029⟩,⟨(R (R Z2882 u24 24) u40 40),Z6474,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3773,Z7727,(R u79 Z340 79)⟩,⟨Z1318,(R (R Z4734 u76 76) u84 84),Z1318,Z1318⟩,⟨Z2237,(R Z5408 u86 86),Z2237,Z2237⟩,⟨(R u127 Z3057 127),(R (R Z6759 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4040,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1471,(R (R (R Z4941 u76 76) u86 86) u96 96),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5731 u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3210,(R (R Z6909 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z735 15),(R Z4224 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5075 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,(R (R Z6035 u18 18) u82 82),Z2645,Z2645⟩,⟨Z3320,(R (R Z7194 u18 18) u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3637,Z7440,Z141⟩,⟨Z1142,Z4496,Z1142,Z1142⟩,⟨(R Z2108 u42 42),(R (R Z5265 u84 84) u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2921 49),Z6595,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3847,Z7784,(R u104 Z392 104)⟩,⟨Z1355,(R Z4780 u84 84),Z1355,Z1355⟩,⟨(R u106 Z2271 106),(R Z5521 u96 96),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3101,Z6819,Z3101,Z3101⟩⟩,⟨⟨Z618,(R (R Z4078 u76 76) u96 96),Z618,Z618⟩,⟨Z1501,(R (R Z4980 u76 76) u96 96),Z1501,Z1501⟩,⟨(R u49 Z2510 49),Z5825,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3229,Z6996,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z757 79),(R Z4264 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,Z5113,Z1817,Z1817⟩,⟨(R (R Z2699 u84 84) u100 100),Z6107,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3397,(R (R Z7226 u18 18) u82 82),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R (R Z7248 u18 18) u82 82),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4320,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1899 102),Z5171,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2777 u38 38),(R (R Z6198 u18 18) u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3697,Z7657,(R u65 Z226 65)⟩,⟨Z1260,(R Z4552 u96 96),Z1260,Z1260⟩,⟨(R u106 Z2177 106),(R Z5328 u86 86),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2989 u42 42),(R (R Z6714 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),Z3882,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1398,Z4898,Z1398,Z1398⟩,⟨Z2352,(R Z5602 u96 96),Z2352,Z2352⟩,⟨Z3124,Z6848,Z3124,Z3124⟩⟩,⟨⟨Z692,Z4140,Z692,Z692⟩,⟨Z1532,(R Z5032 u76 76),Z1532,Z1532⟩,⟨Z2541,Z5869,Z2541,Z2541⟩,⟨(R u127 Z3255 127),Z7095,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3542,(R (R Z7278 u18 18) u82 82),(R u65 Z32 65)⟩,⟨Z978,Z4372,Z978,Z978⟩,⟨(R u102 Z1970 102),(R (R Z5200 u84 84) u86 86),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2840 127),(R (R Z6232 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3749,Z7697,(R u102 Z291 102)⟩,⟨Z1295,Z4704,Z1295,Z1295⟩,⟨Z2198,(R (R Z5365 u86 86) u96 96),Z2198,Z2198⟩,⟨(R u106 Z3010 106),Z6744,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 Z504 106),Z3998,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1414,(R (R Z4923 u76 76) u84 84),Z1414,Z1414⟩,⟨(R u106 Z2386 106),Z5681,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3189,Z6882,Z3189,Z3189⟩⟩,⟨⟨Z719,(R (R Z4190 u84 84) u86 86),Z719,Z719⟩,⟨(R Z1627 u24 24),(R (R Z5057 u84 84) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2597 49),Z5992,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3272 63),(R (R Z7180 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,Z7339,(R u1 Z92 1)⟩,⟨(R Z1072 u86 86),Z4452,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2064 104),(R Z5244 u84 84),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2886,Z6536,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z346 79),Z3813,Z7736,(R u79 Z346 79)⟩,⟨Z1326,(R Z4747 u76 76),Z1326,Z1326⟩,⟨Z2242,(R Z5413 u86 86),Z2242,Z2242⟩,⟨Z3071,(R (R Z6763 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z576,(R Z4052 u76 76),Z576,Z576⟩,⟨Z1481,(R (R Z4949 u76 76) u86 86),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5743 u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3216,(R (R Z6914 u18 18) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z741 15),(R Z4236 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5082 u86 86),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u36 Z2664 36),Z6052,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3326,(R (R Z7199 u18 18) u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3644,Z7450,(R u36 Z159 36)⟩,⟨(R u88 Z1156 88),Z4506,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2121,(R Z5290 u84 84),Z2121,Z2121⟩,⟨(R u49 Z2932 49),Z6612,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3858,Z7793,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1369,(R Z4795 u86 86),Z1369,Z1369⟩,⟨Z2295,(R Z5536 u96 96),Z2295,Z2295⟩,⟨Z3108,Z6826,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z633 15),(R Z4100 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1505,(R Z4988 u76 76),Z1505,Z1505⟩,⟨(R u49 Z2524 49),Z5829,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3235 63),Z7007,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4282 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1826 36),(R Z5127 u96 96),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2719 49),Z6139,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3418,(R (R Z7230 u18 18) u82 82),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3510,(R (R Z7254 u18 18) u82 82),(R u65 Z20 65)⟩,⟨Z925,Z4338,Z925,Z925⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5183,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u102 Z2787 102),(R (R Z6204 u18 18) u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3704,Z7674,(R u65 Z239 65)⟩,⟨Z1267,Z4640,Z1267,Z1267⟩,⟨(R u106 Z2181 106),(R Z5338 u86 86),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 Z2994 106),Z6720,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z470,Z3902,Z470,Z470⟩,⟨Z1402,(R Z4907 u76 76),Z1402,Z1402⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5606 u96 96),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3151 127),Z6853,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z703,(R Z4148 u96 96),Z703,Z703⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5044 u76 76),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2546 49),Z5955,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3259 127),Z7134,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3563,(R (R Z7285 u18 18) u82 82),(R u1 Z39 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4380 u96 96),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1990,(R (R Z5205 u84 84) u86 86),Z1990,Z1990⟩,⟨(R u127 Z2849 127),Z6276,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3760,Z7703,(R u15 Z309 15)⟩,⟨Z1304,Z4714,Z1304,Z1304⟩,⟨Z2212,(R (R Z5370 u86 86) u96 96),Z2212,Z2212⟩,⟨(R u63 Z3024 63),(R (R Z6749 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4008 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z4931 u76 76) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2390,Z5701,Z2390,Z2390⟩,⟨Z3197,Z6899,Z3197,Z3197⟩⟩,⟨⟨Z723,(R Z4198 u84 84),Z723,Z723⟩,⟨(R Z1631 u24 24),(R Z5065 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2622 113),Z6008,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3292 127),(R (R Z7185 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,Z7359,(R u65 Z117 65)⟩,⟨Z1085,Z4466,Z1085,Z1085⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5254 u84 84),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u88 Z2898 88),Z6551,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3826,Z7740,(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1335 u82 82),(R Z4757 u96 96),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u36 Z2250 36),Z5495,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3091,Z6777,Z3091,Z3091⟩⟩,⟨⟨Z583,(R (R Z4060 u76 76) u86 86),Z583,Z583⟩,⟨Z1492,(R (R Z4968 u76 76) u96 96),Z1492,Z1492⟩,⟨(R Z2476 u40 40),(R Z5747 u96 96),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3221,Z6929,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z746 79),(R Z4244 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1791,(R Z5086 u86 86),Z1791,Z1791⟩,⟨Z2669,Z6071,Z2669,Z2669⟩,⟨Z3375,(R (R Z7216 u18 18) u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3656,Z7576,(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),(R Z4522 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2165 106),(R Z5302 u84 84),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u113 Z2947 113),Z6656,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3863,Z7846,(R u1 Z414 1)⟩,⟨Z1376,Z4822,Z1376,Z1376⟩,⟨Z2319,(R Z5541 u96 96),Z2319,Z2319⟩,⟨Z3112,Z6830,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z647 79),(R Z4112 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1509,(R Z4998 u76 76),Z1509,Z1509⟩,⟨(R u113 Z2528 113),Z5833,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3240 63),(R (R Z7037 u18 18) u82 82),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4294 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1833 36),Z5136,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2738 113),Z6159,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3436,(R (R Z7235 u18 18) u82 82),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,(R (R Z7259 u18 18) u82 82),(R u65 Z24 65)⟩,⟨Z943,Z4354,Z943,Z943⟩,⟨(R u102 Z1957 102),Z5187,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2801 u86 86),(R (R Z6219 u18 18) u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z264,Z3721,Z7682,Z264⟩,⟨Z1285,Z4680,Z1285,Z1285⟩,⟨(R u106 Z2185 106),(R Z5349 u86 86),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3002,Z6727,Z3002,Z3002⟩⟩,⟨⟨(R Z483 u42 42),Z3978,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1406,(R Z4913 u76 76),Z1406,Z1406⟩,⟨Z2378,Z5630,Z2378,Z2378⟩,⟨(R u127 Z3162 127),Z6871,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z709,Z4170,Z709,Z709⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5048 u76 76),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2569 113),(R (R Z5962 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3263 127),Z7165,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R (R Z7289 u18 18) u82 82),(R u65 Z62 65)⟩,⟨Z1046,Z4408,Z1046,Z1046⟩,⟨(R u104 Z2004 104),(R (R Z5224 u84 84) u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2859,Z6404,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z328 79),Z3764,Z7722,(R u79 Z328 79)⟩,⟨Z1311,Z4726,Z1311,Z1311⟩,⟨Z2224,(R Z5394 u86 86),Z2224,Z2224⟩,⟨(R u127 Z3049 127),(R (R Z6754 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4028,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,(R (R Z4935 u76 76) u84 84),Z1452,Z1452⟩,⟨(R u102 Z2394 102),(R Z5727 u96 96),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3201,(R (R Z6905 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z730 15),(R Z4206 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5070 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),Z6023,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R Z3316 u96 96),(R (R Z7190 u18 18) u82 82),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,Z7389,(R u65 Z128 65)⟩,⟨(R (R Z1098 u18 18) u24 24),Z4482,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2083,(R (R Z5260 u84 84) u96 96),Z2083,Z2083⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6571,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 Z383 104),Z3830,Z7766,(R u104 Z383 104)⟩,⟨(R Z1339 u82 82),(R (R Z4768 u84 84) u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u36 Z2260 36),Z5517,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3096,Z6785,Z3096,Z3096⟩⟩,⟨⟨Z588,(R Z4070 u76 76),Z588,Z588⟩,⟨Z1496,(R Z4975 u76 76),Z1496,Z1496⟩,⟨(R u104 Z2491 104),(R Z5751 u96 96),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3225,Z6979,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z750 79),(R Z4254 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1812 u100 100),(R Z5104 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2695 u84 84),Z6091,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3392,(R (R Z7222 u18 18) u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3665,Z7643,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4536 u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2169 106),(R Z5306 u84 84),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2956 113),Z6675,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3873,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,(R Z4854 u96 96),Z1389,Z1389⟩,⟨Z2341,Z5573,Z2341,Z2341⟩,⟨Z3116,Z6837,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z659 79),(R Z4122 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1513,(R (R Z5006 u76 76) u96 96),Z1513,Z1513⟩,⟨(R u113 Z2532 113),Z5856,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3247 63),(R (R Z7042 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4302 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z5143 u96 96),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u113 Z2745 113),(R (R Z6172 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3454,(R (R Z7239 u18 18) u82 82),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3465,(R (R Z7245 u18 18) u82 82),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4314,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),Z5166,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2771,(R (R Z6192 u18 18) u82 82),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z213 1),Z3684,Z7651,(R u1 Z213 1)⟩,⟨Z1235,(R Z4546 u96 96),Z1235,Z1235⟩,⟨(R u106 Z2174 106),(R Z5311 u84 84),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2978,Z6695,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,Z4890,Z1395,Z1395⟩,⟨Z2347,Z5585,Z2347,Z2347⟩,⟨Z3121,Z6845,Z3121,Z3121⟩⟩,⟨⟨Z689,Z4132,Z689,Z689⟩,⟨Z1518,(R (R Z5011 u76 76) u96 96),Z1518,Z1518⟩,⟨(R u113 Z2537 113),Z5864,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3252 127),(R (R Z7051 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3538,(R (R Z7267 u18 18) u82 82),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),Z4364,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5195 u84 84) u86 86),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z2826 63),(R (R Z6227 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3742,Z7693,(R u102 Z282 102)⟩,⟨Z1291,Z4696,Z1291,Z1291⟩,⟨Z2191,(R Z5360 u86 86),Z2191,Z2191⟩,⟨(R u106 Z3007 106),Z6738,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z495 106),Z3990,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1411,(R Z4919 u76 76),Z1411,Z1411⟩,⟨(R u102 Z2383 102),(R Z5660 u96 96),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3175,Z6879,Z3175,Z3175⟩⟩,⟨⟨Z715,Z4184,Z715,Z715⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5053 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,Z5980,Z2594,Z2594⟩,⟨(R u63 Z3269 63),(R (R Z7176 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3589,Z7335,(R Z87 u82 82)⟩,⟨Z1065,(R Z4428 u96 96),Z1065,Z1065⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5236 u84 84) u96 96),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6476,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3774,Z7728,(R u79 Z341 79)⟩,⟨Z1320,(R (R Z4735 u76 76) u86 86),Z1320,Z1320⟩,⟨Z2238,(R Z5409 u86 86),Z2238,Z2238⟩,⟨(R u127 Z3061 127),(R (R Z6760 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4042,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1478,(R (R Z4944 u76 76) u86 86),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5739 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3212,(R (R Z6911 u18 18) u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z736 15),(R Z4230 u84 84),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5076 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R (R Z6036 u18 18) u82 82),Z2647,Z2647⟩,⟨Z3323,(R (R Z7196 u18 18) u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3639,Z7441,(R u36 Z150 36)⟩,⟨Z1148,Z4498,Z1148,Z1148⟩,⟨(R u106 Z2110 106),(R (R Z5266 u84 84) u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2926 49),Z6600,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3848,Z7788,(R u88 Z393 88)⟩,⟨Z1356,(R Z4782 u84 84),Z1356,Z1356⟩,⟨Z2274,Z5530,Z2274,Z2274⟩,⟨Z3105,Z6820,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4080 u76 76) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1502,(R Z4983 u76 76),Z1502,Z1502⟩,⟨(R u49 Z2511 49),Z5826,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3232 63),Z6998,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4266 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1820 36),Z5114,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2700,Z6132,Z2700,Z2700⟩,⟨Z3399,(R (R Z7227 u18 18) u82 82),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R (R Z7251 u18 18) u82 82),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4322,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1905 102),Z5178,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2778 u38 38),(R (R Z6199 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3699,Z7658,(R u65 Z232 65)⟩,⟨Z1262,Z4628,Z1262,Z1262⟩,⟨(R u106 Z2178 106),(R (R Z5329 u86 86) u96 96),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2990 u42 42),Z6715,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z459,Z3883,Z459,Z459⟩,⟨Z1399,Z4900,Z1399,Z1399⟩,⟨Z2358,(R Z5603 u96 96),Z2358,Z2358⟩,⟨(R u63 Z3127 63),Z6850,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z694,Z4142,Z694,Z694⟩,⟨Z1533,(R Z5034 u76 76),Z1533,Z1533⟩,⟨(R u49 Z2542 49),Z5870,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3256 127),Z7126,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3553,(R (R Z7281 u18 18) u82 82),(R u65 Z34 65)⟩,⟨Z979,Z4374,Z979,Z979⟩,⟨(R u102 Z1975 102),(R (R Z5202 u84 84) u86 86),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2841 127),Z6244,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3756,Z7699,(R Z294 u86 86)⟩,⟨Z1298,Z4708,Z1298,Z1298⟩,⟨Z2203,(R (R Z5367 u86 86) u96 96),Z2203,Z2203⟩,⟨(R u106 Z3011 106),Z6745,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u106 Z505 106),Z4000,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1424,(R (R Z4924 u76 76) u84 84),Z1424,Z1424⟩,⟨(R u106 Z2387 106),Z5683,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3194,(R (R Z6884 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨Z720,(R (R Z4192 u84 84) u86 86),Z720,Z720⟩,⟨(R Z1628 u24 24),(R Z5059 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2598 49),Z5996,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3273 63),(R (R Z7182 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,Z7341,(R u1 Z104 1)⟩,⟨(R Z1074 u86 86),Z4456,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2065 104),(R Z5245 u84 84),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u88 Z2892 88),Z6539,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z353,Z3814,Z7737,Z353⟩,⟨Z1327,(R Z4749 u76 76),Z1327,Z1327⟩,⟨(R u36 Z2247 36),(R Z5414 u86 86),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3085,Z6768,Z3085,Z3085⟩⟩,⟨⟨Z579,(R (R Z4054 u76 76) u84 84),Z579,Z579⟩,⟨Z1482,(R (R Z4950 u76 76) u86 86),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5744 u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3218,(R (R Z6915 u18 18) u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z742 79),(R Z4238 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5083 u86 86),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2665,Z6056,Z2665,Z2665⟩,⟨Z3328,(R (R Z7200 u18 18) u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3645,Z7458,(R u36 Z160 36)⟩,⟨(R u88 Z1158 88),Z4508,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2135,(R Z5299 u84 84),Z2135,Z2135⟩,⟨(R u113 Z2940 113),Z6615,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3860,Z7794,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1370,(R Z4796 u86 86),Z1370,Z1370⟩,⟨Z2300,(R Z5538 u96 96),Z2300,Z2300⟩,⟨Z3109,Z6827,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z634 15),(R Z4104 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1506,(R Z4989 u76 76),Z1506,Z1506⟩,⟨(R u113 Z2525 113),Z5830,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3237 63),Z7028,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4284 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1827 36),Z5130,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2727 113),Z6151,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3420,(R (R Z7232 u18 18) u82 82),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3512,(R (R Z7255 u18 18) u82 82),(R u65 Z21 65)⟩,⟨Z926,Z4340,Z926,Z926⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5184,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2790,(R (R Z6211 u18 18) u82 82),Z2790,Z2790⟩⟩,⟨⟨Z244,Z3706,Z7676,Z244⟩,⟨Z1268,Z4644,Z1268,Z1268⟩,⟨(R u106 Z2182 106),(R Z5339 u86 86),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2995,Z6721,Z2995,Z2995⟩⟩,⟨⟨Z471,Z3922,Z471,Z471⟩,⟨Z1403,(R Z4908 u76 76),Z1403,Z1403⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5607 u96 96),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3152 127),Z6854,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z704,Z4158,Z704,Z704⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5045 u76 76),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2547 49),Z5956,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3260 127),Z7139,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,(R (R Z7286 u18 18) u82 82),(R u1 Z40 1)⟩,⟨(R (R Z996 u18 18) u24 24),Z4392,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z1998 u40 40),(R (R Z5206 u84 84) u86 86),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2850 127),Z6283,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3761,Z7706,(R u15 Z315 15)⟩,⟨Z1307,Z4716,Z1307,Z1307⟩,⟨Z2214,(R (R Z5371 u86 86) u96 96),Z2214,Z2214⟩,⟨(R u63 Z3025 63),(R (R Z6751 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4018,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z4932 u76 76) u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5704,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3198,(R (R Z6901 u18 18) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z726 15),(R Z4200 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1659,(R Z5067 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2623 113),Z6011,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3293 127),(R (R Z7186 u18 18) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,Z7365,(R u65 Z118 65)⟩,⟨Z1086,Z4468,Z1086,Z1086⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5255 u84 84),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6552,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3827,Z7760,(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1336 u82 82),Z4763,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u36 Z2251 36),Z5499,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3092,Z6781,Z3092,Z3092⟩⟩,⟨⟨Z585,(R Z4062 u76 76),Z585,Z585⟩,⟨Z1493,(R Z4971 u76 76),Z1493,Z1493⟩,⟨Z2477,(R Z5748 u96 96),Z2477,Z2477⟩,⟨Z3222,Z6937,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z747 79),(R Z4246 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,(R Z5087 u86 86),Z1808,Z1808⟩,⟨Z2678,Z6079,Z2678,Z2678⟩,⟨Z3376,(R (R Z7217 u18 18) u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3660,Z7577,(R (R Z189 u76 76) u100 100)⟩,⟨Z1168,(R Z4524 u96 96),Z1168,Z1168⟩,⟨(R u106 Z2166 106),(R Z5303 u84 84),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u113 Z2952 113),Z6659,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3864,Z7849,(R u1 Z415 1)⟩,⟨Z1381,Z4824,Z1381,Z1381⟩,⟨Z2338,Z5562,Z2338,Z2338⟩,⟨Z3113,Z6834,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z648 79),(R Z4114 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,(R Z5000 u76 76),Z1510,Z1510⟩,⟨(R u113 Z2529 113),Z5834,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3241 63),(R (R Z7038 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4296 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1834 36),Z5137,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2739 113),Z6163,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3437,(R (R Z7236 u18 18) u82 82),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R (R Z7260 u18 18) u82 82),(R u65 Z25 65)⟩,⟨Z960,Z4356,Z960,Z960⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5189,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2806,(R (R Z6220 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R Z269 u38 38),Z3722,Z7684,(R Z269 u38 38)⟩,⟨Z1286,Z4684,Z1286,Z1286⟩,⟨(R u106 Z2186 106),(R Z5350 u86 86),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u106 Z3003 106),Z6728,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z484 u42 42),Z3980,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1407,(R Z4915 u76 76),Z1407,Z1407⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5643,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3163 127),Z6875,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z710,Z4172,Z710,Z710⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5049 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2570 113),(R (R Z5963 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3265 63),Z7168,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,(R (R Z7290 u18 18) u82 82),(R u65 Z63 65)⟩,⟨Z1048,Z4412,Z1048,Z1048⟩,⟨(R u104 Z2006 104),(R Z5231 u84 84),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2870,Z6432,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z331 79),Z3765,Z7723,(R u79 Z331 79)⟩,⟨(R Z1314 u18 18),Z4728,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2225,(R Z5396 u86 86),Z2225,Z2225⟩,⟨(R u127 Z3050 127),(R (R Z6755 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4032,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1464,(R (R Z4936 u76 76) u84 84),Z1464,Z1464⟩,⟨Z2401,(R Z5728 u96 96),Z2401,Z2401⟩,⟨Z3203,(R (R Z6906 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z731 15),(R Z4208 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5071 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z6024,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3317,(R (R Z7191 u18 18) u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,Z7395,(R u65 Z129 65)⟩,⟨(R Z1100 u24 24),Z4490,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2104 u42 42),(R (R Z5262 u84 84) u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6572,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3831,Z7767,(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1340 u82 82),(R Z4770 u84 84),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2261,Z5518,Z2261,Z2261⟩,⟨Z3097,Z6790,Z3097,Z3097⟩⟩,⟨⟨Z589,(R Z4072 u76 76),Z589,Z589⟩,⟨Z1497,(R Z4976 u76 76),Z1497,Z1497⟩,⟨(R u104 Z2498 104),(R Z5752 u96 96),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3226,Z6989,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z751 79),(R Z4258 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1813 u100 100),Z5110,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6095,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3393,(R (R Z7223 u18 18) u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3666,Z7647,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4538 u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2170 106),(R Z5307 u84 84),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2958 113),Z6676,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3874,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1390,(R Z4855 u96 96),Z1390,Z1390⟩,⟨Z2342,Z5581,Z2342,Z2342⟩,⟨Z3117,Z6838,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z660 79),(R Z4124 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1514,(R (R Z5007 u76 76) u96 96),Z1514,Z1514⟩,⟨(R u113 Z2533 113),Z5857,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3248 127),(R (R Z7044 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4306 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u36 Z1844 36) u40 40),(R Z5144 u96 96),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨Z2750,(R (R Z6176 u18 18) u82 82),Z2750,Z2750⟩,⟨Z3456,(R (R Z7240 u18 18) u82 82),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3467,(R (R Z7246 u18 18) u82 82),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4316,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),Z5167,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2774 u38 38),(R (R Z6195 u18 18) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3686,Z7655,(R u65 Z221 65)⟩,⟨Z1236,(R Z4548 u96 96),Z1236,Z1236⟩,⟨(R u106 Z2175 106),(R Z5312 u84 84),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z2986 u42 42),Z6703,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z449 65),Z3880,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1396,Z4894,Z1396,Z1396⟩,⟨Z2348,Z5586,Z2348,Z2348⟩,⟨Z3122,Z6846,Z3122,Z3122⟩⟩,⟨⟨Z690,Z4136,Z690,Z690⟩,⟨Z1519,(R Z5030 u76 76),Z1519,Z1519⟩,⟨(R u113 Z2538 113),Z5865,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3253 127),(R (R Z7052 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3539,(R (R Z7268 u18 18) u82 82),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),Z4366,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5196 u84 84) u86 86),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z2834 127),(R (R Z6228 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z284,Z3745,Z7694,Z284⟩,⟨Z1292,Z4700,Z1292,Z1292⟩,⟨Z2192,(R Z5361 u86 86),Z2192,Z2192⟩,⟨(R u106 Z3008 106),Z6739,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z502,Z3992,Z502,Z502⟩,⟨Z1412,(R Z4920 u76 76),Z1412,Z1412⟩,⟨Z2384,(R Z5661 u96 96),Z2384,Z2384⟩,⟨Z3177,Z6880,Z3177,Z3177⟩⟩,⟨⟨Z716,Z4186,Z716,Z716⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5054 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2595 49),Z5984,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3270 63),(R (R Z7177 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,Z7337,(R u1 Z89 1)⟩,⟨(R Z1070 u86 86),Z4440,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5239 u84 84),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6488,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3799,Z7733,(R u79 Z343 79)⟩,⟨Z1321,(R Z4737 u76 76),Z1321,Z1321⟩,⟨Z2240,(R Z5411 u86 86),Z2240,Z2240⟩,⟨(R u127 Z3062 127),(R (R Z6761 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4044,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1479,(R (R Z4946 u76 76) u86 86),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5740 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3213,(R (R Z6912 u18 18) u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z737 15),(R Z4232 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1712,(R (R Z5077 u86 86) u96 96),Z1712,Z1712⟩,⟨Z2654,Z6043,Z2654,Z2654⟩,⟨Z3324,(R (R Z7197 u18 18) u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3641,Z7442,(R u36 Z151 36)⟩,⟨(R Z1153 u24 24),Z4500,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2112 106),(R (R Z5267 u84 84) u96 96),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2927 49),Z6607,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u104 Z394 104),Z3849,Z7791,(R u104 Z394 104)⟩,⟨Z1364,(R Z4785 u86 86),Z1364,Z1364⟩,⟨(R u106 Z2280 106),Z5531,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3106,Z6824,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z622 15),(R Z4092 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,(R Z4985 u76 76),Z1503,Z1503⟩,⟨(R u49 Z2514 49),Z5827,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3233 63),Z7004,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4270 u86 86) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1821 36),(R Z5116 u96 96),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2706 49),Z6135,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3412,(R (R Z7228 u18 18) u82 82),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R (R Z7252 u18 18) u82 82),(R u1 Z18 1)⟩,⟨Z917,(R Z4326 u96 96),Z917,Z917⟩,⟨(R u102 Z1906 102),Z5179,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2779 u38 38),(R (R Z6200 u18 18) u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3701,Z7659,(R u65 Z237 65)⟩,⟨Z1264,Z4634,Z1264,Z1264⟩,⟨(R u106 Z2179 106),(R Z5336 u86 86),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z2991 u42 42),Z6716,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z460,Z3885,Z460,Z460⟩,⟨Z1400,(R (R Z4904 u76 76) u84 84),Z1400,Z1400⟩,⟨Z2364,(R Z5604 u96 96),Z2364,Z2364⟩,⟨(R u63 Z3128 63),Z6851,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z695,Z4144,Z695,Z695⟩,⟨Z1536,(R Z5035 u76 76),Z1536,Z1536⟩,⟨(R u49 Z2543 49),(R (R Z5886 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3257 127),Z7128,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3560,(R (R Z7283 u18 18) u82 82),(R u1 Z36 1)⟩,⟨Z980,Z4376,Z980,Z980⟩,⟨Z1977,(R (R Z5203 u84 84) u86 86),Z1977,Z1977⟩,⟨(R u127 Z2846 127),Z6255,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,Z3758,Z7700,Z300⟩,⟨Z1300,Z4710,Z1300,Z1300⟩,⟨Z2204,(R (R Z5368 u86 86) u96 96),Z2204,Z2204⟩,⟨Z3013,Z6746,Z3013,Z3013⟩⟩,⟨⟨(R Z506 u76 76),Z4002,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z4926 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u102 Z2388 102),Z5694,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3195,Z6896,Z3195,Z3195⟩⟩,⟨⟨Z721,(R Z4194 u84 84),Z721,Z721⟩,⟨Z1629,(R Z5061 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2610 49),Z5999,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3274 63),(R (R Z7183 u18 18) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,Z7350,(R u65 Z115 65)⟩,⟨Z1075,Z4460,Z1075,Z1075⟩,⟨(R u104 Z2066 104),(R Z5246 u84 84),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6540,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z375 u40 40),Z3817,Z7738,(R Z375 u40 40)⟩,⟨Z1330,(R Z4750 u76 76),Z1330,Z1330⟩,⟨Z2248,(R Z5415 u86 86),Z2248,Z2248⟩,⟨Z3086,Z6774,Z3086,Z3086⟩⟩,⟨⟨Z580,(R (R Z4056 u76 76) u84 84),Z580,Z580⟩,⟨Z1490,(R (R Z4951 u76 76) u86 86),Z1490,Z1490⟩,⟨Z2454,(R Z5745 u96 96),Z2454,Z2454⟩,⟨Z3219,(R (R Z6916 u18 18) u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z743 79),(R Z4240 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R Z5084 u86 86),Z1765,Z1765⟩,⟨(R u36 Z2666 36),Z6059,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3351,(R (R Z7201 u18 18) u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3652,Z7572,(R u36 Z161 36)⟩,⟨(R u88 Z1159 88),Z4510,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2163 106),(R Z5300 u84 84),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u113 Z2943 113),Z6619,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z406,Z3861,Z7795,Z406⟩,⟨Z1371,Z4813,Z1371,Z1371⟩,⟨Z2303,(R Z5539 u96 96),Z2303,Z2303⟩,⟨Z3110,Z6828,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z645 79),(R Z4106 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1507,(R Z4990 u76 76),Z1507,Z1507⟩,⟨(R u113 Z2526 113),Z5831,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3238 63),Z7032,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4290 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1828 36),Z5134,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2731 113),Z6152,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3432,(R (R Z7233 u18 18) u82 82),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R (R Z7256 u18 18) u82 82),(R u65 Z22 65)⟩,⟨Z940,Z4346,Z940,Z940⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5185,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u102 Z2793 102),(R (R Z6212 u18 18) u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z247,Z3716,Z7677,Z247⟩,⟨Z1282,Z4648,Z1282,Z1282⟩,⟨(R u106 Z2183 106),(R (R Z5341 u86 86) u96 96),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u106 Z2997 106),Z6722,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z481 u42 42),Z3958,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1404,(R Z4909 u76 76),Z1404,Z1404⟩,⟨(R u106 Z2375 106),Z5627,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3153 127),Z6855,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z705,Z4160,Z705,Z705⟩,⟨(R Z1549 u96 96),(R Z5046 u76 76),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2549 49),Z5959,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3261 127),Z7142,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,(R (R Z7287 u18 18) u82 82),(R u1 Z42 1)⟩,⟨Z1023,Z4400,Z1023,Z1023⟩,⟨(R Z2001 u40 40),(R (R Z5207 u84 84) u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2852 127),Z6287,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3762,Z7710,(R u15 Z318 15)⟩,⟨(R Z1309 u18 18),Z4720,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2217,(R (R Z5372 u86 86) u96 96),Z2217,Z2217⟩,⟨(R u63 Z3037 63),(R (R Z6752 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4020,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z4933 u76 76) u84 84),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5707,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3199,(R (R Z6902 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z727 15),(R Z4202 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5068 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),Z6012,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3295 127),(R (R Z7187 u18 18) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3617,Z7367,(R u65 Z126 65)⟩,⟨Z1096,(R Z4470 u96 96),Z1096,Z1096⟩,⟨(R u104 Z2076 104),(R Z5256 u84 84),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2902 104),Z6555,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3828,Z7761,(R (R Z379 u24 24) u40 40)⟩,⟨Z1337,Z4764,Z1337,Z1337⟩,⟨Z2252,(R Z5510 u96 96),Z2252,Z2252⟩,⟨Z3094,Z6783,Z3094,Z3094⟩⟩,⟨⟨Z586,(R Z4064 u76 76),Z586,Z586⟩,⟨Z1494,(R Z4973 u76 76),Z1494,Z1494⟩,⟨(R Z2478 u40 40),(R Z5749 u96 96),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3223,Z6943,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z748 79),(R Z4250 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,Z5102,Z1809,Z1809⟩,⟨Z2684,Z6084,Z2684,Z2684⟩,⟨Z3378,(R (R Z7218 u18 18) u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3661,Z7633,(R (R Z190 u84 84) u100 100)⟩,⟨Z1181,(R Z4530 u96 96),Z1181,Z1181⟩,⟨(R u106 Z2167 106),(R Z5304 u84 84),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2953 113),Z6667,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3866,Z7850,(R u1 Z424 1)⟩,⟨Z1382,(R Z4827 u96 96),Z1382,Z1382⟩,⟨Z2339,Z5564,Z2339,Z2339⟩,⟨Z3114,Z6835,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z656 79),(R Z4116 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1511,(R Z5001 u76 76),Z1511,Z1511⟩,⟨(R u113 Z2530 113),Z5853,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3242 63),(R (R Z7040 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4298 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1838 36),(R Z5140 u96 96),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2743 113),(R (R Z6170 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3451,(R (R Z7237 u18 18) u82 82),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3530,(R (R Z7262 u18 18) u82 82),(R u65 Z26 65)⟩,⟨Z961,Z4358,Z961,Z961⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5191,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u63 Z2814 63),(R (R Z6222 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3733,Z7685,(R Z270 u38 38)⟩,⟨Z1287,Z4688,Z1287,Z1287⟩,⟨(R u106 Z2187 106),(R (R Z5352 u86 86) u96 96),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3004,Z6729,Z3004,Z3004⟩⟩,⟨⟨(R Z485 u42 42),(R Z3982 u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1408,(R Z4916 u76 76),Z1408,Z1408⟩,⟨(R u106 Z2380 106),Z5647,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3164 127),Z6876,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z711,Z4174,Z711,Z711⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5050 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),(R (R Z5964 u18 18) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3266 63),Z7170,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R (R Z7291 u18 18) u82 82),(R u65 Z65 65)⟩,⟨Z1049,Z4420,Z1049,Z1049⟩,⟨(R u104 Z2009 104),(R Z5232 u84 84),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2880 u40 40),Z6448,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3769,Z7724,(R u79 Z334 79)⟩,⟨Z1315,Z4732,Z1315,Z1315⟩,⟨Z2230,(R Z5404 u86 86),Z2230,Z2230⟩,⟨(R u127 Z3051 127),(R (R Z6756 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4034,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1465,(R (R Z4938 u76 76) u86 86),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5729 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3208,(R (R Z6907 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4210 u84 84) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5072 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z6028,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3318,(R (R Z7192 u18 18) u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,Z7434,(R u65 Z130 65)⟩,⟨Z1129,Z4492,Z1129,Z1129⟩,⟨(R Z2105 u42 42),(R (R Z5263 u84 84) u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2912,Z6580,Z2912,Z2912⟩⟩,⟨⟨Z390,Z3832,Z7768,Z390⟩,⟨Z1341,(R Z4771 u84 84),Z1341,Z1341⟩,⟨(R u36 Z2262 36),Z5519,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3099,Z6809,Z3099,Z3099⟩⟩,⟨⟨Z590,(R Z4074 u76 76),Z590,Z590⟩,⟨Z1499,(R Z4977 u76 76),Z1499,Z1499⟩,⟨Z2503,Z5823,Z2503,Z2503⟩,⟨Z3227,Z6990,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z753 79),(R Z4260 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1814 u100 100),Z5111,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z6103 u18 18) u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3394,(R (R Z7224 u18 18) u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z194,Z3668,Z7648,Z194⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4540 u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2171 106),(R Z5308 u84 84),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2961,Z6683,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,Z4877,Z1392,Z1392⟩,⟨Z2343,Z5582,Z2343,Z2343⟩,⟨Z3118,Z6839,Z3118,Z3118⟩⟩,⟨⟨Z669,(R Z4126 u86 86),Z669,Z669⟩,⟨Z1515,(R (R Z5008 u76 76) u96 96),Z1515,Z1515⟩,⟨(R u113 Z2534 113),Z5858,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3249 127),(R (R Z7048 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4308 u86 86),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1871,(R Z5145 u96 96),Z1871,Z1871⟩,⟨Z2753,(R (R Z6184 u18 18) u82 82),Z2753,Z2753⟩,⟨Z3458,(R (R Z7242 u18 18) u82 82),Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31416 ok31416)
