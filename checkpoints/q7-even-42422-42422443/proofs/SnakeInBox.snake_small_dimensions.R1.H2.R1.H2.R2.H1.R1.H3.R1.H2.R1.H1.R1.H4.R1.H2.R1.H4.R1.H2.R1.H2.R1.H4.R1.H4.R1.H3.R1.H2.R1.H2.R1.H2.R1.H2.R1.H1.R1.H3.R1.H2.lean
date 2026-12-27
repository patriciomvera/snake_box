import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s23949 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913528579162128) (lf 57349) (lf 57349)) (node (lf 10773348923201055662114) (lf 1008889885857841176) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1728595) (lf 1004393985495842824) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 972858889278521364) (lf 16712130791) (lf 16712130791))) (node (node (lf 684626317392527492) (lf 1008900885470511148) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8633913991695749628042) (lf 819747495453573160) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 136904298930391) (lf 118760074313764) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105583) (lf 8560262118987189125158) (lf 2105583) (lf 2105583))) (node (node (lf 12013756563) (lf 16644595832) (lf 12013756563) (lf 12013756563)) (node (lf 16376103090) (lf 1008900880974118956) (lf 16376103090) (lf 16376103090)) (node (lf 1892547) (lf 115455096930360) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 972892974139195460) (lf 3162407) (lf 3162407))) (node (node (lf 14698111123) (lf 8264925050528321617936) (lf 14698111123) (lf 14698111123)) (node (lf 103916399599773) (lf 16107044928) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925293) (lf 115455096930384) (lf 1925293) (lf 1925293)) (lf 3277145))) (node (node (node (lf 1335431) (lf 756694358065217564) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 8855211860285916020764) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327403610195) (lf 105013292859412) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905775554777) (lf 91263223513124) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11611119755) (lf 1008913530592428078) (lf 11611119755) (lf 11611119755)) (node (lf 131403384971431) (lf 1080956277062533160) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357961242) (lf 860290894061338662) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067553) (lf 8560262121186212380714) (lf 8658067553) (lf 8658067553))) (node (node (lf 10268876933) (lf 131954482479188) (lf 10268876933) (lf 10268876933)) (node (lf 1107989974220161174) (lf 11677466670) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1908965) (lf 972882535489667132) (lf 1908965) (lf 1908965)) (node (lf 3359031) (lf 1098993765584617552) (lf 3359031) (lf 3359031))) (node (node (lf 846764701413228692) (lf 131951059927056) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 96718788228421268288241696) (lf 117661569302606) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175194343) (lf 1098993770618060882) (lf 16175194343) (lf 16175194343)) (lf 3178857))) (node (node (node (lf 1220741) (lf 981891931620196380) (lf 1220741) (lf 1220741)) (node (lf 57727112241161) (lf 10469670940) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327672045589) (lf 105013293318164) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255135803) (lf 891816085010481188) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301739535) (lf 981886984287633466) (lf 5301739535) (lf 5301739535)) (node (lf 4362444841) (lf 100067101294636) (lf 4362444841) (lf 4362444841)) (node (lf 1826911) (lf 105014769418282) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 134148203872312) (lf 3187075) (lf 3187075))) (node (node (lf 7896026202252887867526) (lf 1080987066810892384) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064487979) (lf 837769590544482358) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577781927) (lf 118753631862852) (lf 16577781927) (lf 16577781927)) (lf 3195205)) (node (node (lf 1826971) (lf 6715371531134182948888) (lf 1826971) (lf 1826971)) (node (lf 12027736546106338197510) (lf 131956025983066) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1990771) (lf 747672307484622856) (lf 1990771) (lf 1990771)) (lf 3506553))) (node (node (node (lf 13356032135) (lf 1116999921246863400) (lf 13356032135) (lf 13356032135)) (node (lf 15570641032) (lf 8855446047466539712540) (lf 15570641032) (lf 15570641032)) (node (lf 9076798002144061472918) (lf 103360468844580) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658288700) (lf 1044953867785797668) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1187857) (lf 123158389325888) (lf 1187857) (lf 1187857)) (node (lf 11289920815357025861650) (lf 981879282807078956) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 140752589668512) (lf 1004411580500721714) (lf 140752589668512) (lf 140752589668512)) (node (lf 3326229) (lf 1044938474622894140) (lf 3326229) (lf 3326229))) (node (node (lf 720660063086346376) (lf 756683906530738192) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9224227823600260169882) (lf 8265105215404137693238) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1080992019110461608) (lf 1004421477447696454) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490127)) (node (node (lf 6509830161) (lf 8043600154838469885976) (lf 6509830161) (lf 6509830161)) (node (lf 61028331806795) (lf 1117015860944044116) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727597867109) (lf 7305757404690416893960) (lf 68727597867109) (lf 68727597867109)) (lf 756694357259911184)))) (node (node (node (node (lf 548869) (lf 1135014318145765392) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 9150593950447406153752) (lf 1368103) (lf 1368103)) (node (lf 102158438002440724053245970) (lf 105012487815176) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880247) (lf 972858889278619668) (lf 16577880247) (lf 16577880247))) (node (node (lf 756688309946753156) (lf 1080971124496269356) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 33538124898341) (lf 92364614402088) (lf 33538124898341) (lf 33538124898341)) (node (lf 136354476007638) (lf 14966030372) (lf 136354476007638) (lf 136354476007638)) (node (lf 2056431) (lf 972870983906426922) (lf 2056431) (lf 2056431))) (node (node (lf 1220629) (lf 963883580894396494) (lf 1220629) (lf 1220629)) (node (lf 16376103060) (lf 8265105209906579554348) (lf 16376103060) (lf 16376103060)) (node (lf 1925283) (lf 122610042732600) (lf 1925283) (lf 1925283)) (node (lf 3162411) (lf 1044953867785797700) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 102264245534736) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 123151745450048) (lf 16980091053) (lf 16980091053)) (node (lf 2072817) (lf 6376095824) (lf 2072817) (lf 2072817)) (lf 3539291))) (node (node (node (lf 1597579) (lf 819744752848519196) (lf 1597579) (lf 1597579)) (node (lf 8486322024707362447522) (lf 819740898383806492) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132995624981) (lf 860280997248581652) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641238745) (lf 1044926379994693668) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11611021445) (lf 100066497396790) (lf 11611021445) (lf 11611021445)) (node (lf 1071961176664227982) (lf 6715398563727063498796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 137453853434010) (lf 105014501130278) (lf 137453853434010) (lf 137453853434010)) (node (lf 8658034753) (lf 97861904138290) (lf 8658034753) (lf 8658034753))) (node (node (lf 3691192343) (lf 1008923975214694486) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558553) (lf 1116988373153087534) (lf 35737953558553) (lf 35737953558553)) (node (lf 7449944167) (lf 1098983325056270396) (lf 7449944167) (lf 7449944167)) (node (lf 3359035) (lf 1099005860212703312) (lf 3359035) (lf 3359035))) (node (node (lf 221199) (lf 1008885487811330064) (lf 221199) (lf 221199)) (node (lf 614467) (lf 136353267253326) (lf 614467) (lf 614467)) (node (lf 16040943791) (lf 1098997069152944216) (lf 16040943791) (lf 16040943791)) (lf 3342697))) (node (node (node (lf 2617319431) (lf 774711505823563816) (lf 2617319431) (lf 2617319431)) (node (lf 31338833158153) (lf 138548935098396) (lf 31338833158153) (lf 31338833158153)) (node (lf 48934106587207) (lf 1044957719029415956) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980598971) (lf 103360267517988) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301723143) (lf 1135009371618508858) (lf 5301723143) (lf 5301723143)) (node (lf 7583834157) (lf 9150404810258172526636) (lf 7583834157) (lf 7583834157)) (node (lf 778319) (lf 891806191083634730) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 1044953867785797688) (lf 3318163) (lf 3318163))) (node (node (lf 48932092846101) (lf 1135030264486920288) (lf 48932092846101) (lf 48932092846101)) (node (lf 94905178124558541550665754) (lf 981884780365217846) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13282160193960349040680) (lf 14966030404) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3342661)) (node (node (lf 1564815) (lf 6420241640352802766872) (lf 1564815) (lf 1564815)) (node (lf 1035945575865442498) (lf 136354475212896) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7718199347) (lf 74772159692808) (lf 7718199347) (lf 7718199347)) (lf 3375485))) (node (node (node (lf 79790579942186610048679940) (lf 819749701120606252) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90068884532266470469812234) (lf 774711499179786280) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 66526426882133) (lf 14965833764) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980598973) (lf 1044926379994841126) (lf 16980598973) (lf 16980598973))) (node (node (lf 10805715081) (lf 138551552344128) (lf 10805715081) (lf 10805715081)) (node (lf 12550824083) (lf 1135001672419377196) (lf 12550824083) (lf 12550824083)) (node (lf 942181) (lf 105015306584114) (lf 942181) (lf 942181)) (node (lf 3490077) (lf 972886377069330500) (lf 3490077) (lf 3490077))) (node (node (lf 972865490711134344) (lf 9150341744470226436112) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 68723839311931) (lf 1008908577555349562) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925227) (lf 1044943972181205062) (lf 1925227) (lf 1925227)) (lf 3293521)) (node (node (lf 15100813469) (lf 83568521379864) (lf 15100813469) (lf 15100813469)) (node (lf 131405532684431) (lf 9298140915524447191126) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104933028083) (lf 74772159954952) (lf 139104933028083) (lf 139104933028083)) (lf 819744752043212816)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212584943640) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553314) (lf 6715389547731715719196) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 120410953375891) (lf 74773166637064) (lf 120410953375891) (lf 120410953375891)) (node (lf 2039929) (lf 972858889278717972) (lf 2039929) (lf 2039929))) (node (node (lf 1171595) (lf 95668450885678) (lf 1171595) (lf 1171595)) (node (lf 1417387) (lf 1134999473396121640) (lf 1417387) (lf 1417387)) (node (lf 1117015867454570648) (lf 134153237332004) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2023647) (lf 846770193803214890) (lf 2023647) (lf 2023647))) (node (node (lf 10182981044251920580612) (lf 1008919579315667022) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 30239992635415) (lf 8855446056262632734764) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929278100447367282850) (lf 105015977476156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244337) (lf 945864779573641286) (lf 3244337) (lf 3244337))) (node (node (lf 85837127663781805736280084) (lf 1008885487811166224) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532543) (lf 981902372551442496) (lf 532543) (lf 532543)) (node (lf 16980418733) (lf 134153237332048) (lf 16980418733) (lf 16980418733)) (lf 3408225))) (node (node (node (lf 1409359877) (lf 10940022812) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 8043618171436002656284) (lf 1384489) (lf 1384489)) (node (lf 51133264076869) (lf 122605479165972) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153058410315284696) (lf 891806189405683748) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1417361) (lf 1008913531129298998) (lf 1417361) (lf 1417361)) (node (lf 3154485265) (lf 7600842279266732589100) (lf 3154485265) (lf 3154485265)) (node (lf 68725718605909) (lf 972882534013272102) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050873) (lf 5369266232) (lf 17249050873) (lf 17249050873))) (node (node (lf 10268893319) (lf 1117010366271782998) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136281) (lf 123156980039726) (lf 66524279136281) (lf 66524279136281)) (node (lf 6912794663) (lf 6375948356) (lf 6912794663) (lf 6912794663)) (node (lf 3277117) (lf 1098993765584699474) (lf 3277117) (lf 3277117))) (node (node (lf 1319067) (lf 8855446040869469945872) (lf 1319067) (lf 1319067)) (node (lf 1459221260487139394) (lf 15033172052) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8855513644349823500462) (lf 127558314950748) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178869))) (node (node (node (lf 9597689991) (lf 837761900606865448) (lf 9597689991) (lf 9597689991)) (node (lf 7046897705) (lf 1008892084881096732) (lf 7046897705) (lf 7046897705)) (node (lf 119311441748167) (lf 122606686879780) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250171) (lf 108857020432420) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745239183) (lf 113262784528448) (lf 11745239183) (lf 11745239183)) (node (lf 7583637521) (lf 837764094328520748) (lf 7583637521) (lf 7583637521)) (node (lf 1827023) (lf 105014769713194) (lf 1827023) (lf 1827023)) (node (lf 3260681) (lf 972880879511175228) (lf 3260681) (lf 3260681))) (node (node (lf 84628054252200188107210760) (lf 6346364587667236257808) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001394393259) (lf 117659958689846) (lf 138001394393259) (lf 138001394393259)) (node (lf 136905372803303) (lf 134153237332036) (lf 136905372803303) (lf 136905372803303)) (lf 3293511)) (node (node (lf 2214830105) (lf 774702704428941336) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 981897974504915022) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443662515) (lf 6936723444023752441864) (lf 16443662515) (lf 16443662515)) (lf 3539325))) (node (node (node (lf 84122371432583) (lf 107213926957100) (lf 84122371432583) (lf 84122371432583)) (node (lf 129205167038635) (lf 8855211866882985787432) (lf 129205167038635) (lf 129205167038635)) (node (lf 66526426882073) (lf 12818399268) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606975676) (lf 7748479278952925855782) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5570207763) (lf 1597524) (lf 5570207763) (lf 5570207763)) (node (lf 133602945163411) (lf 123156845821996) (lf 133602945163411) (lf 133602945163411)) (node (lf 106994141370981130044981282) (lf 105015977410616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 118753161986116) (lf 3490079) (lf 3490079))) (node (node (lf 3959660571) (lf 94567664025616) (lf 3959660571) (lf 3959660571)) (node (lf 35738221912093) (lf 138550948364346) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925291) (lf 115455096930378) (lf 1925291) (lf 1925291)) (lf 3277139)) (node (node (lf 303139) (lf 113259898847256) (lf 303139) (lf 303139)) (node (lf 1071978770998018190) (lf 8855446081551400173658) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980582645) (lf 1044909887320621064) (lf 16980582645) (lf 16980582645)) (lf 89619861864464)))) (node (node (node (node (lf 1335429) (lf 1008913529116033048) (lf 1335429) (lf 1335429)) (node (lf 96218610196615) (lf 7600833263271384809500) (lf 96218610196615) (lf 96218610196615)) (node (lf 1089990970752647314) (lf 1004418174752014344) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66527500640313) (lf 945837291782946836) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11476885643) (lf 927848737299611694) (lf 11476885643) (lf 11476885643)) (node (lf 3154436111) (lf 123156577386536) (lf 3154436111) (lf 3154436111)) (node (lf 67626206978123) (lf 860285396503117862) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445859000902036996286) (lf 93463857627178) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10268876947) (lf 117658683621460) (lf 10268876947) (lf 10268876947)) (node (lf 100617327796375) (lf 9298239971626505338924) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258149) (lf 1004411581171810364) (lf 7047258149) (lf 7047258149)) (node (lf 3227955) (lf 115454895603786) (lf 3227955) (lf 3227955))) (node (node (lf 103914386186389) (lf 9664364560) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564859) (lf 1080987063388209216) (lf 1564859) (lf 1564859)) (node (lf 1957999) (lf 115461539463250) (lf 1957999) (lf 1957999)) (lf 3514795))) (node (node (node (lf 4630683653) (lf 107212853379100) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 85767544635420) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933972254741) (lf 945860935041040404) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056315) (lf 5369167908) (lf 2056315) (lf 2056315))) (node (node (lf 1417373) (lf 12483584058) (lf 1417373) (lf 1417373)) (node (lf 7583686697) (lf 9150368781461153497132) (lf 7583686697) (lf 7583686697)) (node (lf 53332555767837) (lf 1044940128051331110) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249018081) (lf 972886377069330488) (lf 17249018081) (lf 17249018081))) (node (node (lf 14429642899) (lf 1008926176385433690) (lf 14429642899) (lf 14429642899)) (node (lf 66524279021593) (lf 1008901980485746734) (lf 66524279021593) (lf 66524279021593)) (node (lf 15638257831) (lf 14965932100) (lf 15638257831) (lf 15638257831)) (lf 3506497)) (node (node (lf 1826977) (lf 702645110390882328) (lf 1826977) (lf 1826977)) (node (lf 11953940565910645915652) (lf 123159664394326) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13577380161132323209296) (lf 1099005865245966440) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 981877088682983464) (lf 11208351879) (lf 11208351879)) (node (lf 15570641062) (lf 8265105201110486532124) (lf 15570641062) (lf 15570641062)) (node (lf 135804116164759) (lf 12818251812) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732084797) (lf 6174670884) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 11745222791) (lf 117658683621440) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 11543248940) (lf 1466419) (lf 1466419)) (node (lf 106390194929471084095471648) (lf 105015306289202) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490065) (lf 7969885255928744820796) (lf 3490065) (lf 3490065))) (node (node (lf 88520954912905) (lf 6346382602065745772560) (lf 88520954912905) (lf 88520954912905)) (node (lf 7010609527555859234970) (lf 981884780365381686) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 132506789388457) (lf 122608834658374) (lf 132506789388457) (lf 132506789388457)) (lf 3244363)) (node (node (lf 2214797329) (lf 6715398552731947221016) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519691862294538) (lf 1008926169741606996) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315699) (lf 74772159856648) (lf 16846315699) (lf 16846315699)) (lf 3506559))) (node (node (node (lf 92918464454789) (lf 107213927120940) (lf 92918464454789) (lf 92918464454789)) (node (lf 6862972516324592599178) (lf 95668786282536) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 66526963769369) (lf 6375997476) (lf 66526963769369) (lf 66526963769369)) (node (lf 974943) (lf 91264834371622) (lf 974943) (lf 974943))) (node (node (lf 12013707411) (lf 15033720928) (lf 12013707411) (lf 12013707411)) (node (lf 16443220147) (lf 8043708252224643252268) (lf 16443220147) (lf 16443220147)) (node (lf 1876163) (lf 122608834625592) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 118753162035268) (lf 3227941) (lf 3227941))) (node (node (lf 10537361547) (lf 9150359758868735950864) (lf 10537361547) (lf 10537361547)) (node (lf 11658900736126696652828) (lf 688192) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1974507) (lf 127556167467082) (lf 1974507) (lf 1974507)) (lf 3424599)) (node (node (lf 1368227) (lf 123155503644696) (lf 1368227) (lf 1368227)) (node (lf 62128917192721) (lf 127558314950719) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147479) (lf 7969741118750436147220) (lf 8121147479) (lf 8121147479)) (lf 927831143100301328))))) (node (node (node (node (node (lf 90117) (lf 1080953530431176720) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 8043744270026546003992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50033618231379) (lf 860280996443275272) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130775) (lf 1098959680723943444) (lf 16712130775) (lf 16712130775))) (node (node (lf 756683911430455428) (lf 1008900880973979692) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1417261) (lf 100066832859176) (lf 1417261) (lf 1417261)) (node (lf 123709622509721) (lf 122610042732580) (lf 123709622509721) (lf 123709622509721)) (node (lf 2105567) (lf 9002983976757023670310) (lf 2105567) (lf 2105567))) (node (node (lf 14161240211) (lf 16912769148) (lf 14161240211) (lf 14161240211)) (node (lf 134153036513428) (lf 1080958476085788716) (lf 134153036513428) (lf 134153036513428)) (node (lf 1892515) (lf 122609640030264) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 115454895603780) (lf 3211559) (lf 3211559))) (node (node (lf 12550627467) (lf 8855220860888101011472) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021037) (lf 16643981376) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980517093) (lf 122609640030288) (lf 16980517093) (lf 16980517093)) (lf 3359067))) (node (node (node (lf 1597575) (lf 774708756574732316) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 9297933718055750565916) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933972369429) (lf 122605478903828) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775456473) (lf 846767993437601828) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1286283) (lf 1080971124630487086) (lf 1286283) (lf 1286283)) (node (lf 855780147877691534) (lf 1116985074618368040) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 137453853434066) (lf 105014501081126) (lf 137453853434066) (lf 137453853434066)) (node (lf 8658067521) (lf 972875381952938034) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537312389) (lf 136352529055828) (lf 10537312389) (lf 10537312389)) (node (lf 1107989974220062870) (lf 95663149285422) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16443580645) (lf 1004421476776607804) (lf 16443580645) (lf 16443580645)) (node (lf 3424567) (lf 1044953867785797712) (lf 3424567) (lf 3424567))) (node (node (lf 270359) (lf 136349106503696) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 119860592590926) (lf 1597507) (lf 1597507)) (node (lf 16175194319) (lf 1099000918718709842) (lf 16175194319) (lf 16175194319)) (lf 3211625))) (node (node (node (lf 1105927) (lf 1008913529384468508) (lf 1105927) (lf 1105927)) (node (lf 3825541157) (lf 119857237147676) (lf 3825541157) (lf 3825541157)) (node (lf 64327135043605) (lf 122605479362580) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599027) (lf 103359059558436) (lf 16980599027) (lf 16980599027))) (node (node (lf 3154239499) (lf 981891933633462330) (lf 3154239499) (lf 3154239499)) (node (lf 3020234769) (lf 819749695819005996) (lf 3020234769) (lf 3020234769)) (node (lf 794719) (lf 860290894329774122) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 972892974139195448) (lf 3219847) (lf 3219847))) (node (node (lf 1253401) (lf 1080987068958376032) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 837769591886659638) (lf 32439015923739) (lf 32439015923739)) (node (lf 15503777959) (lf 122610042732612) (lf 15503777959) (lf 15503777959)) (lf 3227973)) (node (node (lf 1237135) (lf 756688304577249304) (lf 1237135) (lf 1237135)) (node (lf 12027736550504384708614) (lf 136354072559706) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852679251) (lf 765686706262540296) (lf 7852679251) (lf 7852679251)) (lf 3539321))) (node (node (node (lf 7305658333200028598407) (lf 1134999476013858856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 9298167905236374257692) (lf 1400875) (lf 1400875)) (node (lf 9076798001593970114710) (lf 122608163455012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227422780) (lf 1098997064119549988) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5435957257) (lf 131952334995520) (lf 5435957257) (lf 5435957257)) (node (lf 12550856883) (lf 1008900880973955116) (lf 12550856883) (lf 12550856883)) (node (lf 1153045214564909216) (lf 105015306485810) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3424537) (lf 972880879511273532) (lf 3424537) (lf 3424537))) (node (node (lf 7969714099905612644488) (lf 92368640737296) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1548349) (lf 9150593966940080570422) (lf 1548349) (lf 1548349)) (node (lf 1117020816129425576) (lf 108858027245638) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3178833)) (node (node (lf 6510092321) (lf 8264961083723387158552) (lf 6510092321) (lf 6510092321)) (node (lf 61028197556295) (lf 1135030259721961556) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867093) (lf 7969840191345168711688) (lf 68727597867093) (lf 68727597867093)) (lf 878294295977984016)))) (node (node (node (node (lf 90119) (lf 107212584779800) (lf 90119) (lf 90119)) (node (lf 30239724216359) (lf 756690503600504860) (lf 30239724216359) (lf 30239724216359)) (node (lf 102158438020455122562727954) (lf 891817738707189768) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 81370035027988) (lf 16577781975) (lf 16577781975))) (node (node (lf 1138699) (lf 1135001675037114412) (lf 1138699) (lf 1138699)) (node (lf 4094009381) (lf 1008898681950699560) (lf 4094009381) (lf 4094009381)) (node (lf 123159866687640) (lf 127556167467044) (lf 123159866687640) (lf 123159866687640)) (node (lf 2056415) (lf 846770192997908522) (lf 2056415) (lf 2056415))) (node (node (lf 46731190542357) (lf 963883583041880142) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 9298122878036193493036) (lf 1499191) (lf 1499191)) (node (lf 1990851) (lf 12818546744) (lf 1990851) (lf 1990851)) (node (lf 3244331) (lf 1098997064119550020) (lf 3244331) (lf 3244331))) (node (node (lf 51129237069845) (lf 9664200720) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091037) (lf 131948912214080) (lf 16980091037) (lf 16980091037)) (node (lf 16980517037) (lf 14966030416) (lf 16980517037) (lf 16980517037)) (lf 3277149))) (node (node (node (lf 1335443) (lf 837759151358033948) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 9150404801462079504412) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327135158341) (lf 860285395295158292) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956185305) (lf 93462246801444) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1187973) (lf 12215148598) (lf 1187973) (lf 1187973)) (node (lf 8781505959233624260750) (lf 6862972516317008347180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332555817045) (lf 91265841102886) (lf 53332555817045) (lf 53332555817045)) (node (lf 8657969249) (lf 972875381953036338) (lf 8657969249) (lf 8657969249))) (node (node (lf 5838675991) (lf 1008923977362178134) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023607) (lf 1135002771931004974) (lf 66524816023607) (lf 66524816023607)) (node (lf 7986815079) (lf 108864469516356) (lf 7986815079) (lf 7986815079)) (node (lf 3391803) (lf 972892974407680082) (lf 3391803) (lf 3391803))) (node (node (lf 778267) (lf 1080943082922999824) (lf 778267) (lf 778267)) (node (lf 680003) (lf 138552290541646) (lf 680003) (lf 680003)) (node (lf 16040911055) (lf 1099000919121363032) (lf 16040911055) (lf 16040911055)) (lf 3285391))) (node (node (node (lf 4764803079) (lf 783718705078321192) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999397) (lf 8043708243428550230044) (lf 57728185999397) (lf 57728185999397)) (node (lf 65426780905495) (lf 1098983322371915796) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846315739) (lf 1044938474622779428) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301985295) (lf 1135014320964337722) (lf 5301985295) (lf 5301985295)) (node (lf 7583670289) (lf 9297978762848117375020) (lf 7583670289) (lf 7583670289)) (node (lf 1843423) (lf 1004411579963850794) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 1098997064119550008) (lf 3326211) (lf 3326211))) (node (node (lf 48932092846089) (lf 1117024662070427760) (lf 48932092846089) (lf 48932092846089)) (node (lf 94905178124558541550600218) (lf 1008906378532094006) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13282196222757368004648) (lf 127556167467076) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162439)) (node (node (lf 1826959) (lf 6715389545532692463640) (lf 1826959) (lf 1826959)) (node (lf 963883583311200390) (lf 138553498501216) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577896691) (lf 972852292208590856) (lf 16577896691) (lf 16577896691)) (lf 3391869))) (node (node (node (lf 9740061023700435124228) (lf 837764099630121004) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102816082665643) (lf 94569274638376) (lf 102816082665643) (lf 102816082665643)) (node (lf 48934106603545) (lf 108864469516324) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249050869) (lf 846767993974652966) (lf 17249050869) (lf 17249050869))) (node (node (lf 87970662170760) (lf 13825761358) (lf 87970662170760) (lf 87970662170760)) (node (lf 16308986035) (lf 113261241024556) (lf 16308986035) (lf 16308986035)) (node (lf 876647) (lf 122607492628530) (lf 876647) (lf 876647)) (node (lf 3522845) (lf 108857825738820) (lf 3522845) (lf 3522845))) (node (node (lf 972865490711117960) (lf 6420241635954756255760) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 33539064438813) (lf 1135009369000771642) (lf 33539064438813) (lf 33539064438813)) (node (lf 7181262891) (lf 1099000917913403462) (lf 7181262891) (lf 7181262891)) (lf 3342673)) (node (node (lf 10805780625) (lf 981868287690801176) (lf 10805780625) (lf 10805780625)) (node (lf 130856783569094) (lf 8855446079352376918102) (lf 130856783569094) (lf 130856783569094)) (node (lf 16712114419) (lf 972852292208853000) (lf 16712114419) (lf 16712114419)) (lf 878301992559493136)))) (node (node (node (node (lf 1106053) (lf 963859940656201752) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 6862963500321660567580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1089990970954113218) (lf 105012487913480) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306077785) (lf 81370035126292) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1269899) (lf 107214061174830) (lf 1269899) (lf 1269899)) (node (lf 1548461) (lf 11274977320) (lf 1548461) (lf 1548461)) (node (lf 136354476007576) (lf 134148203995172) (lf 136354476007576) (lf 136354476007576)) (node (lf 2023615) (lf 7969840210036866383914) (lf 2023615) (lf 2023615))) (node (node (lf 10182981046450943836164) (lf 1080977171206242382) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65424633258023) (lf 9150593961442522431532) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876069) (lf 122608163520572) (lf 1876069) (lf 1876069)) (node (lf 3326257) (lf 9002956972751445442630) (lf 3326257) (lf 3326257))) (node (node (lf 10478164998020239958042) (lf 1080943082922835984) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516155) (lf 1008923970718318656) (lf 516155) (lf 516155)) (node (lf 1876141) (lf 134148203995216) (lf 1876141) (lf 1876141)) (lf 3440993))) (node (node (node (lf 2483101701) (lf 13087506460) (lf 2483101701) (lf 2483101701)) (node (lf 2751782949) (lf 8264979100320919928860) (lf 2751782949) (lf 2751782949)) (node (lf 64327672078421) (lf 1004411578487455764) (lf 64327672078421) (lf 64327672078421)) (node (lf 1121531563521933528) (lf 93463857414180) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11611119749) (lf 1080963977066709046) (lf 11611119749) (lf 11611119749)) (node (lf 7583686701) (lf 783720898799976492) (lf 7583686701) (lf 7583686701)) (node (lf 51133398294557) (lf 1004421475300212774) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050865) (lf 115454224400440) (lf 17249050865) (lf 17249050865))) (node (node (lf 12282175639) (lf 1117010368419266646) (lf 12282175639) (lf 12282175639)) (node (lf 35737953443865) (lf 131953073193006) (lf 35737953443865) (lf 35737953443865)) (node (lf 16040927463) (lf 14965882948) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 1098997064119582808) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 9150666003643397701648) (lf 1319063) (lf 1319063)) (node (lf 1459212463387459588) (lf 16107044948) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1974385) (lf 134148203970623) (lf 1974385) (lf 1974385)) (lf 3277173))) (node (node (node (lf 10134560903) (lf 92369916002344) (lf 10134560903) (lf 10134560903)) (node (lf 7046766601) (lf 1116978477548601372) (lf 7046766601) (lf 7046766601)) (node (lf 119311441649815) (lf 105014769303588) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 972886377069330468) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892722831) (lf 10939433024) (lf 13892722831) (lf 13892722831)) (node (lf 7583834129) (lf 8264979109117012951084) (lf 7583834129) (lf 7583834129)) (node (lf 1843297) (lf 122606955757610) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 1044938474622844988) (lf 3293449) (lf 3293449))) (node (node (lf 84122774184073) (lf 684626312492679184) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001394393243) (lf 123157516910646) (lf 138001394393243) (lf 138001394393243)) (node (lf 132506789404841) (lf 134148203995204) (lf 132506789404841) (lf 132506789404841)) (lf 3342663)) (node (node (lf 2214830097) (lf 8264916047727113371672) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519692063694914) (lf 1135020364117213262) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577880275) (lf 7969741112153366380552) (lf 16577880275) (lf 16577880275)) (lf 3359103))) (node (node (node (lf 92918464454791) (lf 11544059948) (lf 92918464454791) (lf 92918464454791)) (node (lf 102816082649227) (lf 9150359772062875484200) (lf 102816082649227) (lf 102816082649227)) (node (lf 66526963769429) (lf 6375948324) (lf 66526963769429) (lf 66526963769429)) (node (lf 1056863) (lf 7969840207837843128358) (lf 1056863) (lf 1056863))) (node (node (lf 5570453523) (lf 14362894422) (lf 5570453523) (lf 5570453523)) (node (lf 133603213598867) (lf 131952938975276) (lf 133603213598867) (lf 133603213598867)) (node (lf 1892581) (lf 12818350136) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 6174621764) (lf 3522847) (lf 3522847))) (node (node (lf 6107144219) (lf 774698306382430224) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311917) (lf 8043744288718243676218) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040943787) (lf 118753631862858) (lf 16040943787) (lf 16040943787)) (lf 3391829)) (node (node (lf 319523) (lf 10201235480) (lf 319523) (lf 319523)) (node (lf 62128917192783) (lf 9298167939321234718810) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712114405) (lf 81367618846740) (lf 16712114405) (lf 16712114405)) (lf 107212047908880)))) (node (node (node (node (lf 1597573) (lf 1080971123154092056) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 774704903452196892) (lf 127005338443943) (lf 127005338443943)) (node (lf 8929206034056095482002) (lf 122604674056200) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950812216) (lf 9002956945263654748180) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537279627) (lf 107214061338670) (lf 10537279627) (lf 10537279627)) (node (lf 61026049810471) (lf 131952670539816) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133398212635) (lf 1004400584578973734) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105473) (lf 972870983906525226) (lf 2105473) (lf 2105473))) (node (node (lf 10537312403) (lf 117660831105108) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418983) (lf 6863008546213539004462) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852564549) (lf 122608163569724) (lf 7852564549) (lf 7852564549)) (node (lf 3277107) (lf 1098993765584617546) (lf 3277107) (lf 3277107))) (node (node (lf 10805813397) (lf 117657408552976) (lf 10805813397) (lf 10805813397)) (node (lf 1564855) (lf 1135030259721961536) (lf 1564855) (lf 1564855)) (node (lf 7584211023) (lf 122609640112210) (lf 7584211023) (lf 7584211023)) (lf 3539297))) (node (node (node (lf 4630814725) (lf 963859940924637212) (lf 4630814725) (lf 4630814725)) (node (lf 3825541159) (lf 981870486714056732) (lf 3825541159) (lf 3825541159)) (node (lf 64327403610133) (lf 1004418175557320724) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389615723) (lf 118753161838628) (lf 8389615723) (lf 8389615723))) (node (node (lf 774704907479498884) (lf 13087752250) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 4362461201) (lf 9297942734051098345516) (lf 4362461201) (lf 4362461201)) (node (lf 68725987057693) (lf 1098983323579875366) (lf 68725987057693) (lf 68725987057693)) (node (lf 17248952545) (lf 118753162035256) (lf 17248952545) (lf 17248952545))) (node (node (lf 12282159239) (lf 1080983768276009050) (lf 12282159239) (lf 12282159239)) (node (lf 11511308769138242404392) (lf 8265105211006091182126) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16040911047) (lf 115461539381316) (lf 16040911047) (lf 16040911047)) (lf 3522881)) (node (node (lf 1269911) (lf 8264843990133075312664) (lf 1269911) (lf 1269911)) (node (lf 47834057990151) (lf 131955757547606) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194345) (lf 1099005867393450088) (lf 16175194345) (lf 16175194345)) (lf 3375481))) (node (node (node (lf 13355835527) (lf 1008898686447255592) (lf 13355835527) (lf 13355835527)) (node (lf 127554691580040) (lf 8265123215508996046876) (lf 127554691580040) (lf 127554691580040)) (node (lf 9076798002144061571270) (lf 6375800868) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329235005) (lf 127550328799268) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13892706439) (lf 119857706909760) (lf 13892706439) (lf 13892706439)) (node (lf 11289668611578869858322) (lf 927836086473326636) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 106390194929471083827036192) (lf 105015306387506) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3178773) (lf 891816086486958140) (lf 3178773) (lf 3178773))) (node (node (lf 119307817394325) (lf 85771570872336) (lf 119307817394325) (lf 119307817394325)) (node (lf 9224227824150620029098) (lf 1008906378532257846) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136904835899561) (lf 108858027147334) (lf 136904835899561) (lf 136904835899561)) (lf 3293515)) (node (node (lf 4362346521) (lf 95667712540696) (lf 4362346521) (lf 4362346521)) (node (lf 99740291233317385788735498) (lf 1117012562409111636) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16309182643) (lf 972852292208754696) (lf 16309182643) (lf 16309182643)) (lf 3539327))) (node (node (node (lf 92919001325701) (lf 963864889196724268) (lf 92919001325701) (lf 92919001325701)) (node (lf 8633913991695816810658) (lf 8264925063722461151272) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12691900407449987498068) (lf 14965932068) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 115457138689183988937637950) (lf 972868784883269670) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161191059) (lf 15033983072) (lf 14161191059) (lf 14161191059)) (node (lf 16443138197) (lf 8265069181109560524844) (lf 16443138197) (lf 16443138197)) (node (lf 1876131) (lf 12818448440) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 6174670916) (lf 3260709) (lf 3260709))) (node (node (lf 12550643867) (lf 9297933711458680799248) (lf 12550643867) (lf 12550643867)) (node (lf 12685107373) (lf 14362001472) (lf 12685107373) (lf 12685107373)) (node (lf 16175161517) (lf 127550328922186) (lf 16175161517) (lf 16175161517)) (lf 3178841)) (node (node (lf 1400995) (lf 131951596797976) (lf 1400995) (lf 1400995)) (node (lf 1513271053890756686) (lf 860268901815189512) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8121147447) (lf 81368424316948) (lf 8121147447) (lf 8121147447)) (lf 927848735286345744))))) (node (node (node (node (node (lf 155653) (lf 1080971122617221136) (lf 155653) (lf 155653)) (node (lf 10773348921001831055364) (lf 8265105198911463276568) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102158438020456222141603906) (lf 801715506838388744) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130743) (lf 81369229721620) (lf 16712130743) (lf 16712130743))) (node (node (lf 756688309476966532) (lf 1008913530458210348) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3020251173) (lf 9150404808059149271080) (lf 3020251173) (lf 3020251173)) (node (lf 136903762043033) (lf 12818546724) (lf 136903762043033) (lf 136903762043033)) (node (lf 2105535) (lf 6936777505910978658346) (lf 2105535) (lf 2105535))) (node (node (lf 14161436819) (lf 16913031292) (lf 14161436819) (lf 14161436819)) (node (lf 16376021140) (lf 1116987273641623596) (lf 16376021140) (lf 16376021140)) (node (lf 1990891) (lf 118753161895992) (lf 1990891) (lf 1990891)) (node (lf 3260711) (lf 1098993765584617540) (lf 3260711) (lf 3260711))) (node (node (lf 14698111115) (lf 100065222246416) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021021) (lf 16912449600) (lf 139100906021021) (lf 139100906021021)) (node (lf 1974501) (lf 118753631862864) (lf 1974501) (lf 1974501)) (lf 3391835))) (node (node (node (lf 1204363) (lf 878296495806578716) (lf 1204363) (lf 1204363)) (node (lf 127005338427527) (lf 783712101364776988) (lf 127005338427527) (lf 127005338427527)) (node (lf 51132995625029) (lf 860278798225293332) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956283625) (lf 91264834125860) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1417355) (lf 1135014320159031342) (lf 1417355) (lf 1417355)) (node (lf 1071961176664260774) (lf 8265105207707556298792) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 122060489244826) (lf 122606687125542) (lf 122060489244826) (lf 122060489244826)) (node (lf 8658034801) (lf 846774591849726002) (lf 8658034801) (lf 8658034801))) (node (node (lf 702645114753925252) (lf 981902377450422358) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 1008901980485582894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2007269) (lf 122608163717180) (lf 2007269) (lf 2007269)) (node (lf 3506487) (lf 1098997064119550032) (lf 3506487) (lf 3506487))) (node (node (lf 778273) (lf 138548129792016) (lf 778273) (lf 778273)) (node (lf 565315) (lf 123159127523406) (lf 565315) (lf 565315)) (node (lf 16175194287) (lf 118760074346584) (lf 16175194287) (lf 16175194287)) (lf 3260777))) (node (node (node (lf 1006706695) (lf 1134996726765027356) (lf 1006706695) (lf 1006706695)) (node (lf 2751766537) (lf 123155772080156) (lf 2751766537) (lf 2751766537)) (node (lf 102762974726248130400632852) (lf 1044940126843371540) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980599019) (lf 103359462211620) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301723147) (lf 1080966176089964602) (lf 5301723147) (lf 5301723147)) (node (lf 7583670313) (lf 8264961094718503436332) (lf 7583670313) (lf 7583670313)) (node (lf 778331) (lf 1004406082405629994) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 1098993765584617528) (lf 3285391) (lf 3285391))) (node (node (lf 31337759285257) (lf 1117015863829921888) (lf 31337759285257) (lf 31337759285257)) (node (lf 67623924949035) (lf 12214337590) (lf 67623924949035) (lf 67623924949035)) (node (lf 1908841) (lf 12818546756) (lf 1908841) (lf 1908841)) (lf 3260741)) (node (node (lf 1564823) (lf 92369177608216) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768159698950) (lf 138553095848026) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852679219) (lf 74770549080072) (lf 7852679219) (lf 7852679219)) (lf 3187075))) (node (node (node (lf 1122313) (lf 783720904101576748) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 6420241649148895789096) (lf 32438747504683) (lf 32438747504683)) (node (lf 1777753) (lf 12818350116) (lf 1777753) (lf 1777753)) (node (lf 14020102025498824769596) (lf 6936741474914936373286) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10035389081661512728584) (lf 131954482479168) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12282388627) (lf 1080958476085624876) (lf 12282388627) (lf 12282388627)) (node (lf 843877) (lf 1004418177570586674) (lf 843877) (lf 843877)) (node (lf 3490073) (lf 1044938474622943292) (lf 3490073) (lf 3490073))) (node (node (lf 972865490711134356) (lf 8043537100045640073232) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35738222026797) (lf 12482773050) (lf 35738222026797) (lf 35738222026797)) (node (lf 1117024664621465768) (lf 122608834805830) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3211601)) (node (node (lf 10805813401) (lf 9150404799263056248856) (lf 10805813401) (lf 10805813401)) (node (lf 100949364644900102929465358) (lf 8265123247394833252438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724918087124272316500) (lf 846751502910849032) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 774708755769425936)))) (node (node (node (node (lf 155655) (lf 13087473688) (lf 155655) (lf 155655)) (node (lf 56628540203047) (lf 92369446043676) (lf 56628540203047) (lf 56628540203047)) (node (lf 102158438020456222074355730) (lf 1004411577682149384) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 1098959680724041748) (lf 16577781943) (lf 16577781943))) (node (node (lf 2885804043) (lf 1135014320024813612) (lf 2885804043) (lf 2885804043)) (node (lf 12684992683) (lf 1080956277062369320) (lf 12684992683) (lf 12684992683)) (node (lf 1117015867454570648) (lf 127550328922148) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2056383) (lf 7305757423382114566186) (lf 2056383) (lf 2056383))) (node (node (lf 10182728842672787832836) (lf 981897981551394894) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772796967) (lf 8265123224305089069100) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990819) (lf 127558314950712) (lf 1990819) (lf 1990819)) (node (lf 3309867) (lf 134148203970628) (lf 3309867) (lf 3309867))) (node (node (lf 51131384569877) (lf 927820693310537744) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135011022429847708) (lf 136347495596096) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1974445) (lf 127556167467088) (lf 1974445) (lf 1974445)) (lf 3318163))) (node (node (node (lf 1597587) (lf 89620667170844) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 837755296893321244) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734814781461) (lf 105013293023252) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302812360920) (lf 846770192460890148) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11611119761) (lf 13087719478) (lf 11611119761) (lf 11611119761)) (node (lf 3154485289) (lf 783720897457799212) (lf 3154485289) (lf 3154485289)) (node (lf 68725987057755) (lf 945860936248999974) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657969217) (lf 97862709542962) (lf 8657969217) (lf 8657969217))) (node (node (lf 5838921751) (lf 1080981569252753494) (lf 5838921751) (lf 5838921751)) (node (lf 31339772715033) (lf 113261375242286) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047274567) (lf 122608834625604) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 8560262143176444936274) (lf 3506491) (lf 3506491))) (node (node (lf 778263) (lf 1134986279256752144) (lf 778263) (lf 778263)) (node (lf 1630403) (lf 14362001492) (lf 1630403) (lf 1630403)) (node (lf 16040911023) (lf 127556167467100) (lf 16040911023) (lf 16040911023)) (lf 3457393))) (node (node (node (lf 2617368583) (lf 819747502097350696) (lf 2617368583) (lf 2617368583)) (node (lf 57727112224777) (lf 8265069172313467502620) (lf 57727112224777) (lf 57727112224777)) (node (lf 103367511432038939215151126) (lf 1099000914557960212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315707) (lf 5369266212) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956875) (lf 1335360) (lf 9731956875) (lf 9731956875)) (node (lf 4362412049) (lf 837764092986343468) (lf 4362412049) (lf 4362412049)) (node (lf 1827035) (lf 93464864358442) (lf 1827035) (lf 1827035)) (node (lf 3178761) (lf 891816085010546748) (lf 3178761) (lf 3178761))) (node (node (lf 84628054144109948558278664) (lf 1135039058432458864) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103916399648939) (lf 1080963973643763766) (lf 103916399648939) (lf 103916399648939)) (node (lf 13282196226605860044840) (lf 127550328922180) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3211591)) (node (node (lf 8191210140627507527822) (lf 774702703086764056) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035941177349128326) (lf 136355548954736) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846332147) (lf 1044909887320260616) (lf 16846332147) (lf 16846332147)) (lf 3416479))) (node (node (node (lf 9740061028098481635332) (lf 878304193461829676) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 96218878664843) (lf 774711500521963560) (lf 96218878664843) (lf 96218878664843)) (node (lf 66526963769431) (lf 108858027065380) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249050813) (lf 846767994377306150) (lf 17249050813) (lf 17249050813))) (node (node (lf 1204243) (lf 13826023502) (lf 1204243) (lf 1204243)) (node (lf 16308920467) (lf 11543412780) (lf 16308920467) (lf 16308920467)) (node (lf 942183) (lf 1044957721042681906) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 1098987168514752580) (lf 3359007) (lf 3359007))) (node (node (lf 1269787) (lf 6715389541134645952528) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 119859250413626) (lf 68723570860077) (lf 68723570860077)) (node (lf 1958123) (lf 6375997514) (lf 1958123) (lf 1958123)) (lf 3162451)) (node (node (lf 15100813465) (lf 1008889885857677336) (lf 15100813465) (lf 15100813465)) (node (lf 122059683840142) (lf 9150593984532266614870) (lf 122059683840142) (lf 122059683840142)) (node (lf 16980549875) (lf 972852292208951304) (lf 16980549875) (lf 16980549875)) (lf 837759150552727568)))) (node (node (node (node (lf 1138821) (lf 963877532842246168) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 774704902110019612) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981902380672499858) (lf 74773166686216) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306077753) (lf 1098959680724140052) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1400971) (lf 11678277678) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 117659019165736) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 134155384815652) (lf 1794139) (lf 1794139)) (node (lf 1958111) (lf 846770194608521258) (lf 1958111) (lf 1958111))) (node (node (lf 10182981046451145187332) (lf 1080977173353726030) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 93696104730989123407855638) (lf 9298167914032467279916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852597349) (lf 891816085010505788) (lf 7852597349) (lf 7852597349)) (node (lf 3162419) (lf 1098987168514932806) (lf 3162419) (lf 3162419))) (node (node (lf 10478164998020239958036) (lf 1116971880478670864) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 516151) (lf 1008926169741606976) (lf 516151) (lf 516151)) (node (lf 2072749) (lf 134155384815696) (lf 2072749) (lf 2072749)) (lf 3473761))) (node (node (node (lf 4630585349) (lf 927848736091652124) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174565) (lf 10469507100) (lf 31338833174565) (lf 31338833174565)) (node (lf 51133264076821) (lf 81370236452884) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153058410315186392) (lf 1044928579017981988) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1286277) (lf 102265520652346) (lf 1286277) (lf 1286277)) (node (lf 4362461225) (lf 8264925065921484406828) (lf 4362461225) (lf 4362461225)) (node (lf 68725718605853) (lf 105014501277734) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050849) (lf 118753161936952) (lf 17249050849) (lf 17249050849))) (node (node (lf 14429659287) (lf 1135024766928781398) (lf 14429659287) (lf 14429659287)) (node (lf 66524816023593) (lf 136351119769646) (lf 66524816023593) (lf 66524816023593)) (node (lf 16577798375) (lf 12818448452) (lf 16577798375) (lf 16577798375)) (lf 3375425)) (node (node (lf 1319055) (lf 6715317487938654404632) (lf 1319055) (lf 1319055)) (node (lf 1459221259480481796) (lf 16643981396) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211049) (lf 134153237332060) (lf 7584211049) (lf 7584211049)) (lf 3309941))) (node (node (node (lf 11208302727) (lf 13087604776) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 1134992876326518812) (lf 128104447402121) (lf 128104447402121)) (node (lf 135804116164807) (lf 105015306240036) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 118753161986084) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745222795) (lf 5637693504) (lf 11745222795) (lf 11745222795)) (node (lf 11216124835161132335144) (lf 8855274919476792344620) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 106390194929471084095537232) (lf 1044940128319766570) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3326217) (lf 891816085278998588) (lf 3326217) (lf 3326217))) (node (node (lf 119307280507029) (lf 83572547584016) (lf 119307280507029) (lf 119307280507029)) (node (lf 102816351084699) (lf 131953610063926) (lf 102816351084699) (lf 102816351084699)) (node (lf 136904835915945) (lf 134155384815684) (lf 136904835915945) (lf 136904835915945)) (lf 3162443)) (node (node (lf 4362346525) (lf 8855211858086892765208) (lf 4362346525) (lf 4362346525)) (node (lf 12175256455500754599946) (lf 8265123242996786741326) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880243) (lf 8560036922513145774088) (lf 16577880243) (lf 16577880243)) (lf 3383707))) (node (node (node (lf 92919001325703) (lf 13087637548) (lf 92919001325703) (lf 92919001325703)) (node (lf 129205167055019) (lf 9297933724652820332584) (lf 129205167055019) (lf 129205167055019)) (node (lf 53332287332377) (lf 14965882916) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007735) (lf 846767995585265702) (lf 1007735) (lf 1007735))) (node (node (lf 10134659219) (lf 14631067738) (lf 10134659219) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 136350985551916) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1925349) (lf 14965833784) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 134148203823172) (lf 3178789) (lf 3178789))) (node (node (lf 6107389979) (lf 8264916043329066860560) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311901) (lf 8265105217603160948794) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846250155) (lf 6376095818) (lf 16846250155) (lf 16846250155)) (lf 3359063)) (node (node (lf 352291) (lf 117657945423896) (lf 352291) (lf 352291)) (node (lf 53331750412305) (lf 105014501302310) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980549861) (lf 81369229459476) (lf 16980549861) (lf 16980549861)) (lf 10939924496)))) (node (node (node (node (lf 1138823) (lf 1116982327987077144) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 8043555121041219354652) (lf 100616656707719) (lf 100616656707719)) (node (lf 51133264076883) (lf 1044940126038065160) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445145505848) (lf 9002983966861419020308) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11611021451) (lf 963877534318641198) (lf 11611021451) (lf 11611021451)) (node (lf 91277957943849737030778894) (lf 136350717116456) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 67626072694859) (lf 105014500982822) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658067577) (lf 7969885246033140170794) (lf 8658067577) (lf 8658067577))) (node (node (lf 86321931657349) (lf 123158389325908) (lf 86321931657349) (lf 86321931657349)) (node (lf 855784546461073558) (lf 819750795330633774) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7852564517) (lf 122608163618876) (lf 7852564517) (lf 7852564517)) (node (lf 3309875) (lf 134148203970634) (lf 3309875) (lf 3309875))) (node (node (lf 103914654638229) (lf 119856431841296) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564847) (lf 1117024657037197376) (lf 1564847) (lf 1564847)) (node (lf 7449731119) (lf 1044950569250971730) (lf 7449731119) (lf 7449731119)) (lf 3162467))) (node (node (node (lf 1122437) (lf 963877533110681628) (lf 1122437) (lf 1122437)) (node (lf 2751782921) (lf 1008892084880932892) (lf 2751782921) (lf 2751782921)) (node (lf 64327672045637) (lf 972882532805312532) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615707) (lf 127550328602660) (lf 8389615707) (lf 8389615707))) (node (node (lf 1171471) (lf 927848738104918074) (lf 1171471) (lf 1171471)) (node (lf 7583834159) (lf 6863008545114027376684) (lf 7583834159) (lf 7583834159)) (node (lf 68725718556701) (lf 1099000915765919782) (lf 68725718556701) (lf 68725718556701)) (node (lf 1157563659344281824) (lf 6174670904) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 14429642887) (lf 1080983770423492698) (lf 14429642887) (lf 14429642887)) (node (lf 11511308765289750265880) (lf 8855446057362144362542) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16040911015) (lf 122609640030276) (lf 16040911015) (lf 16040911015)) (lf 3547567)) (node (node (lf 1269903) (lf 9150287705672744402968) (lf 1269903) (lf 1269903)) (node (lf 12027736550504854511682) (lf 136353804124246) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 17248952553) (lf 666607514057605128) (lf 17248952553) (lf 17248952553)) (lf 3424633))) (node (node (node (lf 11208417415) (lf 1080956280485314600) (lf 11208417415) (lf 11208417415)) (node (lf 127554691580040) (lf 8855419025868775440412) (lf 127554691580040) (lf 127554691580040)) (node (lf 8191327264458147414166) (lf 14965735460) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020102025499227619420) (lf 134148203872292) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 13892968591) (lf 119859854393408) (lf 13892968591) (lf 13892968591)) (node (lf 11289920815357227327522) (lf 94563637657644) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 140752589668568) (lf 122607492431922) (lf 140752589668568) (lf 140752589668568)) (node (lf 3277077) (lf 8560181066288524214332) (lf 3277077) (lf 3277077))) (node (node (lf 119307280490633) (lf 6346436645261274316816) (lf 119307280490633) (lf 119307280490633)) (node (lf 9224227824150620029082) (lf 1135007169977679926) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136905372803241) (lf 122608834707526) (lf 136905372803241) (lf 136905372803241)) (lf 3359055)) (node (node (lf 6509830169) (lf 819738699360550936) (lf 6509830169) (lf 6509830169)) (node (lf 1695823) (lf 1135026961187029076) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 1044909887320424456) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 734172510832263184))) (node (node (node (lf 92919001391241) (lf 981891932693938220) (lf 92919001391241) (lf 92919001391241)) (node (lf 8633859947400709554314) (lf 8855220874082240544808) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12691792317210438565912) (lf 115461539381284) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2105595) (lf 91265639776294) (lf 2105595) (lf 2105595))) (node (node (lf 12013723795) (lf 16107462768) (lf 12013723795) (lf 12013723795)) (node (lf 16443220117) (lf 963864884029325356) (lf 16443220117) (lf 16443220117)) (node (lf 1925351) (lf 6375997496) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 127550328799300) (lf 3309861) (lf 3309861))) (node (node (lf 14698127515) (lf 783705504295010320) (lf 14698127515) (lf 14698127515)) (node (lf 12685107357) (lf 14630469696) (lf 12685107357) (lf 12685107357)) (node (lf 2072811) (lf 127558314950730) (lf 2072811) (lf 2072811)) (lf 3211609)) (node (node (lf 1466531) (lf 136349643374616) (lf 1466531) (lf 1466531)) (node (lf 1513262256791076880) (lf 105012487553032) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986667575) (lf 81369229623316) (lf 7986667575) (lf 7986667575)) (lf 981891930814890000))))) (node (node (node (node (node (lf 286725) (lf 1134996725959720976) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 9150548914451132366872) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 102157552558725185994768402) (lf 105012487716872) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880279) (lf 945837291111743508) (lf 16577880279) (lf 16577880279))) (node (node (lf 756688309946753158) (lf 1080958479508570156) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 4094009387) (lf 11274813480) (lf 4094009387) (lf 4094009387)) (node (lf 136904298930329) (lf 6376095780) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056439) (lf 846770192461004842) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 113262784577614) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134153036513428) (lf 1135001672419541036) (lf 134153036513428) (lf 134153036513428)) (node (lf 1925315) (lf 118760074313784) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 118753430536260) (lf 3309863) (lf 3309863))) (node (node (lf 14698373275) (lf 837748699823554576) (lf 14698373275) (lf 14698373275)) (node (lf 12684992669) (lf 119852807913536) (lf 12684992669) (lf 12684992669)) (node (lf 16175112365) (lf 12818546768) (lf 16175112365) (lf 16175112365)) (lf 3440987))) (node (node (node (lf 1335435) (lf 878297595318222876) (lf 1335435) (lf 1335435)) (node (lf 6715398561535624495238) (lf 8043564128240474112028) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 64327672045651) (lf 1004393986301149204) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303956283609) (lf 972868784883023908) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537279621) (lf 837769597188259894) (lf 10537279621) (lf 10537279621)) (node (lf 1071961176664260750) (lf 9150666016837537234984) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1126021967331868826) (lf 1004411579695415334) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658034785) (lf 846774592655032370) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237015) (lf 981902379597906006) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 1080959575597252654) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892455) (lf 1044940129527726140) (lf 1892455) (lf 1892455)) (node (lf 3211577) (lf 134148203970640) (lf 3211577) (lf 3211577))) (node (node (lf 221207) (lf 981863889644453904) (lf 221207) (lf 221207)) (node (lf 581699) (lf 131955220676686) (lf 581699) (lf 581699)) (node (lf 16040943823) (lf 1044957723592818776) (lf 16040943823) (lf 16040943823)) (lf 3309929))) (node (node (node (lf 1543577607) (lf 1135014318951071772) (lf 1543577607) (lf 1543577607)) (node (lf 7046766629) (lf 131951865233436) (lf 7046766629) (lf 7046766629)) (node (lf 1761367) (lf 1044916484390510612) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 972880879511109668) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154239495) (lf 1080971125435793466) (lf 3154239495) (lf 3154239495)) (node (lf 4362444817) (lf 8855256905078282829868) (lf 4362444817) (lf 4362444817)) (node (lf 778327) (lf 105014769516586) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 118753430536248) (lf 3293443) (lf 3293443))) (node (node (lf 48929945329673) (lf 1117015865977405536) (lf 48929945329673) (lf 48929945329673)) (node (lf 94905178124558541550665770) (lf 100061195796534) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 108807751488355205487820840) (lf 6376095812) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3293509)) (node (node (lf 1826967) (lf 9150341748868272947224) (lf 1826967) (lf 1826967)) (node (lf 127008023109831) (lf 131956428636256) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255332403) (lf 846751500763168776) (lf 8255332403) (lf 8255332403)) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 878297596391964716) (lf 22541666230281) (lf 22541666230281)) (node (lf 90068884478223274941366282) (lf 6715389554328785485864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53332287348821) (lf 6375899172) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980599029) (lf 7969759143044550311974) (lf 16980599029) (lf 16980599029))) (node (node (lf 9731956873) (lf 138549404860480) (lf 9731956873) (lf 9731956873)) (node (lf 16308953267) (lf 1116987273641459756) (lf 16308953267) (lf 16308953267)) (node (lf 876645) (lf 972882534818578482) (lf 876645) (lf 876645)) (node (lf 3391773) (lf 108857020432452) (lf 3391773) (lf 3391773))) (node (node (lf 972861642219094152) (lf 8855193839290336739344) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738222026781) (lf 102260219052090) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117024664621449384) (lf 1044943978019749958) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3244369)) (node (node (lf 10805813393) (lf 10201071640) (lf 10805813393) (lf 10805813393)) (node (lf 100949364644900102929432590) (lf 9150566962934502342742) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724936101522781798484) (lf 8560136001704948105224) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 878297594512916496)))) (node (node (node (node (lf 155659) (lf 927848735823216664) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 6420241642551826022428) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 133605361377491) (lf 105012487864328) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 945837291111841812) (lf 16577650871) (lf 16577650871))) (node (node (lf 5033517067) (lf 878301994572759086) (lf 5033517067) (lf 5033517067)) (node (lf 12684992683) (lf 1116985074618204200) (lf 12684992683) (lf 12684992683)) (node (lf 136354006220952) (lf 127558314950692) (lf 136354006220952) (lf 136354006220952)) (node (lf 2023663) (lf 846770193400561706) (lf 2023663) (lf 2023663))) (node (node (lf 10182981046451145187346) (lf 1008919577168183374) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 31339772796951) (lf 9298140892434703007788) (lf 31339772796951) (lf 31339772796951)) (node (lf 1597603) (lf 134153237332024) (lf 1597603) (lf 1597603)) (node (lf 3359023) (lf 7969939304621831503942) (lf 3359023) (lf 3359023))) (node (node (lf 10478020867438799962132) (lf 79170474868752) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564735) (lf 138546787287104) (lf 1564735) (lf 1564735)) (node (lf 2072805) (lf 127550328922192) (lf 2072805) (lf 2072805)) (lf 3375457))) (node (node (node (lf 7158066364012550996100) (lf 107212853215260) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 102265050841116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135158293) (lf 105013293121556) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315284712) (lf 93463052107812) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1286289) (lf 927848737836482614) (lf 1286289) (lf 1286289)) (node (lf 4362461229) (lf 95669054717996) (lf 4362461229) (lf 4362461229)) (node (lf 53332555816989) (lf 1004418176765280294) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657838145) (lf 972880879511109688) (lf 8657838145) (lf 8657838145))) (node (node (lf 10268893331) (lf 1080981571400237142) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136297) (lf 11677630510) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047274535) (lf 12818399300) (lf 7047274535) (lf 7047274535)) (node (lf 3522875) (lf 9002984000946279481426) (lf 3522875) (lf 3522875))) (node (node (lf 86441664369572614215221262) (lf 9298140877041540218896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 14630469716) (lf 1728707) (lf 1728707)) (node (lf 16040714415) (lf 127550328922204) (lf 16040714415) (lf 16040714415)) (lf 3482023))) (node (node (node (lf 4765048839) (lf 878301994170105896) (lf 4765048839) (lf 4765048839)) (node (lf 3825541129) (lf 981870486714220572) (lf 3825541129) (lf 3825541129)) (node (lf 103367511432038939215052822) (lf 105014500835364) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250203) (lf 118753161936932) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956871) (lf 1597504) (lf 9731956871) (lf 9731956871)) (node (lf 7583834153) (lf 102266124582956) (lf 7583834153) (lf 7583834153)) (node (lf 1827031) (lf 972882534281707562) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 103359462277180) (lf 3211529) (lf 3211529))) (node (node (lf 84628054252200188107210772) (lf 1135039060579942512) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916399583387) (lf 1116992771199598646) (lf 103916399583387) (lf 103916399583387)) (node (lf 13282196226605860028456) (lf 127558314950724) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3227975)) (node (node (lf 1318945) (lf 94568200896536) (lf 1318945) (lf 1318945)) (node (lf 1035945575395639430) (lf 138554572243056) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443662547) (lf 747672308692598792) (lf 16443662547) (lf 16443662547)) (lf 3506557))) (node (node (node (lf 9740061028098951421956) (lf 94568939257900) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 129204361732267) (lf 8264916056523206393896) (lf 129204361732267) (lf 129204361732267)) (node (lf 53332287348761) (lf 122608834625572) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980549821) (lf 846767994779959334) (lf 16980549821) (lf 16980549821))) (node (node (lf 3422724115) (lf 1335380) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 117659287601196) (lf 133603213631667) (lf 133603213631667)) (node (lf 942187) (lf 1099000916571226162) (lf 942187) (lf 942187)) (node (lf 3440927) (lf 5369315396) (lf 3440927) (lf 3440927))) (node (node (lf 1946378259) (lf 774698305040252944) (lf 1946378259) (lf 1946378259)) (node (lf 68723570860061) (lf 131953878499386) (lf 68723570860061) (lf 68723570860061)) (node (lf 2056427) (lf 14965932106) (lf 2056427) (lf 2056427)) (lf 3227987)) (node (node (lf 15100813457) (lf 1116976278525181976) (lf 15100813457) (lf 15100813457)) (node (lf 130856783569038) (lf 9298167937122211463254) (lf 130856783569038) (lf 130856783569038)) (node (lf 139104933028069) (lf 74772965359624) (lf 139104933028069) (lf 139104933028069)) (lf 878304191582781456)))) (node (node (node (node (lf 1204357) (lf 1008895936929988632) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 94568469331996) (lf 100617059377319) (lf 100617059377319)) (node (lf 1089988771729391762) (lf 945830694914506760) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305946681) (lf 7969939277134040809492) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11476787339) (lf 13087653934) (lf 11476787339) (lf 11476787339)) (node (lf 3154468903) (lf 119858042454056) (lf 3154468903) (lf 3154468903)) (node (lf 51133398278219) (lf 860280998456541222) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958079) (lf 8560136020396645777450) (lf 1958079) (lf 1958079))) (node (node (lf 86321931657363) (lf 1135020368882270286) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 9150666019036560490540) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047258181) (lf 891816086688284732) (lf 7047258181) (lf 7047258181)) (node (lf 3195187) (lf 134148203872330) (lf 3195187) (lf 3195187))) (node (node (lf 10537361557) (lf 113259361976336) (lf 10537361557) (lf 10537361557)) (node (lf 516143) (lf 1135026961187029056) (lf 516143) (lf 516143)) (node (lf 1135039063198040236) (lf 1004421478253002834) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 3490145))) (node (node (node (lf 2483200005) (lf 89620667334684) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 927827290380304412) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327403610181) (lf 122605479264276) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153058410180968664) (lf 103358120001572) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1417349) (lf 107214866481210) (lf 1417349) (lf 1417349)) (node (lf 3154452497) (lf 8855220876281263800364) (lf 3154452497) (lf 3154452497)) (node (lf 68725987057749) (lf 122606687322150) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249018097) (lf 134148203774008) (lf 17249018097) (lf 17249018097))) (node (node (lf 12282159251) (lf 1008926174237950042) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023577) (lf 138550143057966) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638257863) (lf 6375997508) (lf 15638257863) (lf 15638257863)) (lf 3440961)) (node (node (lf 1564833) (lf 702645109048705048) (lf 1564833) (lf 1564833)) (node (lf 11953940565910645915652) (lf 119861129461846) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584161873) (lf 134155384815708) (lf 7584161873) (lf 7584161873)) (lf 3342709))) (node (node (node (lf 13355786375) (lf 927848736896958504) (lf 13355786375) (lf 13355786375)) (node (lf 11342758024) (lf 8043744272225569259548) (lf 11342758024) (lf 11342758024)) (node (lf 118211661586583) (lf 122607492284452) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 118753162035236) (lf 2072701) (lf 2072701))) (node (node (lf 13892706443) (lf 13086916672) (lf 13892706443) (lf 13892706443)) (node (lf 11216124835161132302352) (lf 9297996777246626889772) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 106390194929471084095537184) (lf 1098983323848310826) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3457297) (lf 891816085681651772) (lf 3457297) (lf 3457297))) (node (node (lf 119307280507017) (lf 8264825971336519286800) (lf 119307280507017) (lf 119307280507017)) (node (lf 138001260109995) (lf 136351656640566) (lf 138001260109995) (lf 138001260109995)) (node (lf 136905372803301) (lf 108858027098182) (lf 136905372803301) (lf 136905372803301)) (lf 3195211)) (node (node (lf 6509830173) (lf 9150359763266782461976) (lf 6509830173) (lf 6509830173)) (node (lf 12175328513094792527882) (lf 9298140911126400680014) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846315731) (lf 6936741458422261956616) (lf 16846315731) (lf 16846315731)) (lf 3408255))) (node (node (node (lf 84122371432581) (lf 94568939421740) (lf 84122371432581) (lf 84122371432581)) (node (lf 129204361715851) (lf 783718698434543656) (lf 129204361715851) (lf 129204361715851)) (node (lf 66526426865689) (lf 12818448420) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007711) (lf 8560136018197622521894) (lf 1007711) (lf 1007711))) (node (node (lf 10403094675) (lf 14631329882) (lf 10403094675) (lf 10403094675)) (node (lf 12685041813) (lf 138550008840236) (lf 12685041813) (lf 12685041813)) (node (lf 1990885) (lf 108858027065400) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 115454224498756) (lf 3195173) (lf 3195173))) (node (node (lf 10537361555) (lf 8855211853688846254096) (lf 10537361555) (lf 10537361555)) (node (lf 68723570745373) (lf 13825065024) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980517099) (lf 14966030410) (lf 16980517099) (lf 16980517099)) (lf 3408215)) (node (node (lf 417827) (lf 119856968712216) (lf 417827) (lf 417827)) (node (lf 62127843434513) (lf 12818571356) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135043461982863588) (lf 972858889278357524) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 13087408144)))) (node (node (node (node (lf 1204359) (lf 1116999920173121560) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 8264916049926136627228) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933972369477) (lf 1044909887320743944) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775554793) (lf 1098959680724238356) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1187979) (lf 981891932828155950) (lf 1187979) (lf 1187979)) (node (lf 96218744414351) (lf 138549740404776) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033349713947) (lf 122606687027238) (lf 50033349713947) (lf 50033349713947)) (node (lf 8658067569) (lf 93464663031850) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537345173) (lf 131952334995540) (lf 10537345173) (lf 10537345173)) (node (lf 1107989974220161190) (lf 837765192497971246) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6778560549) (lf 1004418178241675324) (lf 6778560549) (lf 6778560549)) (node (lf 3326259) (lf 115454895603792) (lf 3326259) (lf 3326259))) (node (node (lf 12684861589) (lf 123154966773776) (lf 12684861589) (lf 12684861589)) (node (lf 4362575929) (lf 13825114190) (lf 4362575929) (lf 4362575929)) (node (lf 16175194347) (lf 1044957723190165586) (lf 16175194347) (lf 16175194347)) (lf 3342691))) (node (node (node (lf 10000343173) (lf 981874339434151964) (lf 10000343173) (lf 10000343173)) (node (lf 7046766631) (lf 113260167282716) (lf 7046766631) (lf 7046766631)) (node (lf 51132995510293) (lf 1004421474092253204) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615675) (lf 103358656905252) (lf 8389615675) (lf 8389615675))) (node (node (lf 3154255887) (lf 102265520816186) (lf 3154255887) (lf 3154255887)) (node (lf 7583686673) (lf 819749694476828716) (lf 7583686673) (lf 7583686673)) (node (lf 12839492374438441861204) (lf 860285396771553322) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3162371) (lf 127550328799288) (lf 3162371) (lf 3162371))) (node (node (lf 14429905047) (lf 1135026965952036954) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 9298167915131978907694) (lf 1531963) (lf 1531963)) (node (lf 16577781959) (lf 118760074313796) (lf 16577781959) (lf 16577781959)) (lf 3178821)) (node (node (lf 1564827) (lf 6346436649659320827928) (lf 1564827) (lf 1564827)) (node (lf 12027664488512300269574) (lf 123159932829786) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140753663541480) (lf 666607517010395144) (lf 140753663541480) (lf 140753663541480)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 1080971124227833896) (lf 13355901063) (lf 13355901063)) (node (lf 127554691580040) (lf 9298140883638609985564) (lf 127554691580040) (lf 127554691580040)) (node (lf 9076798002144061571222) (lf 105015977410596) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025499227619388) (lf 972892974139195428) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 7600842263877932630150) (lf 123156241842240) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11289920813158002606098) (lf 963864884029161516) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709958062240) (lf 891810589130145842) (lf 123709958062240) (lf 123709958062240)) (node (lf 3293461) (lf 972880879511224380) (lf 3293461) (lf 3293461))) (node (node (lf 119307817394313) (lf 6420223621556246741008) (lf 119307817394313) (lf 119307817394313)) (node (lf 9224227824150619963546) (lf 8043744286519220420662) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117024664621465828) (lf 1004418178912763974) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457359)) (node (node (lf 4362346513) (lf 100065759117336) (lf 4362346513) (lf 4362346513)) (node (lf 44535523139655) (lf 1080987063388209236) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007157) (lf 846751501300236296) (lf 2007157) (lf 2007157)) (lf 878287698908119056))) (node (node (node (lf 6198790635083801870468) (lf 1008900880973791267) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8633913990596238000266) (lf 9297942731852075089960) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12691900407449987498008) (lf 122609640030244) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2105591) (lf 7969939287029645459494) (lf 2105591) (lf 2105591))) (node (node (lf 14161207443) (lf 16107724912) (lf 14161207443) (lf 14161207443)) (node (lf 12617924756) (lf 981879282807242796) (lf 12617924756) (lf 12617924756)) (node (lf 1990887) (lf 115461539381304) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 134148203872324) (lf 3326245) (lf 3326245))) (node (node (lf 12550627475) (lf 95667175669776) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 15033172032) (lf 16980091067) (lf 16980091067)) (node (lf 16980467885) (lf 115461539381328) (lf 16980467885) (lf 16980467885)) (lf 3227993)) (node (node (lf 10773096719422698307588) (lf 981868287690965016) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1513271052884099088) (lf 74773166325768) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130803) (lf 945837291111645204) (lf 16712130803) (lf 16712130803)) (lf 1008895936393117712))))))
set_option maxRecDepth 524288 in
private def p23949 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ba377c6f3035d1bb637781ae8d971bb40d740118d960042363c6c700211afe35f801086930e4c1a4434b87260d2a250c4c509411136263844c889f131c22743e789920f9a1eac3a907a90f661d483d887a70ea41e9440b8756102a26bc4c309ad135626184d49e6f10e479b4fd383c63f8a7e2c3991fa53efe0fc8fbe9f6b0e647da4fbd875e3f127cec56b1f393e3e2ed8f8e87730e941dc4f7f87263dfa7b7c3a71edd3d461ce8f50854b0e7415242ab873a0aaa13cc1fb04f109f60fd827c84f707ec13d44a3899a128a1f6c4d107d90fae26883ea87e313441f8431f87360c7a191c39b06450c961cd832488270ebc209436187320d821adc39906b50d661cc8358845b07e4116422983f208a2117c1f9045d09fe0fd827e88370ebc20d4415875e1052113c1f9044d0f3e1d683ce88c7133c2314461899e118222fc4cf08bd0c761cd831c86430e6c19042f583fa0bd2140c1fb05010f361d683cc87930eb41e443cb875a0f2a20cc3af0831116e267845a88bb133c22e44a7899a129a252c4cd094912a626684a889bf132c26f44dd89961372270c4cb09c10f461d683d0969f0ebc7de450f8a1e2d3a7afc4cf1ebd3da61cd8f689ff316942df4ff781d601641154ff5829e3fce3c986e38f7e1b8a153c227045a14f41534f9982263e641db47238f7e1c8a7f8c1eb01d53fbe2f283b70e8e1ed27f6c0591fd208aa7f5c5410a7218ba1e8c0610a860f42321c1fd0c92190c17a4fe981b2035401743b7874a0eda7f3c501004608aa7f2c39b0c0a04cc1904fe389861abc26b4fe185860b144c94fdf8d5e11d425c810b13863e2c7ed4e179c2e108421d84371c0d385e70b842f0856382270bce1708863c0220bc3af082d3f761ce80d11ea13f6e0ea836702e206427ecc42f1e05068e35384c702ea100c3c187850faa1f343c787771f2e068c2264fd78a42158a375c73d0dd505d60ba8641080612827eac1eb02c13f4e324835a89b7130c26d4fd1899e132c2444fcf8a72158a7e6c47708e611a45024fcb8b42167c2884a81873604cc18e49dd8f261ef63df87bc9387130c0eb84b909ad27064ee8a8113860cac4e04a81866e0cc454049dd86720cbc19a89dc9f93387c786842d1e6127be1d2803902223e641db44178bb6105a4e3c9ef138d368e6268da3085a355220bc105082d2d3e280802304590d761cc835c950b06c40dd816093df27bc1998329150927be547832d169d27960dc81c702c1271e4f289c7064e27ba7e3cfb903ca06ec0d04fc581f610627e1c4cf099612327e0c2f5005e09cc0c1835e9f7f01541164fbd899a133c2094fbb8a8214f434c42df83ee0b7a7dcc1e502c13ede1d780fb082d3ed6324835c9ef71acc7bd4fb3875e105a7d8c7a70da71e343694faf875a14dc1e64eed9dda3bd41ef8efe9f5b07e429c822886bf0e641af4fab873219241af42a9873a0aa27d4c5170a953e9e1528fa58b5a16a42884fa388e211bc5e44fa18d3e1982386c3a90ad61c347ce4f9f873217342e8835a9f3b07d404782688e8f1e343a34f9b836206ec0b446df8f1a1b7a7ccc7490dc31ccc3704f418a863d027cbc47309ad3e5635183a09f273e1c35886989f230eb426884cf07a13e160f78f8484cf023c13347158f8a1c520b5c2b9059e25f20b3c167036605aa7c7c10508350c561ca83148d931b243a04f8d806a0ed2178c02f1e8e0bc4190470f8faa1c3a7c5c7910dcf1f343734f89826a05a27c3c6450c8614427c2c0d101d508ae0fc822a9e8307e47a043ef89a203741f74f838e721e5e3cc87969f03010407b802e9eff19040ba83489efb0e643288f7b8b3e1a627bcc4cd0732194c34c4f77888603bc0894f758a3208127b7c531009e0f0a367c6f70d931f1c36746378d92148476446338c6e19fc3194f6b849a080a763c6c10e7d1b2628985251d963ad476387470d921bf471d81f11ede3daa7b9c2471c753dc60f88289040d3dbe71d803b1d693db605d8197033607327b5c24704091b1636287b30bcd3da6307813f06413b1e1d283b1087a3b1a7b3c15902a607321dcc51b0072110c1dc4f658b7a16ec34c4f63885e03c40894f618a3a081a7afc60f027e117a7aec1d7035e135c37687d50f1d3d6e37d86dd8f561b727acc61f0c4a1a627abc1510c3a3d5637287990f813d462d282a88113025405d40878112004c04344e38996138a7a6c6230c561a62003c007000a3d4207bc0f701ea0732380cf4d0e010fbe2d783ee9ea70e741534f518b8a0b7a7a7c13302c11d5626883ee8ea31e343a8474b8f8a1d52360c6c10e953d363e287a08e131f1438447a38e9a1d5a3b8c13503991dbe362877080130024000852d07811b0e36187a28e371b1438d474d8d861d323adc7590f721dba381c7030f8e1c5a386c3d70eb61c327a5c7c70e050a8e1ce82a28eb71b243ad47198f8a1c02385c7190f721c2a36bc7950f5e1b5a7a4c139027a00ba7a3c13b026e00ba7a2c131025e00ba7a1c5210b7d3d06030822c9e7f1ca43ea87c89e7b01cc03c802e940f11d42398467140d3cee79d841d08623aca79dceb5084a3b0a451c1f900461404117420383e2080a402c6850cfa05ec1ae47f3900a23943f982bf1125201679d88a30576201279dc2bd05a61f9a79cc05900ba073279bc41f086238621d9c3a508720eca79ac1e30741) (q (ReplayFast.packedGroup 6 0x325a7dec5cf1f7943f61cd839d21f7015411350cf88e2433a87cc3930c7e1bca87bc7210e6943d639d867aa1e743cc87a8ba507ee267a87ac3f907e6265a879c9a1174e0fd45e345d983f607e415245d58bb21752878c63f0cc543be17681070b9e0c12839c02f1fd241ca876c03703fd43ae35d8f94a1d33d4c154826f04361442873c1ed026a138c33f8460a1cb07bc35d84e287cb078406083e509b5438e01982490a3a438603686cf0409406e0c3901a9e6b1a8479a50df8d7218c286ec0cd019e00ba86ac6b921a9436e03b8071005d436635a84e0a1af18fc1a450d583d2138a869c37704ca40fa868c4bb0325433e09585f90899404625d9010a19b147c1db501186de4042865d0cb04a6091471e50cb9bba091c6e250c99e8e00bc17283209f0302540fd8f80a18f157c13050c59e8a0582861c3f3148d3e2e0eb8173095e3e2c26b50b3866242ca18bc331025217ec18b4fa393f23e8c5dc50afa15e27f2860c4fd09e6165a85fd0bf161e12bc51150bf895a12ec50e50bd8ae209fa85dc24304a2398285cc13f08c542de0ee8150a16b17e430d50b382523fca081c10301fe0732858c475176942be23989f2a15b005400e80849fe71a9c0ee84791fe542ae1cc817b039942a633e864d0ca23d0c28850a781ba0fc2842c12d2109429604a90a38ae209f22b3c09504f915962b284f30acd428606c82210551427e01e80baa13b012410a50898b5e422284dc2a32133070c19250978aea09fa84ac63d0cc51d7e01f808087cb0f943af8794a12312dc0ee9090a12704d4230509188ea3cd626b8f350cc1423e10c902ca0031a84800508d9fd20aa2845c3af0949422606e82a8a10f05ec0d050858bfa0c52841c1850951420609685fd0f3941fe33e8681095241f60de8754a0f7403c0c9501182e218fc8088192a0f301040445077a01e198283ac041017541ce1368f52a0e306f4254506d842e0a94151868f20d941be10b82a920db070c191506b8a8601841e74f6d81ba3db2834c6c30e81419e03282090a8a097a82dd05b04ad413e1cc904ea0cb00fc4e0802ea0c73cd426b5061837a03aa82fc647095141760998164a027404c13c505b81d609840678553045e144430482f0a0b31ba439c5023a0460eda82bc6b51ff91dd63ba878f09b540f60b8903ca0ab05dc0bc802ea0a705fc0e6503d86de40f2828c6070d31413e326835d0bab175434c504d8a96412e36186f6a0931ce4821c79709b540560bd90429f5709ac80a81bd1f55411e0b8836703253d761b78f5ca08b12ec35083bca08709ac80a90418d120d7a81fc171207b18fc1a5503b8ae209ea81bc5a501a216fc81b80ea8ee3133c3b850398d763ff208ec11d022e00ba81bc2551ea140d62418f889fc702f40d48fe2a06705f42544ff389b63fcc0a8503180ca082412d502f8d6a3e52816c2a3055216a413f502b8a3e40a601d90278762409610290238dfe1d22810c1c302c1407e0f684e29f1b0e847c68150a03b3d1c191501b8ca6129a2c3c10b029d02a62c38510813b02a404e802e9ebb18fc25d86a11eb940660998320a02f034480ac26b1ea5404e0c384a8a023198c807c6eb0fa140360f780d301d5402e0998322a0130154115500784fa0d82802c5a32007034c3aa50019eba0ef27ffc53904553ff60f484e09ff7061c32984a89fdb042c0c84fe38696098c7a94fe181a23d4a7c5cf8b03253f060688f709f4f3e0c1de4f978a46158a7cac1ef09c13e3637287389ef705cc7bbc63d080612827bac0d104d63dc62d28f529edb16bc7a94f618a723efa3b7c76f0e893d763318f358f661e424e3c6f30f1d2706028805303991e760d7879c8fb7146c7f747d98b4a0a923ebc1fd1f811f560208f6c85e30e6c17847d389863d72153c1f9054d068e2fc81a28f9b0e747d347cb83f23fb23e3c6a71f2d1f161608fe082eb13140ba46458c8a3dea386c08f0e191efe4e089c682d70b440b547b987223e523d7c3a51f19099e2b582668f3300dc7b0478d8a3a3dc23b0c1f11ee9136601c8f7685b707dc16d41ff83e207fa134c1f504d10f6e1d483da877b130c26c43a7874e0ef21e1c3a707850c5e1ca8316842b07cc10a421183e60842109c1f30425083e0f9820e87af0ea41eb434787260d1a14ec397053908160f88204840307c4100420783e2081a170c1f705c10b760fb82dc8e7b0e4479a43a187220e821dac3a507690ece01c83b287630e941d84409875610221dfc3a7077d0f061d383c0878b0e9c1e2440587561012206c3ab0819101e1d5840687cb13241f246ef8e7a1bba39dc73d0e751cbe39e872e835f1e640d746e98f321ba2399c7990ec11b663cc86d88dcb1e6437240118e660042389c7330e251bfe39986fe8dab1ccc36a471f8e661c7a363c78d0d8d1da63c687688f5b1ebc3d6475f8f5e1d7a3bcc7bf0ef11ece3e687ca8f0b1f343c247738f9a1dca395c7cd0e551bce3ea86f28d971f5436547838faa1e0a3bac7d50ee91d763ea875c8e531f5439447218faa1c823d5c7ab0f651e2e3d5878a8f031eac3c047318f561cc23b3c7b90ecd1d663dc87588e231ee4388477d8f8e1df23b2c7c70ec91c9e3e3872689e31f1427846bf8f8a1afa3b6c7c50ed919ee3ed867a8f3f1f5c33d479d8fb219ea379c7d30cf513c63ce84f08de31e7c27841af8de2) (ReplayFast.packedGroup 6 0x410a3a9c009006600ec4c3851901862cb43a986ff040208c487e8c08965b030c4c3800900663e7401d8001189e34ac6978d3507be0f024c3cb2d0012261c01d8d4a965b30740618b2d21fa08c44c3800903fe1bf43a38cd517f530764c380c300120a0c1428c8a965b261c0618c4f1ace002434b81c9073a30740198cd51a960fc46bc8d8d18d60f7c5968b770e921bfc157820699ab261c8914c8b818e3352635c00900660ed25fdc3b51a9500265fd89870186313c6458c6b0a5a3194898851718e231dc87e83df046200242db86c10f4215225fdcbfb18c933ee15882c7164d2fee4c380c307360e745fd90fd00aa08c411791231916149c1da87410d8615242db8c7699430afc1698b2097f7261c0618c4f2246322c6358bfd0096094c68749878186261c5fd8c59225231925fdc98701860e6c1ce8fad046209545fd8ca10a3e410c0ff8cfb185d410e89680c299f7030c4c3839b073a3eb46508cfb0a3e09545fd8539045e010c11886fd18121b4c8214ca18736030c1ce8fad04aa261c5fd823121c208125fdc03719422fea870c98701860e6c1ce8fad04aa1bf43a390e117f600dc1da8c08a26b173c7d950e18dfa1d1c3d780c3130e438467dccfb19e543861cd839d0a7208bc02190e1185d261e1cd80c3073a3eb41188255130e44d428e9137181244c48125137a26a00cc4c3851d01860e6c1ce8539045e010c7d68231040a1bf4369874700d61ebc89b5135930e030c1cd839d0a7208bc0218fad046209546328bfd0a3644c4687c3b50e921b5403580e318ed263668782fb19b1261e4c680c307360e747d6825518ca30246798d51225a0bec66d82fd1a220e7c4c38399018e2b341a08cc6930f0e640589135130e44de0718d34a26b0d04899c291198d26364c6851f0736030c1ce8fad04aa44c41189025a04a0ed24c6cc91131a0bf462f498d8736030c1ce8fad04aa2ff46278c6b18b21a5c0e481b7073e0fc463b80eb01c626341ef8c70a26300ec01a8bfca25f2d141988b82a25b0a0c14280c7198d44ae0788399073643fc17a85d11b4144a61cd839d1f5a09541188c4f18d62ff46108035028a444436886dd224e4454088512781de03c462a90ff18f944961c7820299f70e6c1ce8fad04aa301c62c803b0a3e14e41178043046233ec37e820499f71b4c03580e319f509e61988337157d031e1cc839b073a09ec0638278a247448c28c851718c9448e6a5851f1915448653282bb14d1447e66382891a2144761cc839b223703e417a5119807e05740405117825642d47aacf55029d445621f8c84a21700ec8858204a223012c03650e1806e051412490e0a2171bdc3618fa8a08705140364281812a0a027cecc4f07360e74293852d045e01546054cbb8dfa1d1c3d74cb98e921bfc3b04cb580661d82658c6f5040132b68258548994715ac1eb4ca1806600c46104725a0861c9221dc51508751b3e3678202993b132406581ae992f03bc885443b8b8a10ea627c39b073a30962a18061045d2fd601b81452215031e27e801d045d030e6518cb5018e30940618c4f087a2fd2627cc4f0076147c0638c2501860edc3a487450dfe1eac10282071f3a328417e8c9d19760cd464b85e49933147c01d86c697eb32ec17e911519392e368118206951314b41d349e988a2235602b83ce8e63023c2b583d8818f1cc462780370186328c28f80c70dfa081c1608204818f313c28f80370e8e0eda061cc4f018632e428c80c713d200dc10386fd0e8e44444f48731996a10fc651443b8c2610ec2f246c7840e0e3e37e83798e8e0ed2063ca89189d030e6278a89189e030c28f8ca28187313c4f48037040e1bf437d8731193232ec65880c3195a031c1bc8ca107120e2c50a40c78cde32840c68cb481871b7c88b8c4f006e07c45fa8399071e0e6c1ce8111022607445c78b6716462d1c46a85f102e204a45c683170e4a06bc06380c30d8d32c632b9119195b326465d89e91946148c21c842d196232b431485cf0bed446662789e9006e081c37e874713d2313c01b9111876e328a64ccc4f13d200dc10386fb0f561bf436f91170736325c65a84410bce444432d8abf0526328264bc5c5192e326288bc0f101de32b487f8c98a2231794627803702220cc464e50ff87320e6c654c1050bb60bd264bc399073617042e182f5020a32b24f4cc25189e27a4544c283221e0a1464b49e9a23232a417b8c9905fa32ec2e28c4f0a3a081c37d87ab13d2179465482fd151232ea4f4cca905fa32ec4f48a89996a10f465149e985fa32ec64e861719620e6c5a3832f06622a2488289e89953313c1cc839b19423e746548c9905f603e464e8cbb05ea14742e090ff2232081c37d87ab2222445c2f25119989e00ec65150ff87320e6c07c82f50bb632b417d90ff1975445e1cc839b0bc62d9c5a3836f066228e408f89e8a2230e641cd80f905ea176c65685c1189e0bec65d851d0bce43fe2158ca29953328487f829119423e746278c970682328c28f803b040e1bd43848ca88e17000c00282690e160b8287fcf9d07322b3488790fe9f3b313c1418289222132a67ce8ca8a22b0e7c650511395ce0ca45645111992e443e1cc839d20754436143834115ad442e0888f5b0ec1442601b910782223d6c1024fa98a5a3ea2882c15d04ad440e10391018bca1eac37d50ff8682))) (q (ReplayFast.packedGroup 6 0x10546278c4901da36ec6d8844105b6353a645cdb11afa125c64584251a9d32463178fd08c5b132c2668bd90d061a446d3862d08da2f6a645c4cd175d32166258c4894ab132c2668a5517ba12bc5f142db80720b6c1dc4c7d803a02ea638c4cb099e122a35fcc4b1b3d032630b8d0c818b031406486be98d71ef430e49b9899613344dc4a01899e133462249ff86420c8c173821f0a2126e64ff8a01095e26e216dc2db0e91317e2678bac98b311f43bec77d0e81315607d841a8f4b1eac3d24c4b899e13346254c4f8b9e2d3a625c0fb082931161d78f8e9883015c1e546658d421992527c4ad149d30f6329818706bd001e28d87b10f6a1c543a38007076d171e2e3863f05c130e60fc825893bb130c25b85e30f8e277430d4c2f86fe3ed2616d0c3147d30ae35b8634985341a42a44c218d723e5260ec33f04fd304e0278212981f184c23d4c0ba096080a603c493168e1adc34c4bfd82fa129a5a3c4930c06122a5a0c52f21391c2e296854a89d3050c24542db8dc20442134c60f2171003e13484e904021bd43848715001d09a616e870b0e361bec0ff400f85ba0b6c277800f04d12c7601d90cc8e23147c388470387421c7c30d404d811a0a040048b41009a336c6178b43006e03bc6638b1d0e060a5c108475b8e2a1bd2381c009046a33ca108c75b0dea081427484e505be1c0c108475b8e321c543ad4b1d8502336c00489d9861a33ca0f9c1f3198d01365a0808d050201344ec8c2b087e33a24ecc04d13b22c745fe843f087a10942188c45189630e45a38c3c97fb01344ec8b1d188210b421c84431b6a36b46cc8da5168f148c2e786290cde17da58ecb47001214bc11c851f007630b418682050dea1c6458e4b47801208e428f803b087e081437a8719001214bc685830d163b0a5c10849d9968630a421f8cd0809b01345a18cbf13b23304004839b073a0c3458e8b47055e2b0a4ecc51f007627625a1c28d221d0136182804d1856147c01d89d900122d0c1868c2c809b147c01d839917fa03bc149866f00992d0e1cc839b073a2d0c58e826515852ff628f803b0012302c66c440b81e6102a5c6c51f00762e32205c5c908152d0614082fe965b147c01d83b493b30a0c5c6471f8e761f0a378c4e9076d0f5e170871f0de10b5611e8bfc83e70a5c004408d8502319416a8c58809b0e340c48f98802307cc046804d00210b561eb82d4931b13d428285f687af0f5c88a8c2087af31541eb8c91087a32121ebc3d718a60024186839907360bf462f8341073e2d023c6c49708151d6e10884ed05bd0b5662a8009061a0e6c1ce83d718a60a5c58e4281a1fe0b546328c7d0502324417d82f91842316462f842d07ae303c629428185aa0a041eb8c5285030b54632828107320e6c17a80ed21fe31f421585c30eb50a0687f8c7d0856170c282828118a61e343adcc8518e2023c2b5849708161d6c1ec478d8a0a0a0462990ff18fa10ac8938c2105ee31646078c5e8df31c64109440980120e7414386f885ab43fc00482d509d2448c28f851d1a76354417c82fb07ae33cc6888c2f198e08d401b898d051243b437a86fd0eda1b7c20484291a8910262048111088e050c0a48d3f0c52123a388c03b0ea6081216ac71105aa1e344ec90ff1872002411a803b040a1bf43a383b7084a31024ecc78d0e2243fc4ec842d087e36624ecc0090076302a4c6c0ed22551e3638882d50ea61e324c3c74707711e36616803b21fe33fc21690268ea708cc004471185aa30bc38883d7198d1c460048233006e1d4c14182030dea1c24388475380120e748878cc7050a0a5c55742d58ea6002488e850505ee0b546798d11050208d4663828904021bd43848281198e0024388c1f3052e099c69746f9852e0e7c55642d5801200ec16a87b70dfe08cc10242d585ee447427b85050b8213fc17d90ff05b22cb460389870c220a044c685e705aa330c32d8cd085ab184401d84f709fe00241cd839d0f1a349c67882350c2e081469086f902ba1c442af85b3050a0a5c16a832b066e27623c6c03b20461e32607c009073a0e7c14b8b22931b00ec0048db9131a34a466b82350512081437c87110abe16cc1cf82d5852e0b52140c399073a0a024c3d0ff05f6301c01d8009130e302e11a9026980f303c6034b2d85f643fc5968c0b181f10ac21e8d9898172cb4603cda1084a36d2596c03b165a409a4c3d11d0b820b644c689870bc92cb60048235046e301a4c3d0ff05b226342158cfe8f5318542f247538ea600ec004823917f51d4e00482390ea61d841008037050630bc88782f7223d1d4e37a86f90dee1c6438886c3001214bc11c83d7198e1d4c2a380090a5e08e4142829705aa08441958cf28ea716dc69a43d787320e742b88280871f1ea437f8200818714b460140098ea600244c385190186313c1eb838f1a5614b45968c0921fa08c410186f70d8634d4601c5b70a912cb64c380c3189e34ac29680090a32093402582030dea1bf437b86c10da61b0c1e0806b0a920fdc69a438f87ae1d4c00489870a320e3c00489870a32081a1ebc75301862cb41eb90fd046200244c3851917f732e41da43d78ea62cb40618283018e00244c38519189e0ed439f874b17f6302c6018c0f1826023c2b583df07ad2fee3a486ff0ea600244c3824d0ec12cb6061912d00111d4e3a980090076) (q (ReplayFast.packedGroup 6 0x441a0c5c1131a8607dc2a28c37189634f42248d430d06133c34885450c6a33d430c8bbc82271514062811318d200dc1d286ed1a71044e0fb8c4f0226062c1bc8039031a145c1db87410d8609440618d82831b044c6278d028317145c26584cf0a8a30dc6258c7f1a0600ec1258205221632ec3088c1902ba1232089c545018a145c1bc803901e20edc39f87490eda1b8437f81130782081463a8c89031a062c17c8c568847091c102440b8d4e3e2a0c6cc89031a318a1e0c251048e31721d5c001076d0de61bc8c4f075600dc28c83c1085a340c125902487830de462783ab006e146426584cf1a7a108c6a18cf5049608141e086f70d8614641d2854a86f3042426784cd06f235542178d3d075e3e3c1824379875600dc28c810903ee132c26784cd088610e46d18cbd1b560ebc7c78415169e33bc076801f09fe17041bc82df061608b4118910b07831844244437986f21c721d5c3ab18d2110c64a43ab8756313c63f43ab885a31a2100c4350852365a0fbc1f7099e13443c341f783ee300434186910a8a146412683c11892102c26c820107562f5c31782610c2a2a8a100c5c3006608042178205220e1bec0a181470f56171c35f85e48817151406283c1189210ec216840a887707dc600824d04022fd45eb43c18782313c26c43c1899e13341d78f8f0782126c21d8443081510ee0fb8c01049a32d437d87ab0876171c01985c50a32132c26785e5192e18440a1849089371514638440b899e134424d43ab8a8a30dc6258c4907561364210840b0b8d0eae2a280c4840303c407783ab1892176c1e041119eb604420fbcc8b1aba322c6378c8b03ee34642db83a50a32091c1458cad040107de64581f718de0e942a282fd186e00dc37643ab899e133407680f1083631221d4c19f20e907de4f2850109b20ea464581f68753133c26685c30b8a31247c783c083ef31bc0f88ca700aa136428a89e50a06140427f83a50a8a2fec1d48c37048e00fc2508c491ab20eac278856b1996025401780ed01f207dc1e043a998de136428a8109006e2f5c30a824b040a0c1437d8a010f560ea46244bfb8dea14541238205007634b24f2ccb918de2f5c1258519197234b401d8bfa875310bc2f241f79ab20ea416c81f7012a279414685698e2a07dc27882e10ad230724f2c0951ab20ea434581c11a320d7414582010dea13c42b4829104fd1bb628c82471806412c102462d9ea608ba1e0c4cf09a23032088c03702210e96296852f074a171c4f28c490c5a10741e0462d8a5e14b45eb86ed04961394814862c93cb15144f28c71989630da62ac03b1fdd303667083d1193527960e381b9074a04240b2852d0a5e171c5eb81490d22151434186350c3227f21d2c4cb099e0e94606810913ca122a624c4cf09a232bc1e88d5e981b3124606854505f630da624c54508150e961d28c708e5f092c10243a5981a28042968c8b1abe0e943978c49191e03c4272814302221b743a28c84981b30343978c55191f00dc3764c55981a31546384c85876e18b262ac72f038e1a44190852d0a5e149c3418545028627946458ca719c23efc11886ed192e3f443178c4f1abe3126216862c981b071c34883210a5e14b45eb84e50a4e1514376824b18e2050c0ae8c010066081437e86d31892329c036804304c208b2600c4cf09a230341e88c009893133c26883c897af133c2688cf907a2327a3c4c24d19691b3638c86cc8ddb133c2688788818b30dc0088c4b0dda31fc63a8c691912145c21280c507612f465e884b717ad1bb662a86ed189230dc0088519189618b469e8ca519ea0bec66e85c901e60c3416f87170e363d2c37d821500020812376cc371896315469e84d1099e0f4462a8d331a5a352469c84970dd9315662480110a32314601d90249893091c0084c3780221cbc6118519186200ec1da87410d8630dc601c519048e300a33dc6eb0cf530ce8268202984f0f7c0644bf98e2a0b725edc52f009209041094a538a323daa3c4c52f0a5a1e1e62883d118dd1cbe26784d10a5e14b461383d118651bbe5ed8be1095e294a376c4cd09a20f7c5d146bf8996133c65f462d899e1344297852d093732941e88d2c8933126c24c879c8b8f133c2688cb307a2358226cc4cf09a232f41e88d6a8943133c2668c5488171a0c3488c908783133c268852f0a5a32dc1e88d64874b132c267815d09150b6e2b885968317125c20540c5892e1cfc3b6840b05f6315a008cd4f0022313c6cf80c5084a36c2064c04f0a620f02062c2db0286132c267848b175a2ec42378da68023353c6dd86bf002200ec64740119b760b6c0a180110c223f0c0648da6802336ec00885c30fb500460628dbb0a360edc3a287ab0e7e1c543a482db17f2133c26084cd1b3e0ebc7c78ced190a1714370851b074a136407785e70bca07440b985c705c20b7c25a84a106de04a43c387890e461cbc3778317002240fa062cdbb0a360edc3a287ab0e921b8439f8715074a0b6c5fc84cf099a18b46cf83af1f1e33b40fb85c51b62312c62484d901de17940e8818b05be031425d85e6818b132c26784c1099a13445f28bd5025a433c06287790dd918b66dd851b076e1cfc3b685c305b610140a186830d2218b43178fc2997f18442484cb980ae3e4235fc44308561afc6244c8b899e134462042db899e13346458d9f1896) (ReplayFast.packedGroup 6 0x3ec60f7868109c132ce659845319660b247d88d6b16fd3ec665982c916fe351465985210a4a1a04347862f00fa01947d84fef842e09627d8cd5d0592148412c821713ce0b245c190b3168932ce68c8cb31f472bc466ec3f319ae16bc5754cb38a4a1484340868f0c5e2bd46a28ad91966163c57881d51a062bdc23c8d0d06ea3372659ccd715e2034403c806509f613e46818a172166079c560821717b632ca6a2cfef1f623e8c6a28fb115e53fbe7d88fa30d922b926f8cdf104a6091c6e44fcd83760c927e1c12906293ed625484a303023eca6f8ce5b048a37c27d8cfa30d9232d27d3c6af1f4e1cf27d1c52104c10c5e4fd8bcd16aa2f1c523831706e21c847cec7350e7933ee0ee872499d30d845664725862e11e43924cb999f6332c4bb8cad995a2b92538ca71197233a457282b5156d3e666ae8f9199ae2bca7c7c9cd13920af44ea4f8d8592279a7c1c355039935ae16483f31ad616bc5bb45b98d5616e426d4b0588ea11e45824f7b820207327b7c0d301261e1c1e783ec878b14c41e24f6b830e05fc20c4ddd827e0c8a658ccb11825373601d82048df31be437a4dc1803e02026ddc4531a3136e601d91249b6b114c6da46d78dae0392609c531182536d668c8af29b63047c83a4dad996a2bca538ccb919d229c2658c7191961369e0b9907b2129368e8178b188cf7130c33d8c6e99671a5c34a8f47215607348168177044200ba0d3c1a70321326e3e28cb314e2326c4bb4c9d879a036415147519aa2018464e42138a62013c3a882129b432e045aa832913f5367e16482cb131d366616482cb132936360bf8f3c9afb0d341824be18d522f8267dccfb05920b2c159897c9af301741164d359a6a377411f8dce9a6b094c11e8e6899e3093c11d8dc097c3076c7c6445388a634d23e2cbe10f8a33c26aecd5d1ad70b241598b209acf2f344fd8bc708f22f3c5c08bc7148e12ec6704cb999720acc1628a788d931b246b0c2c91abf0b145434d5d96660abc5c04d59830e0d8265cccb9151a0abc53e4d5180c208aa6a7cdc1047e37326a2c2c115351b2654d82c1170101be364806e9a87372c11e8e269a7f2f3423c8bc699e30b2c4b14bdb81aa33c2380c52f17b61c042a44d0b8d52076c6854d3b87421c7c30e445385960b244c543cf80be114c1e74d3593420b1c5c04d2f983a42ba696c5e30c7a318a695c6af1f1533ee67d8993055e260a65cc2c1055a2c9a5f0ccb90f8a259a366c0310d991b863708be09a530154029832498fb004c63e4d2783c6337268cc78d12e1329600a8ca49a1f120c8494d0d95ea0cdc56c4d0b862e43dc1d04d038f1a273c03e897099f32c1419b8adc99eb0cac4e543c38d820f0a3a8c7070ea23dba672c1db19c933c604a82a299df3fd426d4ced939a0b4c4a84ce999d20af41678a6499d329a415c8aac99cb11e466e4ce19fa63e0c39e4cdd8d5e412439e4cd99f6201aa66bcad9057a2aba66ac04b195d33461698978938f19044e34ccb99960afc15e896e99972ab4169896a9983085c8054cbf8bf61872635c5fb18d532be01a8cae997b061c2534cbb80ae3eba65cc2c705862a32659ccb312de0b3c4ae4cb595b20b3c5354cb385a20b4c5344caf80d6261e36487ae8f5b05ec1ae479581a20a8a2dcc7950f5a16e238ec33f05c2261c38e4cad85762ada653c0d103ce03aa652c01d01011b360248bdb0d9a01aa64fc057079932762d78814985330a41da4c9b859a2b9264bcb1915aa0da45724c9188e2445a647c5d920e532167d290e898eb1a2485442f18a160bc23d4c5150f51277634e89dc87cb0fd41f24c718a2e442a637c1d721a1318e3509090834711b40d149318a6624c23bac1d70ee913c67e684f0822711b40894c5f806e0812062c429018931261cb8c9c983b11e48584381870240525a7c4b31ef51f1e26187c6968309545a7421d82760872529c03314a509061208b409833120c873479983ae4112133c1ed206907d60fa826683e307c43cc473d8d5e1cf2606c291214930066008c0d11920d9c4224c0d86d20dd44154c01916a239c1b7882c97f70a2c1428e9097eb2fd415782b510912fd642982ad10dd2fb628b87ae97af432c12182511b991cbe28b803b0e5d2d3e29186291f9d2a8e29985350d31277623989dc862b17ec18a4a0984d630f2503c09501223d4a4f2cbbf133a0fd45d1494583d2137a498c56d0a42144240ac53b0799204e02d81cc843b0874191478d85960b4c56c478789a2034c0e64775895e135a3b0c813102a1442370c6111f45062e236818a8d7f24c423789448b8f130c2638bec89e3281c5048a0708d62fb226cc5a70a21128683f84e1036206d4254849b8d121d5221dc0c107ee166c1f34435812a09fa211c1e500fa029c04d90c487830754823437986560ca4504418b8d4e42d2089c6a703ba1dd486740c581e21e3201cc545018a062c28b837900720edc3a486ff02260f04500842301e231fc3b0824b1a05108e1bc851713dd0f06089818b06f2145c4f780ed0782106e07880ef19c90f0626784cd0b9e106a0fbc0550101044e0c583790226145c01c83b70e921bfc0fb8423190507de1bc84cb099e06365d6846f1761062e0c58113099e13340fb8d3d0b9e106c63480ed06f2146401b818d1a86052467a41f7831607dc0898d4308920de462f418d848e)))) (q (q (ReplayFast.packedGroup 6 0x166434788670ee6062c19b81a710e22ba456e8acd1f9612dc17387c71ed21e3c8588ade831700c466b849f0b3e1a24433877304f6168423c897d0b32062c33a830305ce3da42468e89221a3a8a33ac6a703ba19d4109cadd06d22b420c5c4790d4e130c3bc82e71ed212346828e891d46084c5748ad716161cf41a2818a84271a9c2618fc315ba2b441098afc90cf335c24f85a308f21a9c0ee84c3006225f434485990d1e219c19b81a7155a21c456e8adb142a0e5c7e580cb13860b9c368878f063e049c0dd870f04121b2c14e817104c633a2433ccd7093e11e40ee803112fa222c1b1886712a22ba45118ad71fbe2c1a4a8c6a710f219d62f184b713ba1f1c33a888d8f221ecc32e488b8b42167c23c86890d1e1de417386d11ed206ec2468eaf0eba0e323bcc7791f860c0a43ccadd196a286a433c59f0d120b8c432cbd706b6060c13e475d8ace0d8224fc47903ba1a245728b1916060cdc65a8fc313ba288464b85fb0ee62b1a1f3c1c301d50f965658a228607222c44685108227044c4b842138c7e1cf40c5c5f921e9044e018844d10ca3d540ee895d0462335c4be8599195a168c55880c107ea25ac3c9878f0f7a1d741f381130f1a084c43c82bb157d044e01888651eaa077466b8cad0b462ac41fa896b0f1e1a9c2cc847907ca0304261897d0d121a3c0d3818b066e2ab443883971f961b4409381bb027e1b2c56f81130802127c66e418b8d1e069c01888651eaa077466b8cad0b462ac41fa896b0f261c8c23c86a712fa1a240c582bb1a4e219c5558abb06c63f2c36882e70bda049c181810919dd062e34781a703ba25ac3c987bd0d1221c47e586d105ce04fc56f8113031610046814865a06a2542226d06315cd084e0ee896b0f2611e4353886710ca2aa47e58cfb089a084a85cca150576283a43cc4790d4e21e25ebc59f0d120d741af81fd05d609f40148fca960b0b8c190487790ee275c5828b1290ef2f5c43b8b00a16f2c0c85b8ac695972b2c58390b782523fd285ac1671f7204d424450b18bf243e2561cac515863f0c56550af8ada165a3b9c17b06fa0b8c1ae41a783f207f418f414f834e053a222c477219e11143b98776969f131c5a7863d0f0a1e7a854c5330abd335e0188cd6a14b2acc15e8adc89b316ac26c4f5f89263d7a84ec2eb06b93fce34e85e30c353ec619b8ae49f471a3c6724031806216945794d198b4a16a42cb4d0f8bd6437a227c217089e0c7a018c0311f623462133cd0f193e099a6ddc17b185d11363de844d0bbe42d2031c21900c5339610b8ce4806300c45784d4580820492681c5df0bb93396173831e99bb129c5704031806234640688ff3139e340c7f846598d021a3c32c4031806211d4576445b88be116c09e83cc806300c44be8d191f460eec2d485ad0d02166434788750a2217ac31785451b7532fe1d783ad08b500c601886ab1fe616942d6897d158233742af8af51a8a33ea3c6c27922251b9609486e519f61b363668cbe806307743558ff3046216a42d685af12fa1664347821715b221d44398aeb1a1a33743c68af507223394288896b0b821e4c3de8ddd00622bba227c2e705c63e94014902c8063113c018509183fa0ebc2ed8510a0cf2bc41f98aea90f333ec8599067197d21de5eb8b0513a11de643b88790a211b4617383208d8b00f404246598bd618ba226c5fd025a1a2434787790e46113230ec2e7203100c64b587930f7a1e3c23c84c30bf200c485a861d0de61b4428a86590d893fd623a81dd02163fd44e14ff38b4a36b27b9cf731d91113e23a812b022642d42178cee877707ec0fc8794806307744b587930ef21b8c23c85f90256113c7f9814f077600c403550739e921182226c44d210a100416c85dc97af11dc23989d296572f5c12790ca95172a2c5955069a01e0abc53f506392f20aec55c4f559eaa25d2548ca91155d403e53f82b113152a4615d897094ff2c84163897e94eb025c13e42ad94ea29fc15782ad152129fe59582c114fd29d655d8a75056a2ba2594c63d02e619840c8d00f03212a2e59485e3164529ee53d82ad151529ee59282c114f50d1e31f8346a09b0dcc19b87b899cb0cdc6724a8b855e2a2a825d04b05820ab4590504b94f20abc5434dd5848e08cc6ea504986ea287a823ca6b208b2b6415a8aae9fef40247fb504384a608f41228e289f8707744ee85e30cea318a555caad066e33941b1836906ea2aac507817b06ba0b641718fc315512ac656d82bb156140fe55d82bb15d140d64e482bb13993d5657182bb156932ce7aa861a92fb1614659496b88f21a9c26d495da06a25744b582c1055a25f24b5c96f056a25aa4aed03512ba257c1578960a06b40d416182cd056e2ab281ad121058e0ac453b5027827e0c92332c1d10d3a12ec23c90630cc9357e096844c8d9b1b346774d45a06242ca372c1290d4a42cc85b85b70dca1f0465f4d3f8d4212dc26b4cb39a7e32cc3648af29a7f35146598d5f1a7e409a814c3711da1409e229807d13f534fe69f85210a4a409634786810c5d34fe6af9025058e32cc34090271a7e3e544d05027a04a357c6599027058e2682813c6811f2a40946599027179a0cdc31b50278286124a812ccb31701357e6598af2996b12ec1ba8ce09967357c1648cb31969357e6598d5f196940561f98dbb83ba16e2659cdbb1966) (q (ReplayFast.packedGroup 6 0xb165c182af166905e60f2811f1f8e068403d807502ee05e401781fd05fd06560188195058a1b9e4ed82af13cd1b360d89060832b0654366466585c630bc2e0c1bb064106560ca80310cca0abc5c14567983a2f220cac58903290f5e012812484272fec72282871c6506560188665055e2e140ca80310cca0abc3e382c512fa084c2cf856721ca0e5c3408ffd08ca1a742d186890b321a3c51c8a37105a20bc2f184c91f96170451483310bf6186c3dd86f321f218f4516875d1475084e018821306da0d8c33282af032a1f1c162897d015e20b44178a2d07ae3f2a109c1950062199415787c7042602bc51c8a3d1a5a28ea109c0310cca0abc37387c7058a1a24841901304260cfc13284931d261dce057838c8dcf11e423b8b888427125401882af12fa1a2437382131f961d745b241958f8e43ac0ca475d85d6356218bc331062d084e1d788dd197a22da0cac97d00620b1433282af04260652373c1fb03fa236c6ac88b48427167c2d0836306d60ddc47488e716d60f5c28841958f8e07440188665055e0b144be868f032a2e6c46f88e114f62e2434e84bd0bc63f2c0858b29172a084c18b8c9116962e4c2078f5e8427238446f833104262d2a0cac1d10b3e00c4157897d0d121a9c23c819511a6235c5c78fcb0fa612ec5b384d70f221ecc3d682eb170e061c3ae419588f21a9c0e8810b138612e43c886e70329199633282c50ee62cca332c589058a2cd43e390eb058a1f043328b368f830b1459846658cca0b14018897d0f820cdc1b98fc3165d1f06344889111262a2c5918a251f961f043908b1e8f8318fc1b68c628ccb1f1c162866521d62c9459f8b390f370cdc3e04665858a2cdc01881d10d4e11e425d84d70f361cec8268377151619923e9c4bb0fa51f1e16287c68fa70ddc8698f3f21e11f1e01887c705620abc4c547c794fe00c23e0c477029d1dd626189c70ee91ef625781730fa51eb625d86a721291de61d7901b127d1dce2d986cd858a113e6ae8030858b1a041628f950ee50b1622782c50b4a2f1a227c44f0ee640bc01882c9058a2dfa227c97d1a310c5e34e81d108ee042c2f1816e858b0b142d289fb058a3e3401842c58b4a0b145e682c500620b245c142c5806225f43b982c50ef208c422786cd0b4a1eb41dd84790b5e2d545c088ff02523e9418b806517c20dc40578c2c862f2e0406884d301d602bc0d880ab013e30b418b872506e208246b38c2f20591b362d282950d991eb6198833716991b360708b5506621b345aa444f8ef225f422787728ef31694372c6c900610b164be80310ee6358416482c506622d14227c3bb01a21a3c22742c5806235ac16482c50ee6038414a87790dca2d123bcc97d00621dcc1dd87791f4635823bcc2c9119e3e923b9c5a508a600c2392c50d0a160bb4175908f005d1b360ee896b0f261ef423c86a702521c9436690b28e7b1a2434086708e430df438f46e583ba25ac3c987bd08f21aac372471f85d61eb2246c1fb03f207f484d411388ea273a018c97d0226123438f8030829b01940a6471f8aba16842cf8659060519d624390e4860721d443985108227044c2468031060618ee2dd807d04c1178601083cc893f2a4456c40318062411a246ccd715e5111608c8160880307e412b43e583c20fd426d4315848a374a089c113139d08360ea83750f721c7c7f9411395ea044c106903919ae00c43408cad1f2a25da181cad900622a42106c20d02261624181427983661382106c113060600c44be86890b321a3c106833704f22ab44378871142a2b7457483971f96042c25e85e30d3a1b440dd813f15be17e45a7844515c21004253420d8d1225f401881130606167c2d185990d1e083485c8a15141e286441288231446286c4ac83910d52076c06584c91f9611dc87285670b82284409485fb062a3fca106c03102260c0c10690eb07ca123423b810b093d083608990eb04191706368813f091d08363478031034e07444be83e5091a1a7423b810b0bc6053c648887115be08347e543158f821eec0d7872121f205b418a8a1305b20d8224fc69d03a2178c0a7816f157d123656e8ab3057625ca1f2d03f12f50f5e2cf868905d62192181ccd700622b946568a211f622c0c4bb84771b46053e08581db06ea12f43dc87370e721b8c374814e83172054231416f825217ec6594113939e2bd466b816f022616245884113822602bc0b7818b0f1a16243538cd7216e28820c5ccd70316162419b868f0d4e335c5108b031fbe3fd456a81271609062e2c48ae482df335c018897d0b321a3c0c58b1115c622044428b150b461aa419b81db1f962bec264816f07ca2b4c1b483a10e6a43e42fd85f9158a2c24106c13f0da105be26485c115c6076c19b86a907222c5455a887f1106166450f837507421cdc39c87350e461ef43878303158a04a42fd8d0b062a312487c86f3041a05bc31d83d70bc221dc30d430381961a242cc868f05ce1b4418f812703760824624829d02e2098c1b08ad282770c8418f813b0455084e36881b3038604dc075809f1e79062e66b803112fa166424f818b0f1a0c0c1f28af703ba123410989dd0bf62afc1b48abc891b1a9c2618ac31f8617ec56e8ad121f23e721f2c17b06fa2f5a181c4790d4e07741f2887913ba17ec55f8cb51421062e66b849f0d4e0774261897d0d12) (ReplayFast.packedGroup 6 0x1bd42778bf89697078c7d3457b8736181434c40a98af602a259bc5a5158501860308b36967f155c2a88510967b25f47a14b399e7208ba59bc54307991186305846086a30d4484b4b258b4a3d4459282a4966713f427a85629653147488145d7803a03541168f508ba7175c2e98698964b035413f4b23965a1d0c1fd4b1f8a7208b23a1c7670e85172e2e685cb0d31197631e84b10cb92c6608d81231fd12c5e5f7836916e9104e1ae81070ca619342094b119a12341c0e64aa78a42157a4d8c6010bfe14422bfc57f13612a363028cc094fb1aec2df49678c0611824afc95f14fa259c15d8a8c94ef2a8c2af49618a72095a4afc96105a60af44af496194ee0afc4b042f1a0d60aa42d782f0951f17640178fe900aa0aa24b4ca8f12d20b4c5534b0b8466090c73442ab83f20aaa582c0190042020a57ec5f70609018e03a806295f712c42018f3095e700dc102810d9eb60432574c50b0a1a43bc0174ae58a0e13e42cb4ad784ae14e42af4ad589fe157a4c7c98f15aa0b4c1638b02931f2b5c4c74ae1a07202bc56fc0b91b692b6e4d982c7162d2b5e4d582c912e52b5656e8d9f17152b4e5738d991739178628185e090e721cc43a802e8f8313fc3e04ad193322ecc1698b78959b015c041403980720042565c1ed090e2b1e35c84e29587157408ac6b70b7d043e28f842d01e24422002c115000a043a55ec5370ac128ee25c84ab14752aee25c84ab14b9068e25581a28e3f193438f46d18c121b42559c60919c91876304861c8e4319343904a2f8c1e3772515c5431aa112662628498927b24f45158bc908ce2ef23a8c53d0ea120762dd8a2e902f08ec1288e808d7f005c00f808488e311c435f881c88e32acc40b847112512ace23c846d0ec106562c48194945724f42398a2a927b2ec45da846d17592486497893d0806248250dca1b1f492ac600c802101092aae1f988fc9473015c40a4a29971228e42578b86857328a415c8b33056a2e0215cc2b9059e2c82115c05504552a4628f8c50951714f411449c5950e2a7419b89c4832b16540ca4a73a0ce2bca537ca6914e60cac5334a2594d226fc19b8a729417299c53789bf216629ca433ca2510cd075e0f181d714151b962f88492832b06543724a7f811e328a53dc43d171929e66fd8e03085637fa197c335065e2afa3edc42b0fb528de8218dd51a9d08ae29e822a946728cc221842d1d8928ce75b842f1d65179e2e185e68dcf1b9c4e74a2f8a6614842b04a2b88d22ee2514ca79150e0af454d4a198926122409a846293c72ee423589f8937b22ec40688fb11e2233c7ef883293772a74549847315312396150875c91c337dc0a28e3a80df1ebc01a806e916f07f445b41058bb60412433c8e114790dae4338a3515b20dac5b246e193761b823c6c78d139923865b4836b15c523765e6832b16a9219e433837106ce2b3a433ca1706ca28ba405c78d19ea275a3e9c7d313791b8643386e08fa70cdc46e437986f2286419b89e28e4b34344e7444f9c3210ac7054195889e03442ca85890d121a04405819504aa1f4c2f88725005240b41bf86708e4b16240ca87d30be2202c22785950776163c3928fa491a32dfc5158b80832b202c03e859503291c9603c80d107761a5c34486950d1e027c0748f3d0e4a040c2ee480b889e03441dd85af0b1e16542c4902f0d0216643478ff10d9a0f9c04f80ab032a15143e985f10c621cf4232837f205a0864514880b00620b2447f480b91a2202c472901511c128a6344868f1f4a00bc39285dd01f643ba0caca29032928b61ef88ec889f16242ca844e8acf34bc2b389f894570fcc5bb4a25944a28cc1b28a1e94531a0434785f10c5d28961b8836715a5288644185dc93ff069c4ff49bb90ce076c0ea89ba832318fc0b8819094370e2413582eb1f8906460c88662937b28ac19489bc936b16b42f689b494330de45b14a1580f60982509c5e308e612dc79a4215809e0852508c4bd1fd921c62fd833110e21514094833117c240c468549dd890605924e3cebf0c263b024e1cebb1e4a185479149b786f60d7a26dc1e309b50a76131829c936b15b44d8c5910a2122de45b802e83ef096401e81f68daf1b5c1de4105820a10624c0c11f1f7125fe344868f06f6170617185c106b925ee2fd832b10e125de28f8db8878b013c1e2496b807a02024acc8970576233a4a8c95112ee0b4c4ac495192a226c2474c96b194223a24bbcb9905762cf24b5c9a113160af44bf46cf8d9e01b24acc2bf164925464c082bd1321159e0a18d2f0ace11dc5d843c99bda0f2475d48e996660aec5c048dd936e0cac4da48d78b1a18ea45bc6970d2a03f47bd489383063632448c6ad0741222e2498636910b07f40808f3c8b63140c28485b08d531aa41d0488381f6049243fc369145d090638c824090f3034c1f6470d86821c32438c6a91a75219e0f181d703ba26da29dc4af09722eba1e4c1451c210bc629d83c8843b08741784865997e41ca1f3c1b307cd1b864f681d1147913c62788d2f0dc120be35486ad17991f4e29090a88f771a5c34486950d021eea3e3c093012207323e0c05b07991d762b9827c8c7718ec372863b0b4a412c018463b8c7600c43ae84528f773eec11747ad89723382222cf45088a00ba3aec97d0c76065403e90a904c118ee018863b0b4a41a231dc63b0329))) (q (q (ReplayFast.packedGroup 6 0x19cc2ef861b0f861cec0d286a906c61314106837306d2128438f8f9f14ba287413582bd144d12862628b6c84e319fc33c84c5034a19cc2638be917222f9c2508703098e13145c884c104e1126e1e3849b0c251306195901916bd128626284c706c60dd41b48a57100a2dca24dc04307b6000c2e7867f08be06cc26f43db89de0f1e00185cf00861a0433e876680870f1c02183da878f010c26284a1175d09c626284c717220cdc50141ab86560832021c3c704e218440218003098a131c2618be5093606ac52c84a588aa17342e78bfc8357131c2618bef098212f45fb81ab0b46172c22a41ab898e130c2628be50cee06ac0d28beb17de177c7fd8b7506de41ec7d0449b8086000c26284c3098e2f943238fb50b9e1292138c3c7098e010c261827114b2171c00185f117de126c1ba8b928937010c1e385c70986131c1388a59000617c45f784bd0bbe19dc0d581a50ce60fee83d866084e30f1c2618043098e09c4502811f17260fec1c38b0907de0abc59d43fb83ca131426184c717ca05f40d0427180860f1c2e38003098e130c1fd8a59125224ac2628be50bbe19dc26081ab034a19cc2f985f10bd62fbc26c8b9304e2126c7bc8b750cbe1f243e887290e760d243dc82d906660ca45528b610af60c7c10f865689371a1c8194271898e130c5f78929125613145f28363162e0dcc13843fb898e130c494892b098a2f942ef86770356069433985f30be217ac5f784d909360d8c1b7837716ea09c65848c3d04e226c47bc43c789420f1a1f4c53711a90f1e3098043898a010c0da83c707d213bc271848117850fa61e384c509862efc02181b509c61194241861107f60f1e1f48043037a417c0e484c10006172c1e384558a4a17da1e3c3e907d60f1c1d680430942072426080030b96130c30186990c9e149447c851087d3010c1f485128087115402183ed08a212922b5c4fb0a1a17da24dc4bd20ee284222ac043098a13bc2408bc30902120c23283fb898a27dc1fd833716f90fee2628bc30006177c33c81a5035a19cc659810b1ffa290a021c003098a130c02187550d1e0fec2e7845f0366138c5df43fb8d1e32fc00183fb0a4a13621fdc4c511e9010e3aa845500060fec2e7868f197e169c2d580430a211156292800287f71a3c24d845e8087130c25088f88007000c02184dd00060fec021867d09be06c42544181830200ba207c6b10c61010e26484c3174a0fec02189670982130c3b483af0ad6103c47c8bb109b21dbc22a83c70cae14441f78755166207240698699133e191415f8bc68c8b130426186450d6e2f2c2f18bc88edf13641f54769894a0fea24dc1bb0386126c25347678eaa06f42534763a0b20e821fdc4ef0006259c26284dd0d720fea25fc60321bd0fee35a83fa8007000c26284c3097e2efa303c3eb07da1a3c0e18462897f12fc28980030c0e131c26184511771181e25284be8ad7131c2618bb88a270fac1f6868920e1129625184a50d1241f225fc4c90986000c5d243db89862ec2001c0030c26128423d800392ce120425f804300060f6c2b585130ec6132430347638eaa0fac0da83c709c21aec2af456b92ce010c0018481097e144c46b90a887b7130486c8513036a15ac3b183db0ea91d8e264865b898a2e8a303c6071751195e325864f0a2112fe0018465090612045da84c9173e27cc5bc8337097e0194071900d1331179e28e84270cb6179a303c5e3175515ae86c86b50c8e06dc2c48a768a2b034c1f845139b5e10f46a644ef898a130c5df44bf8cf206940d686731ead0fee5d78bc50bc62f0a1edc5a321510f5e00c802b02490ec600a83d683e314d43038510800707c427789670a2a132426284c30a260ec439f87490e8a1d04360876d0dfe1e2c3b28a8917c20fec2d980031aea0f6c6ab8d71097e195c86089e918221e2463940038006259a289c43d000635d21fec4c9098a0ff20f8c9670a2a15ac0f88d470866144a2b5cd41000635ca289c4c90986144c3b140038a2a13242618bb309921314261800307aa2e643ab43db850635d453d8c72811f1324262808f0ad60f6a3b1c4c70986303a021c0430ec614846a64763808613ba289c77f0ece2da2277cc671a62132426284c30b6e0fec3b187690e961e9c1e984eb1805010e4b380430a2613242618bad09dd184e26284c7176d13be59683b1087a321a23dc4c9098e2e821fec74f0d821d6439f83d500060ed20f8c4c7098610dc30983b10efa11ea021c967008614840f842dd8b8a0b720f8c513183e36bc21e80e307f9010e0218966811713145d7404397f22c8c277852117f22cb439f86c10e921bfc26484c703e2311c045804300ae0efc6b4408b8a2600ec3b78d9d01f600fc596873f0e9613ec27c84c9098a00bc04583d51af52fee1188a9083e30b2c0f8476f88561dba5fcc52119191dbe1db876f17c3131426385c308090ff626484c307fa1d0c1d84bd781261f1c7b380e912d52ef604887548ed701ac36a876a951313242638a8897670ed45d6c74117331d945b44b6b8496317a203c4c5098e03c4203496792ce354a5b4c5b707f52d9e07d802e96c7130c2648ba4969b012c1df4b238992130c596874307f9259e649851f0992130c59684ef0e821d941fe82cb05a236e2277c4c909862c8a16fc5c905bd08d62428966801f08d418681ff001e) (ReplayFast.packedGroup 6 0x258a40ac135090a05923cdc39d03d601dc3b8809912ae406235ed089102a0aa2168c2d10d791dfe29288d686330c64108474385c6084224dc74307fd0b461e6823f00c23db48358f41027e14fc24d81f9073a322c1d682d102be40640e681010132436c3a8c8d513420b345c042d1847e41ac7a0813f0a7e0f340308f6d0ea2126c64583ad08be0b441ce81eb00ee07340818099151d0b463cd82d10efd1e6e168823f20d63d0409f853f08be0f340308f6d0a86126c0fc839d1916015c1d6894503da07ac64d901904de42444c989950f3611cc5e349958be618ca4c9d0bb0c6d0b4616882cf132607ac4c54993847e41ac7a0813f0a7e117c1e680611eda126c0fc839d1916015c1d68945839a0264309816491ab0b3c168898a879b0f3446a816b079a16344ae48d5879a25741e6858d12bd1af602b86c48a7f14fc30788d4879b015c3628995079a0ae44b48a7c879b0f3415c899512d216fa1e6c3cd13261af4515859512890f364c983cc8bc30b0482243cd81ce1acc342807703d6322c02b83ad200a178462083cd026a1dc427984ff0f8e00bc07b810115f926564c985371fad264e15c86b712d216fc4c1d005197525a62d18a3890bb07bc563484b90ba212c15e885292cf15b42b78698928b251453847e190a61f8415d884a92af04040174945993618ec39d47858b4a1e122c9c5850a2116062c985810a2124a614f90532179235e7d285110ae23d4a18cc3191f05079e82a81e7039a026c7a3480b8ada15c47f047c384ee16a47f045ef8bd217bc28847a7940e427a3cdc9690f360b4416789948f3726cc1668b9c8f1b2b4c56d8d9919a11dfe4d58aa1059a2e2a192c605064908fe3bf8251047d1dfe3c6877f1c511e3611d823e8f171adc045478985523d444be90ae84f715c413d46f98a0a1be20b5c16b0f120adc15a89928f13260c1668b268ed30eb40fc85430ed23d0211fc77f1c4208fc71e47858d6616fa3bfc24716151df605083b08eef398c72382fd1bed1dbe33f868f0b7d09ee85e827b012e0aa23b4c6d10a211d9e2b882910b2d1cee06882a88e3f04d4301848508bd1c762b8829108691c460998d7880cf29ac4b88067139d1c0e30790268df309bc3e646ed82964442363c55713611a5627f84f70abd19e61168fad00b23d4a33bc03f00aa09547b080851fca158a339c21705511986302900a868312d46d3400f83e6198400782fd0099003e640828119ce348401d8009038a07240db81bf073a303466783410512003c58846619b52320401d851f1b4a1c4421e90228cbf133c828465b89fe13dc2b1464f8baa0bd2322c5911435186e1bd8a088c2700fc5b342d585aa00222e6c64d2139171e5458fad0b7d169e5198a788a93041413442df81e60b7a277c68f04560c8a26fc5550ab6144226ec50309f6157a260c56b06011296405878c89433ad4761842d1c01103e76c8ee307be3b7a204c4fd09ea157a155c1fb05550b962ae8c2a84231814190420f85ca0c720f9c40f03e6443c663840919e507ce107829103e5083e20784a12265003610886f5001a1c6410744a180120e641cd839d0502336c1a089d91635103e68882931a222d0c663840f050a3192207c39d1a222d0c0f98009081e302411e8a650412095a207cd11168607cc663800907360e74207829318ca08cc1428a65155a2aa4679832b06522ae44e4855d00fa332c55b440f881e00241048258881f00246a5823f1a222d0c0f98cc7073a0a4c632828514c90f463148f96874b076c0ef895685bb17c420740c99912352428f803b0d8e12840648c1b1a92147c34a81cb099e134460682a9048a0f446b2804b195e038c6c540c989a203246b284cf1881032616e80c90072004411c83a51a92147c596873f0e821c643618c1305661522064cd8b05ba148c6a4803d1aee0f7c596873f0e821b043b280c9196e14e402a82550ac2020c2d980e107fd0b7616e84a1850a334a16ec09509820a0c6a482dd19d60d3485e42dd85ba36dc25084a505061c7485e42dd898236dc1418695039606e462184dd002215c404a819f181a10d483a82a9067e0d346758d4901d609547b08b2d06161cfc38a82dc89bb0e946a48d8b00761bb2260c28b1a49128607880ef094112962e285c3094333ac5008d9a84071be4101449b94560374030447b896205d20d2c7850eed06161ce85ad0d31022e7e585be80870bf40b240038992000c021865a800713240218b770116061423d84810006069482b84a4835b0be47b441a58116061423d8483008613240d6849b034a28fa24dc04309922e7a0d6c043099227c20d2c08b030a11ec24080030086177c33c84c9034a06b4339849b175111ee021847a89370cdc24d41858116010c2648185094213040f684dd0d722e7c5d58b7717521e6c4f844c189be022a250c0430992022c4a28a3e830b1ad426e4181830a060224dc10b08ee32ca1edc1e502c5022e5b18043808641fc04542718d6e1acc2fb408b898a130c5df80030a4a010c35a82710c22022c2fb800284e309c427743c783de137a138c0430d7213145e1408b808613141e383db0d722f0c1ed849b0006177c02185d1078e1ae435a846504e2120c262808b1ed20836106833706562782106c9eb06622d22045c04307b61ad4001849b078e119404586bb098a2df42628bc50cf2)) (q (ReplayFast.packedGroup 6 0x2402235c46f10190c2e23a830a88d311e4408440f8722233a1d1c46711e10cf6406846b11e10cee23c891c861711cc40f42e188d223c210ac3ad075e2782006c1c10d31001e0068007075e38ec75a8ec31d9600ec2e487da801b001c006821505fa3aba10ace3b051607fa006c007075e38ec75a84a1001a40aa087c2472055001e003800d881e07fa003c8cf000e085416c81ff00d2008c00d82c9055e0034087830b05c2095433b430b842a001c0ff82af001a043c034802300360eb41d78e5f1ca60b7c38b86c30e4e3ea419e8e6102860954042400d875a0ebc0068e5f0e5e394a006c51f007600346e6410f875e389c73f851f05be1d6c6e6400783fe008c280830b061a043c46782c70592001c3f1885f045a3f72087c1ff050600a428388a304fa389c1428e66800f0c3410a800703fe01a41d7832905920e7c19d82551d06389c73f8e73021e0bf46fc433b875e0b8472f8e610fe603cc28b89ef0eed0b860ff82830052141c1d7851f050a373437a86f70e2a1b0c19d8f2d1d4203cc2e482e0867707fc14180290a0e0eb41d78fa90a8e3c3c74e84ed01e60b8613f833f05c108560ff828300d200a41d183ad075e3ba47808e4f01e617242ef821506160c3473d850f04aa233c7848285059214b428c8e9b0a8e15a43d042158bbe393c1d78f01075a3ba416c81ff00d20b7c38b8f4b0d861c9c10a833b1cf61e9412a8f090a5a146416485468f4b01a4011801b0cef21844278fe50109177e1218e4e800f07fc003840f8582233a003c0070b8a177c16c83af10c218cc18287a5081e146c33b8e271cfe373421591008cef01a427c85010ced103e03484f90a02103a3d2c2d904120c3442786ff8c0a0c7a003c00700d20eb41d782310dfe3ba47808f0904aa39ec186872f93920b7a37fc231000e1714034851b0e5e10ac2f287b10f6e1c5437f82df061a373471382551cc11cbe1188069075a0ebc7878e5f1e5a00ec12a82051cfe1bd418687190429001e2e285df05b20eb41d78301000e08c43978f0f1e0231c472f40078bbe0b642a2863306020d8c2e288610496205c72787f30a1e1ea418580068e5f177c2a2863312460eb4118888908561e943d48e530f6e1bfc397488983fe0a0c03480291112067c84f47a588563ea43d287a893931c5c7a5821492472814491494b82f60d62444cef1075a3ba477c887914591fce1d78e5f085a10ac3bb440d898e1314206440f8cee39ea17bc6a10f790a3e4ac87f683ff07fc64c894b01620eb47298e551cae0f7c4a5828f0ff616341d68e531caa395c1ef891505cb0b4c467428f939225a43f941ff805a008c014801b10e63ad450982931da101a627c8501081e01a40ff887504c216342af41ff83fe103c14782831c9e0b9446741ff851e3ad2034c06904c2103a034c40f051e13e42ae8e4f1d6a284c7688069050a3a6c38e837f0ecd01a6467840f04620a3c6f5803303fe1bf436986f50e2a1c241d68ee900960ebc7808ef105ee01a416982bb111207d41468e9a85ef05141948e0905be0bdc755440f851e37ac42a82451c9d0a3e467828f046228cc20789771c8e0e7c71d440f875a0b1c16487f711fe4014476840f015e0dc44194a33947e23dc1b18a5910ea02c451987f694b30b1c16487f711fe02bc87288331a5623ea51fc02d004600a400d8a3f106602e4057887314af0b1c3fb4a3f83120cfc51987f7016200b40118029003621cc1c682c91473162447f4a33858e0b4c43a8a278b1a23fa147c855062a0b3416782c11fce1fdc47f88751f823dd405688bb10660d9c1478e47048a378a50dc2cd119d284e1cf88ce85cb00b40118029003621cc5098329066e22b41728900942737ac1d68ee90096203487181671e16047c17e902910650b9627c85070c0a0b7417285969423181417249878d72407a18acd4304660c52036c98700d92826343867d0c6108562988214940b0ebc70b8f0b1c3a10b479749f787ea23b44b4c3ad12d127ae09a89f6927f27ac49f88469407122c5a384629403065480b49f7875a0ebc241845c929700b40118029003621ca47bc3af1176406c47b48b1916209a449549439286251c355894a92871a943538942927f2524257893e93e33d743cc49eb93d612d425d893893d7210c2568840907320e425e84bb123920e641c84b71085278609a845c93b3180c65f464786de43c2251c3af0c8e128a4e4c5af075a429a4d9c1bb036606824d5c3af132526561d685a307e1264e7958f0708563cca4b4c5a307d5255e0be908a8f3740e43b4c0b915c9164e617864905f619c223cc47908de164c49186031235164e232846f197e246a1e6c1e5023e06820bbc177023606820b7c5e308ee05ba168cd7d061108fe11f83cd05a2255c2c98fdd14d61af64b182c7150d0d1e3c78729068d164e3b483cc8a7f079485542ef92e20b3456c423f85de14dc2a1823e85df255c1e68c9f1eda42247a0853f0f36037416889690bb21af42b8827f075a3da4177859292af1634168494586d2284a3cdd06b2112310235ec057075a0054856879b15990b46168852115790b461e682d1010e034402b86bd0ed30fbc03042d1879a015c1d682d1211203747b681f920d6150c7a087110a7e1e6c041803f193609bc3b4828f0a4a0c22168c3cd05a2015c03086bd01a2235654d8a8705a6) (ReplayFast.packedGroup 6 0xccc42a414d8046006c0a18081051e233c19488ad0197085c12b40bf8e9629fa056c8cf065222b406581930c0a02fc467833307220ebc80d83ad0e860b8c33281270376070c37f8855042e05340b9846f053a0fc43fd80ad03510a760c9874303760b8c014850707c106a610a890d12221ef441a417382e6064c3a181c3075a0fb43fd414d8196233c19980bf10aa05343fb81739842064a0a6c33f11ee064c17186ff042e08243a181bb024e18143328391067e08540a688090fce2004256859d05ee3f4c3ef878f06fa1c3c14e8358829b064c302866508de0b8c37f82170e8606ec09383af20360eb413483a303b60e440a689490c7a02b4421893f02e60dd436587c90cc502b6014850706fa0d64056827c829b064c302866508de1d0c09381db07220ebc80d82150f7a053426d84d7095a144c49f414d83260b8c37f82170e8606ec09381db042a1e4c37181a905060dec0ff84ed060218a4084814d04c106a6014850704fa0d641be8827055e2092065c193119e0ccc0658958817f02fc4678329115902fe0a188cf06520ccc05f819301970b8c37f821710a902fe0c983230c0a02fc33280ca817f02f40c980290a0e0eb405f80c111321d0c17183e28197064c19183ad075e09a40d480bd20360e1419e8995079a103c26982e10196215c2458a1085c3085444f82e1095a3f4c3c787831eee226a207c1930d6e103c7ca88a0881f02f44ca80cb11d90f363f380cb0ff50cf619180bd032600a428383ad067a1f9c3a182e3079a0f8e0dd83f107c31a244bf9006867b0cf444b83cd81960af448a4385832600a4452880901961d0c171891703761bfc28a868912fe23941b04323911e02fc06587eb067a22ba17bc21510120bdc223430b8c0a0c8a036c03500d9064e0c9830b079a28e4185833b10ea280446782bd112d0cee16488ce83270cec1f083e30616064c2ca838510d90f8e52b88ce87c30c2c014801b0ad10f360c988ba86770cec10a80230036124c287433b8bbe0c2e48283cd12020cec264869d0c7a142c27c85f7061623c42f184b11b6619743e4840f1e2e0f8c37985fb07c222b2223c3af0ffa406c3f7440f875a3c521f0c8f11202178c1d683af04d223c428584f90bee064c1d784d51e610f360c988f6867723c44808641067623ec478830b0326240410a86a7120a12dc1e687910f66197447b433b91e224041f0879b06750f86478830b0a1613e42fb819312020ebc48284d50bc63c82185c8f107c2111c251850b09f217dc0c9890100520eb41d7840f07be11a4185849d0bc610ac22188cb122e38644b4887907da0fac3b39075037a1a244db449d87c2111c251850b09f217dc20783df08d20c2c1d7849d1e610c2e0c983af127e20e4185449d888e0f84251850b09f217dc20783df08d2085421289ab075a0ebc24e848888d3142c27c85f7032624041d7833b0cee241447b8afb11e5103e1d683af081e10f42158f10881f0eb41d7840e87c31e6c1f0440f9e26109478a43e18a261bac4ab84a30a1613e42fb8901075a0ebc234840f127212c457d8f3112560f8424ec60711d911a628986eb0946142c27c85f7075a12dc78a83df0e2a23b21f0c3e1093a241400182150d3a19743e787c90f2e1bcc2348fd3119d111e22384a30a1613e42fb83ad075e255c3758f0d1dda3c1424b890d0e2b25a43b446eb9202178c289c0af01721e6c4048ae513ee2522223c4a30a1613e42fb8901075a0ebc22385130dd6178c423877909663c0c775840307be24d430389168dd70ebc7868f05092e210425e87788a27142c27c85f70326240446588c30bc612c478644478a1613e42fb819312020eb41d7901b0a26232c45e85e31dd90cee1d683af088e181c4f5833b122e20d418b880e8947142c27c85f71202128c3208ef48cef190448044a39202128c320c5e31209128e28584f90bee0ebc78d842509451356479840311ed128e1d78ef31e3210ac78e43cd8d4e13521c2c17b070a0f320d1c6870ce1064e0d18ae1032620ca0d1c8f11202068c47d88cf0c7e078c4a2447b8b6a069423d41a3834624120c9c1a3120a064c25e88f08327064c0ea88ce8327064c480869d0fa2191a0c9c36f02e21bac0c941a38946177c2c488ff0346233c164859510f9068e0d188fa8b6b100c6af41a39286240410a82e50fee0cf4320859b120e068c25588cf06760cac7e987930b6a31aa320c8f112860b943fb867707e619042628393120208541d683af034612ac26a878f0de617ec456826911e519de19e83931202085448381a3067617ec3ba80af1069177e014801b20ae40bc2b4c5950175151e0ca873a8a2b0eb428a450f810201a2276c37b05c60bfa250c2af112d11e603e8fd488d70cd465a4469875a0ebc2fc85fb116111761be90868747131c2628926867b0eb443c433b875a0ebc457826912150c2e80d88ca85c30eb41d7888f04d2227210ac46505c2085419d846906761194170821513b20c2a19dc465075a0ebc170845d036632fc33f84e3042a276440c894708ee0cea170c3a308ca0cf4170898711f50b8617088f287470e8c479433d88ca142c27c85070a0211ac19e8761125611e486a893308ee246a23cc33d107a141c28084f90a161d84016801b075e246c092810b1e6e382c20e8e0688d711ac479446f8d5e1a8c4a442e185c2))))) (q (q (q (ReplayFast.packedGroup 6 0x13ec28480230506165a014c18b0052240c0d2882d0976237a0d2c023055e00820c5c0af0046008415782b10fe100a601480230042062c15788b48317062c011802103f6099474a40298046008415781fd03f60d640bd882d120600a446d84b5046a22a40d8816d06b619f431c818b00420e5c0fc84e11d4e3a5473a88df06260a6c350867a8317240c011828303fa07ec1b98377034a252c41640238316008c15f8c3903f2095c01082bd05760a3c0fe807d10060c042ae856a85c300840fc81fb1c5a0a5c71142bf804621bc01081f905c2095c61c828f0aba01f447182bf0fe10a3e0fc825701620a3a170c1fd0981008e0108bf5004602e4418402385c2240c17b802302e20c3c45a402385c20624600890305ee0c0c3e78023061f008435181d5056a2144808885a804722d446f863f0d42008a181c6e905c20624600890305ee0c0c63788de86071ba401082b518de216a17bc90305c20bdc18188cd056a0082181c021052a212a17bc18918020bdc18184bd11a50c0e42981f91cea39248758237160a379217bc021052a0ad487587e085c3008417088e7056a218a170c1fd03f60d640bd802105c20c0c17b81fd03f60d640bd82e106060dd44378021056e02c43f8430390a60dd441042e180420c3c170820b06050c3e11a802111520ad442642e185c20c0e0fe81fb06b205ec014885310b2208435181d506810b860fe81fb06b205ec01082e105ef0ad441642e183f239d40fe81fb06b206c41ad867d005212ec25a84e1126d0b2e5fa8020846b07f40fc81fb06b60d643438fcc82eb07f40fc87030a1a13ec284850315021bfc23840bd826a08d2010c895004202f41dd82cb02ea0fd417b8802817b008444a831103fa07e40fd83bb0bb21f64151868f0b321a2440180bd037a12341b086ab0fe20b8416487e485c31fc40f187ed0fd2130c17083030712201c18783870fb90c3e31f81e3072a130c0b8879909761e3c5a587290d960c3c1a44303872a07f40fc81fb1d4a3a441818e6e85c302e41704311919a22541698318824f07f40fc812706220c74434431985ee23f20bac17503f207ec3ec89128043008444a82f712820eec3ff82d311bd0c0e1a1834506220c4c3ce42f783f207ec3ec42cb804222540ba82f705961ffa17bc021112a05d41fc83f7121d0b863f887ed06ce1f72165c3f30ff10aae155882306ce21aa155c36506e220aa0d2c86f11ce0db445a417581ba16bc155402195c222541dd87f5112a176434081fb03f20a8c0da8689037a138c23284a90d1e12340fe8361004220c445585fd11ea23bc45c85b5096606940ba418b8a1a13ec28485030605008644a85d903f242240fd87d9054602f40da868f091a1a0434481bd0042070c271850d005612a420c818b08ca07f41b085991212246441d892d124a12cc1708595059621ea170c2e105ee20a4415883f106e0b9442242f785ee230445388bf118a23241ca85fd0d3e2d3a17bc2f7116624ec4a682e5123d0bde16988e702e20e4c0e984c90c7e1a7c32387cf0f921ccc0d786f3089610ea172c5fd08f50b8649682d311b1062e347818a830f0e34014c18700510b760fe81fb06fe3f12167c007073604fc30783210f0e024c442429d800e1912147c0190042020210ac387061107fe29c82551f7d06a631086270d31064e76383b482e714bc28c82390a9505ae144870c82a3001c3268651167d053621b84211e0502b62198431083a3c12034c4b3097a12e45f9402d8b460452014c1fd03f6194c1b040238976198a00dc16b12bd001e00382e510e9001e19d8a27000e064c0b988ff029a1a3c56140078326001c01680230052006c313887300d223fc7fc84a1119d01a60c9815102e5001e0b98069015a064c10a850b005a0ebc4ec800705ea406c0d48ec30aba2482003c1930c22085400380ad1d4506a610a8231015a064c30883ad1c763ad475c8c711d9105ce14e806910aa23fc3fb80230a0208b47ee88cf056a225a0a7c28d06a101a6467806902e60eb41d7826911fe122c40688f1015a08542ef9039120a053c41941518aba23fa034c8cf02e606a440d83ad075e09a4497812b042a01a403280ad032607fc30281db02a21b8c1478737118e0d9416e87b9129d0a3e10a80ad0326184400382e31d4506a610a80690326008c00d8a11010905ce0c980ad042a008c014850700363f94330813311fe05cc03481ff1422020c1418fe703d63f04068827f06aa2c420b9c193090e23ec4788173032604cc4678743130222ec4198367035105ce0c988f1090e23ec1d78661051e3f9c7f28133119e082416c839b015a008c00d815f02ba020c2d38fc101a218a401c831902e50a3e0c98fe50c0a053417d8193151a04cc23c828e835302b410a87ac815b06a40c982cf119e02b4406807d05ca21d416482e111fd0b9605882ce85c3157413042cf805a008c014801b0fee233c17282c711fe163443941a983521fdc14eca1b10a906a60d48855115a0c9c46741a9815a064c27c85010c0a06a435c880d0cea121c2b086348353233c0c980ad101a215447d8fe50cc20b647f382e311e205cc16788fe82e722ec10a80290a0e3f04131827f02e6162c482417383c634fc1b48346829b1adc2ae862e815b05340588143029a02b40b980af137905ce0a690eb205e2b920a6c14d119e) (q (ReplayFast.packedGroup 6 0x1a401c8a5480d3132c2668069018a12ac2588a62818b1334265806914be12dc52d4011800a132c2668011018a08e42018069097216245f84403899a290a11cc4ab096212cc531858914c1080610084b3099613342688a4b09722f52062c0110996133406284b309722efa062c011018a0014265820107e62912100c4cb099a134452684ab149503160628d83189636542208612818b109c6ca4011800a00e452a85890b2a132c0088b0117be0b245c44039800a132c2668039149e294201cc4cb099a12ec25a8bd88023133429d8a41000b181c0028c4f002200e41008c3f083a30ea01cc403071602bc2da84cb099a031401c8bd9170e0b1c2e240c588060e2c05785ff0b6900e605785b5099612b44d482c7171100463038403000a0be4627838b0312132c26785df002230dc01c8415018a146411c84e915e503160e386910642132c2668c5718fe3174214830d16ba2d642568b5a800b181c26584cf099a031431e8005189a12243088c23060a311461d85c31862146c62a40058bca031431e86070312132c26784cd091612240a18611000a1b743a2830508360ee462285c31a79179631e86410dba1d1432285e51929191601b8c948c83031431e81890996133c27480048c7b181c3098441087e3552309cc4d087a30c2307c4cb099e24f22f2d0cd1aa9106e36e86df0e8a1ed41dc85e50a3a31a220ac4cf099a03b420a841a818b06e43038189038e1a0c26584cf0d22059431884f11b5630fc22084cf099a0c146418c450a3a00dc6cb8f630b861b6c36e876d0e8a03141db8d328c0f067c20145df8c523f422dac403099616d42ef860709620e1c1c58b148c0f177c20184cb099a0e1c58645df8b6a100c2668387071617ba2dac403099a16d41c38afe8b6b100c2da85df070e2c1a2efc38b080516d620184cb095a0e1c5804403899a02e42da84030bbe17bc58384ad15fd17be25b84ab161d177e2da8403015e13342ef84b7095617141638b968bbf16d42ef84031a3a02bc2f784ad0bff26b41638b8e8bdf13345ee8373170d100e2ef80b90bfe100c2f78d1c8807132c26784cd16122c342018b008bdf16d42ff85ef06e6181c24b84b10c1d181e26584cd172917fe2ef81b9038206846258d828bbf16d40dc81c10342312c05c80af0996177c2ff8d1f0c7a184c580860717c518f626584cd161a2fcc1b98b948c27132c2588bca8bff16d405785df099617fc5d8460f899602e45808d1b0c0f0dcc5c445ff8bbe17bc26584cd09a212c44f245ef8996133c2668bef17e6100c5f145df89a2177c25584ad17a60fd44d645df899a13442e283f517a117164d384b7135d16d60dc81c10342312c05c80af099613442c490f3099a34746b78d391b0631ec24b842505162bfa2d3c01d010516760ed88708b1715ac318458190fe28d22bfc5790b0a0d122b5c5f30bd60d122b4cac30aba19641d6454f84b2021a2a6c0210fea0aec466416386da058a28ac5210b2d017e02f881281b7036c0174513a0960b1c06889628a23091c28c80330a1f012c0718cd90185143600c839908d20d1c07480e705d20bfc1ae868b01ed142e2a784e50a99001e003878a8a13001c46b41e7800e079a283c0070efd140e00385ee8a03001c2c044fb800e423227cc007136913b600386c689bf001c37c44db800e184a26cc00709bd135e003857e89ab001c32b41f1800e07c20c0c0070301022e003808a8983001c54744a3800e4152250c007136112760038b18891b001c80e447b800e2cfa054c007015111c600388b688df001c4ff4469800e224a222c0070889112e003888482f3001c0bc4447800e1362211c007084510ee0038930886f001c6474433800e4372210c0071909103e00390c8823b001c08e43f7800e3e021f6c0071f490f8e0038c7487c3001c832409d800e02721e6c00720b50ebe00387ca875b001c7e543a5800e1f5a1d1c0070f990e5e0038f92870b001c7c34383800e3d1a1b6c0071e890d560038f48868f001c79e402f800e00ba1a2c0070a210d0e2e28b28867b23ac55588f886771d941ff43258d1216fa006c1bf00190c8e0fe81f906490536219814c86330e0c7d5406381b2018a014c50d00510b563a982d48627169433943118a322daa107c1e3074904de09b820e829f02540a7430f800630d2181c0031a6d0bde0018c1485c3000c6c742bf80063622158c00319550aae0018cfc8537000c6664299800631e2147c0031ad909960018d80846b000c6c9421d8006356a0d2c0031b090646003829500423fa20c5c36f0321049e0f086d68053182410e40278bfe343a011c3291a15006600c80af0052008c01082951872006a011c1fd004613742f883008033069401380190176049c817802282eb07b42704127834a049c0ba8287050a0b820bac021004621bc15e8589110d049e0938021034a2fd2093c18b00460084093888111be162c15e8940824f062c13280b1031608d413284c303fa07ec0118fc500420e5c0fc886f10460aac0f186af02e2330c7328e85198a00c414c82bd110e1acc09381af0e5a1ce41a583a10c720c3434c825710d2181403e870302ea124474942658042069443782bb0fc908d60c581fd03f6008c7e2886b034b1654011418b8046008415782b30b12238a014c5890047009c00c80230506062c05d802921d6) (ReplayFast.packedGroup 6 0x106c0cd805d07ed011e0a081cc808b00a4141823b0ae214442d2871d008a011c7ee8f5100ff06f4345806f80d6144c543406b85820b0c4c540478b7a148404a871d0b4a15c41ce8019053e14e41f1834509d212b423a81bb0d9a106c1834045805214442d285bf0cfa08ec38e80451ea206f41ae81b5050602547ee85b30ae20a2c14a8585048e3fec023825b00d639ac7698ddf0a321c02035c03b165a1d2436a806f1bce39dc77280e3009201aa037c0c30a4e14bc8488dd11cde39d47368e7101c6125c4b24047803200f484f82c509f5011628880290b4a16fc33e869b047616cc1458295050616141f7824700fe01146f38ee51dc200cc071820100c23b72022c519008a3b3c6ef80330a1e018476640458a3200ec0618b2d09d614b429585290e7e1d243a5871300c23b5c76d8ed51a2a37840718caf00de0b5c0058047008a076c142407f853e025438e8571073a006401e8055005e05fc1ae82f301fa0d142e2821b01d202ec29f807e848f0a2c11882c3048e17a47698ee51dc208fc5968edd0e820f7c19d4511847615c401480190506114c06885c10a221484341c6830b2d170600c85c08a2300a4145823b08a61b2411883ef00c21a9c5488ecf1da6377c2888ecc8d4f1c7404a850c8d070e7415085390a7917a612382451bcd045e04a871d0032427c0bd81170b831e24154858f0c760fb42f4873c822f00f40da80d90322068408b896a8a7b157c24cc4a1072d0f661758300859f19ac27442c581f20682142c49907b108ee142828b00523db4747823b1f821f640308e8d04260f7c4cb82c716ed08ee01480190506114c4058fe10f2a25f431d81e7a15e14f4281873c81c30ddc5c240c38a2e30a205fce3f050e38ba014cc0d0051022e0ab815f039900a60f3823b209600a471f906901c2022c12b8dc7006a35742d98e45032639041008e42811741a401481e71c5a412c341807d0116070471182971aba157459089db066e2cd2045c02903ce38b48348e4501d238fc825823b1c96096404580bf20d5022e720808b1c8502fe03082cf1849022e28b80c307be02fc3d04029a096079c11d82851d16147c834802904ae375c6ae808b032740140304029a0d2079c14280290382084c6ae8e651d1600ec28f89831d1a3a3c0c98c268117038466a8e8c8053079c825868300320a0c1308259007a0154834807d1aba0b1435b8ac3167a022c3dd809f00510b166ae82851d2e0a0c31d85bf0d760b1430c84931d25079e00c82832096079c6ae86b7167a15a20f3d04b050e0a2c6068c5300320a0c31d81e71aba16f433984ad09d20c020f3c2830c76412c3538287051630346298683073e006413080e7007a01f40398d5d13ce16fc897867f0cfa079c2e0836a8d5715ac81246a78d060e7c807469989460682348cc2b0c661494250468b8032154c29085bd08ea0d12341c68305160a1c6068e2a84a303e4017423b8d06090c11d824f04a2388c6e381c11c951a0e71b8285181a3a1a33dc561005d198e1068f8b0cc508361068bc28cef26144d1832b1315044608890ec8ceb25bc4b6832b12f1118e1aa8462894f0604253446da12611b2339c5530afd0fd61fa89708ccb090c87646638fa628d21facaeb07ea2bc232ec09f068d112e18281fd08960d1c07e81cc8cb30cac4f346578d261a14318445b8c06116a1bcc37916fd194e17581950719193e4ae801b8b1a006a29ac6610ac614d480546479ea225720a8c39902a20d92236caf515de11b45784183830619160bf802e8c8306d4810463d873604cc0e6462d823204840c8461383d603440e6460f84e6060c8208f528c0f1ad427145ff83da04d44ee45e5849a40aa2efc197039903161ce839b018a0022227c44f0bbe386c21e8e068bbf10942138e0c889f113c70f45d59ed230921f1c53903fe16f41f183450c120d922c3c4770b0d174e04c81cc8b97172c2e9814b028e37ca2e9cdc5029236f22e5c8e11b95017e56a85f6800b001402f41a9800a06a22e2c0051251170e00289668a7f001429f41e7800a079a2dac0051e99164e002864e830b00140c24581800a2f5a2bdc00514ed158600287c68a7700142e944e9800a172a268c0051671133e002857a899b00147b344cb800a2a8a259c005180d12b600285d48957001485543f7800a0fda081c00502050f8600283e088eb0014827441d800a270220dc0050fa910560028fba872f00141cb4403800a3d621ffc0051ec90fce0028f7c81ef001407b4365800a1a620e6c00503990b7e0ea83670ec63f6a100c3df00961dac1ff41cb800a07e4333866b0afa3eec1a241c7869a0b8c31641c180aa09547ff41b986ea2d2a064c4ff09ee1582062cb5304162cc2034c9e308ce11d44fa4043804a09fa002c005019100e618682de8023160452440058022001401c84cb099e17c42444005899a132c0348005037228a40e581c703820804021860f16220e7c69140438022072c0e384cb099e06e40e0836500860314278833716210d960348005099613343774201802217c401c40c580d200144dc40698022313c0348d3d007200443378c4f00d2347c2ca80050d06070421f8c3b0b26132c2668867095612e451d8a1d06ca28c2034c429084a00e42c48595002219bc00282010d06132c0e084cd1a2630c469c859310ce0fcc55d4039800a))) (q (ReplayFast.packedGroup 6 0x95c10d80ff0ab618a416383050ca60fb207fc63b0abe3f84503852301fd0de60ed8479038a01f40f58f4f150a02241b0c2570a721342192c1210889079e04481db03d615642de903703d601f41f381e70ac23fc42008641008215e41e6420d8a422a9c860866d0cd215ea0edc0890a420834159802905060c941ce80d11016165c336866f0cd2132c284836104aa076a1b0c029011214841068283064a202c2cb866d073a19a426582b306c212840bb4361841a022401482830a42157c860866d0cd2079c2bd40ff81fe0c121a7c68f0d0218c2192c20d1ab90c5e26d804d02050b1e2ad86230aaa0e5c2da838d0587193432884d8855f14dc230423987320d941f982c2841b43ac05782830112157431d85590aa600a4370820d092216f42c4838d1ff60e64157857f058e197a106c0af0dc20a0c044855d0c7615642a985b3005216f42c4838d1ff60e64157857f058e13a429d83ff0cbe18242788363062e264c11c820d1e750abe014836300420abc46f88e711b620b43508340811302241a742c99d62185477f408981120de20ebc5c30ad50226141802906c2075c205863b0b7e1acc1928089181a01e403982c900420abc466440b83ae30e4044836100e61adc12c83e30be615a21eec5c30b2d0ace01082b307b90f8e7f5862f0c0a08ba1efc09f06a90f7601082af11c50e7e2e186548593027c057802f071a05fc1644379811241a21b0c261069f022482543258cfa0c920ebc0891ab906ae1948d2681c717ec0d5408981c6075c7e0808900d50cee16b836484f715ac317425b80b208b2022c01d0089091e2d2829500420e7435b84a106c9075e2b88089052a00841ce80290506075c1bf866d0b1219a42c790bd1936080400e827b06ca105416b822c83af0a0c014825b01120a5401080950e3a0df407185a503ae00f43d38045048e1b120ebc0e30b4a16fc34d8a7d00521c741be828304b6053c254808906c62cac54c8a97141a2a7c0eb834081c71b24044c26101c616940448f7101aa0cec03d84c10fb2086c0e181bd052a008431690ef0afd0cee07180890fb209847b880591f8225aa18dc43f089d0c4e22784431f910b261748360858f15bc161c64d068902260718589011101160098044838f197c305834481ff071c1644089850600a4161826100f603fc04442c38ae203fc13080e30b4a0a54010839d00520a0c65290bd06a20b1c35b836504b21a44300821922320b0a163c0290506098407f8ca5217a0df47f782c681ff0a0c01480e304c203441898fdd043601e4039807d0b4a08c414a8021015e161459b838d04b614241a68273098216942df867d0cfe1a6c057838d21d60e741b184b30ace0cec57480ff20360c6c71d8a911d690cee17e8a2081131c741be80888637198c1bc4317948224f45da8bb108162eba0eec1dd12a50c1e25b9000858f0c1c16389e7146a2de45a28b83062e2e12183c95512b6268c4cc8985062e2692179c1031f650b5e306860906890b2613f850505e90b0e14a8021069a09d4160c56b06090a2e13d82a4850f15c41a241db8e761a24347807300f2034414a8021073a2f6c074834708e2040c2ee40e3850636d40ed825904360a0c14a802101c60984405856b00520e7410d821901a20a1c7f041db850636d414182610c76096410c821b052a00841ce802901a2202c7f081db050f03a438e83f7038e0c1212dc34f013242f2129c6690cda0d92123c39d06da184a112c1b5038618b40b042138b520fb4390827e8403065485741e7836e072407541778b86165c0ca80e0822f1adc2b584a10c5d038e2d6828a81c312642cb407f84120024256831b0b860d12035c06b0d7901be11684a307060732022c01f098100a60148283008a0b0c0378bdb01c2045c02882a280df00a4022806f01c616943ec8fdd1ea215c403f871c81c70a0c0148045058636d2037c0450052096c0718fdd00de3d42071c04500520a0c16187c4817f06f40da81a0808b00a41418045017e01542d28a0701c23f0407482c0817f011402a80290506079c50380bf01c300f400c80810176079408e8698817f281c01e84c100aa0e7400c828301d23f8438e85c506da14343624045805201142908539017e16f416285bd005216941ce8539003215fc27484ad140e148407082d7016a06d402c8177005d038601485a5140e0a0c83a8306817f011401480190506030c0f38fe11b69011602282470b6602fc6e38e3f1c8a392c01a80e30a2e094c2878e410402018205fc029048e1694022878501c2329c0358287140e16fc1418579016a0fbc030822504fe084c05f8dc31c6a38c401a85170a1d089600c88050e420ba42bf8225005d038616480e114690b261b983711491091e02282471b8e391472582530b6e098454d42478506079c02280291b6a0fbc141880b015e3f847c28435048e3fec16488d116fe2df451a84af1cb10b5e2d280191ee2142438e817b08e90b1600c80d10a1216947e086cd08ea1c72161c0d10b81017604a805d20e9079e00c897d0c7615b40f342c18b4a281c01e84c1073a006438e85c502fe0e0c07e81ff06ba19f42df428b8d1e1a044be863b0ada42bc281862e850b0e7c5434247948e0dc45c0423b89d212b418341db873a076a100c3dd09362fb20edc5250a0e0b3c2cb40c38a4215c4341405d812a) (q (ReplayFast.packedGroup 6 0x4ec7d644b38ae615d420142f581fa0bd207bc0f71a8912c61218dca895f034453a435d8d1e42621adc35b06ba09cc32244a18cd6199c19d4447810e02c404380230d7e42b401e8031088d126e00c819f07ad04060118a7100621cea07ec0fd0201113e3238c9a862b1a4c3428634819f033c22784410629123632484ca88db146461942a7854e1e520c6c18d13e50c8e77f89771cb909a6191826882e705cc28c8c0a88d70fb4277445f873618142e144458d6219c219dc39b067506a62ba81a8834f18140d3432d865a1112199c56b069d0cb61998abf065a2732223c4c114e1109634485dd088d0d662128f2e848b09147b5835888a70ad4549443f86ea2d92210cef91932395a1f8c44707e107461f682a88307060c4e2418b83a2042c25e818a854f43f402a90fb01a20a9a129c6d10a01031e0ca825280bb031c02e41518d6e05420e5c58f039505be34e816e879b0eec284433581220cd2100c02304010b761e68672853b0b7414e441b8bb213ea20ac3bb09f1104e27a84de881f0eec21043a387760e8a122c64d0489102e06a860e826704cc4c043e7879a15fa031c13100c50f36011854c87770eec2a643bd8412102a19cc4c7210105be198816e866b00742c0432982fe104a0d3c1a7081d00c60148030859b2b7453682cd12e50c9617382fe86473da41119090863b0cd451242b5965e0ad45bc431b802a169a061c0c303f20c7218ac42906363c12189c1a709190b1e5a989f906522dfa080c10103990ace2a886b709da162a156c6b70c5d09ee08c816484f30ba41ac424585d60d6a062c0c5153108f61aa845e84670d9c5b8420b950e2c841058b44838f2cd41058b56819f3f241898fd9089d008e2c68022819b1a8444683bc810b2bd456c832b1581008e042802300fa022e20081eb1fe2033406783250c81008e2c490eb004600a4392802308a600a4057808a837f0b9c1d64023838e008c01481be838f157404241bf8d6e16fc20a8c39109105f60e383648117285c57b8af1196a2b62042c02914d6008e1188023010a05f404585390e2206fa115c71103d6106a113c0991b8a08f471041bf841200240f586cd0835064e0df8ae282fb021459541578b4a2a2a04cc233048a090c6e74085804601dc03881eb0462022c113808503822ccc58f8fc101a209e431e40858462022c87e81f9004601dc0388157026605f40c98fc101a2184c04c80852179064e0ab808b03f208c480484fd004613cc044813303d601c403b90fd032618f4080867a832708c4804860d03f20334207417d8046055c0998231011643f40fc807700e207ac0be8fc101a2184c04c83f282fb08c4045802303d601c403b90fd02ae04cc0b281f9201213cc27e808901f219ea0abc231011608ac53e802300e2064c1138029045a0cbc0be854102ae0ce423642278462022c11590fd004601dc03886b7022a15440e08b1f0e223f0430984cf0aea09e20bec23121fa008c03b8071045a089c27e8fc104f2184a045cfdd00524112011c589005200c4045817d004643ac22982310a423f3c2498314814f026c053802e804705f401185390462022c7eb402382fa008c118808b15622ccc29082d7215a00f4246417d8116114c53e802915ea2bdc5788ad908d602bc50b408b8462008c13d85510aae181435b839b0b76170c0be83e7015e0c8c159808b079905f635b86050736170c2dd8ab108f612b469486c4801b05f4006427b855a1adc2df85a1004618141cd85c307ce0c8c13d42ad8d6e16fc2d080230c0a0e6c2e18231156209ea011c02300522b62011c58921d60b1c05780290666008c21f82ad1fba124c23644978a723f5a156c2b504620ab223ccddb048a38ea156c2ad157211ac507443f858e00a443b4023858e02bc01481bf00450b1e11882c71fba1782163c6b703f2171c7e085a510163fe47a1843f058d11b611886371f9e3dca199c333064e272a011c02913a62c4c56280230412082c7ee8ab4822700a4576811315e111865768af108e62bd21cfc1d10b0d06fe8248b1482f7046c091802e801b06fc006817b073d114e014846521ca21da1ccc121023200ba19cc46508d90cbe1978ae7064e2b22042c39901090cd619a8ae70666275a19ac33506722732222ca69137e0ca453344158b3e1684355440b80121052162c4b11619060e20589e7066a27f2045c5bd0a423f7429c82c4810b02140c1808a800f1adc3b780070a4a18ba023c41d008d110e171901884571694115443f89420542211c4f309fe17da20dc6131fed102e19c833317050fce1b6802f01ee05921e6c39b068a0b5c256813a875315d41b24379952a2a4c2338a9884f3026413f827d02fe16942604247848e27f432c89de848f44bc194833716ad076e07481da83cf15841d440298052091a061c2d70641022616b901880d7124413c831c805301ac1418029018602240f385530b76281c1d4839d0b7a15342bf82cb895a13a418242c784fe2c9429c85d680d7030c03542478186114a0f3c0c320d103fe29083dc8187079c07f82830596022401480d10a42202c40e82a91fc23f3c0a7824701850ace2a88151072e0e320f3c0ff2095076e07380f7068d03fe0ed807d01fe01040f382b3023210cc7f840ff83ce0acc0ed81eb00fa0224014828302ce19047a7842308f20714097813106f2) (ReplayFast.packedGroup 6 0x1c4223807901ce03a40e480f70c2207cc04682811b22338c01d8883005209141a141c980e2111c03980790046027c0e2833d03b6136c32b80d30915071607480e7009a112a069c60308c50086038844701fa156c039807901a603a40e286290c3e0084012802b062e08f41f4802b01a617ac1f8402180e2111c010865c838b0724038844701fa1554106807900e603a4157802f004302c4010802903890abe5de8f6f069d0836038844701a601cc0748025062e03f403c855b0056400c3478471084903f604f802309ba0af4038844700f203f4157849081fb0c5400780b100461374038844700f201cc01780e701d2076c07e820d05fd0c5601184dd00e2111c03c82bd09e20abe1aa8023154e01c424982ae80bf148c02f42bd8162008c81785151842102215cc095068d0ade04380988107111c0388082856b148429e41eb806207aa02ec29f00b90a9e01986ce84f707ec1b6827f04fa064429f40df868a123421a40c5818a273a028c05101bd082e523895b05a628d20f5c23312b9071e31f8338838b21bc15e835a818b031457a4169884e10ba064c40b005d0316560859d15b1027625682b706c9022e014807100463e3a03ec0290a4d01c60f58023011601c434281c5001e138c04e816900fa03242b281f30cae05942918abd017a3edc1bc800907360e74062820b056a119c20f8b51064e33fa04ec1eb011601c434284e3001e05a403e8315137600241cd839d018a071c239845280ef04bc13d407183d605a403882b901a201dc045829500420fcc26682b903d605a403880d100ee022c14a802107e6009404e807d20ba0a9c3e182730869027614a80210139133604984cc857305a403e82b8896b00a45764169811602c404c81eb02d2100425a408b8162022a194c2e90651022e011808b00fa12c21b0c4170609093e2a48f6882ef0d84130408b804612c4200808b04c2095c311862b0aaa156c104800902ed022e04580230aca2cac12740e38052038a25cc513097212dc5114527a14a2c0a071caed15822b6457a8a1701c62bda289cb15097a287a25ac09f01560db215cc0230571083e85f84b483bb083c0ee4511841e14440ec89908a23083c0ee89ec889b00a4226450f842e42220eec1e103b9041e2a6802f020e02ea044c0890455104e1de822e811301fc04443bb836a070c3168164871f14641c7854a820f128c083421383f6084a1acc1f906b107461dd81d0872b0eec209425183fa0942143c1fb050d0d6e2a68023110d05de0118176862f00ac18b406f83f201ba109c2130eb901fe0fe807e86730e5419c42eb85d60d6a25acb15161a12d450f450d8e7a42ba284c04306c9141e0a4814b1b7d11be10b8a2e827713fc304813a88834284110868f06250dde33f8376886f270c4e386170c323ca2164c2c91df910a616b846e8393072434b8754884f10a422084271c1d10be2148f1f085e384a214ce151e4210a479342a184320a820cec219086d06660ce8199083914064d28b8505a62f3a279c0171b810f2e136849887630ec4441823c81af035c3aa436f9eda0dba178c2f101b203741e5436f86de01842798c9c89af199c335857a8933064415142a1854210da21fc36f14550c6605b802e853b0a7418c442b8ea223521c2c1fb04360a8424c4373814202cc0174163814202cc0b143598cce19ac2f6835882c7079408e816286df3db403083a30f820a8a19fc209001108ce0c88f5280230044119843f067e0dbc00840db97022f3c1ba8a4681af035c06d41a38cfe068a1acc3bd09ad09160f98d91085635fa0a6c0190b220e1433840ad815a0532119c233170902b60568245087a0dca122c0ad06b23c2a082cc3d020a09120a6c993029a3c3420f8f3086ef1a1c347869302f90dce2138f008227163408940438aea0d5c021859286e3007485e419383260dc45cd837714790dc61b9837114c5127e014849e86572ab41958aa8889f047c280422b85ae402a090ca87153a2a0c54f8a0d01c62a4a089c2570226008c2278119024208ac4ae444f84ae044c0118641089d140605980a106da3ee227dc0970ba513e627482d0896707cc548808c88b302d4051836c82ab05541b5c56120e9044e12b811286172b041b58af512f62b62089c1130d76008c2c684b309c1060e01484a482271634089825f0052060c011844f03860c2c1968d3514d50ade1ab8458844f0e7432741138b1a060c2dd855d00461534089862302a20a2c4ae4183844e095c0c1427580521c92113c22704be34d4014858d14d5089e2c680290b7a16ec0118971044e1f6455782b704ae29aa113c5210a9a303438e908904ea0fd411344efa21e0ea421a422784ae089c0338a0a863f33e44e8427584ea0cec16b8357063d13ae7588a911c710b56180911b061108ae2d2841a831b3f3c29a406980d2063204cc4b10046153427582d509d6008c2a68099103a2b1c0da822b1ea62572275c09909d600c453e44eb81321aec01185211f9e138c259c1b5089d12c60148dac865f0cbc53744799bb2051c6fe44598aea1952179c45905e50b562bc8690856707ec25940998132093e0148a6a81330264595422b8ae20aca04cc1130052026429c8f9b05aa08ac1774113822600a453584790962093c23c4099844e026467844df89960d12268c5390cf112ce259856a8983)))) (q (q (ReplayFast.packedGroup 6 0x1f439d409f815601c42238021015a02ac148809f001e18cc03890a31fde091c0e440ab81560a447cc85710522008404c84af01d606c406882db0a8e086c14385cd0e39034614880ab05b60dfc38e40ab852215c42c781ca804303a40f78c0d01a20e7403881fb1f2a3e1401082b90d721c74055817f039a0f7c24740e981d216540748c0d01a201c401882a90b1e04e425840e981d215c414881cb8a2a098425840e9981a0e7406881fb0e3a025407441b786a20c0209cc39d0ae20e1424940e980e2111c0748469068e073409c848a83232b5c13040ad8a4a1d9c292857103f602b42f68344815b19ac33383bd015a01c400781c4815b06443358667015a15c40fd8595221e132c28180dc832314943b3418d8aca05f64b08aa6815b149414882db0be240bc03882010cd6199c88785250ae207ec167817d0396124405641558162008c0aa41758462111a0aac02914e5047601482cc820f2dfc1fc8b80818b031472d85171c99031628c851f1df90226184806787321d7a00dc5ab07d614dc2a1900307de006c12c895c803716ac80183ef003616ac03383ea80d7153c12f40678a8614dc12c40518b6a0262026c0230a9a00342de85bb0aba01ac026801d002a009406b82dd0462014429d8faf00ce1a1c50c4067846201ac02680510af2157429085bb0b7a0034011854d02fa1222028c0230a9a009400a85bb01ae16242c6868d03e6420c014802307ea019c63b810720550136026858d00d6157400680230af2124c244813518fa0142026c5790b1a01ac2ae85530a4216ec2de800d00461534249848903ca04d40f8804d0472004c00f807504fe08cc0448197001206440bb4089a16a124a028c58d009b008c2a685530a420d14035855d0b7616f4006805120ea01341654051804615341a28493023a013429d84ad00a101ae2ae85bd09c20224062800d0362073c81c85bb0a8a163416e860908ea01aa062c58d06c6022429080230a9a15e416b85bd02ea0034232855d00520312044c521004615342a985bd09c206dc2e183450a0a14842de84e10366008c2a68429001a16ec2a98239039e40e42ae85450b1a01ae23280290615019e2c680290a4216ec2de80230a9a0554035818d0aa2117c0448066831b01ac0aa8ebd005214840c6831c80d705546c385bb0b7a00340118ac303a201ac25682dc80d728bc540806a83a3085c24f4191945e01fc7b441559d7a00a42dd82091586129410485530b762b0c0c88ebd1b0e14842de800d0046089c0e8822b03fe08941e68f7102aa13e2115c2a5220a13e414341d1805219d46c3852103a20aec55f822b1cfa0c3414b8ead1d3e12b41434227804600a42dd8ac30aa6089c81d81d11d3e0a5c73e822b98fa08ba113c5bb051607fc112871d1ee1082675e80290b760034011854d065e25743118151044d019e22380671bdd064675e802903220824196820903223af401485bb00460cbc4ae802d044f092414542099b0e08242de85c303223af401485210b76008c2a68ac30aa60d1425284e9095a047c182420983223af4014800d0c4602120c8c521004615340c8857905ad064675e80291b0e14842de85c30322008c2a685390aa2154c115831c8323361c2de85c3207214842dd800d004615341a28089095a3da4245410183860c8412d40f78d6e0f8a004c00901ee089a004c0f701620024104839d0201058e007825681ef08c425940e78082049407384f280bf18a402f40e7801e03a407380f7067e0712083c5ef058a2c5207fc96b00aa071206ec52501fa135a051c5212182028c2af40c380e215340b1402d83ca00b408f816500e2153422c402d83ca01c42a6802d0489014605a8106805b00b402880dd017201c465c402d80a201c42a685a3018600b2051c62b0c4603fa028c37d023e070c24280b500a20ca40c84051823e028c03880510c81091622c84aa8187188c0a840ad84ba026204ec575079e0e5c26a809d0185021e038895c801b163400685bb0b7a091416e84e90a7602b2006c58d0019020e0da81c302c9003601182450af209342de85bb0a9a003423d84e9141100360118099048a15e412685890b7a16ec32d86870636021c01e909f010600340f2841c849b16f429080230a9a0ffc26584ed0ac5092658f837109a109161ce8023047b163424f40ad815a12d2102c51d006609241024237801e2b32106c29106dd056e01e808282ab056c0aa41fd8a3209340ebc04b054d0556038815483a30cac226410182022572024c049046e0a9a0e4c5671115071612c8446830f3d4c65c414185aa0c0417483570749040e17981cc81fb1acc29186670aee16ec16784de811b028c1c1407d8432086c175834480e7008c03e810b011501a612a9088808f01ec0c8402b8aee160c214402180e2111c075400f81fa023430f8629015e03a40738071088e0af403c802101ee126c1d88069001d008607e808d0bd617c405780e901ce01c4223804d0042040c20c80b10cba061c00c402180e2111c02680fd011a189430f8555004200ac0eb402180e2111c07e855500420234314845b038a01c4223804d01ce03f42ad8255011a17ac0e885f101d20084039807900461bfc17f8141008e158401785b1080602c41a98772838b01c422381fd0cb902360578021197601c422380fd057a023404f81c4811b) (q (ReplayFast.packedGroup 6 0x2bc009801f0e7a4284606859503d500160ee83f4800700140d280030016023c29185370c52157c02683d08017002c10e4003801a0c0c14c8065000637c4548400d85560bdc00680050349003617083030016087414c8057001a0c3c18886f50eda08ec13289e908a2006c620400d82b6057488c849b01ce026c0e540058076003400283030872042423281670b9627ca01dc03b001a0bda01dc005060610e40a381f0801b0a640068005060610e408782e0801b00f4007803b00ae02040028109046e11941f485ff04aa32ec84484c3001a254201dc00b000a0c0c21c8c6d03e2052467b400586061194005808f0076173c18780411f6e016c04980050242025409a84571a2e067c44140058082023c04985cf1f6e029c2a680fb005e00147c4805718310016053854d0082024c44184e3000a19fc4324095811e173c7db800b0992025417d812108ae31b466f8cc902d6355a049c1ed03d2220a02dc08f0b9e3edc053854d01f63ef4020805b012606c40cd888302b20bf405d802f08ca130c052905f032602645fd8c60817731f41418c990531016e04785cf1f6e029c2a680fb0082002c048802f00b60872049c08f0b9e3edc053854d1f7a0104232800b01e606ec0498197030202ec44182831f12015c6368d6308622e32079c08f0b9e3edc053854d0082119400584c3010e040c08e813d08ae0d5409c819518da358c3be819f199210c468b82891601029e07d804100e2220c24d81970336029c219813d010d00ee18780f30076052c15540f381e6081c01d814302e9081e17b800f05c105d617b800b0ebe015c10e40678a9a019a01dc299007605d413241f1898e130c62c8b1c82eb131c261841f08fa1314263877b0f021db43a286f1080903ce14c80f30076081c132817503e1081e28b84c70986050c1da87450f0211f423f841f0c323402079c08f040e305c20f8bff163a1cfc3b680f305f63012103c517098e130c01a8207076e1d143c0847d0296179462d4207883e0992005c207099213142638303034a0afc14784310016139c27283d30f460e9a005c4c9098a131c1fe8235077e002c1ea40e38876148c55380e30689081e181823905ee00d4103423984721b0439f82448473023c11c8a89047909161818b2d0531081e103874f0d821d6439f84c9098a0ed427383d3051d08f61588b4105c108ee216840681e71724079840c81c715bc07142398992131c1e242358992131c3ab874b0e9a1cfc1d583be845b120425f408f846a08b414d828f06060afc047843d0e961cfc58e8298845b00a46068291099213141f78af91ff61c72103c4c9098e2d32086c037021a081a061c11f07b604c40614223805e104425342138bea17b420741fb8926026206ec66f003203720c3c031030d07de0b88348839b04242ff400980120bd204ec0090139028e00480a281bb002406e419980120662081c0090205070600484fa81fb002407e41ad80120ad206fc00901bd05de00481768087002402141a9801208ea0c2c0090565059600483f281c30024070406f801201ba0a7c0090b6904ce0048592824300242b0411d80121dc207bc00907c1038e0048402819f00241b2408780120732002c009032e05ec0cd8004805b0a4403880951b6202540168071010e427c06785f70c3a059c23280e2819f01c404a8087213e00b44c684350846148c13080cf069a148c0388c7d1656059c232842301ee08b40d681f7091103de5408120819f01c404a909f04c2059c2328c7d05fe0b8c1168a370241021e016898d086a025405a827b06fa0ba417f402d801202540fd85f3010e079422c802d023e084c0b281a904fd021e0438071012a41e484f81670c4e188400480cf0ae60ea2067c0090be617ac04a81fb04fa15ac1f681850a12053c17f40878cc2033c10f8223010d033e0678fe501ee198408e83090d6e01c42a6861d0be60eb403f411d8012181407b86b71fca1874038854d05f618bc2e1847a81ef01c407b40cf80e2033c07bcc9b151a32e2067c00900623f9417c860508861984038854d0d6e0ab42ab8feb072e0e34099866100e2047c0f288151fca105c30280f71982033c08e40f780aa070407b8cb8845f141c1e440518012014200ac015004a0672113c015044d08ae10d8258844f00941e542098012059c03d83f284030e242f88308833b067420d40479982085c3478257055204dc02341b9897606e20fbc1ed1e9d07ce00485210c4a187c2aa85c30a060f720f8c41f205507be0188db51fc2027a0b0c07502c1079e10c849883bb008c53941db80ea01ec017412589e604920e8c539098104ee0fc83ad0b4a04ec0ab41cf80520bbc53540018a5a1c2c23687a100020f0a0e5c00903b5010e33e80428393002419a419580120fda0c1c17f04f1055628884d303b9008601180208177010405d819b0012177a09cc3d7076103ae1ce838481d300241b540d18012079a021c6890085031e1348a2e815b149425040ab83ee098204fc09f004600a40588f90813f08f4474407d80ca113a03cc04d0b7d008603c8021078d01e60558291013e0b6c03c8021015a003c319910f00e215c40fd807d09e20ddc063407d801e18cc0ca866d0cd215c403881fb0676400c0aa81831d7501e60558071088e0a4404f82db015a14340558c0d0e3a192403c857103f6) (ReplayFast.packedGroup 6 0x8c401880290b6600ac2df86b300a201e4164850a80f7118477c40798a4a09c2028c1431c9a38140288ef701e2044425c8efa80a3173c2ed8304800f00cc7588029031201440038143023e381472680c500f2021c0868ef701de176c7544079801a00cc7588051000e047c0f280791c0a050c0188ac30046002c0c4805703f200a41308e4d018a01ec043810d09463bdc07681db08aa3ecc164811d01aa1132028cdb5004300840f7403380a23a64019800d00ae393475882551bd2025c37a874b0a7201340fc80291df602fc28a8eef0e62125465c80af0146023442e820e817f003402680310afa06b2028cc0d0067003402b8e4d1d6209546f480970a7201340fc80310052085c02880330a4215c407084a4812f081402ec00f1dfd00ce0188f53038606d40288057001a09546f480971dce020472680331d62013411886fd0df61b4c3d586ed1df2017c77f803f017e010411980fb1dee034476785e71df5014602b800d04aa020401880511ea606d40e18641130203a2028c057001a095410c81f9019e015c0068255010201340fc803100ba10d40b384f500a20642067c27307320b4402f8166818f05940208166812f0fbc0308057801a00c406780d3054a0aa40da81c301b2025c01cd089052a058c2a68e4d1cf208c4758825719763b9c60987050e321c6c37a80571c0a010406384db1d5200e477b40d3801a033c0b1800d009a32e2067c2590019031e07c825103821262061c1df03c625d205fcde9028a381204ac539012902ee24380270776103a00cc5f10bea00641ac81c50321028610d9088801f0064026800f0142155421140a1812a17ac071400f8a9a003c2004019809a03742ca866f003207ca041c0710a9a030c08f81e500ea020c0508208816b0a8412b40ad86f60f62054c4ff0d620e240a6409ba26a0d82024c24b0066294c02481730dea0cc4120408b85460d74152407f979a0cdc5c0403f807e026a009c013088101e6098816080e7004c0f340578052199201fc081011500ee0408072803b057400e803b007d007600e8057006202b202fc62900f2037421140578522007600e803f807e0574092401d82ba1d7c005815d0152015400e81c5009a017a00ec05500ae00742a6803f02ba02d4249848b01a6041403f8300816b046c00e854d03d2065c07b40ad82ba44646528045214502a600684470b1a01c421540a78102027a00dc1530035027657b8af103722b6204dc02919da2752028c62b00a2188c277408180620202000c449000101e6291807881330f241178478812b148403c409393462f341698b8281232b2c879408f8b1a0032046c4fd09ea01e203fc417145e32a203cc563009a157a028c2c3029d010e0b8805b0e5a0d2a006c1cf004612c2003c58d04ea0034011854d000e13fc28284f7022d001e011854d000e0036026800d00a20e1c3df8043088e044c29c80230a9a0c940544051801a013403c400d809a111c08985390046153400682b70c4601442ab804d088e044c011854d00fe0eb4173813a80ff0134011800d12ba013422381130a72155c35b807f009a008c00682b70c4615340a886b7099e111c089853902023d4c2ba8434801b02340268447022614e404785bb01220884049826d01660032049c6b70c0a155c29c804d1ea601fc08040918c0a013404881d0811b155c02684470226008c2a681b3011a023c10881bf0123155c35b853900fd023e2ab86b70086013422381130a72008c2a6822902ae1344137838703520d12046c04d088e044c29c80230a9a0adc311808d00a308a40ab84d10bae01440a89096811b013401182b703d206cc22381130422122c17385570d6e14e402680230a9a0eb423d84cf09aa15d421f824e8087013422381130086125a03cc0290639010e0268447022614e435b811b02460ebc03c822902ae13442eb818500860e041c381330601010e0288043036d01e6091804d088e044c29c811b0d6e155c011854d0c0a02e415b808f0b4a01e411980cf04ee0274063808c811f013401180b912b9023681c848a810300847f040798442069a015c6bb00f1002e01580810716047c17f81e5001617d42f6802b015e15344d980bf08ba3f1c004846b0afa02b2043c0f102190206223800b0b2a415c3728098805702440478081001619bc333866b0b2a02bc04389b3030e1534026802b0125021e00585950122023c04080af0a9a066c0cb8041010e023404a4091811e002c292866f015e15340de81b5038602fc048857d023610a407b8176811f002c33780af0a9a023c06a80d902f602fa047c08100161494057854d011e3d4a04ac6670cd6153404980fd030d024e12c826100aa104a047c5ed07d9020600585250cd61654057854d181a1c742b88dbb0ba20a1c06f822a8007000c3ce406f800643e202dc003035d0166001879e80a70574130400b8b2a02bc00585891971002e005838b0e7a068c8378179015e15341848301093a046c091864305523d4c2228671043608640a086b302f613dc65290c6807706643af401b80a61d7a006c29f00dd002e005838b20ae003408d811f0602190c2ca8447088a07ea006c38b0611002e1c580af0a9a002c0de81b5016a0684048838b02f6068c02c831280170e2c00580410611002e057854d0016128c046838b010e066c184400b8716))) (q (q (ReplayFast.packedGroup 6 0xb8c045400d9702002e2a6809f085636d400b81df05a6003c006800b00322f3c351863f003e1cb4394872b0db21cd43dc80330046098c137802500560072012cba70182002c0ef83910a9a011c5aa88dd005a0244523807d01c9008e5d380c103be0e4483680251b42237402c80910b3203947a980650449007e00b82d300322f3c351800f001a36d4215809f0a9a007c0198ba7004616642d485ad006241b40128da111ba01bc199878f159611941f28bc6804b0dbc8368b551b4223742fe80248047153404f842b1b6a005c169801f0066003c006800b00322f3c31f80230d4600c48368f531b42237411283bb012201942438ad1178e12dc093403184c640f40184033a11216bc050850f1eda086400a8da111ba09bc14683990ad60c22011c0c11fc616bc5d3401f802e003c00682d300322f3c31f800b013e00cc1a582631eda2e9c060809f0856005c007800d05a6002c00c8bcf0c7e00cc1a5826320da3db41b790d705b2077c35183a10e7236d41c8805b006a007c00e8bbb017a008c17f85ff070e2f1c87981b9041500d602d834b0252098c8368b548067005c169800f001a36d40b880318172291a016c1710c7e40f4021872d025a1ba45dd8c6f031e07345e3402b9b4201fc7f780299566136200fc01705a610ac04f812b025a00740238b5480170da41b38bcf0016291a007c01705a636d4215809f0a9a003c14e801f01b5005e6da809f134200ac3568adf0416005c4c4829d0c3626944ce8375068100662ca8db4802f005c6da842b013e00a44d2838900320c04184873d01f201040ce402995be082c4d086ad002e0074010c18b15a1007e0598020802f10ac6da809f016e02e4052820b0052005c00f80750169005e6da8029051a027c21580470a9a0e6400b83090cee080401640298a9a027c2158db5005e2624023836f1eda018c1cc80170cee080404889a513e22b2c4cf40178a9a027c2158db5005e26241b38047130a00ac4d088910e6e1ce439a87230dd21ca41e0801705b242147bf81f71336267431c8222802f027c2158db5002e00a44d2402f816e0082015c1e303aa267c570895a804b02f45dd4023905e024c02081091b6a10ac04f854d0042008c00681df05a62d5446e802504160b7c2ca8bcf005312f456840258212002c08f8bcf003a05bc56840238a9a027c2158db50082008404989850cee2624011895b0016047c4d2801d15a20da423b859c8047153404f842b1b6a01040108989012617ec41781d506ce1aa439b87350dc6008c0ce8119003a2b44094839e8047166434085ad00de26941c4841502990086135837b030601cc064401787120c0417f862d0425003e6da82d3013e003c30d8bc0801f36d41bd8adf04160b4c04f8db5085609ac0ef854d0816003c1af817f00e60c62007c649179e1a8c1a0400d96ca0b4c5b740058b12027c2d2804d14fa00a404f804d1fde003c2c6854d0b0a15e400b84ff022e0014006400f801e027c3908017809a08ac1f3400f8052003c2c68ad915e22bdc56780c30c7e0da41838aec801f027c014858d000b0fbc002400d810a0032000c01b04aa000402690f3013e36d410c800f0ab600840b3848500be2b440b4801701350086000804d1b6a003c100801b04aa027c06590f3003a0264232805f061208541b1837b0a02008451a8b7f13e22d92010c02105a62f1c52389f116dd00864c281ab133d00764f389fb05a6255200bc025002e0894542812f15d2103a007c04d003609540be4001809a43cc00080290462003c00d832300c2095428d801d04622a4421084eb1b9239440a5804b00da146c0078e5c803b01348798231152237243d787490daa00d4020854d0036018472891110286027c10c8db501720294441802f01ea280a00dc09f009a43cc12b8cbb046200045488e511c4a13ac014854d0a8a0a5460987070e8e36d41ca8227003637d40338075008a004c2cc8533058e36840aa8247066611942dc401b80020ecc1dc842100be3972006c09d142d001e05880a68003008404f83ef000201840008007013e095c0348cba800f001c000820d0002006c12c8c25000e41ac09f821f001a1534129401b9dfa0004014823f145637a473c8eb11c9a03140244001813e0a54773800d0a9a00a47268021046200ac0a18063003a3bf406281fd1bd23ac40118e05003644640e484db1df23bdc30c800080473bf4003802900460c4200ece4d004200740158063028608c477380290062075c6f440319c9a00741188295001a15340038029007a095473c82270a62013c1b68203007200dc0ac8e04805700841188e4d052a3b9c0068029005603fc00e8255196239e2015ceb11c9a0a5400380291bd2098404b80238dea1c241488e9903ea3bba010ce4d1d62090c758800705260a14767401d8a3a0172006c0b1000f008c01080230076001c019800d04c23ac477e801d1df218643c640238076001c019800d04c200c401480230056007403d403b800e00cc006826100ae08c4014803b0c22393477e8ee70a5a0e3a01dc04100aa07e4018854320d6327c06b80fb01f21c7c2ea80810ebd001e0148007142e00cc02b80311c0a01440388115007e042c01d898e80e300a47028eb1001a129410b86e702160c7a028c05100e236d2028c033001a3bf47588e4d1c0a0c4437b86c3000e) (ReplayFast.packedGroup 4 0x96402f808880232d940b881d3170a004431f85e3097a0fea00bcad10016153404f842b1b6a00240178b650002024c4c58b7f020e003c0f08013170a18fc2f184b70199004e1c48359012a014c184400fa112006c12c40099b6a10ac0018001013e0a4405586950a4206340ff83a2800336d4005801715be082c0058001003a004c5b2800d0d3e0082000cadf0016004c5b28003168a262c6da809f001a082c0e9817100020dbc7b680bd16ee2dec060859b0b2a2e1434f81c6800310ac6da8001142a004c04f800f0432086c001826f04da0a7c150854d04c215ac03386330582057c17680088003002c4c5820b00262d940078db50856027c12a855b044a02ec2078b7f020e000428289f11eda03ac5c24013813e36d4215854d005d003e2158259001a002c04f908916ee166c4c580c11b6a0e540018b45085615342aa84d90ab600042b580bb004e02b4116801d01522b442328b6516f607645c282e50d3e18fc5be83390c9605b425440039b6a10ac04f854d042e0e540018a8d005201aa001cdb5013e10ac10b82270a9a000c09b801306e5000e001842b008e027a001c20b0016003c5b281710726262c0e9800d01261a94215809f0a1e2ddc2cd80c11b6a00742378b7b025617e4001863f002f16545c2400f9b6a027c215821704d6)) (q (ReplayFast.packedGroup 2 0x4c5bf8107001e27c45c28213012a10da009c09f077600bc5b281ed00ee004c10d8219002e00540ed80c6802f07b434785990b5e2ddc303826701822e140e38b7a8027089c0ed82568023153404f842b1b6a0024017800d0002024c352800b13162b4400b8ae10906082c178806300220e24009822704ae) (ReplayFast.packedGroup 1 0x70002001404740018a9a002c006809f085636d44c58003168a000404986a5001200bc5b280110776020c10581d302e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23949 : (runProg 6 (evenMask 217) (s23949,get4 s23949 0) p23949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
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
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h36 h70 h82 h88 h90 h92 h96 h100 h102 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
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
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23949 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4036,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z886 u26 26),(R Z5038 u106 106),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2083,Z5968,Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R Z7113 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z189 u100 100),Z4298,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1075,(R Z5236 u96 96),Z1075,Z1075⟩,⟨Z2274,(R Z6214 u82 82),Z2274,Z2274⟩,⟨(R u127 Z3250 127),Z7389,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4584 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z5399 u106 106),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u113 Z2532 113),(R Z6471 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3498,(R Z7754 u98 98),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z657 79),Z4809,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1534,(R (R (R Z5714 u36 36) u96 96) u100 100),Z1534,Z1534⟩,⟨(R u118 (R u102 Z2789 102) 118),(R Z6631 u104 104),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4122,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,Z5085,Z960,Z960⟩,⟨Z2139,(R Z6102 u82 82),Z2139,Z2139⟩,⟨Z3100,(R (R Z7176 u82 82) u92 92),Z3100,Z3100⟩⟩,⟨⟨(R u70 Z281 70),Z4356,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1168,(R Z5295 u106 106),Z1168,Z1168⟩,⟨Z2318,Z6250,Z2318,Z2318⟩,⟨(R u63 Z3267 63),Z7480,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4664 u106 106),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1390 u92 92),(R (R (R Z5454 u36 36) u96 96) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6514,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3572,(R Z7822 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4865 u36 36) u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1629,(R (R Z5762 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u127 Z2837 127),Z6670,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3793⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4172,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z980,(R (R (R Z5150 u36 36) u100 100) u106 106),Z980,Z980⟩,⟨Z2155,(R Z6154 u110 110),Z2155,Z2155⟩,⟨(R u63 Z3140 63),(R Z7239 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4494,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1193 24),(R (R Z5342 u36 36) u100 100),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2401,(R Z6302 u92 92),Z2401,Z2401⟩,⟨Z3318,(R (R Z7672 u92 92) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z562,Z4710,Z562,Z562⟩,⟨Z1452,(R Z5587 u96 96),Z1452,Z1452⟩,⟨(R u113 Z2635 113),(R Z6551 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3633⟩,⟨⟨(R u79 Z750 79),Z4924,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1788 u36 36),(R (R Z5780 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2912,(R Z6748 u82 82),Z2912,Z2912⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4248,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z5187,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2240,(R Z6191 u82 82),Z2240,Z2240⟩,⟨Z3200,(R Z7284 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z353,(R Z4540 u96 96),Z353,Z353⟩,⟨(R Z1260 u26 26),(R Z5368 u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6416,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3420,(R Z7709 u101 101),Z3420,Z3420⟩⟩,⟨⟨(R Z612 u92 92),(R Z4773 u96 96),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1499,Z5639,Z1499,Z1499⟩,⟨(R Z2696 u100 100),Z6584,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3686⟩,⟨⟨(R u15 Z767 15),Z4986,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1980,(R Z5848 u106 106),Z1980,Z1980⟩,⟨Z2976,Z6830,Z2976,Z2976⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4048,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,Z5052,Z917,Z917⟩,⟨Z2107,(R Z5990 u98 98),Z2107,Z2107⟩,⟨(R u127 Z3057 127),(R Z7132 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z193 u100 100),Z4304,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1081,(R (R Z5261 u96 96) u106 106),Z1081,Z1081⟩,⟨(R (R Z2289 u100 100) u106 106),(R (R Z6220 u82 82) u110 110),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3254 127),(R Z7429 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z459,Z4626,Z459,Z459⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5404,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u113 Z2536 113),(R Z6476 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3517,(R Z7760 u98 98),Z3517,Z3517⟩⟩,⟨⟨Z671,(R (R Z4839 u36 36) u100 100),Z671,Z671⟩,⟨(R u90 Z1544 90),(R (R Z5734 u96 96) u106 106),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u118 (R u102 Z2793 102) 118),(R (R Z6639 u104 104) u110 110),(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4138,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z965,(R Z5116 u96 96),Z965,Z965⟩,⟨Z2143,Z6110,Z2143,Z2143⟩,⟨Z3111,(R Z7185 u82 82),Z3111,Z3111⟩⟩,⟨⟨(R u70 Z285 70),(R Z4426 u96 96),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R Z1180 u88 88),Z5314,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2345 u101 101) u110 110),(R Z6262 u101 101),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,⟨(R u63 Z3271 63),(R (R Z7590 u98 98) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4678,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1400,(R Z5462 u96 96),Z1400,Z1400⟩,⟨(R u49 Z2595 49),Z6530,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3589,(R Z7831 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z732 15),(R Z4885 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5766 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2847 127),Z6686,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4190,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z984,(R (R Z5156 u36 36) u100 100),Z984,Z984⟩,⟨Z2191,Z6160,Z2191,Z2191⟩,⟨(R u127 Z3154 127),(R (R Z7244 u82 82) u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4510,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1197 24),Z5350,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6315,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3326,(R Z7679 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z581,Z4720,Z581,Z581⟩,⟨Z1470,(R Z5603 u96 96),Z1470,Z1470⟩,⟨(R Z2670 u36 36),(R (R Z6556 u98 98) u110 110),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3641⟩,⟨⟨(R u79 Z754 79),Z4937,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1812 u100 100),(R (R Z5784 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2932 49),(R (R Z6757 u82 82) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3873⟩⟩,⟨⟨⟨Z162,Z4262,Z162,Z162⟩,⟨Z1048,(R Z5197 u96 96),Z1048,Z1048⟩,⟨Z2245,(R (R Z6196 u82 82) u98 98),Z2245,Z2245⟩,⟨(R u118 Z3212 118),(R Z7340 u92 92),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u70 Z390 70),(R Z4552 u96 96),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u90 Z1267 90),(R Z5372 u96 96),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2511 49),(R Z6434 u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3456,(R Z7736 u98 98),Z3456,Z3456⟩⟩,⟨⟨(R Z616 u92 92),Z4782,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1504,(R Z5659 u96 96),Z1504,Z1504⟩,⟨Z2700,Z6591,Z2700,Z2700⟩,Z3694⟩,⟨⟨(R u79 Z788 79),(R (R Z5005 u96 96) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2022,Z5856,Z2022,Z2022⟩,⟨Z2992,(R (R Z6841 u98 98) u104 104),Z2992,Z2992⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4096 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z939,Z5075,Z939,Z939⟩,⟨Z2122,(R Z5999 u101 101),Z2122,Z2122⟩,⟨Z3071,(R Z7153 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4326 u96 96),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u118 (R u70 Z1112 70) 118),(R Z5267 u96 96),(R u118 (R u70 Z1112 70) 118),(R u118 (R u70 Z1112 70) 118)⟩,⟨(R Z2293 u100 100),(R Z6230 u82 82),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u127 Z3258 127),(R Z7437 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4636,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1355,Z5412,Z1355,Z1355⟩,⟨(R u113 Z2540 113),(R Z6494 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3547,(R Z7783 u110 110),Z3547,Z3547⟩⟩,⟨⟨Z694,(R Z4855 u96 96),Z694,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5738 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u118 Z2797 118),(R Z6650 u104 104),(R u118 Z2797 118),(R u118 Z2797 118)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4150 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,Z5133,Z970,Z970⟩,⟨Z2147,(R Z6132 u98 98),Z2147,Z2147⟩,⟨(R Z3120 u92 92),(R Z7193 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z4456,(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨(R u24 Z1185 24),Z5319,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2354,Z6274,Z2354,Z2354⟩,⟨(R u127 Z3291 127),(R (R (R Z7645 u92 92) u98 98) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4686,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1404,(R (R Z5469 u36 36) u100 100),Z1404,Z1404⟩,⟨(R u49 Z2610 49),(R (R Z6539 u98 98) u101 101),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3602,(R Z7839 u110 110),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z742 79),Z4898,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z5770 u36 36) u100 100) u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2855,(R Z6692 u110 110),Z2855,Z2855⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4206,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z988 24),(R Z5174 u106 106),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2217,(R Z6172 u82 82),Z2217,Z2217⟩,⟨(R u127 Z3165 127),(R (R Z7258 u82 82) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4524 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1201 24),(R Z5356 u106 106),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6334 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3355,(R Z7692 u98 98),Z3355,Z3355⟩⟩,⟨⟨Z590,Z4735,Z590,Z590⟩,⟨Z1482,(R (R Z5611 u36 36) u100 100),Z1482,Z1482⟩,⟨Z2678,(R Z6566 u98 98),Z2678,Z2678⟩,Z3649⟩,⟨⟨(R u15 Z759 15),(R Z4945 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,(R Z5818 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2947 113),Z6768,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3879⟩⟩,⟨⟨⟨Z172,(R Z4272 u96 96),Z172,Z172⟩,⟨Z1058,Z5205,Z1058,Z1058⟩,⟨Z2252,(R (R Z6202 u82 82) u101 101),Z2252,Z2252⟩,⟨(R Z3226 u110 110),Z7347,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1277,(R (R Z5378 u36 36) u100 100),Z1277,Z1277⟩,⟨(R u49 Z2524 49),(R Z6450 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R (R Z7743 u98 98) u101 101),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4789 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1514,(R (R Z5671 u36 36) u100 100),Z1514,Z1514⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6607 u101 101),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3703⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5013 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2028 u104 104),Z5863,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u90 Z3004 90),(R Z6866 u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩,(R Z4006 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4108,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z949,Z5080,Z949,Z949⟩,⟨(R Z2134 u106 106),Z6008,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3091,(R Z7159 u110 110),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z237 65),Z4340,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1135 24),(R (R Z5273 u36 36) u100 100),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2303,Z6242,Z2303,Z2303⟩,⟨(R u127 Z3263 127),(R (R Z7446 u98 98) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4650 u106 106),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1381,Z5416,Z1381,Z1381⟩,⟨(R u49 Z2545 49),Z6500,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3557,(R (R Z7804 u101 101) u110 110),Z3557,Z3557⟩⟩,⟨⟨Z703,(R (R (R Z4861 u36 36) u100 100) u106 106),Z703,Z703⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5747 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2806,(R Z6658 u110 110),Z2806,Z2806⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4164 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z974,(R (R Z5141 u96 96) u106 106),Z974,Z974⟩,⟨Z2151,Z6146,Z2151,Z2151⟩,⟨Z3124,(R (R (R Z7231 u82 82) u92 92) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),(R (R Z4474 u36 36) u100 100),(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨(R u24 Z1189 24),Z5325,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2361,Z6282,Z2361,Z2361⟩,⟨(R u127 Z3296 127),(R Z7655 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4696,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1414,(R Z5490 u106 106),Z1414,Z1414⟩,⟨(R u113 Z2624 113),(R (R Z6544 u98 98) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3618⟩,⟨⟨(R u79 Z746 79),(R Z4914 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1737 u38 38),(R (R Z5775 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2880 u54 54),Z6706,(R Z2880 u54 54),(R Z2880 u54 54)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4234,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5179,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2231,(R (R Z6186 u82 82) u92 92),Z2231,Z2231⟩,⟨Z3184,(R (R (R Z7274 u82 82) u104 104) u110 110),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z343 79),(R Z4530 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1235,(R (R (R Z5363 u36 36) u96 96) u100 100),Z1235,Z1235⟩,⟨Z2478,(R Z6402 u92 92),Z2478,Z2478⟩,⟨Z3397,Z7700,Z3397,Z3397⟩⟩,⟨⟨Z602,Z4752,Z602,Z602⟩,⟨Z1494,(R Z5633 u106 106),Z1494,Z1494⟩,⟨Z2686,(R Z6572 u101 101),Z2686,Z2686⟩,Z3665⟩,⟨⟨(R u15 Z763 15),Z4953,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1896 u38 38),(R Z5843 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2956 113),(R (R Z6822 u92 92) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3885⟩⟩,⟨⟨⟨Z179,(R Z4288 u106 106),Z179,Z179⟩,⟨Z1070,(R (R Z5212 u36 36) u100 100),Z1070,Z1070⟩,⟨Z2261,(R (R Z6207 u82 82) u104 104),Z2261,Z2261⟩,⟨(R u63 Z3242 63),(R (R Z7355 u98 98) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4574 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1321 90),Z5392,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u113 Z2528 113),(R Z6460 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3491,(R (R Z7749 u98 98) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z646 79),Z4797,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1526 u26 26),(R (R (R (R Z5710 u36 36) u96 96) u100 100) u106 106),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u118 (R u102 Z2782 102) 118),(R Z6618 u101 101),(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5017 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2050,Z5942,Z2050,Z2050⟩,⟨(R u63 Z3024 63),Z7063,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4038,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,Z5042,Z887,Z887⟩,⟨Z2084,Z5970,Z2084,Z2084⟩,⟨(R u127 Z3050 127),(R Z7117 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z190 u100 100),Z4299,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1076,(R (R Z5237 u36 36) u100 100),Z1076,Z1076⟩,⟨Z2275,(R Z6216 u82 82),Z2275,Z2275⟩,⟨(R u127 Z3251 127),Z7391,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4586 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5400 u106 106),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u113 Z2533 113),(R Z6472 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3500,(R (R Z7755 u98 98) u110 110),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z658 79),Z4810,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1535,(R (R (R Z5715 u36 36) u96 96) u100 100),Z1535,Z1535⟩,⟨(R u118 Z2790 118),(R Z6632 u104 104),(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4126,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,Z5087,Z961,Z961⟩,⟨Z2140,(R Z6104 u82 82),Z2140,Z2140⟩,⟨Z3105,(R Z7177 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z4360,(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨(R Z1176 u88 88),(R Z5296 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2342 u101 101) u110 110),(R Z6254 u98 98),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,⟨(R u63 Z3268 63),(R Z7573 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4668 u106 106),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1392 u92 92),(R (R Z5457 u96 96) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2569 113),Z6516,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3575,(R Z7824 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4866 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1659,(R (R Z5763 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u127 Z2840 127),Z6672,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3794⟩⟩,⟨⟨⟨Z88,Z4176,Z88,Z88⟩,⟨(R u24 Z981 24),(R (R Z5152 u36 36) u100 100),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2156,(R Z6156 u110 110),Z2156,Z2156⟩,⟨(R u127 Z3151 127),(R (R Z7240 u82 82) u101 101),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4496,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u24 Z1194 24),(R Z5345 u106 106),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6306,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3320,(R Z7673 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z565,Z4712,Z565,Z565⟩,⟨Z1464,(R Z5591 u106 106),Z1464,Z1464⟩,⟨(R u113 Z2636 113),(R Z6552 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3635⟩,⟨⟨(R u79 Z751 79),(R Z4926 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1789 u36 36),(R (R Z5781 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2920 49),(R Z6749 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3864⟩⟩,⟨⟨⟨Z139,Z4250,Z139,Z139⟩,⟨Z1023,Z5189,Z1023,Z1023⟩,⟨Z2241,(R Z6192 u82 82),Z2241,Z2241⟩,⟨(R Z3201 u54 54),(R Z7286 u82 82),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4542 u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1262 90),(R Z5369 u96 96),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2505 u104 104),(R Z6422 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3434,(R Z7713 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z613,(R (R Z4774 u36 36) u100 100),Z613,Z613⟩,⟨Z1500,Z5648,Z1500,Z1500⟩,⟨(R Z2697 u100 100),(R Z6587 u110 110),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3689⟩,⟨⟨(R u15 Z768 15),Z4987,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1989,(R Z5849 u106 106),Z1989,Z1989⟩,⟨Z2977,Z6834,Z2977,Z2977⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4080 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z922,(R Z5062 u96 96),Z922,Z922⟩,⟨Z2108,Z5994,Z2108,Z2108⟩,⟨(R u127 Z3061 127),(R (R Z7133 u98 98) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z194,Z4310,Z194,Z194⟩,⟨(R u24 Z1087 24),(R Z5264 u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z6222 u82 82),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R u127 Z3255 127),(R Z7434 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z472,Z4628,Z472,Z472⟩,⟨Z1341,Z5407,Z1341,Z1341⟩,⟨(R u113 Z2537 113),(R (R Z6478 u92 92) u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3521,(R Z7762 u98 98),Z3521,Z3521⟩⟩,⟨⟨Z678,(R (R (R Z4849 u36 36) u96 96) u100 100),Z678,Z678⟩,⟨(R u90 Z1545 90),(R (R Z5735 u96 96) u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u118 Z2794 118),(R (R Z6640 u104 104) u110 110),(R u118 Z2794 118),(R u118 Z2794 118)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z966,Z5125,Z966,Z966⟩,⟨Z2144,Z6118,Z2144,Z2144⟩,⟨Z3114,(R (R Z7190 u82 82) u92 92),Z3114,Z3114⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),(R (R Z4430 u36 36) u100 100),(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨Z1181,Z5315,Z1181,Z1181⟩,⟨Z2349,(R Z6267 u104 104),Z2349,Z2349⟩,⟨(R u63 Z3272 63),(R Z7592 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4680,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1401,(R Z5463 u96 96),Z1401,Z1401⟩,⟨(R u49 Z2596 49),(R Z6534 u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3591,(R Z7833 u110 110),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z734 15),(R Z4886 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5767 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2849 127),Z6688,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4194,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z985,Z5167,Z985,Z985⟩,⟨Z2209,Z6166,Z2209,Z2209⟩,⟨(R u127 Z3162 127),(R Z7245 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4512,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1198 24),Z5351,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6316,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3327,(R Z7681 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z585,Z4724,Z585,Z585⟩,⟨Z1471,(R Z5604 u96 96),Z1471,Z1471⟩,⟨(R Z2671 u36 36),(R Z6558 u98 98),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3642⟩,⟨⟨(R u79 Z755 79),Z4939,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1813 u100 100),(R (R Z5785 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2940 113),(R Z6759 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3874⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4266,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1051,(R (R Z5198 u36 36) u100 100),Z1051,Z1051⟩,⟨Z2246,(R Z6198 u82 82),Z2246,Z2246⟩,⟨(R u118 Z3214 118),(R Z7343 u98 98),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4558 u36 36) u100 100),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1268 90),(R (R Z5374 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2514 49),(R Z6436 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3458,(R (R Z7737 u98 98) u110 110),Z3458,Z3458⟩⟩,⟨⟨(R Z617 u92 92),Z4784,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1508,(R Z5662 u96 96),Z1508,Z1508⟩,⟨(R u49 Z2719 49),Z6600,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3696⟩,⟨⟨(R u79 Z789 79),(R Z5007 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z2024 u101 101) u104 104),Z5857,(R (R Z2024 u101 101) u104 104),(R (R Z2024 u101 101) u104 104)⟩,⟨(R u90 Z2995 90),(R Z6843 u98 98),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4098,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,Z5076,Z940,Z940⟩,⟨(R Z2130 u106 106),(R Z6002 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3085,(R (R Z7154 u104 104) u110 110),Z3085,Z3085⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4328 u96 96),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u118 (R u70 Z1122 70) 118),(R (R (R Z5270 u36 36) u100 100) u106 106),(R u118 (R u70 Z1122 70) 118),(R u118 (R u70 Z1122 70) 118)⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z6231 u82 82),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨(R u127 Z3259 127),Z7439,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4638,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1356,Z5413,Z1356,Z1356⟩,⟨Z2541,(R Z6496 u98 98),Z2541,Z2541⟩,⟨Z3551,Z7786,Z3551,Z3551⟩⟩,⟨⟨(R Z695 u6 6),(R Z4856 u96 96),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5739 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u118 (R u102 Z2798 102) 118),(R Z6651 u104 104),(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4152 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z971 24),Z5134,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2148,Z6136,Z2148,Z2148⟩,⟨(R Z3121 u92 92),(R (R Z7195 u82 82) u104 104),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u70 Z290 70),Z4458,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u24 Z1186 24),(R Z5320 u106 106),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2355,Z6276,Z2355,Z2355⟩,⟨(R u127 Z3292 127),(R (R Z7646 u92 92) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4688,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1411,(R (R Z5470 u36 36) u100 100),Z1411,Z1411⟩,⟨(R u113 Z2621 113),(R (R Z6540 u98 98) u101 101),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3613,(R Z7845 u110 110),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z743 79),Z4901,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5771 u36 36) u100 100) u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2859,(R Z6697 u110 110),Z2859,Z2859⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4210 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z989 24),(R Z5176 u106 106),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2224,(R Z6174 u82 82),Z2224,Z2224⟩,⟨(R u127 Z3166 127),(R Z7260 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4526 u96 96) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1202 24),Z5359,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2454,(R Z6336 u110 110),Z2454,Z2454⟩,⟨Z3357,(R Z7694 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z593,(R Z4740 u96 96),Z593,Z593⟩,⟨Z1483,(R (R Z5613 u36 36) u100 100),Z1483,Z1483⟩,⟨Z2680,(R Z6567 u98 98),Z2680,Z2680⟩,Z3651⟩,⟨⟨(R u15 Z760 15),Z4948,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1892 u38 38),(R Z5822 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2952 113),Z6774,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3880⟩⟩,⟨⟨⟨Z173,(R (R Z4274 u36 36) u100 100),Z173,Z173⟩,⟨Z1063,Z5206,Z1063,Z1063⟩,⟨Z2254,(R (R Z6203 u82 82) u101 101),Z2254,Z2254⟩,⟨(R u63 Z3235 63),Z7348,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4568 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1280,(R (R Z5379 u36 36) u100 100),Z1280,Z1280⟩,⟨(R u113 Z2525 113),(R (R Z6454 u92 92) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3467,(R (R (R Z7744 u98 98) u101 101) u110 110),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z622 15),(R Z4792 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1515,Z5693,Z1515,Z1515⟩,⟨(R u113 Z2739 113),(R Z6611 u101 101),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3708⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5014 u36 36) u100 100) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2038,Z5865,Z2038,Z2038⟩,⟨(R u90 Z3006 90),(R (R Z7041 u82 82) u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩,(R Z4008 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4112,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z950,(R Z5081 u106 106),Z950,Z950⟩,⟨Z2135,(R Z6016 u110 110),Z2135,Z2135⟩,⟨Z3094,Z7162,Z3094,Z3094⟩⟩,⟨⟨(R u70 Z275 70),(R Z4344 u106 106),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1142,(R (R Z5274 u36 36) u100 100),Z1142,Z1142⟩,⟨Z2304,Z6244,Z2304,Z2304⟩,⟨Z3264,(R Z7448 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u90 Z491 90),(R Z4652 u106 106),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1382,Z5431,Z1382,Z1382⟩,⟨(R u49 Z2549 49),(R Z6504 u101 101),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3559,(R Z7807 u101 101),Z3559,Z3559⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z4862 u36 36) u100 100),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5749 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2814 63),(R Z6660 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4166,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z975 24),(R Z5143 u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2152,Z6148,Z2152,Z2152⟩,⟨(R u63 Z3126 63),(R (R Z7233 u82 82) u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u70 Z294 70),(R (R Z4476 u36 36) u100 100),(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R u24 Z1190 24),Z5326,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2364,Z6290,Z2364,Z2364⟩,⟨(R u127 Z3298 127),(R (R Z7668 u92 92) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4698,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1416 u26 26),Z5495,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u113 Z2632 113),(R Z6546 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3619⟩,⟨⟨(R u79 Z747 79),Z4917,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1783,(R (R Z5776 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u118 Z2886 118),Z6708,(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4238,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5183,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2236,(R (R Z6187 u82 82) u92 92),Z2236,Z2236⟩,⟨Z3196,(R (R Z7275 u82 82) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z344 79),(R Z4534 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1256 u26 26),(R Z5365 u96 96),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2479,(R Z6410 u98 98),Z2479,Z2479⟩,⟨Z3412,(R Z7701 u110 110),Z3412,Z3412⟩⟩,⟨⟨Z604,(R (R Z4758 u36 36) u100 100),Z604,Z604⟩,⟨Z1495,(R Z5634 u106 106),Z1495,Z1495⟩,⟨Z2688,(R Z6575 u104 104),Z2688,Z2688⟩,Z3668⟩,⟨⟨(R u15 Z764 15),(R (R Z4956 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1897,(R Z5845 u106 106),Z1897,Z1897⟩,⟨(R u113 Z2958 113),(R Z6824 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3886⟩⟩,⟨⟨⟨Z181,Z4290,Z181,Z181⟩,⟨Z1071,Z5218,Z1071,Z1071⟩,⟨(R Z2263 u36 36),(R (R Z6208 u82 82) u104 104),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u63 Z3247 63),(R Z7357 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4576 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1324 90),Z5393,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2529 113),(R (R Z6466 u92 92) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3493,(R (R (R Z7750 u98 98) u104 104) u110 110),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z647 79),Z4798,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1531 90),(R (R (R Z5711 u36 36) u96 96) u100 100),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u118 Z2783 118),(R Z6619 u101 101),(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3725⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5018 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5958,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z3025 63),(R (R Z7108 u92 92) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4040,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z888 u26 26),Z5043,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2104,Z5979,Z2104,Z2104⟩,⟨(R u127 Z3051 127),(R (R Z7130 u98 98) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z191 u100 100),Z4300,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u24 Z1077 24),Z5245,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2278,(R (R Z6218 u82 82) u110 110),Z2278,Z2278⟩,⟨(R u127 Z3252 127),Z7412,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4588 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5401 u106 106),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u113 Z2534 113),(R Z6473 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3503,(R Z7758 u98 98),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4828 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1536,(R (R (R Z5716 u36 36) u96 96) u100 100),Z1536,Z1536⟩,⟨(R u118 (R u102 Z2791 102) 118),(R Z6635 u104 104),(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4128,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z962,(R Z5091 u96 96),Z962,Z962⟩,⟨Z2141,Z6106,Z2141,Z2141⟩,⟨Z3108,(R (R Z7181 u82 82) u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z4368,(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨(R Z1177 u88 88),Z5299,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2343 u101 101) u110 110),(R Z6256 u98 98),(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,⟨(R u63 Z3269 63),(R Z7581 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4674,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1393,(R Z5460 u96 96),Z1393,Z1393⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6520 u110 110),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3578,(R Z7826 u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4867 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5764 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2841 127),(R Z6674 u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4186,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z982 24),(R (R Z5153 u36 36) u100 100),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2159,Z6158,Z2159,Z2159⟩,⟨(R u127 Z3152 127),(R (R Z7241 u82 82) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4502,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1195 24),Z5348,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6308,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,(R Z7677 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z579,Z4714,Z579,Z579⟩,⟨Z1465,(R (R (R Z5598 u36 36) u96 96) u100 100),Z1465,Z1465⟩,⟨Z2647,(R (R Z6554 u98 98) u110 110),Z2647,Z2647⟩,Z3637⟩,⟨⟨(R u79 Z752 79),(R (R Z4927 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1791,(R (R Z5782 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u49 Z2921 49),(R (R Z6752 u82 82) u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3866⟩⟩,⟨⟨⟨Z141,Z4254,Z141,Z141⟩,⟨Z1025,Z5193,Z1025,Z1025⟩,⟨Z2242,(R (R Z6194 u82 82) u98 98),Z2242,Z2242⟩,⟨(R Z3203 u54 54),Z7296,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R Z375 u6 6),(R Z4544 u96 96),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R u90 Z1264 90),(R Z5370 u96 96),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2509 49),Z6428,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3437,(R Z7715 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R Z614 u92 92),Z4779,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1502,(R (R (R Z5653 u36 36) u96 96) u100 100),Z1502,Z1502⟩,⟨(R Z2698 u100 100),(R Z6588 u110 110),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3690⟩,⟨⟨(R u79 Z785 79),Z4989,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2001,Z5853,Z2001,Z2001⟩,⟨(R Z2989 u26 26),(R Z6835 u110 110),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4084 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,(R (R Z5063 u36 36) u100 100),Z935,Z935⟩,⟨Z2109,Z5996,Z2109,Z2109⟩,⟨(R u127 Z3062 127),(R Z7136 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4312,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u70 Z1110 70),(R Z5265 u96 96),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R Z2291 u106 106),(R Z6223 u82 82),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3256 127),Z7435,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4632,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1343,Z5408,Z1343,Z1343⟩,⟨(R u113 Z2538 113),(R Z6484 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3524,(R (R Z7765 u98 98) u110 110),Z3524,Z3524⟩⟩,⟨⟨Z690,(R Z4851 u96 96),Z690,Z690⟩,⟨(R Z1550 u96 96),(R (R Z5736 u96 96) u106 106),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u118 (R u102 Z2795 102) 118),(R Z6642 u104 104),(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4146 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z967,(R Z5127 u96 96),Z967,Z967⟩,⟨Z2145,(R Z6122 u92 92),Z2145,Z2145⟩,⟨Z3118,(R Z7191 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u70 Z287 70),(R (R Z4432 u36 36) u100 100),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u24 Z1183 24),(R Z5316 u96 96),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2351,Z6270,Z2351,Z2351⟩,⟨(R u63 Z3273 63),(R (R Z7614 u104 104) u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4682,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1402,(R (R Z5465 u36 36) u100 100),Z1402,Z1402⟩,⟨(R u49 Z2597 49),(R Z6536 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3595,Z7834,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z737 15),(R Z4888 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2850 127),(R Z6690 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4202,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z986,Z5168,Z986,Z986⟩,⟨Z2212,Z6168,Z2212,Z2212⟩,⟨(R u127 Z3163 127),(R (R (R Z7250 u82 82) u98 98) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4514 u36 36) u96 96) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1199 24),(R Z5352 u96 96),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6323 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3351,(R Z7688 u98 98),Z3351,Z3351⟩⟩,⟨⟨Z587,Z4726,Z587,Z587⟩,⟨Z1478,(R Z5605 u96 96),Z1478,Z1478⟩,⟨(R Z2672 u36 36),(R Z6559 u98 98),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3644⟩,⟨⟨(R u79 Z757 79),(R Z4941 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1814 u100 100),(R (R Z5786 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2943 113),(R Z6761 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3875⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4268,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1052,(R Z5201 u106 106),Z1052,Z1052⟩,⟨Z2248,(R Z6199 u82 82),Z2248,Z2248⟩,⟨(R u118 Z3218 118),(R Z7345 u101 101),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z406,(R (R Z4560 u36 36) u100 100),Z406,Z406⟩,⟨(R u90 Z1271 90),(R (R (R Z5375 u36 36) u100 100) u106 106),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u49 Z2515 49),Z6440,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3460,(R Z7740 u98 98),Z3460,Z3460⟩⟩,⟨⟨Z618,Z4786,Z618,Z618⟩,⟨Z1509,(R (R Z5667 u36 36) u100 100),Z1509,Z1509⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z6603 u101 101) u104 104),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3697⟩,⟨⟨(R u79 Z791 79),(R Z5008 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z2025 u101 101) u104 104),Z5858,(R (R Z2025 u101 101) u104 104),(R (R Z2025 u101 101) u104 104)⟩,⟨(R u90 Z2998 90),(R Z6864 u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4100,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R Z5077 u96 96),Z941,Z941⟩,⟨(R Z2131 u106 106),(R Z6003 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3086,(R Z7157 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4330 u36 36) u100 100),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1129,(R (R Z5271 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2295,(R Z6232 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3260 127),(R Z7440 u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4640,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1364,Z5414,Z1364,Z1364⟩,⟨(R u49 Z2543 49),Z6497,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3553,(R Z7793 u110 110),Z3553,Z3553⟩⟩,⟨⟨(R Z697 u6 6),(R Z4857 u96 96),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5743 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u118 (R u102 Z2799 102) 118),(R Z6652 u104 104),(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4160,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z972,(R (R (R Z5138 u36 36) u96 96) u100 100),Z972,Z972⟩,⟨Z2149,(R Z6143 u104 104),Z2149,Z2149⟩,⟨(R Z3122 u92 92),(R Z7199 u82 82),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),(R Z4470 u96 96),(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨(R u24 Z1187 24),Z5323,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2358,(R Z6278 u110 110),Z2358,Z2358⟩,⟨(R u127 Z3293 127),(R (R Z7647 u92 92) u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4692,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1412,(R (R Z5471 u36 36) u100 100),Z1412,Z1412⟩,⟨(R u113 Z2622 113),(R (R Z6542 u98 98) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3614⟩,⟨⟨(R u79 Z744 79),Z4908,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5772 u36 36) u100 100) u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u24 Z2866 24),(R Z6698 u110 110),(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4216 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1006,(R Z5177 u106 106),Z1006,Z1006⟩,⟨Z2229,(R Z6182 u82 82),Z2229,Z2229⟩,⟨Z3175,(R (R Z7267 u82 82) u101 101),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4527 u96 96) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1204 24),Z5360,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2475,Z6338,Z2475,Z2475⟩,⟨Z3359,(R Z7697 u101 101),Z3359,Z3359⟩⟩,⟨⟨Z595,(R (R Z4741 u36 36) u100 100),Z595,Z595⟩,⟨Z1490,(R (R Z5614 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2682,(R Z6568 u98 98),Z2682,Z2682⟩,Z3661⟩,⟨⟨(R u15 Z761 15),Z4949,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1893 u38 38),Z5828,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2953 113),Z6776,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3881⟩⟩,⟨⟨⟨Z175,(R (R Z4276 u36 36) u100 100),Z175,Z175⟩,⟨Z1064,Z5207,Z1064,Z1064⟩,⟨Z2255,(R (R Z6204 u82 82) u101 101),Z2255,Z2255⟩,⟨(R u63 Z3237 63),(R Z7349 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4570 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1287,(R (R Z5380 u36 36) u100 100),Z1287,Z1287⟩,⟨(R u113 Z2526 113),(R (R Z6456 u92 92) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3488,(R (R Z7747 u98 98) u101 101),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z634 15),Z4795,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1516,Z5694,Z1516,Z1516⟩,⟨(R u113 Z2744 113),(R (R Z6615 u101 101) u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3716⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5015 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2039,Z5891,Z2039,Z2039⟩,⟨(R u90 Z3009 90),(R (R Z7046 u82 82) u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩,(R (R Z4010 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4114,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z951,Z5083,Z951,Z951⟩,⟨Z2137,Z6018,Z2137,Z2137⟩,⟨Z3096,Z7166,Z3096,Z3096⟩⟩,⟨⟨(R u70 Z276 70),Z4348,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1155,(R (R Z5275 u36 36) u100 100),Z1155,Z1155⟩,⟨Z2312,(R Z6246 u92 92),Z2312,Z2312⟩,⟨(R u63 Z3265 63),Z7456,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z496,(R Z4660 u106 106),Z496,Z496⟩,⟨(R Z1388 u92 92),(R Z5436 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2550 49),(R Z6508 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3560,(R (R Z7814 u101 101) u110 110),Z3560,Z3560⟩⟩,⟨⟨Z709,(R (R Z4863 u36 36) u100 100),Z709,Z709⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5750 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2826 63),Z6663,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3765⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4168,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u24 Z976 24),(R Z5144 u96 96),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2153,Z6150,Z2153,Z2153⟩,⟨(R u63 Z3127 63),(R (R Z7235 u82 82) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z300,Z4484,Z300,Z300⟩,⟨(R u24 Z1191 24),Z5340,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2367,Z6292,Z2367,Z2367⟩,⟨(R Z3316 u96 96),(R (R (R Z7669 u92 92) u104 104) u110 110),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z556 79),Z4700,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1418 u26 26),Z5503,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2633 113),(R Z6548 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3620⟩,⟨⟨(R u79 Z748 79),Z4919,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1786 u36 36),(R (R Z5777 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u118 Z2896 118),(R Z6731 u82 82),(R u118 Z2896 118),(R u118 Z2896 118)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4242,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1020 u82 82) u92 92),Z5184,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2237,(R (R Z6188 u82 82) u92 92),Z2237,Z2237⟩,⟨(R Z3198 u54 54),(R (R Z7277 u82 82) u104 104),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4536 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1257 u26 26),(R (R Z5366 u96 96) u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6412 u98 98),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3417,Z7702,Z3417,Z3417⟩⟩,⟨⟨Z606,Z4768,Z606,Z606⟩,⟨Z1496,(R Z5637 u106 106),Z1496,Z1496⟩,⟨Z2691,(R Z6576 u104 104),Z2691,Z2691⟩,Z3680⟩,⟨⟨(R u15 Z765 15),(R Z4980 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1977,(R Z5846 u106 106),Z1977,Z1977⟩,⟨Z2961,(R Z6826 u92 92),Z2961,Z2961⟩,Z3978⟩⟩,⟨⟨⟨Z184,Z4296,Z184,Z184⟩,⟨Z1072,Z5219,Z1072,Z1072⟩,⟨(R Z2264 u36 36),(R Z6210 u82 82),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u127 Z3248 127),(R (R Z7379 u104 104) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4578 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1333 90),(R Z5397 u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 Z2530 113),(R (R Z6467 u92 92) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3495,(R (R Z7751 u98 98) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z648 79),(R Z4802 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1532 90),(R (R (R Z5712 u36 36) u96 96) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u118 (R u102 Z2787 102) 118),(R Z6620 u101 101),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,Z3726⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5019 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5962 u82 82),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3037 63),(R (R Z7111 u92 92) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4046,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z889 u26 26),Z5045,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2105,(R Z5982 u92 92),Z2105,Z2105⟩,⟨(R u127 Z3056 127),(R Z7131 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z192 u100 100),Z4302,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u24 Z1078 24),(R (R (R Z5258 u36 36) u96 96) u100 100),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2287,(R (R Z6219 u82 82) u110 110),Z2287,Z2287⟩,⟨(R u127 Z3253 127),(R Z7423 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z455,(R Z4624 u106 106),Z455,Z455⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5402 u106 106),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u113 Z2535 113),(R Z6474 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3505,(R (R Z7759 u98 98) u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z660 79),(R Z4838 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1543 90),(R (R Z5733 u96 96) u106 106),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u118 Z2792 118),(R (R Z6638 u104 104) u110 110),(R u118 Z2792 118),(R u118 Z2792 118)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4132,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z964,Z5097,Z964,Z964⟩,⟨Z2142,Z6108,Z2142,Z2142⟩,⟨Z3109,(R Z7183 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u70 Z284 70),Z4422,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R Z1179 u88 88),Z5310,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2344 u110 110),Z6260,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3270 63),(R Z7584 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z512,Z4676,Z512,Z512⟩,⟨Z1399,(R Z5461 u96 96),Z1399,Z1399⟩,⟨Z2594,Z6522,Z2594,Z2594⟩,⟨Z3582,(R (R Z7829 u104 104) u110 110),Z3582,Z3582⟩⟩,⟨⟨(R u15 Z731 15),(R Z4884 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5765 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2846 127),Z6680,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4188,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z983 24),(R (R Z5154 u36 36) u100 100),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2189,Z6159,Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R Z7243 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4504,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u24 Z1196 24),Z5349,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6310 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,(R (R Z7678 u92 92) u110 110),Z3325,Z3325⟩⟩,⟨⟨Z580,Z4716,Z580,Z580⟩,⟨Z1469,(R (R Z5601 u96 96) u106 106),Z1469,Z1469⟩,⟨Z2669,(R (R Z6555 u98 98) u110 110),Z2669,Z2669⟩,Z3639⟩,⟨⟨(R u79 Z753 79),Z4935,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1808,(R (R Z5783 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u49 Z2930 49),(R Z6753 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3868⟩⟩,⟨⟨⟨Z158,Z4256,Z158,Z158⟩,⟨Z1046,Z5195,Z1046,Z1046⟩,⟨Z2243,(R (R Z6195 u82 82) u98 98),Z2243,Z2243⟩,⟨(R u118 Z3208 118),Z7302,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u70 Z380 70),(R Z4550 u96 96),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u90 Z1265 90),(R Z5371 u96 96),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2510 49),Z6430,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3452,(R (R Z7734 u98 98) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R Z615 u92 92),Z4781,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1503,(R (R Z5656 u96 96) u106 106),Z1503,Z1503⟩,⟨(R Z2699 u100 100),Z6590,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3691⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5002 u36 36) u96 96) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2002,Z5855,Z2002,Z2002⟩,⟨(R Z2990 u26 26),Z6836,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4092,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,Z5073,Z938,Z938⟩,⟨Z2121,(R Z5998 u101 101),Z2121,Z2121⟩,⟨(R u127 Z3063 127),(R Z7152 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4320,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u118 Z1111 118),(R Z5266 u96 96),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z6224 u82 82),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u127 Z3257 127),(R Z7436 u101 101),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4634,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1344,Z5411,Z1344,Z1344⟩,⟨(R u113 Z2539 113),(R Z6490 u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3536,Z7782,Z3536,Z3536⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4852 u96 96) u106 106),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1553,(R (R Z5737 u96 96) u106 106),Z1553,Z1553⟩,⟨(R u118 (R u102 Z2796 102) 118),(R Z6643 u104 104),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4148 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R (R Z5128 u36 36) u100 100),Z969,Z969⟩,⟨Z2146,(R Z6130 u98 98),Z2146,Z2146⟩,⟨(R Z3119 u92 92),(R (R Z7192 u82 82) u98 98),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z4440,(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨(R u24 Z1184 24),(R (R Z5317 u36 36) u100 100),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2352,Z6272,Z2352,Z2352⟩,⟨(R u63 Z3274 63),(R Z7638 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4684,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1403,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1403,Z1403⟩,⟨(R u49 Z2598 49),(R (R Z6538 u98 98) u101 101),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3596,Z7836,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z741 15),Z4897,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2852 127),(R Z6691 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4204,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z987 24),(R Z5173 u106 106),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2214,(R Z6170 u82 82),Z2214,Z2214⟩,⟨(R u127 Z3164 127),(R (R Z7252 u82 82) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4516 u36 36) u96 96) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1200 24),(R (R Z5353 u36 36) u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6330,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3352,(R (R Z7690 u98 98) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z588,Z4728,Z588,Z588⟩,⟨Z1481,(R Z5606 u96 96),Z1481,Z1481⟩,⟨(R Z2673 u36 36),(R Z6560 u98 98),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3645⟩,⟨⟨Z758,(R (R Z4942 u36 36) u100 100),Z758,Z758⟩,⟨(R Z1815 u100 100),(R (R Z5787 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2946 113),(R Z6767 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3878⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4270 u96 96),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1053,Z5204,Z1053,Z1053⟩,⟨Z2249,(R Z6200 u82 82),Z2249,Z2249⟩,⟨(R u118 Z3221 118),(R Z7346 u104 104),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1274,(R (R Z5376 u36 36) u100 100),Z1274,Z1274⟩,⟨(R u49 Z2518 49),Z6448,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3463,(R (R (R Z7741 u98 98) u101 101) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z619 15),(R Z4788 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1510,(R (R Z5669 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z6604 u101 101) u104 104),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3701⟩,⟨⟨(R u79 Z793 79),(R Z5010 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2027 u101 101) u104 104),Z5859,(R (R Z2027 u101 101) u104 104),(R (R Z2027 u101 101) u104 104)⟩,⟨Z3002,(R (R Z6865 u104 104) u110 110),Z3002,Z3002⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4106,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,(R (R Z5078 u36 36) u100 100),Z948,Z948⟩,⟨(R Z2133 u106 106),Z6007,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3087,Z7158,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4332 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1130 24),(R (R Z5272 u36 36) u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2300,Z6234,Z2300,Z2300⟩,⟨(R u127 Z3261 127),Z7441,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z486,Z4648,Z486,Z486⟩,⟨Z1366,Z5415,Z1366,Z1366⟩,⟨(R u49 Z2544 49),Z6499,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3555,(R (R Z7802 u101 101) u104 104),Z3555,Z3555⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4860 u36 36) u100 100),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5746 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u118 Z2801 118),Z6656,(R u118 Z2801 118),(R u118 Z2801 118)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4162 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,(R Z5140 u96 96),Z973,Z973⟩,⟨Z2150,(R Z6144 u104 104),Z2150,Z2150⟩,⟨(R Z3123 u92 92),(R (R Z7227 u82 82) u92 92),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),(R Z4472 u96 96),(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨(R u24 Z1188 24),Z5324,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2360,(R Z6280 u110 110),Z2360,Z2360⟩,⟨(R u127 Z3295 127),(R (R Z7651 u92 92) u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4694,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1413,(R (R Z5472 u36 36) u100 100),Z1413,Z1413⟩,⟨(R u113 Z2623 113),(R (R Z6543 u98 98) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3616⟩,⟨⟨(R u79 Z745 79),(R Z4910 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1736 u36 36),(R (R Z5774 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u24 Z2878 24),(R Z6700 u110 110),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4224,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5178,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2230,(R Z6184 u82 82),Z2230,Z2230⟩,⟨Z3177,(R (R Z7273 u82 82) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4528 u96 96) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1207 24),Z5362,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2477,Z6346,Z2477,Z2477⟩,⟨Z3395,(R Z7698 u104 104),Z3395,Z3395⟩⟩,⟨⟨Z600,Z4747,Z600,Z600⟩,⟨Z1491,(R (R Z5615 u36 36) u100 100),Z1491,Z1491⟩,⟨Z2684,(R Z6571 u101 101),Z2684,Z2684⟩,Z3663⟩,⟨⟨(R u15 Z762 15),Z4950,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1894 u38 38),Z5831,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2955 113),Z6782,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3882⟩⟩,⟨⟨⟨Z178,(R Z4286 u106 106),Z178,Z178⟩,⟨Z1065,(R Z5211 u96 96),Z1065,Z1065⟩,⟨Z2258,(R (R Z6206 u82 82) u104 104),Z2258,Z2258⟩,⟨(R u63 Z3239 63),Z7350,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4572 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1320 90),(R (R Z5381 u36 36) u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u113 Z2527 113),(R Z6459 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3489,(R (R Z7748 u98 98) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z645 79),Z4796,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1520,(R (R (R Z5709 u36 36) u96 96) u100 100),Z1520,Z1520⟩,⟨(R u118 Z2781 118),(R (R Z6616 u101 101) u110 110),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3718⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5016 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2040,(R Z5939 u110 110),Z2040,Z2040⟩,⟨(R Z3012 u106 106),(R Z7048 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R (R Z4012 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,Z5084,Z952,Z952⟩,⟨Z2138,Z6019,Z2138,Z2138⟩,⟨Z3099,(R Z7169 u110 110),Z3099,Z3099⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z4352,(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨Z1167,(R (R Z5276 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2313,(R Z6248 u92 92),Z2313,Z2313⟩,⟨(R u63 Z3266 63),(R (R Z7470 u104 104) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4662 u106 106),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1389 u92 92),(R Z5443 u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2551 49),Z6512,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3561,(R (R Z7819 u104 104) u110 110),Z3561,Z3561⟩⟩,⟨⟨(R u70 Z714 70),(R (R Z4864 u36 36) u100 100),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u24 Z1617 24),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u127 Z2834 127),Z6664,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4170,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z977 24),(R (R Z5149 u36 36) u100 100),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2154,Z6152,Z2154,Z2154⟩,⟨(R u63 Z3128 63),(R (R Z7238 u82 82) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4486 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1192 24),(R Z5341 u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2369 u38 38),Z6298,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3317,(R (R Z7670 u92 92) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z557 79),Z4708,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,Z5505,Z1447,Z1447⟩,⟨(R u113 Z2634 113),(R Z6550 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3632⟩,⟨⟨(R u79 Z749 79),Z4921,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1787 u36 36),(R (R Z5779 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6741 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4244,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5186,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2238,(R Z6190 u82 82),Z2238,Z2238⟩,⟨(R Z3199 u54 54),(R Z7278 u82 82),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z349,(R Z4538 u96 96),Z349,Z349⟩,⟨(R Z1259 u26 26),(R Z5367 u96 96),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2502 u104 104) u110 110),Z6415,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3418,(R Z7707 u101 101),Z3418,Z3418⟩⟩,⟨⟨Z609,Z4769,Z609,Z609⟩,⟨Z1497,Z5638,Z1497,Z1497⟩,⟨(R Z2694 u100 100),Z6580,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3684⟩,⟨⟨(R u15 Z766 15),(R (R Z4981 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1978,(R Z5847 u106 106),Z1978,Z1978⟩,⟨Z2965,(R Z6829 u98 98),Z2965,Z2965⟩,Z3980⟩⟩,⟨⟨⟨Z188,Z4297,Z188,Z188⟩,⟨Z1074,Z5221,Z1074,Z1074⟩,⟨(R Z2267 u36 36),(R Z6212 u82 82),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u127 Z3249 127),Z7383,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4580 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z5398 u106 106),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u113 Z2531 113),(R Z6470 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3496,(R (R Z7753 u98 98) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4803 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1533 90),(R (R (R Z5713 u36 36) u96 96) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u118 Z2788 118),(R Z6630 u104 104),(R u118 Z2788 118),(R u118 Z2788 118)⟩,Z3727⟩,⟨⟨(R Z885 u26 26),(R Z5037 u106 106),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5963 u82 82),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3045 127),(R Z7112 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4034⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23949 ok23949)
