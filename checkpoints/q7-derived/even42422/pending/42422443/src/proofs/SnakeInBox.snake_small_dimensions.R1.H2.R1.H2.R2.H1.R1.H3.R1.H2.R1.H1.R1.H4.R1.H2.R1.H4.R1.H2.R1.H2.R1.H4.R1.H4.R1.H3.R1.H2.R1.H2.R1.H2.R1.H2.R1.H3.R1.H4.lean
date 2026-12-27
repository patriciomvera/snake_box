import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s27080 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 88521223348365) (lf 9297942718657935556624) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362575929) (lf 8265096213702441074752) (lf 4362575929) (lf 4362575929)) (node (lf 1990851) (lf 8560172032700990390284) (lf 1990851) (lf 1990851))) (node (node (lf 92919001325701) (lf 3309929) (lf 92919001325701) (lf 92919001325701)) (node (lf 1035923583082487942) (lf 9150449835259330035736) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12322920488879339913230) (lf 765688908842614796) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13429788193594314408036) (lf 8560172037099036901396) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 79724190736521) (lf 13087506460) (lf 79724190736521) (lf 79724190736521)) (node (lf 7583686697) (lf 837761893560320040) (lf 7583686697) (lf 7583686697)) (node (lf 119311307415701) (lf 972885278027612228) (lf 119311307415701) (lf 119311307415701)) (node (lf 66527500640313) (lf 7969822200036403380274) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1253401) (lf 954876383787122766) (lf 1253401) (lf 1253401)) (node (lf 66524816023607) (lf 1080977167783411756) (lf 66524816023607) (lf 66524816023607)) (node (lf 120960977551514) (lf 7969840191345168711688) (lf 120960977551514) (lf 120960977551514)) (node (lf 3260681) (lf 9002956967253887303740) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3260743) (lf 1597579) (lf 1597579)) (node (lf 86441664369572614215221262) (lf 9298113855443775946768) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 136353804124246) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2007269) (lf 9003074034455920082956) (lf 2007269) (lf 2007269))) (node (node (lf 10403029131) (lf 3342709) (lf 10403029131) (lf 10403029131)) (node (lf 15637749927) (lf 9298275989428408090648) (lf 15637749927) (lf 15637749927)) (node (lf 102158438020455122562727954) (lf 828743701672427540) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129856946281) (lf 8117540251321749930004) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 82814444134824463330082835) (lf 107214061027372) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11216124835161132335120) (lf 105564391079976) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 118761685926086) (lf 1044950569250971730) (lf 118761685926086) (lf 118761685926086)) (node (lf 2072701) (lf 9002983983354093436978) (lf 2072701) (lf 2072701))) (node (node (lf 119307280507017) (lf 1135026965952036954) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953526441) (lf 8855256906177794457646) (lf 12953526441) (lf 12953526441)) (node (lf 12839492372788973043740) (lf 6272559594774731063308) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3424537) (lf 8117513256112264724548) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1220741) (lf 3359063) (lf 1220741) (lf 1220741)) (node (lf 4362346513) (lf 8855139800492854706200) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 8265123242996786741326) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 7231925398996240449556) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887652997286160605188) (lf 3408255) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 102266259726474) (lf 8855220867485170778140) (lf 102266259726474) (lf 102266259726474)) (node (lf 64327403610195) (lf 882796792805621798) (lf 64327403610195) (lf 64327403610195)) (node (lf 111830139851395719213236274) (lf 7969822193439333613606) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10182981044251920580612) (lf 954870335063883822) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548467) (lf 11677319212) (lf 1548467) (lf 1548467)) (node (lf 12691900407449987498068) (lf 7231754255613330292744) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16980549853) (lf 8707746009480191049784) (lf 16980549853) (lf 16980549853))) (node (node (lf 6107144219) (lf 702640709660016656) (lf 6107144219) (lf 6107144219)) (node (lf 103916399583387) (lf 8855274924974350483510) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 6936741460621285212172) (lf 778331) (lf 778331)) (node (lf 3326247) (lf 9002984000946279481426) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 13356032135) (lf 13356032135)) (node (lf 1876137) (lf 1080947480969183256) (lf 1876137) (lf 1876137)) (node (lf 13624713357) (lf 630578720997998600) (lf 13624713357) (lf 13624713357)) (node (lf 1117024664621465768) (lf 8707691946493453205524) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 9731956875) (lf 878301993096364056) (lf 9731956875) (lf 9731956875)) (node (lf 1433647) (lf 123155772080156) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 909828286174543928) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641205973) (lf 8707908129171172032550) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7822122132367603810436) (lf 927848738104918074) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772796967) (lf 1135009369000722476) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117015867454570648) (lf 6789149491433807593480) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1974465) (lf 7305793462074738245692) (lf 1974465) (lf 1974465))) (node (node (lf 33537051025429) (lf 927820693310373904) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311901) (lf 8855301948771138011194) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 8560117989505461846028) (lf 876647) (lf 876647)) (lf 3359031)))) (node (node (node (node (lf 90119) (lf 3506497) (lf 90119) (lf 90119)) (node (lf 103914386137229) (lf 9150404794865009737744) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 116562057658446) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 8117477196528920117260) (lf 7852597349) (lf 7852597349))) (node (node (lf 756683911430455428) (lf 3244397) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3825541159) (lf 123155503644696) (lf 3825541159) (lf 3825541159)) (node (lf 1843407) (lf 882782499154460684) (lf 1843407) (lf 1843407)) (node (lf 13429788191944845590572) (lf 8117459186528457113620) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731940489) (lf 1080971123422527516) (lf 9731940489) (lf 9731940489)) (node (lf 4362444841) (lf 1080956277062205480) (lf 4362444841) (lf 4362444841)) (node (lf 8117540287063797563540) (lf 1098986069003329604) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13872496542763149099064) (lf 8117414167024857743410) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 31337759285257) (lf 1135020368882270286) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953443865) (lf 1135023662652096556) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057755) (lf 9002857859474782650376) (lf 68725987057755) (lf 68725987057755)) (node (lf 3195149) (lf 9002983988851651575868) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 1409359877) (lf 1409359877)) (node (lf 1269911) (lf 9298140877041540218896) (lf 1269911) (lf 1269911)) (node (lf 1026937276495052932) (lf 138553095848026) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986815079) (lf 7231871355800711905300) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476885643) (lf 3449251) (lf 11476885643) (lf 11476885643)) (node (lf 12416524425) (lf 8855193845887406506012) (lf 12416524425) (lf 12416524425)) (node (lf 118211795902611) (lf 891794096455729172) (lf 118211795902611) (lf 118211795902611)) (node (lf 1657386792662171752) (lf 8560280123490093989908) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12013723795) (lf 113262784528428) (lf 12013723795) (lf 12013723795)) (node (lf 11289920813158002606098) (lf 113260972589096) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 118211594469526) (lf 1062968266563772504) (lf 118211594469526) (lf 118211594469526)) (node (lf 68727732019293) (lf 9003056040948131495986) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 119307280490633) (lf 1117024662070427760) (lf 119307280490633) (lf 119307280490633)) (node (lf 16711622825) (lf 8855301942174068244526) (lf 16711622825) (lf 16711622825)) (node (lf 14832853205) (lf 7231790286609372577804) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 8117540277710028996676) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3211609) (lf 1006706695) (lf 1006706695)) (node (lf 10805813393) (lf 6420223625954293252120) (lf 10805813393) (lf 10805813393)) (node (lf 12175328519691862294538) (lf 9150593983432754987092) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13282196226605860044900) (lf 8117369114535909539860) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 86321394720901) (lf 136352529055779) (lf 86321394720901) (lf 86321394720901)) (node (lf 1053944579064422538) (lf 8264961085922410414108) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 51132995624981) (lf 1044926379995160614) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007157) (lf 7231970444888118886438) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235091) (lf 1080971124630487086) (lf 117108257235091) (lf 117108257235091)) (node (lf 16443138197) (lf 1116988373152940076) (lf 16443138197) (lf 16443138197)) (node (lf 123709622509781) (lf 8707493781512778776584) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104127525053) (lf 7969939296925250109496) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10537361555) (lf 9297861653864642740240) (lf 10537361555) (lf 10537361555)) (node (lf 103366643826842) (lf 131953610063926) (lf 103366643826842) (lf 103366643826842)) (node (lf 1585320401457348696) (lf 9002776796880513089548) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309867) (lf 9003002018643323879512) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 22541666230281) (lf 22541666230281)) (node (lf 88858040197222780681601030) (lf 8043564126041450856472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613965) (lf 846751503112175624) (lf 1613965) (lf 1613965)) (node (lf 7315742795) (lf 7453331363877431509012) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706443) (lf 927848735823216664) (lf 13892706443) (lf 13892706443)) (node (lf 96218744414351) (lf 8265096193911231774748) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704738771155) (lf 1062950674377728056) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298276040563618513108) (lf 6936804527508742930474) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3691175955) (lf 1116999922454822970) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730989123407855638) (lf 1080969471201902636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626206978123) (lf 6936777487219280986120) (lf 67626206978123) (lf 67626206978123)) (node (lf 3187075) (lf 8560172059089269456956) (lf 3187075) (lf 3187075))) (node (node (lf 51129505521677) (lf 1080943082922672144) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557187741) (lf 136351925076026) (lf 106115557187741) (lf 106115557187741)) (node (lf 942147) (lf 7305757406889440149516) (lf 942147) (lf 942147)) (lf 3522871)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 8117288054694580748428) (lf 8855301925681393827856) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 680003) (lf 131955220676686) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 8560262104693537964044) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 57728185999399) (lf 8855401009271242670104) (lf 57728185999399) (lf 57728185999399)) (node (lf 1974497) (lf 972854491702034444) (lf 1974497) (lf 1974497)) (node (lf 1135039063399416036) (lf 7969903248337021779988) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1204243) (lf 878301994170105896) (lf 1204243) (lf 1204243)) (node (lf 7583834157) (lf 95668786282536) (lf 7583834157) (lf 7583834157)) (node (lf 9003002018649834291348) (lf 1098987168514957382) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16712016057) (lf 7453367409167124955186) (lf 16712016057) (lf 16712016057))) (node (node (lf 48932092846089) (lf 981902379597906006) (lf 48932092846089) (lf 48932092846089)) (node (lf 11511056563710617518104) (lf 1135026961187029036) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 68725718605853) (lf 8707745983091911983112) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326221) (lf 8707908141265799938108) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 4630683653) (lf 4630683653)) (node (lf 1318945) (lf 9298239956233342550032) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 136355548954736) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798663) (lf 6789167512429386874900) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 1044936279962468488) (lf 864776894657429532) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361344659) (lf 990873288056496148) (lf 133605361344659) (lf 133605361344659)) (node (lf 1974505) (lf 9003056024455457079316) (lf 1974505) (lf 1974505))) (node (node (lf 14161436819) (lf 123158389325868) (lf 14161436819) (lf 14161436819)) (node (lf 16308953267) (lf 8265123222106065813544) (lf 16308953267) (lf 16308953267)) (node (lf 48934106603545) (lf 1062977062656868447) (lf 48934106603545) (lf 48934106603545)) (node (lf 68727329235005) (lf 7969840217733447778360) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6789122479188201341064) (lf 6420151563962208682000) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1531963) (lf 136351119769646) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 8559955859918876213260) (lf 15101305045) (lf 15101305045)) (node (lf 3440927) (lf 8707854102468317904964) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 9597689991) (lf 9597689991)) (node (lf 12953329817) (lf 9297915701458217795608) (lf 12953329817) (lf 12953329817)) (node (lf 15772377291) (lf 9150666042126304673878) (lf 15772377291) (lf 15772377291)) (node (lf 13282196226605860044840) (lf 6936804515414115024916) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 702640716170477700) (lf 878297594512916496) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538124898317) (lf 8264979100320919928860) (lf 33538124898317) (lf 33538124898317)) (node (lf 51133264076869) (lf 909820589593149482) (lf 51133264076869) (lf 51133264076869)) (node (lf 13724936103172250681444) (lf 9002857875967457067046) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537345173) (lf 927848737836482614) (lf 10537345173) (lf 10537345173)) (node (lf 1515669) (lf 1008906378532012076) (lf 1515669) (lf 1515669)) (node (lf 136903762043033) (lf 6789068426640514777096) (lf 136903762043033) (lf 136903762043033)) (node (lf 2072825) (lf 8560262128882793775160) (lf 2072825) (lf 2072825))) (node (node (lf 12550627475) (lf 92368640737296) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026797) (lf 8855392018564662329398) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101305049) (lf 7969795157547918180364) (lf 15101305049) (lf 15101305049)) (node (lf 3211569) (lf 8707908158857985982556) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740061028098481635332) (lf 3228003) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 100617059377319) (lf 100065759117336) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832672909) (lf 945830694914506760) (lf 14832672909) (lf 14832672909)) (node (lf 7181262891) (lf 8560136008302017871892) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187857) (lf 1080971123154092056) (lf 1187857) (lf 1187857)) (node (lf 11745411214) (lf 9150566931048665137180) (lf 11745411214) (lf 11745411214)) (node (lf 121510330785941) (lf 972880879981101116) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986896951) (lf 7231970447087142141994) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282175639) (lf 13826023502) (lf 12282175639) (lf 12282175639)) (node (lf 828762948696850582) (lf 14227767340) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 104576584825608357357895706) (lf 6936804508817045258248) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3285391) (lf 8707755018878469062716) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569869) (lf 6862972500923845558288) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980123837) (lf 9298239979323086733370) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 8117414146134136815628) (lf 1925349) (lf 1925349)) (lf 3326265)))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1138823) (lf 1138823)) (node (lf 8117414157133615890572) (lf 123154966773776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1728707) (lf 131955623329876) (lf 1728707) (lf 1728707)) (node (lf 1908965) (lf 8707854071681992327180) (lf 1908965) (lf 1908965))) (node (node (lf 5033287691) (lf 3178869) (lf 5033287691) (lf 5033287691)) (node (lf 7046766601) (lf 8855446045267516456984) (lf 7046766601) (lf 7046766601)) (node (lf 1728595) (lf 1098955282677751820) (lf 1728595) (lf 1728595)) (node (lf 7449960495) (lf 7969939277134040809492) (lf 7449960495) (lf 7449960495))) (node (node (lf 5570207763) (lf 1008913530189774888) (lf 5570207763) (lf 5570207763)) (node (lf 7583637521) (lf 8264961092519480180776) (lf 7583637521) (lf 7583637521)) (node (lf 119311441748167) (lf 1044946171204460618) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615723) (lf 9002893911361545863218) (lf 8389615723) (lf 8389615723))) (node (node (lf 84122774184073) (lf 1135024766928781398) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639129) (lf 1117024657037197356) (lf 12416639129) (lf 12416639129)) (node (lf 68725718556701) (lf 8707836055084459556872) (lf 68725718556701) (lf 68725718556701)) (node (lf 3227925) (lf 8117477227315245695044) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221568645) (lf 3227987) (lf 13221568645) (lf 13221568645)) (node (lf 6509830173) (lf 7084252369413516525592) (lf 6509830173) (lf 6509830173)) (node (lf 963883583311200390) (lf 8265096221399022469198) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638257831) (lf 8707628896098669903892) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887580933094851559428) (lf 3506557) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 90068884532266470469812234) (lf 1080949679992438812) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056095482002) (lf 1098959680724000788) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679219) (lf 6936804525309719674918) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944596496389) (lf 878301994572759086) (lf 15944596496389) (lf 15944596496389)) (node (lf 12685090995) (lf 9298239969427482083368) (lf 12685090995) (lf 12685090995)) (node (lf 66526963769429) (lf 6272523563778688778248) (lf 66526963769429) (lf 66526963769429)) (node (lf 14020088513050675216444) (lf 9002857885863061717048) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7969822190145161576584) (lf 7895891089861657165840) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 94905178124558541550665770) (lf 9150666020136072118318) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832803997) (lf 6936723446222775697420) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 9003074065242245660740) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3293533) (lf 11208351879) (lf 11208351879)) (node (lf 319523) (lf 864774695634173976) (lf 319523) (lf 319523)) (node (lf 1663173) (lf 9298276025712291807322) (lf 1663173) (lf 1663173)) (node (lf 1117024664621465828) (lf 7748461254658811691028) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5301739535) (lf 878287699444989976) (lf 5301739535) (lf 5301739535)) (node (lf 7315365933) (lf 8855301932278463594524) (lf 7315365933) (lf 7315365933)) (node (lf 48933972254741) (lf 990889780932476978) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936103172250566740) (lf 8560235097389424853030) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14295441557) (lf 1080971125167358006) (lf 14295441557) (lf 14295441557)) (node (lf 2007229) (lf 12482723884) (lf 2007229) (lf 2007229)) (node (lf 136904298930329) (lf 8117233999950018412552) (lf 136904298930329) (lf 136904298930329)) (node (lf 2040049) (lf 9003002001051137835064) (lf 2040049) (lf 2040049))) (node (node (lf 14698373275) (lf 819734300642869264) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860077) (lf 8855446061760190873654) (lf 68723570860077) (lf 68723570860077)) (node (lf 843877) (lf 9002812825677532119052) (lf 843877) (lf 843877)) (lf 3227955))) (node (node (node (lf 92918464454791) (lf 3178857) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005875314855) (lf 8855274908481676066840) (lf 127005875314855) (lf 127005875314855)) (node (lf 1695823) (lf 1062924286098661384) (lf 1695823) (lf 1695823)) (node (lf 129758144315562) (lf 7453367392674450538516) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 18143082815497) (lf 107212853051420) (lf 18143082815497) (lf 18143082815497)) (node (lf 3154485265) (lf 9298239962830412316700) (lf 3154485265) (lf 3154485265)) (node (lf 121510599237829) (lf 1098981670956818492) (lf 121510599237829) (lf 121510599237829)) (node (lf 66528440393833) (lf 8117540263416377835562) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159239) (lf 15033983072) (lf 12282159239) (lf 12282159239)) (node (lf 100617260679318) (lf 16107044908) (lf 100617260679318) (lf 100617260679318)) (node (lf 120410684874907) (lf 8560117987306438590472) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 9002920938456868274236) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 8043564121643404345360) (lf 86322065875085) (lf 86322065875085)) (node (lf 516155) (lf 131954281152576) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 7305793435686459179020) (lf 1990887) (lf 1990887)) (lf 3473723))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 90117) (lf 90117)) (node (lf 103914654638229) (lf 7084369458605781860368) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806208975238779568160) (lf 9150666030031676768320) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1089999768121016514) (lf 8707745985290935238668) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 92919001391241) (lf 3342697) (lf 92919001391241) (lf 92919001391241)) (node (lf 1035927981128999046) (lf 9298023787849274884120) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13893198023) (lf 801717705861644300) (lf 13893198023) (lf 13893198023)) (node (lf 110016824881924623630630956) (lf 8707745989688981749780) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9731956877) (lf 963877533110681628) (lf 9731956877) (lf 9731956877)) (node (lf 4362461201) (lf 864783491727196200) (lf 4362461201) (lf 4362461201)) (node (lf 134704738771093) (lf 990899676537126980) (lf 134704738771093) (lf 134704738771093)) (node (lf 13872496543863466164280) (lf 8560118010396182773810) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13745439023113) (lf 963883583041880142) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772715033) (lf 1008922871206674476) (lf 31339772715033) (lf 31339772715033)) (node (lf 120410617757850) (lf 8117414143935113560072) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293449) (lf 8117540273311982485564) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (node (lf 1319067) (lf 8265105194513416765456) (lf 1319067) (lf 1319067)) (node (lf 11953940565910645915652) (lf 138552827412566) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876165) (lf 6567788569145960087572) (lf 1876165) (lf 1876165))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 101716168335497) (lf 756690502258327580) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020456222074355730) (lf 846758098034458644) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7584211053) (lf 8560262109091584475156) (lf 7584211053) (lf 7584211053))) (node (node (lf 10134659219) (lf 107214597963820) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161132302352) (lf 7822284270745919422504) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 972895731106496662) (lf 1062964968028889170) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 68727732084845) (lf 8560280139982768406578) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 88520954912905) (lf 1080987068958376032) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526425) (lf 8855274920576303972398) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441811996) (lf 6567707499954620760076) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3490073) (lf 8560235113882099269700) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 13221666949) (lf 13221666949)) (node (lf 6509830161) (lf 9150287705672744402968) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519692063694914) (lf 9298167932724164952142) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66527500754985) (lf 7453286327881157722132) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 86321394720907) (lf 3506559) (lf 86321394720907) (lf 86321394720907)) (node (lf 128655344124075) (lf 9150368772665060474908) (lf 128655344124075) (lf 128655344124075)) (node (lf 48933972369429) (lf 909818390569893926) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662547) (lf 8560118003799113007142) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981046450943836164) (lf 963877534318641198) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16443220147) (lf 954858784151683116) (lf 16443220147) (lf 16443220147)) (node (lf 12691792317210438565912) (lf 7969624018563054534664) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16980484317) (lf 9002893914660080746552) (lf 16980484317) (lf 16980484317))) (node (node (lf 3959644179) (lf 6420169578360718196752) (lf 3959644179) (lf 3959644179)) (node (lf 102816351084699) (lf 9297996782744185028662) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 7969759128750899150860) (lf 778327) (lf 778327)) (node (lf 3162411) (lf 9003002015344788996178) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15302197380) (lf 1116976278525018136) (lf 15302197380) (lf 15302197380)) (node (lf 14832722061) (lf 666607518017028104) (lf 14832722061) (lf 14832722061)) (node (lf 1117024664621449384) (lf 9002839851673342902292) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 9731956871) (lf 878304192119652376) (lf 9731956871) (lf 9731956871)) (node (lf 3154468903) (lf 131951865233436) (lf 3154468903) (lf 3154468903)) (node (lf 64327135043605) (lf 972878680957845560) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114405) (lf 9003056034351061729318) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 963877535123947578) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 12885426220) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454554264) (lf 7969741112153366380552) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 1843393) (lf 7453367414664683094076) (lf 1843393) (lf 1843393))) (node (node (lf 51129237069845) (lf 954842291477250064) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570745373) (lf 9150449853951027707962) (lf 68723570745373) (lf 68723570745373)) (node (lf 942183) (lf 8707691942095406694412) (lf 942183) (lf 942183)) (lf 3408183)))) (node (node (node (node (lf 155655) (lf 3522881) (lf 155655) (lf 155655)) (node (lf 121506572181645) (lf 8855274904083629555728) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 117661569302606) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 8707773006888699510796) (lf 7047258181) (lf 7047258181))) (node (node (lf 756688309476966532) (lf 3260781) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 2751782921) (lf 131951596797976) (lf 2751782921) (lf 2751782921)) (node (lf 1974479) (lf 891789698409218060) (lf 1974479) (lf 1974479)) (node (lf 13429788193594314358828) (lf 8560181044298291658772) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10805715085) (lf 1116999920441557020) (lf 10805715085) (lf 10805715085)) (node (lf 3020234769) (lf 1116985074618040360) (lf 3020234769) (lf 3020234769)) (node (lf 9003002018649834406036) (lf 909835982755938374) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114393) (lf 8560136024794692288562) (lf 16712114393) (lf 16712114393))) (node (node (lf 48929945329673) (lf 963886881576763476) (lf 48929945329673) (lf 48929945329673)) (node (lf 66524816023593) (lf 1008926169741606956) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555816989) (lf 7453367386077380771848) (lf 53332555816989) (lf 53332555816989)) (node (lf 3244301) (lf 8560280145480326545468) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3260747) (lf 4630585349) (lf 4630585349)) (node (lf 1269903) (lf 8855446040869469945872) (lf 1269903) (lf 1269903)) (node (lf 12027736550504854511682) (lf 131956428636256) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274567) (lf 8560036929110215540756) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624369291) (lf 3506553) (lf 13624369291) (lf 13624369291)) (node (lf 15637881001) (lf 9150341751067296202780) (lf 15637881001) (lf 15637881001)) (node (lf 120410819158163) (lf 909808494965243924) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175177961) (lf 8707854076080038838292) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161207443) (lf 116561319460908) (lf 14161207443) (lf 14161207443)) (node (lf 11289920815357025861650) (lf 117659019165736) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1777753) (lf 1044956066809110620) (lf 1777753) (lf 1777753)) (node (lf 68727732019261) (lf 9003074055346641010738) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 101715631349897) (lf 1135039060579942512) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622809) (lf 116559910174766) (lf 16711622809) (lf 16711622809)) (node (lf 121510733455517) (lf 7453151215494289850380) (lf 121510733455517) (lf 121510733455517)) (node (lf 3522845) (lf 8707836088069808390212) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3277145) (lf 2617319431) (lf 2617319431)) (node (lf 12953329821) (lf 6862945483724127797272) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233317385788735498) (lf 9298167936022699835476) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807751488355205487820840) (lf 8560090972305744085012) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9731940485) (lf 878285499884830736) (lf 9731940485) (lf 9731940485)) (node (lf 4094009387) (lf 8855256896282189807644) (lf 4094009387) (lf 4094009387)) (node (lf 64327135158341) (lf 1062940778773078054) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867123) (lf 8117414160427787976742) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537312403) (lf 1135014320159031342) (lf 10537312403) (lf 10537312403)) (node (lf 1548473) (lf 1135002771930857516) (lf 1548473) (lf 1548473)) (node (lf 136903762043093) (lf 9002641686692668473352) (lf 136903762043093) (lf 136903762043093)) (node (lf 1139544861982818492) (lf 8117513249515194957880) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10537361547) (lf 756683905188560912) (lf 10537361547) (lf 10537361547)) (node (lf 103366643761306) (lf 136351656640566) (lf 103366643761306) (lf 103366643761306)) (node (lf 12986944728738600517664) (lf 6936777489418304241676) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326251) (lf 8707908156658962727000) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79790579942186610048679940) (lf 3539297) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952419553314) (lf 8264925054926368129048) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1941725) (lf 882780300131205128) (lf 1941725) (lf 1941725)) (node (lf 7315742763) (lf 7748479269057321205780) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745222791) (lf 963877532842246168) (lf 11745222791) (lf 11745222791)) (node (lf 96218677297294) (lf 9150539909450900865052) (lf 96218677297294) (lf 96218677297294)) (node (lf 119311307530389) (lf 882808887433527356) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147495) (lf 7969822195638356869162) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838921751) (lf 1135014320964337722) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 1116998268757737516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398212635) (lf 7231925392399170682888) (lf 51133398212635) (lf 51133398212635)) (node (lf 3219847) (lf 8707746011679214305340) (lf 3219847) (lf 3219847))) (node (node (lf 33537050976269) (lf 1116971880478507024) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107357) (lf 138550948364346) (lf 12685107357) (lf 12685107357)) (node (lf 942115) (lf 7453331359479384997900) (lf 942115) (lf 942115)) (lf 3178809)))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 8117414157133615939732) (lf 9150449830861283524624) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1614019) (lf 117661971955796) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 8707836057283482812428) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 3457393) (lf 1006739467) (lf 1006739467)) (node (lf 57727112241161) (lf 8265123213309972791320) (lf 57727112241161) (lf 57727112241161)) (node (lf 1843345) (lf 990868890211549196) (lf 1843345) (lf 1843345)) (node (lf 7584211023) (lf 8117477200926966628372) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 927848736896958504) (lf 1543675923) (lf 1543675923)) (node (lf 7583670289) (lf 7822203205952626606120) (lf 7583670289) (lf 7583670289)) (node (lf 1761367) (lf 945866978798223434) (lf 1761367) (lf 1761367)) (node (lf 136904835801273) (lf 8117450195821876772914) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 84628054252200188107210772) (lf 1008923977362178134) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11511308769138242289688) (lf 1080987063388209196) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 68725987057749) (lf 9002893888271801679880) (lf 68725987057749) (lf 68725987057749)) (node (lf 3457297) (lf 9003056046445689634876) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3490127) (lf 9463472261) (lf 9463472261)) (node (lf 2214830105) (lf 6198808653873847435288) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 138554572243056) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798631) (lf 6936741465019331723284) (lf 7986798631) (lf 7986798631))) (node (node (lf 15944059559947) (lf 3375485) (lf 15944059559947) (lf 15944059559947)) (node (lf 1400875) (lf 10469343260) (lf 1400875) (lf 1400875)) (node (lf 8043744303020015894674) (lf 990873288258060308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986913395) (lf 9003074038853966594068) (lf 7986913395) (lf 7986913395))) (node (node (lf 7748434236364146507923) (lf 131948912074796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 8855446054063609479208) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 1099005860212703327) (lf 66526963769431) (lf 66526963769431)) (node (lf 68726792364093) (lf 8117414170323392626744) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7969714099905612644488) (lf 6715299469142098378768) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33539064487979) (lf 138550143057966) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890928797) (lf 8707529812508821061644) (lf 123709890928797) (lf 123709890928797)) (node (lf 3490079) (lf 9003002007648207601732) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3178845) (lf 10134560903) (lf 10134560903)) (node (lf 12953329809) (lf 783709901133545496) (lf 12953329809) (lf 12953329809)) (node (lf 14698504331) (lf 8855446081551400173658) (lf 14698504331) (lf 14698504331)) (node (lf 13282196226605860028456) (lf 7231952420594004721684) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1171471) (lf 13087408144) (lf 1171471) (lf 1171471)) (node (lf 59927477723179) (lf 8855274910680699322396) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672078421) (lf 1062942977796333610) (lf 64327672078421) (lf 64327672078421)) (node (lf 13724936103172250681428) (lf 8560172046994641551398) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 117108525703317) (lf 954870335600754742) (lf 117108525703317) (lf 117108525703317)) (node (lf 2007225) (lf 1080963973643681836) (lf 2007225) (lf 2007225)) (node (lf 136904298930389) (lf 6936642379230459625480) (lf 136904298930389) (lf 136904298930389)) (node (lf 2072817) (lf 8707836081472738623544) (lf 2072817) (lf 2072817))) (node (node (lf 14698111123) (lf 7822176171160722800656) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026781) (lf 9298113876334496874550) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843421) (lf 8117369110137863028748) (lf 1843421) (lf 1843421)) (node (lf 3244337) (lf 9003056064037875679324) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740061028098951421958) (lf 3260771) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 96218610196615) (lf 8855256894083166552088) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906414733) (lf 972852292678778888) (lf 15906414733) (lf 15906414733)) (node (lf 15906726091) (lf 8707709960891962720276) (lf 15906726091) (lf 15906726091))) (node (node (lf 9346855575561) (lf 1116999920173121560) (lf 9346855575561) (lf 9346855575561)) (node (lf 96218677297294) (lf 8855446047466539712540) (lf 96218677297294) (lf 96218677297294)) (node (lf 134704470319301) (lf 990895278490615868) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986798647) (lf 8707709972986590625834) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429659287) (lf 14228676692) (lf 14429659287) (lf 14429659287)) (node (lf 101167352135846) (lf 14362001452) (lf 101167352135846) (lf 101167352135846)) (node (lf 104576584825607806998102042) (lf 7231952413996934955016) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293443) (lf 9002902924058358759484) (lf 3293443) (lf 3293443))) (node (node (lf 85837127537679366701088780) (lf 7084333429808762830864) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091037) (lf 116561118134336) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 8560136003903971360780) (lf 1990885) (lf 1990885)) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 270359) (lf 131951059927056) (lf 270359) (lf 270359)) (node (lf 1613893) (lf 136353669906516) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 9003001976861882023948) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885902347) (lf 3228021) (lf 2885902347) (lf 2885902347)) (node (lf 57728185999369) (lf 9298167903037351002136) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618231379) (lf 747678908379611156) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449927727) (lf 8117513229723985657876) (lf 7449927727) (lf 7449927727))) (node (node (lf 3422740499) (lf 1080971124227833896) (lf 3422740499) (lf 3422740499)) (node (lf 7583834129) (lf 8264979106917989695528) (lf 7583834129) (lf 7583834129)) (node (lf 119311441748119) (lf 1062960569982378058) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615707) (lf 9002902918560800620594) (lf 8389615707) (lf 8389615707))) (node (node (lf 101715094462613) (lf 1008926176385433690) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719529) (lf 1135039055815114796) (lf 106115288719529) (lf 106115288719529)) (node (lf 12839492374438441861204) (lf 9003001974662858768392) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3277077) (lf 8707773037675025088580) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3277139) (lf 10000375941) (lf 10000375941)) (node (lf 2214797329) (lf 7822122132363240767512) (lf 2214797329) (lf 2214797329)) (node (lf 1035941177349128326) (lf 9298113889528636407886) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15503777959) (lf 9002776801278559600660) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652990688889487364) (lf 3539325) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102816082649227) (lf 1116978477548273692) (lf 102816082649227) (lf 102816082649227)) (node (lf 1744981) (lf 1098959680724262932) (lf 1744981) (lf 1744981)) (node (lf 7986896979) (lf 7231952430489609371686) (lf 7986896979) (lf 7986896979))) (node (node (lf 46731190542357) (lf 878304193596047406) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515699) (lf 819750793317302316) (lf 1515699) (lf 1515699)) (node (lf 53332287332377) (lf 6567671468958578475016) (lf 53332287332377) (lf 53332287332377)) (node (lf 14020088513050138345532) (lf 7969876246530466807864) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7969822190145161560200) (lf 8264825971336519286800) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 94905178124558541550665754) (lf 9298239972726016966702) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353181) (lf 7231871351402665394188) (lf 16980353181) (lf 16980353181)) (node (lf 3227943) (lf 8560262136579375169606) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3342685) (lf 13355835527) (lf 13355835527)) (node (lf 352291) (lf 10200907800) (lf 352291) (lf 352291)) (node (lf 1810635) (lf 9150666047623862812768) (lf 1810635) (lf 1810635)) (node (lf 9150666052579048063144) (lf 7969822183543728963604) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5301723147) (lf 878294296514854936) (lf 5301723147) (lf 5301723147)) (node (lf 7315234829) (lf 113260167282716) (lf 7315234829) (lf 7315234829)) (node (lf 64327403610133) (lf 1062947375842844722) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641320661) (lf 8117540261217354580006) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10537312389) (lf 1116999922186387510) (lf 10537312389) (lf 10537312389)) (node (lf 2007189) (lf 1008908577555300396) (lf 2007189) (lf 2007189)) (node (lf 1117015867454570708) (lf 8559955857719852957704) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2040033) (lf 8707908139066776682552) (lf 2040033) (lf 2040033))) (node (node (lf 8043618171440365453450) (lf 837748699420786704) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 9150666024534118629430) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 6936804511016068513804) (lf 876645) (lf 876645)) (lf 3277107))) (node (node (node (lf 92919001325703) (lf 3211625) (lf 92919001325703) (lf 92919001325703)) (node (lf 100617059360903) (lf 9297996766251510611992) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028197556295) (lf 1098953083654496264) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 7748515297854340235284) (lf 1941613) (lf 1941613))) (node (node (lf 1140957193) (lf 878297595318222876) (lf 1140957193) (lf 1140957193)) (node (lf 7583686701) (lf 9298275991627431346204) (lf 7583686701) (lf 7583686701)) (node (lf 134705007239381) (lf 891820484734795844) (lf 134705007239381) (lf 134705007239381)) (node (lf 66528306077785) (lf 8707836073776157229098) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429642887) (lf 16107724912) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 16643981356) (lf 1515577) (lf 1515577)) (node (lf 120960977617098) (lf 8707691939896383438856) (lf 120960977617098) (lf 120960977617098)) (node (lf 3178761) (lf 8117513251714218213436) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186389) (lf 8264925050528321617936) (lf 103914386186389) (lf 103914386186389)) (node (lf 516151) (lf 136352327729216) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 7453367388276404027404) (lf 1892547) (lf 1892547)) (lf 3506491))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 155653) (lf 155653)) (node (lf 121506840682645) (lf 100065222246416) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953559225) (lf 9298239982621621616704) (lf 12953559225) (lf 12953559225)) (node (lf 1876069) (lf 9002893890470824935436) (lf 1876069) (lf 1876069))) (node (node (lf 6198790635083801870468) (lf 3178861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1035927981531652230) (lf 116558433779736) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893165199) (lf 828739303625916428) (lf 13893165199) (lf 13893165199)) (node (lf 13429734148749317144620) (lf 9002893894868871446548) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731956873) (lf 981891931620196380) (lf 9731956873) (lf 9731956873)) (node (lf 7583834159) (lf 11274649640) (lf 7583834159) (lf 7583834159)) (node (lf 134704470204565) (lf 1044942872669577284) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872496543863466033208) (lf 9002839868166017318962) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 31337759301653) (lf 1008919579315667022) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524279136297) (lf 1080980466318344236) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 8560136001704948105224) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 8560262131081817030716) (lf 3326217) (lf 3326217)))) (node (node (node (lf 873778601320824964) (lf 3162443) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1319063) (lf 9150548910053085855760) (lf 1319063) (lf 1319063)) (node (lf 11953940565910645915652) (lf 123159932829786) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 6789149498030877360148) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 128105521160359) (lf 6420223628153316507676) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410953392339) (lf 846758100181942292) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584211049) (lf 8707836061681529323540) (lf 7584211049) (lf 7584211049))) (node (node (lf 10403094675) (lf 548908) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835160998084624) (lf 8855301938875533361192) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 118761685926038) (lf 990910671653404760) (lf 118761685926038) (lf 118761685926038)) (node (lf 68727732084829) (lf 8707854092572713254962) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 119307817394325) (lf 1117015865977405536) (lf 119307817394325) (lf 119307817394325)) (node (lf 16711688377) (lf 105564793733166) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 6789068428839538032652) (lf 15101305051) (lf 15101305051)) (node (lf 3375389) (lf 8707809066472044118084) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1613957) (lf 3490135) (lf 1613957) (lf 1613957)) (node (lf 6510092321) (lf 9297861658262689251352) (lf 6510092321) (lf 6510092321)) (node (lf 12175256455500754599946) (lf 8265123246295321624660) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642341) (lf 7748434233061047418900) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731940491) (lf 3539327) (lf 9731940491) (lf 9731940491)) (node (lf 128654538793098) (lf 100066027552796) (lf 128654538793098) (lf 128654538793098)) (node (lf 51132995625029) (lf 972868785353195558) (lf 51132995625029) (lf 51132995625029)) (node (lf 16309182643) (lf 8707691956389057855526) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981046451145187332) (lf 981891932828155950) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1466517) (lf 1008901980485435436) (lf 1466517) (lf 1466517)) (node (lf 12691900403601495457816) (lf 8117197971152999383048) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 16980484285) (lf 7969885253729721565240) (lf 16980484285) (lf 16980484285))) (node (node (lf 3959644171) (lf 7084252365015470014480) (lf 3959644171) (lf 3959644171)) (node (lf 846779546229620890) (lf 105565330604086) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 778319) (lf 8560054939110678544396) (lf 778319) (lf 778319)) (node (lf 3195179) (lf 9003056058540317540434) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3473761) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 1134990677302935576) (lf 1368103) (lf 1368103)) (node (lf 1810629) (lf 747672311309844488) (lf 1810629) (lf 1810629)) (node (lf 1925227) (lf 7231970434992514236436) (lf 1925227) (lf 1925227))) (node (node (lf 11745239183) (lf 878307490654584856) (lf 11745239183) (lf 11745239183)) (node (lf 3154468879) (lf 136349911810076) (lf 3154468879) (lf 3154468879)) (node (lf 121510599237843) (lf 990893079467360312) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712114389) (lf 8117369126630537445418) (lf 16712114389) (lf 16712114389))) (node (node (lf 3691192343) (lf 981891933633462330) (lf 3691192343) (lf 3691192343)) (node (lf 65424767508519) (lf 954868679756480556) (lf 65424767508519) (lf 65424767508519)) (node (lf 1794139) (lf 8560036922513145774088) (lf 1794139) (lf 1794139)) (node (lf 1135043461647171776) (lf 7969876248729490063420) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 51129237069837) (lf 981863889644126224) (lf 51129237069837) (lf 51129237069837)) (node (lf 11658900736126696652828) (lf 123157785346106) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 942187) (lf 9002839847275296391180) (lf 942187) (lf 942187)) (lf 3424567)))) (node (node (node (node (lf 155659) (lf 3547567) (lf 155659) (lf 155659)) (node (lf 121508719730829) (lf 105562780467216) (lf 121508719730829) (lf 121508719730829)) (node (lf 581699) (lf 119860592590926) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 9002956940865608237068) (lf 7852630117) (lf 7852630117))) (node (node (lf 756688309946753158) (lf 3309933) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 7046766631) (lf 136349643374616) (lf 7046766631) (lf 7046766631)) (node (lf 1695889) (lf 909804096918732812) (lf 1695889) (lf 1695889)) (node (lf 16980517101) (lf 9002902902068126203924) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805715081) (lf 1135014318951071772) (lf 10805715081) (lf 10805715081)) (node (lf 7583670313) (lf 1134999473395957800) (lf 7583670313) (lf 7583670313)) (node (lf 9002984002601856041108) (lf 990900776048754758) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641238745) (lf 8707709977384637136946) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 48932092846101) (lf 1008922877850550356) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524816023577) (lf 1080983764853276716) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605909) (lf 8117450172732132589576) (lf 68725718605909) (lf 68725718605909)) (node (lf 3260685) (lf 8707854098070271393852) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 1409392645) (lf 1409392645)) (node (lf 1237135) (lf 9150593946049359642640) (lf 1237135) (lf 1237135)) (node (lf 12027664488512300269574) (lf 136354475212896) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274535) (lf 8707610881700160389140) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624500363) (lf 3539321) (lf 13624500363) (lf 13624500363)) (node (lf 15637749897) (lf 783712100156801052) (lf 15637749897) (lf 15637749897)) (node (lf 133604958691475) (lf 945837291984273428) (lf 133604958691475) (lf 133604958691475)) (node (lf 16175177961) (lf 9003001981259928535060) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013756563) (lf 117660831105068) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 123156577386536) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348821) (lf 1062970465587028060) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329366109) (lf 7231970454783723536440) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 119307817394313) (lf 1135043458626453624) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115288604825) (lf 123156980039726) (lf 106115288604825) (lf 106115288604825)) (node (lf 16980353243) (lf 7969660049559096819724) (lf 16980353243) (lf 16980353243)) (node (lf 3359007) (lf 9002983993249698086980) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 4764803079) (lf 4764803079)) (node (lf 15100813469) (lf 8264898033328603856920) (lf 15100813469) (lf 15100813469)) (node (lf 14698537163) (lf 9298276022413756923988) (lf 14698537163) (lf 14698537163)) (node (lf 13282160193960349040680) (lf 8707664924895688933396) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10537279629) (lf 878287698908119056) (lf 10537279629) (lf 10537279629)) (node (lf 3020251149) (lf 9297978754052024352796) (lf 3020251149) (lf 3020251149)) (node (lf 46734814781461) (lf 1098969576328912934) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867109) (lf 8560136018197622521894) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 117108525670547) (lf 878307492667850806) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685090965) (lf 864791188308672556) (lf 12685090965) (lf 12685090965)) (node (lf 119311441764505) (lf 6124985639985762959368) (lf 119311441764505) (lf 119311441764505)) (node (lf 974959) (lf 8560235107285029503032) (lf 974959) (lf 974959))) (node (node (lf 12550643867) (lf 6420223621556246741008) (lf 12550643867) (lf 12550643867)) (node (lf 102816283967642) (lf 138550679928886) (lf 102816283967642) (lf 102816283967642)) (node (lf 1585320401457348640) (lf 7231925394598193938444) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3391789) (lf 9003056061838852423768) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9739988966106397196292) (lf 3162467) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811084653856798556166) (lf 8855220865286147522584) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1810573) (lf 891787499385962504) (lf 1810573) (lf 1810573)) (node (lf 7449960523) (lf 7969840197942238478356) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892706439) (lf 981891931351760920) (lf 13892706439) (lf 13892706439)) (node (lf 11745444006) (lf 9298113862040845713436) (lf 11745444006) (lf 11745444006)) (node (lf 121510330785989) (lf 891816086688284732) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147479) (lf 8117396148228301717546) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893331) (lf 13087801408) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957927) (lf 1135012667535654956) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 8117369107938839773192) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 9002893916859104002108) (lf 3252619) (lf 3252619))) (node (node (lf 51129237020685) (lf 1134986279256424464) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091067) (lf 8855446063959214129210) (lf 16980091067) (lf 16980091067)) (node (lf 106994141370981130044981282) (lf 7748479264659274694668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277113)))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 8117414157133615939724) (lf 9298023783451228373008) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630403) (lf 119860995244116) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 9002983962463372509196) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885787659) (lf 3482023) (lf 2885787659) (lf 2885787659)) (node (lf 3825541129) (lf 8855419023669752184856) (lf 3825541129) (lf 3825541129)) (node (lf 1974417) (lf 1044912086343999500) (lf 1974417) (lf 1974417)) (node (lf 7584210991) (lf 8560199058696801173524) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812111379) (lf 963877533915988008) (lf 1812111379) (lf 1812111379)) (node (lf 4362412049) (lf 8855220874082240544808) (lf 4362412049) (lf 4362412049)) (node (lf 48934106587207) (lf 972888576562495562) (lf 48934106587207) (lf 48934106587207)) (node (lf 1121530463204868280) (lf 8560172053591711318066) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 84628054252200188107210760) (lf 1080981571400237142) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953526455) (lf 1117015860944044076) (lf 12953526455) (lf 12953526455)) (node (lf 53332555767837) (lf 9002920909869565952008) (lf 53332555767837) (lf 53332555767837)) (node (lf 3391763) (lf 9003074060844199149628) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10000343173) (lf 3162451) (lf 10000343173) (lf 10000343173)) (node (lf 2214830097) (lf 702645107706527768) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 138555109113976) (lf 127008023109831) (lf 127008023109831)) (node (lf 6912794663) (lf 7969759133148945661972) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957888523) (lf 3391869) (lf 24740957888523) (lf 24740957888523)) (node (lf 32438747504683) (lf 981870486713892892) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929188018558074372242) (lf 1044916484390510612) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255348851) (lf 6789203551122010554406) (lf 8255348851) (lf 8255348851))) (node (node (lf 1220629) (lf 131954482479148) (lf 1220629) (lf 1220629)) (node (lf 16308986035) (lf 9298167911833444024360) (lf 16308986035) (lf 16308986035)) (node (lf 53332287348761) (lf 1099008059235991647) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020088513050675347548) (lf 8560136028093227171896) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7969822190145161576596) (lf 7084234350616960499728) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 67624059232307) (lf 8855419035764380090414) (lf 67624059232307) (lf 67624059232307)) (node (lf 15101304989) (lf 9002677717688710758412) (lf 15101304989) (lf 15101304989)) (node (lf 3522847) (lf 8707908145663846449220) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3244381) (lf 11208302727) (lf 11208302727)) (node (lf 15100813457) (lf 819738698689380376) (lf 15100813457) (lf 15100813457)) (node (lf 129207314800843) (lf 9150593986731289870426) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789404841) (lf 7305739396888977145876) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1140973575) (lf 954870333050617872) (lf 1140973575) (lf 1140973575)) (node (lf 59926403964941) (lf 105563585773596) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133264076821) (lf 882803389875388466) (lf 51133264076821) (lf 51133264076821)) (node (lf 13724918087124272316500) (lf 8707745999584586399782) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10268876933) (lf 963877534855512118) (lf 10268876933) (lf 10268876933)) (node (lf 16443187349) (lf 1116992771199516716) (lf 16443187349) (lf 16443187349)) (node (lf 123709622493337) (lf 7231790284410349322248) (lf 123709622493337) (lf 123709622493337)) (node (lf 2072801) (lf 9002983986652628320312) (lf 2072801) (lf 2072801))) (node (node (lf 12550627467) (lf 8855193839290336739344) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311931) (lf 9298122883533751631926) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843417) (lf 8560090967907697573900) (lf 1843417) (lf 1843417)) (node (lf 3326257) (lf 9003074078436385194076) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9740061028098951421956) (lf 3309923) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 127005338443943) (lf 7084387477402337886232) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906611341) (lf 990866691188293640) (lf 15906611341) (lf 15906611341)) (node (lf 15906726059) (lf 9002857866071852417044) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973581) (lf 1135014318682636312) (lf 1140973581) (lf 1140973581)) (node (lf 3154485289) (lf 9298167905236374257692) (lf 3154485289) (lf 3154485289)) (node (lf 117112149942421) (lf 1062952873400721468) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 9002857878166480322602) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 14362894422) (lf 12282159251) (lf 12282159251)) (node (lf 101167352135830) (lf 14630469676) (lf 101167352135830) (lf 101167352135830)) (node (lf 121510733439179) (lf 7453313342881852227592) (lf 121510733439179) (lf 121510733439179)) (node (lf 3318163) (lf 8117477222917199183932) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280084) (lf 95667175669776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135012671898730652) (lf 119859653066816) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876163) (lf 8707709956493916209164) (lf 1876163) (lf 1876163)) (lf 3391803)))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 221199) (lf 136349106503696) (lf 221199) (lf 221199)) (node (lf 1459221260487139394) (lf 119861129461846) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1941733) (lf 8707908114877520871436) (lf 1941733) (lf 1941733))) (node (node (lf 5033517067) (lf 3277173) (lf 5033517067) (lf 5033517067)) (node (lf 12416524455) (lf 9150666008041444212760) (lf 12416524455) (lf 12416524455)) (node (lf 102158438020456222141603906) (lf 801722103908155412) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7449731119) (lf 8560235087493820203028) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422773267) (lf 1116999921246863400) (lf 3422773267) (lf 3422773267)) (node (lf 11216124835161132335144) (lf 8855274917277769089064) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 119311441649815) (lf 1098989367538212938) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615675) (lf 9002920932959310135346) (lf 8389615675) (lf 8389615675))) (node (node (lf 119307280507029) (lf 1080983770423492698) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288719513) (lf 100067235512366) (lf 106115288719513) (lf 106115288719513)) (node (lf 12839366271999406669852) (lf 8707908112678497615880) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3293461) (lf 9002920942854914785348) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1155205) (lf 3293523) (lf 1155205) (lf 1155205)) (node (lf 4362346521) (lf 8043483061248158040088) (lf 4362346521) (lf 4362346521)) (node (lf 1035945575395639430) (lf 8265105228598277226574) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 127558852591782) (lf 6789203541226405904404) (lf 127558852591782) (lf 127558852591782))) (node (node (lf 9887652997286160605194) (lf 3359103) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 129205167055019) (lf 1134992876326191132) (lf 129205167055019) (lf 129205167055019)) (node (lf 51133264076883) (lf 828753595129593894) (lf 51133264076883) (lf 51133264076883)) (node (lf 8255332403) (lf 7305739406784581795878) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182728842672787832836) (lf 13087653934) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416606357) (lf 837765192095219756) (lf 12416606357) (lf 12416606357)) (node (lf 66526426865689) (lf 6789032397843495747592) (lf 66526426865689) (lf 66526426865689)) (node (lf 14020088509751603462204) (lf 8117450199120411656248) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1269787) (lf 8855121781696298680336) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 102266795671606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9298167940976811344028) (lf 7969741114352389636108) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3260711) (lf 9003056054142271029322) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 417827) (lf 954846689523761176) (lf 417827) (lf 417827)) (node (lf 1941707) (lf 9298240000213807661152) (lf 1941707) (lf 1941707)) (node (lf 1080992019110461608) (lf 8117396136133673811988) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5301723143) (lf 107212584615960) (lf 5301723143) (lf 5301723143)) (node (lf 59927477723149) (lf 116558702215196) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327672045637) (lf 882806688410271800) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662549) (lf 8560262118987189125158) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108525670533) (lf 1135014320695902262) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098981675520901268) (lf 1080966172666970156) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1008925627905638552) (lf 8707529810309797806088) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2040001) (lf 9003056044246666379320) (lf 2040001) (lf 2040001))) (node (node (lf 1286173) (lf 864770297587662864) (lf 1286173) (lf 1286173)) (node (lf 35738221912093) (lf 9298239977124063477814) (lf 35738221912093) (lf 35738221912093)) (node (lf 942181) (lf 7969822179145682452492) (lf 942181) (lf 942181)) (lf 3309875))) (node (node (node (lf 84122371432581) (lf 3228009) (lf 84122371432581) (lf 84122371432581)) (node (lf 819750800968704134) (lf 105563317338136) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 43435743043599) (lf 666609717040283660) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792478765) (lf 7969876226739257507860) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2214731785) (lf 878301993364799516) (lf 2214731785) (lf 2214731785)) (node (lf 4362461225) (lf 783718697226567720) (lf 4362461225) (lf 4362461225)) (node (lf 121510599237781) (lf 909834883244310596) (lf 121510599237781) (lf 121510599237781)) (node (lf 66528306077753) (lf 8560280135584721895466) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429905047) (lf 16644595832) (lf 14429905047) (lf 14429905047)) (node (lf 35737953558569) (lf 16912449580) (lf 35737953558569) (lf 35737953558569)) (node (lf 990912328639266970) (lf 7231970428395444469768) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211529) (lf 8560235109484052758588) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230805) (lf 8855220860888101011472) (lf 121506572230805) (lf 121506572230805)) (node (lf 516143) (lf 138551351017536) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 7748515293456293724172) (lf 1990891) (lf 1990891)) (lf 3522875))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 286725) (lf 286725)) (node (lf 103914654638221) (lf 8855256889685120040976) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115490054304) (lf 9298276011418640646208) (lf 106115490054304) (lf 106115490054304)) (node (lf 7315726437) (lf 9002902897670079692812) (lf 7315726437) (lf 7315726437))) (node (node (lf 684626317392527492) (lf 3195245) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1384489) (lf 117657945423896) (lf 1384489) (lf 1384489)) (node (lf 113813011087502) (lf 846753702135431180) (lf 113813011087502) (lf 113813011087502)) (node (lf 13429788193594314407980) (lf 7453376399873705295892) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 88520417976457) (lf 1008913529384468508) (lf 88520417976457) (lf 88520417976457)) (node (lf 7583686673) (lf 1008898681950535720) (lf 7583686673) (lf 7583686673)) (node (lf 9003002018649834406084) (lf 1062957271447494724) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872496543862660726840) (lf 7231970451485188653106) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 31337759301641) (lf 1080977173353726030) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524279136281) (lf 1117009263874179116) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555817045) (lf 8707709954294892953608) (lf 53332555817045) (lf 53332555817045)) (node (lf 3178765) (lf 8707836083671761879100) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3195211) (lf 872488965) (lf 872488965)) (node (lf 1319055) (lf 8265123208911926280208) (lf 1319055) (lf 1319055)) (node (lf 15369674949) (lf 131956025983066) (lf 15369674949) (lf 15369674949)) (node (lf 7449944167) (lf 6936723450620822208532) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 128104447402121) (lf 8264898035527627112476) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605092925651) (lf 882786897200971796) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584194665) (lf 9002983966861419020308) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161191059) (lf 1597484) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 9150449844055423057960) (lf 1466419) (lf 1466419)) (node (lf 118761685827734) (lf 1044953867785855064) (lf 118761685827734) (lf 118761685827734)) (node (lf 68727732084797) (lf 9003001997752602951730) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 101715094446217) (lf 1135030264486920288) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416524441) (lf 7822284274044454305838) (lf 12416524441) (lf 12416524441)) (node (lf 123709890977949) (lf 6936642381429482881036) (lf 123709890977949) (lf 123709890977949)) (node (lf 3391773) (lf 9002956971651933814852) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3178841) (lf 1105927) (lf 1105927)) (node (lf 10805813401) (lf 756688303235072024) (lf 10805813401) (lf 10805813401)) (node (lf 12175328513094792527882) (lf 8855446078252865290324) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66528037642281) (lf 7969795161945964691476) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10537246859) (lf 107212852977692) (lf 10537246859) (lf 10537246859)) (node (lf 128655344099466) (lf 8043600157037493141532) (lf 128655344099466) (lf 128655344099466)) (node (lf 64327672045651) (lf 990883183862710310) (lf 64327672045651) (lf 64327672045651)) (node (lf 134156727763122) (lf 9002839861568947552294) (lf 134156727763122) (lf 134156727763122))) (node (node (lf 10268876947) (lf 1008913530592428078) (lf 10268876947) (lf 10268876947)) (node (lf 2007219) (lf 1080959575597105196) (lf 2007219) (lf 2007219)) (node (lf 12691900407449987498008) (lf 8559919828922833928200) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16980353213) (lf 7969903268128231079992) (lf 16980353213) (lf 16980353213))) (node (node (lf 6107389979) (lf 8855139796094808195088) (lf 6107389979) (lf 6107389979)) (node (lf 103366643826858) (lf 8855301946572114755638) (lf 103366643826858) (lf 103366643826858)) (node (lf 1843297) (lf 8707628891700623392780) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 8707854113463434182744) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13745036271623) (lf 3490145) (lf 13745036271623) (lf 13745036271623)) (node (lf 56628540137479) (lf 95667712540696) (lf 56628540137479) (lf 56628540137479)) (node (lf 1941701) (lf 828737104602660872) (lf 1941701) (lf 1941701)) (node (lf 7449976939) (lf 7305757411287486660628) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222795) (lf 13087473688) (lf 11745222795) (lf 11745222795)) (node (lf 61026049777679) (lf 138548935098396) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311307530437) (lf 1044936275599810616) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980549845) (lf 9002812842170206535722) (lf 16980549845) (lf 16980549845))) (node (node (lf 5838675991) (lf 1080971125435793466) (lf 5838675991) (lf 5838675991)) (node (lf 30239992635415) (lf 1008911876090232876) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 6789167505832317108232) (lf 51133398278219) (lf 51133398278219)) (node (lf 3162371) (lf 8117450201319434911804) (lf 3162371) (lf 3162371))) (node (node (lf 51129505521685) (lf 1008885487811002384) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953559227) (lf 131953878499386) (lf 12953559227) (lf 12953559227)) (node (lf 876611) (lf 7231970430594467725324) (lf 876611) (lf 876611)) (lf 3506487)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6936696433977169445004) (lf 7822284257551779889168) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 614467) (lf 123159127523406) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 8117540246923703418892) (lf 7315693637) (lf 7315693637))) (node (node (lf 756688309946753156) (lf 3342701) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 31338833174537) (lf 138548666662936) (lf 31338833174537) (lf 31338833174537)) (node (lf 15101190289) (lf 945832893937762316) (lf 15101190289) (lf 15101190289)) (node (lf 16980484325) (lf 7748542319452104507412) (lf 16980484325) (lf 16980484325))) (node (node (lf 720655664502898824) (lf 92363473387560) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4362444817) (lf 7084333443002902364200) (lf 4362444817) (lf 4362444817)) (node (lf 9003002017000365523092) (lf 1062958370959122502) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712016089) (lf 9002857882564526833714) (lf 16712016089) (lf 16712016089))) (node (node (lf 31338296188937) (lf 1080980471888609364) (lf 31338296188937) (lf 31338296188937)) (node (lf 66524279021593) (lf 1117012562409111596) (lf 66524279021593) (lf 66524279021593)) (node (lf 51133398294557) (lf 8560172030501967134728) (lf 51133398294557) (lf 51133398294557)) (node (lf 3293453) (lf 9003002003250161090620) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 4630618117) (lf 4630618117)) (node (lf 87971266216078) (lf 9150666003643397701648) (lf 87971266216078) (lf 87971266216078)) (node (lf 12027736546106338197510) (lf 138553498501216) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449927751) (lf 9002758786880050085908) (lf 7449927751) (lf 7449927751))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128105521160329) (lf 819740897712635932) (lf 128105521160329) (lf 128105521160329)) (node (lf 133605092909203) (lf 972858889748545556) (lf 133605092909203) (lf 133605092909203)) (node (lf 1974509) (lf 8707908119275567382548) (lf 1974509) (lf 1974509))) (node (node (lf 14161240211) (lf 119859854393388) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 131952670539816) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 1098999263142862940) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727329366077) (lf 7305757431078695960632) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 119309428007049) (lf 684626311150501904) (lf 119309428007049) (lf 119309428007049)) (node (lf 9150449853405433495704) (lf 131953073193006) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 14832853149) (lf 8117234002149041668108) (lf 14832853149) (lf 14832853149)) (node (lf 3408159) (lf 8560280149878373056580) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 4765048839) (lf 4765048839)) (node (lf 10805780625) (lf 8855193843688383250456) (lf 10805780625) (lf 10805780625)) (node (lf 13893197963) (lf 8855446079352376918102) (lf 13893197963) (lf 13893197963)) (node (lf 13282196222757368004648) (lf 9002812830075578630164) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10537246853) (lf 107212047745040) (lf 10537246853) (lf 10537246853)) (node (lf 7315234859) (lf 102265050841116) (lf 7315234859) (lf 7315234859)) (node (lf 64327135158293) (lf 882798991828877354) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 8707709970787567370278) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295408787) (lf 13087719478) (lf 14295408787) (lf 14295408787)) (node (lf 16443220153) (lf 12214255660) (lf 16443220153) (lf 16443220153)) (node (lf 123709622509721) (lf 6567707497755597504520) (lf 123709622509721) (lf 123709622509721)) (node (lf 14093861976347205419070) (lf 8117540271112959230008) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 14698127515) (lf 7084306408210998558736) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 8043735279319965663286) (lf 1548349) (lf 1548349)) (node (lf 1585320401457315872) (lf 7748434228663000907788) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457325) (lf 9003074076237361938520) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740061023700435124228) (lf 3195235) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120682653817520134) (lf 6863008534118911098904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1941645) (lf 909801897895477256) (lf 1941645) (lf 1941645)) (node (lf 8255266891) (lf 8117414150532183326740) (lf 8255266891) (lf 8255266891))) (node (node (lf 13892968591) (lf 1008913529116033048) (lf 13892968591) (lf 13892968591)) (node (lf 11745443982) (lf 8265123215508996046876) (lf 11745443982) (lf 11745443982)) (node (lf 134705007206611) (lf 909830485197799484) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147447) (lf 8707691958588081111082) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893319) (lf 1116999922857476160) (lf 10268893319) (lf 10268893319)) (node (lf 100617327796375) (lf 13825065004) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 9002812823478508863496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260675) (lf 7969885255928744820796) (lf 3260675) (lf 3260675))) (node (node (lf 51131384569877) (lf 6715398548333900709904) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953559197) (lf 9150666026733141884986) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 7969840193544191967244) (lf 1892581) (lf 1892581)) (lf 3309881)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 8117414155484147122316) (lf 116557896908816) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 123159530176596) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 8560280119092047478796) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033271307) (lf 3539315) (lf 5033271307) (lf 5033271307)) (node (lf 7046897705) (lf 9298140881439586730008) (lf 7046897705) (lf 7046897705)) (node (lf 131956429406352) (lf 1062926485121916940) (lf 131956429406352) (lf 131956429406352)) (node (lf 7449960527) (lf 9002920916466635718676) (lf 7449960527) (lf 7449960527))) (node (node (lf 3422724115) (lf 981891932425502760) (lf 3422724115) (lf 3422724115)) (node (lf 7583834153) (lf 100066832859176) (lf 7583834153) (lf 7583834153)) (node (lf 103367511432038939215151126) (lf 990902975072010314) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615731) (lf 8707746006181656166450) (lf 8389615731) (lf 8389615731))) (node (node (lf 84628054252200188107194376) (lf 1117010368419266646) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639145) (lf 1135030259721961516) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057693) (lf 8560262102494514708488) (lf 68725987057693) (lf 68725987057693)) (node (lf 3178773) (lf 8707755023276515573828) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122437) (lf 3195219) (lf 1122437) (lf 1122437)) (node (lf 4362346525) (lf 6420169582758764707864) (lf 4362346525) (lf 4362346525)) (node (lf 1035945575865442498) (lf 8043735292514105196622) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638257863) (lf 8117333085738890510356) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957921293) (lf 3416479) (lf 24740957921293) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 1008892084880769052) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929206032956583854226) (lf 1062930883168428052) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679251) (lf 9002812839971183280166) (lf 7852679251) (lf 7852679251))) (node (node (lf 15944596496403) (lf 136352529055788) (lf 15944596496403) (lf 15944596496403)) (node (lf 1089973376620322962) (lf 9150666016837537234984) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 66526426882073) (lf 5460866824533992112136) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020088513050675347516) (lf 8707709980683172020280) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7969822186296669536392) (lf 83572547584016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 94902964506261946789871642) (lf 8855446057362144362542) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980353237) (lf 6789149493632830849036) (lf 16980353237) (lf 16980353237)) (node (lf 3162407) (lf 9003056050843736145988) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3277149) (lf 13355786375) (lf 13355786375)) (node (lf 8265006124671490523280) (lf 837753097467297816) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8634058124478159274122) (lf 9298167939321234718810) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803241) (lf 7453313349478921994260) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3154255887) (lf 981891930814890000) (lf 3154255887) (lf 3154255887)) (node (lf 4094009357) (lf 7822284264148849655836) (lf 4094009357) (lf 4094009357)) (node (lf 64327403610181) (lf 909824987639660594) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101522781798484) (lf 7969885243834116915238) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117108257235077) (lf 981891933365026870) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548437) (lf 864793387331960876) (lf 1548437) (lf 1548437)) (node (lf 136903762026649) (lf 7453151213295266594824) (lf 136903762026649) (lf 136903762026649)) (node (lf 2072769) (lf 8707854095871248138296) (lf 2072769) (lf 2072769))) (node (node (lf 14698111115) (lf 783705503087034384) (lf 14698111115) (lf 14698111115)) (node (lf 33539064438813) (lf 9298140897932261146678) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101272225) (lf 8707664920497642422284) (lf 15101272225) (lf 15101272225)) (node (lf 3162419) (lf 9003074085033454960744) (lf 3162419) (lf 3162419)))) (node (node (node (lf 84122371432583) (lf 3342691) (lf 84122371432583) (lf 84122371432583)) (node (lf 100616656707719) (lf 8043618169236979400728) (lf 100616656707719) (lf 100616656707719)) (node (lf 1062970471896088716) (lf 1044909887320743944) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15772246187) (lf 7305793440084505690132) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973577) (lf 878294296783290396) (lf 1140973577) (lf 1140973577)) (node (lf 4362461229) (lf 9150666010240467468316) (lf 4362461229) (lf 4362461229)) (node (lf 134704470319253) (lf 1062952873400983612) (lf 134704470319253) (lf 134704470319253)) (node (lf 2039929) (lf 8117450191423830261802) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 14631329882) (lf 14429642899) (lf 14429642899)) (node (lf 101167352037526) (lf 15033172012) (lf 101167352037526) (lf 101167352037526)) (node (lf 121510733439131) (lf 7969822176946659196936) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326211) (lf 8707773033276978577468) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280076) (lf 7822203192758487072784) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 532543) (lf 123158187999296) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 9002857861673805905932) (lf 1925351) (lf 1925351)) (lf 3440955)))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 1204363) (lf 1204363)) (node (lf 188431) (lf 8043735258429244735504) (lf 188431) (lf 188431)) (node (lf 1459212463387459588) (lf 123159664394326) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16443547845) (lf 9003056020057410568204) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3309941) (lf 9597722763) (lf 9597722763)) (node (lf 11342766217) (lf 9298239960631389061144) (lf 11342766217) (lf 11342766217)) (node (lf 102157552558725185994768402) (lf 828743699524943892) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1974385) (lf 9002956945263654748180) (lf 1974385) (lf 1974385))) (node (node (lf 5570453523) (lf 95662008287276) (lf 5570453523) (lf 5570453523)) (node (lf 11216124825265393434640) (lf 9150422822457658785832) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 118211661586583) (lf 990907373118521426) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 9002956961756329164850) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094462601) (lf 1117012567442522202) (lf 101715094462601) (lf 101715094462601)) (node (lf 136901614297241) (lf 8264961095818015064110) (lf 136901614297241) (lf 136901614297241)) (node (lf 12839492374438441861148) (lf 9003074032256896827400) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3326229) (lf 7969939303522319876164) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221601413) (lf 3342675) (lf 13221601413) (lf 13221601413)) (node (lf 6509830169) (lf 8264843990133075312664) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 9298122896727891165262) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 6936777493816350752788) (lf 1908841) (lf 1908841))) (node (node (lf 9887652997285959254020) (lf 3383707) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 129204361715851) (lf 95667980976156) (lf 129204361715851) (lf 129204361715851)) (node (lf 48933972369477) (lf 828753597277077542) (lf 48933972369477) (lf 48933972369477)) (node (lf 7718199347) (lf 7453313359374526644262) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981046451145187346) (lf 927848737299611694) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16443187379) (lf 864786790262095916) (lf 16443187379) (lf 16443187379)) (node (lf 66526963769369) (lf 6936606350433440595976) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980549869) (lf 8560172056890246201400) (lf 16980549869) (lf 16980549869))) (node (node (lf 3959660571) (lf 9150269686876188377104) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648939) (lf 8043618185729653817398) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 6789167508031340363788) (lf 794719) (lf 794719)) (node (lf 3309863) (lf 9003074068540780544074) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 13355901063) (lf 13355901063)) (node (lf 1384581) (lf 1008889885857513496) (lf 1384581) (lf 1384581)) (node (lf 1663117) (lf 9298276037806919712880) (lf 1663117) (lf 1663117)) (node (lf 1117020816129425576) (lf 8560117993903508357140) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5301985295) (lf 878297595049787416) (lf 5301985295) (lf 5301985295)) (node (lf 11068532865973856059404) (lf 119857237147676) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51132995510293) (lf 891813887665029176) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980582645) (lf 8707836071577133973542) (lf 16980582645) (lf 16980582645))) (node (node (lf 14295474325) (lf 13087752250) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 1116994970222805036) (lf 1499191) (lf 1499191)) (node (lf 1117012018962530456) (lf 9002677715489687502856) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 1974497) (lf 9003074058645175894072) (lf 1974497) (lf 1974497))) (node (node (lf 15944730714125) (lf 9664036880) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311917) (lf 105565599039546) (lf 68723839311917) (lf 68723839311917)) (node (lf 827427) (lf 8117396131735627300876) (lf 827427) (lf 827427)) (lf 3326259))) (node (node (node (lf 92918464454789) (lf 3260777) (lf 92918464454789) (lf 92918464454789)) (node (lf 1035927981531660455) (lf 8855301930079440338968) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12322920488879339945998) (lf 747674510333100044) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727060930605) (lf 8117450179329202356244) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10035172900632860393480) (lf 878304192388087836) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 3154452497) (lf 819747494782402600) (lf 3154452497) (lf 3154452497)) (node (lf 134704738771141) (lf 945863680263340100) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528305946681) (lf 9003001993354556440618) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7896026202252887867526) (lf 16913031292) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558553) (lf 1008919572671741996) (lf 35737953558553) (lf 35737953558553)) (node (lf 120960977617050) (lf 7453331357280361742344) (lf 120960977617050) (lf 120960977617050)) (node (lf 3227913) (lf 8707809062073997606972) (lf 3227913) (lf 3227913))) (node (node (lf 103914386186381) (lf 9150368766067990708240) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 8043735284817523802176) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 8117450174931155845132) (lf 1925315) (lf 1925315)) (lf 3326269))))))
set_option maxRecDepth 524288 in
private def p27080 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28c8178eea90f721ec22d8f46a06b4054407487b820e17ac6ee80a31dd618847aa88250bca21ec817c61d0c423d5441286b91e0217947a982cf2003181481745eb8c423d5441286b91e0217ac2f485e50bc618748008f52a05f1a243979056a00300bc82c834105ba3cc27a2c5f50be612ec265903c904b40fc08386211eaa18143118f3b1d82203c3b488251e8e02b40528eeb1bba00bc16a90369d83102c210841d005e12ec6ee80a1205d209633481070c463cec2058091003218847aa8605104a21b4223847920023d1431585ed10f6096c7608eeb1e621cbc051868905ba3772800c5f50bde10ea760c25d06823c0243dc40b0122007c30285f50be6221444487690eda20944098449083a159425d84cb206920ee2f687b7910a22bc436476b8e5a138436b41258cd21a12083c1250bea00dc01286231e7618847aa8605020e377401787b70ed6102c81684251cb6132c0938f488ed718747a985f5006e00940888f550c0a17c440788130ed21db43eb88890ed60d04780825d0d720cac1d882c71dd61f0e33582d50d091dae30e8f531eaa3cc43b5872f0d0d1ede30e86a71ea5179e12881b4820f04942fa8037004a18747a987b71e621dac353861d1ea618847aa872f0c463cec30281070bce1a1a3b5cf310c3a0b647a945e78c463cec20580370c423d54302888711121dac3b6887b10261f0c8168085028e396a083cf530e5e102c080810702460b6472d80310bce41523cdc8150ee21e6c0a147b7806e04942fa80250f6e396c08886231e76102c30e8f530c423d5430285f1205a203c40986a70ed21db43eb88890682179c780868504ba1ae419582cf07620b1c77547c3850e0a7c326862d1d811ede8268209024604040684125907618747a981251e62188c79d803106ae396a092c0551d820a3430286211eaa011c02a8ec100ae3d14315801b1076049477582d30cd61cbc3db876920011ede169866b000609642f987b70f861f5c13782b9200a0d7c1d883371e01049641d80551d82014c02880110c423d542f886230c3a3cec7a9802f0062377472d82c505c2049482dc0d1209f07e4100822e90770154760805300a200443108f550c0a17c43118f3b0c3a3d4c8278eeb1076377416282c705c2416c798905d045e0734047812581e20a34092505d8e5e015c7a280551d820964315840d008e004408380d10402108472d880f1026205427187690eda1dc42f387b711122274340826d0c8e1b6282dc05300a2004482683c1045d20ee02a8ec10c463cec30e8f5300ae3d14315840d008e1814210880f0ed2206c217847905b6181430e8f530842204c3b6885504b218847aa85f50be241642f286691e8e115c2b2883b1e621cbc22d8f4f09ba07c42d0483b902a1dc430e8f530c0a0d5c41d50598c0a1084407876910da18747a985ed20aa1ae43978f0120af0d04798504f8c463cec30e8f530cd6015c7a2840d0c423d54302904f1e620b4c397905588421a24829c81320a3228c444504f80aa3b043118f3b0c3a3d4c33580571e8a09642068605059e413c6ee80950842203c3b487c305c60ada827c0551d82014c028801b002217d4826822f03fe03447f5828d16094136103810701a1412e3118f3a907720ec72d50498d4e193281cd0390f85409e23c84831e8a18ac026842e907720ec27084cf1e9e15d47a4483b9076227481386d70e5a3d3a2f3c6691e8e138c2f385e508c640b47a788150e5a411e3b8889d0dad410e193825d0c0a17d42f786b90bda18ac3168f451d82018421f9043050641160be8374a0870a7c6bb80fb05b602ea820c2d5207f18747a9503d9e9215d425b503b904a40e6457880ea06f18747a9866b0c463cec20586191ea21084409876d111240ca81ac4b71e9140ce3538684a0630064009809f0212068c043502f881640b472d801f0026107421084dd005e00ac7a78ddd1aee082c04f81610347068c0cc822ea05b184401884e3084940ae2678119028540a611c82210b961eb445f885ea04f15942ba8f4908221adc08c84a0a04b22443cd5023904a22bc3c3502182ce1bb40ca87070f471e8c43488aa914b089c17847e187f60594377836b0e0e1f8445f88a4811f028c068408d811e0044046470f8e1e1962345c05d05051a1e34585db0d0d407e3348688a03b407473a83531ca140761ac834b1cc540661ac83411c9d0496353860705b21cbc18f87d10fa61dac3b6888710fa1a0c2f0864c800f001c002901882470494091822ea0371f5c4578898a027404c3db50198d720ca23e0c171073206c23bcc7790f8120b641687c2a02f22bc41250158ed2206a802c007000a4012809c8af10f1404645787c2a01f1cbc344500d82e608ba3f8c7790fe1402e3b8883aa01318ac21750078ed621ea802c3b30d720caa3edc7710fb520763b5881ca00720a44518838a003221434447758eea1f227ffc6891ffb2094416c8af11091ee645887b88eeb1dd44164ffb8a023fda7fcc8af0f6d3fde20984288f8f1f6445187c68f27219444a87929feb05dc0bd80249fe705e40ba80249fe305bc0b680249fdf01841414fed8fe622fc4594feb80f201fc0124fe985b60b347794fe7844a08a410a4fe5882a105c2434fe3844e08ac10a4fe1839a0f227efc05900ba08ba7eec4bf09a23a6a7edc40b09b2107a7ecc2450805) (q (ReplayFast.packedGroup 6 0x1f5a2b8c5c10ae12256206900890d300cc826477d80621df242ec35720310ae612d82b8856f096c15b444b881e112a2e6c5bf0b9910ae206842a88631034218436b87f60daa137c25904dd09ae12c826a84db0964136426984b209a2223c40f088d0ee61fc83b886570974195485187ee3f62201c3f7080510862058420901b00c47ed441d88161072216c40d085910be206842e88671034219449d88221272251c4110945127e208849e88ff171423f47ad901a1eb2405c80d10151ff640687fc8fd320343f4422190d208823d4c8690f5120ce4348832900321a4428400f9002003a3ffc8010ffd1f5640087d48f2320043c8478590021e123efc8010fbd1dce42e877290b3217442c478f90ba1e3a41ec85d1079224e44a88928f9f22543e74121916e0482448c8b71169213e45b884e8feb22dc3fa47cd916e1f32438c8bf10e11dde45f8776909b22fc4264841917e2102418c8bf10611fce45f87f290ef224444e48579122215a425c89110951fb644887ec90ab228c42a4829914620a23e9c8a30fa51e2e451878a909322c442447d191621f423dac8af0f691d9e4578766906b22bc41a474f918a1d3a43ac8c10e9d21ce461874e90e322f43a746c1912e1b022f6c8730bd921be43885ec90db21bc2f647b590da17b23d9c8770bd91ec643a85ec84431ecc11047ad8f6a08823cac7b104411dde3d6822082431e54090400f8eee003a3b9c773001d1dbe3b7800e8ecf1d9c00743b787f20eda1ddc3f907750ef61fc83bc8ae717042b9456f8b8215ba28bc5c30a2d12062e28480888b103c2224449881e1122221c40f0885128620884a08b9316fc2e44fdd89b23f7285bc2450b95425e14f90968853104c214507d853e41f2825c671209540be362902ea05b102c8164771881a1dc285ac6171ff5115e20b84568973106425c44b3883212ca21ec415087910fe20a843e8877105421d4437882a10da21cc415087112de20c84b6a1670e7c7cf50b18c3a3b0281bc117065240dc0a150af832622a643187a191521e82856c2ef04f91ebe3d78220a15700c421150a98286429e8218422908b21a442247e591521f92852c6d50846428e40b889ea143045c842509f8f3a227a84ec0eb01ce0092211c40b0845426e00b85f504c53e7e0b883748b9716fc2e54e9986160c345084d598a76165409d8d5910f64252260ce990982136c26b8e7a9d333a6426784cb1cf93a6674c84e31f3d12d620c84b4a13303941785097806e41dc2f78262a12b08dc1e99093837e07d27d0c4cf1f413e8e27184cf1f45210e0eb80e1045d086e2e190910936213442788bf116e217c421903f0436145a3d5c80d0f5542460e3871f093615ba847c24f0361173e2df85ce885300e4214508d8c72197a845c17106e1356e43188a79152229a6acc5bf047216542e54d479b0a351c0f58d5a9a8b422c6a281ef03e234da6a2cd5903d63512845cd531a7e07b46c150418c464102844ce851f5a130c7d350879d5a3ecc2668fc2a10b102c01881412086108a25ac6c50969420e20c84130a193e0673a8f81099a3db225ac131096931562c7859518a942062fd801d050541fe1118229036141f601b805501091f2e33580950bda0adc43b88010f9541ee83a82470452084a83cc337004a0aec0ea83caa0ef0154141432984ba0ca283ac247036141ce20c8127096941c620c84b4a0df18ac026864f00e241b6440878390ba1e0a835c24f037141a620a86370875419e0e68214a0cb19dc05682c69b8f092c2034dc19b8e37041678df49b8f0b641658dc69fd30b5c7f450638c16193a20fc40b083d40e616a9038a0c314dc29a8c2ca0bf417c0c8818b1b49417e6ee81891b59417630584229acf359c718818b1dd541660178424a0af088c11481b2a097096c04e82b8884b183c21250398c1e19ac205825b012a00bc15c90390849205e42e88168f3b21743ce504390321e7e400879ea08301141314fef8c763fba81fc5390b9540f6205860f0841403e306900ea06f06ec3cb47d7813a0ada0ddc8af0fad06de0db8225037540be09884b886d30fec1b4406d8056108403690278ed22042800c61904c53d2601584209e8b1864760c03d04c522267fa8025039208ba43dc8610f4f22dc3d34571838215c2433c809104b21a4433481b8076048c012421981ca094c0874217842e088c10c47b78bda1edc344477d89c6045c0a147718c6a013c218476d83a200923b4c8b10ef9041e08386191ea117ae3348f46820f041c6bb86231e761da42f58f47081e181430e8f530842204c3b688890cd218847aa86a70d021a1439682db1e9e11b46ee47698056412a2f5c5eb0816412a2f5d04b0bd6041c6bb85f50be22094407876910361dc481384568ee3116c3108f5510f62094409876d10aa1dc472d861d0aca3d3c7aa8f530e5a16840f6845f1bb91dc622d8f4f0c423d5443d8825102a1dc444e86211eaa181430e8f530e5a3b02780c2991aed3b061a286d70d723c0243dc4e309ba132c72d8f4f1e92049c7a248258c0a10822f5c6211eaa18143118f3b1d8240fc409876d11121e2c407876910da206c0838d770c463cec20580a51bba009c0568eeb208202443108f550cd640047809027208517a63968688820f412c3108f55104a17a4083860510f63d3c26e841d10261db444485eb1bba) (ReplayFast.packedGroup 6 0x1f3c40080cb01460b1c2ff881b148608fc0c0848d079e02c401287f908da11a4095843b06b2143c2b18521148a14fc2e788630fca455c5e98bd717aa2f0c2c3821a948b451457d913b18b1206e051881a9487032c11f80a3058e17fc1e782b3016200943fc846d08d204ac1ac850f148614fc2e7886310be21843f287f30f4e22448ab8bbf158e2aba521c23f157645142e788610f9a0b7c33f8c3090031f3c5af80390146094c1d0840707ce0b1c2ff80e505e209cc1f783cf0eba0acc058875704be0d5c40087f915a2290c53b8aa09003028c1f382c70bfe0fbc1e782b30162097c1ac8357004a1fe4568846d08d204ac522850f14ee28ec51e86cf0b0e421a3e7c03901460e84129840701ca0bc41f382730f9e032c3fcc2c70bfe009409591588f9f094c1d0875d080e1d8c01c8c2d01461d841f780e505e209d41f382c716be12342ff8273079e446415980b10eae2e3c065846d08d2009421d812302560d642878ac915a22f94617856321d214843fd87f90f9e200416f867f18a6311c627858f20b92b467f8913c8b1f16442c78c4a95932bd45648af315de2b44574867f07f61bbc0e386cf0b821c7c1de87f30fea22cc43a87370d26310a5c7cb5b172e2e4c55b8b5117160fe438f90e90dde17043fa88750d262dfe2468b7e96bf042401c4abb96be2aec88b8b8ea27708e40e0858b217f42fc2e54bbf8b2e43a40fb81c1177d2b1e5668ac722762b2a53bc2390b2e43ac42f88610fe61e9c87481f7038229da522ca97148a29ec88bc239222d00e607282190072446484b82f0a2970e1c8a54e9994ae28d453281bf047243ac38e8e98a2b71fcc8745157870e0594377836aa1f343e47ad86ff1fad43e637d87011ebd418615d90f907912e465449061183d00e610c80e505e2015412982ef172200e420383a322a9450e8a18a8c880b07bc0f88dac8073094c095841900aa0fbc1f3840522b600e403e8025223a210c2d4817302e2455c8384039a0ca04ac02a80390116004c16385f70bfa19d414184770b5215dc838817d045d456e095805522b6022c00982c703b617dc2fe822f050605f425c515b825601548ad822f02e605c425c91578bf241da5c8c21901ca0bc402a825305de455c1d1807d080e0fbc1f3915900aa456c1178171212d2ad655a8b910b162af255ac5890b2e2ad28adc0a9058e076c2fb812d1f3e0a0a8acd0650b0602a40e982c70bfe00928abc2f100aa455601b808aa2a705f429450dd847e43728a8c5891489065611f8194a29f453c610853f150d453e2998535151945363768704a297059489f51498bee0b1a8a3c1c9041d04ae097812b045d00e601c808aa0cf085483381cb058d451629d8c1aa28714e4542514180260064045513f847e14fc86e513d874606c2228c1cf08a2160289dc67f0e36162439d5139814644de33a82c4a22f06fc38f858b077a198e88b81f68cc319842f7866282af03ac13d82f0829305240ab8024a26b00cc0685133894a1492898c04b04dd44be38d873aa25b05d41b851298b2608fc894512b82e6149a894c53b2053172c8148738a24f1fa43a75125a13a0bc2891c419082e15f2890c0ef05e1447e0e68212a23b114c0eb8580a237074c11751198736437a45dc8bb03ed445e3d487faa1a706fc38e90d303ed435686a81f48ee7012c3168772a22b00ec047511380760342888c3f90fe61ddc1dd8163064e0dd2436d00710d9443e13882eca21716a4077844d05e2121c2bd827504e6442a3e4c79d0f91443631d80610879442e252843ca21303bc1775107817644163c88818a207401c408510180ca099431f82b0a1ff00d43d88024a1fb3e2473684e31ec943ee81485ca8a0b14147fb50f98252009287bc84f10c12106420885f0b9d43d630c865ea1e7032444448a9837e22a2873c1c903960092454c3db21cd065e2e788a9032d43c63c8888e90132024877c8250b9d43b601780be8d3708d487583db0d3543ae2cb85cca1d306fc873c71d0779439633a82c2a1c7187c7fb50e19122201286fc27106ee430611682f0843b034c10e90c0a1bb173c4548194a1b716042bf90650956427417748c38106093c86c86f3845a06c2240c0df09011a6e38e81bf07f2165c11c85bf10be21843f987a711220ef41dd81f503ee1cec39c88c3012a19ac35c81170d0a221480881bb0f6a0adc19486f30d3621c286cc08321af093c08750d58f4e1eba869c73b11771eac45d50d1844e08b40d950cf82e20dda866c055050140c681885cca197073c2c050c98d2611fa863c24702a60842862c1af0119430e0ec8580a1830ef415982eea17f21ec0fb50bd81ca0bba85dc8670b9942e630a865ea14b06fc0fb5091a1461072844c7b1011141760e0871b093615ba82dc0e5011141568058814a09b1c6c2b750318e7640a64488860a043005483847b180a2014c11747738ee61ec280cc6130cb540261108872810b00cc068801901093f6e30890a48ae31c6c2b84fd98b2e172a7a4c08f01a2039c1754e99877a23163fe886a91871ce4306873a918300ec82d47cb84b61f2a45fc5bf205122f6205905484371bb410d406d881601b245bc0a1206122d629b90209163130484447e1870e1f823b5c60d0ed517a630685e8915f0c2474c48a38b82424244ec02b20b910962058424912f102c7a447d78ce2))) (q (q (ReplayFast.packedGroup 6 0xb2c83750e98cd61a12869c42320a61a1285ac81720594286025818900d542061718b40a0df0b8c2008b3e863b0b8c18e46d58dfa1b52830c66b0bd1417604b8567089140ce0c681409fe703ec05d4fd185f20c3c5d44e99812e02ec3c4876900dd3676315864c98b331644464c5d80aa2f0a62cc78f171d300e3998ae697db2c841818b1097cb1b0c8384bd786fe27625e2cbc5070e2fea1f2c73307c92f560158423204e01ba5e9d071097213942c04bc7870e0e345a64b1985862c641604bc3806a06a40434bbf82ce45343d1c7a303252ef627190a0971f025405d4b5fa00e193259bc817112d2b1e3388446945b18245634a238a6e14fc5114a25944a26fc29a8a2c966b182437d906e9663171406f8220936726cc1c089b4958f1ae45634b1f83161bec5464b1b8c7601841424b198bee00641424b17832201c257dc62b08552bd628c8af180ae10f2568c09d0ce21122564c5d10ab92b1e37d84db0da92b1609886c5066d2aee2e88562955f010c85a4aaba0a21a22553cc03070e2f1a550c0450c463fda547c189135d29de5b5837f16a9294635c811714a20ca43ee81bb0f3a22640a0838d0da929461c0837f0282427c36a4a4f8c0e40ca282c0430a09293605182c0949718ac0268430948b14648394a358c3e13fc21445058c3e1412519c61f0851224e35c86d490030eac3fcc15903691f9e02a827c85bf14dc16f47e387f21c7443847e18bf210ec25785288f9f1c7439d47cd84a2101a3b6c1d90afd1c0e07080e30049072e0e581c90d5301f403b8024877706fc38e83ba8cc716242e6416b8dea05ac1b5451787c60ad4874403981ca00e417743bd8b2e07da16fc1670dda145a0abc7e50fed00e612980e50eae00e43e787610cc61d8c16f80cb019a055c449867f16ed055e05182f104ca1d740588b9318b6317457983e3077a2a64119815707ce101c1ca8bd914ee455c0de81d90fce314c3d487e082af08cc5c983e305662fb487481bf0fee1fec3f287a922ae07dc5ec859102ae1fe462943bd81461aa216fc2530072028c3e786a90ec61d5c01c82530eba1d8433183bd01ca028c17882650f9e0acc0588c5b18ba2a645c98801072a2f648ab87e30f9a1d341f382df07c61c0c579474d81462b1a1dec2530072028c3e783bd0d530e8c3a643bd8ec6198c3ae8c2d04a6039401c80a305e21f3c3548a3310020e543318265016228d43b68b071632455c3f387e30f521fd41de8a45019629da522c1bd039a07645538b3104660f8c3f0c59103ed0ef658382b3058e2c6c2fb871d07b20a0c1de81bd1fbd1db61298a350f9e039401c80a305e220041ca908115760b1c3f0803300aa1db453b47e180721d743e780e505e21d843548801072a1984331826508de191c6ce8351061a3abc5a8818b0fc128d61a588009467198c3e787570ec62cd41868b969127124c61747038192073453b46a98d52198c3b1830d14bd1aa633187cf0ec62932331c75d0ec2039401c80a305e21f3c05887570cc620041d18395146608e43818a51149e165c44986a914960f9c5578a46912719fc52347039466039401c82f10f9e20041ca83a306f61d743318757146a224c55083e7151e08e405180b10b2e19fc52a8a630dde191c0658a450e5e1c0c455882521d52a860ee82b3151e19fc52b83db1d31224e40083a30eba1d843318757153e28cc01c82b314c20f8c0658893146620041d1875d0ec2198c3ab8a9f14c20f8c2cb8239072a039401c80a305e21f3c05883e7148928d6519823910020e541d1875d0cc61d84072803901460bc43e780b10eae28d454f85970d5229e41f38aaf14c128d651980390f9e20041d1875d0cc61d843ab866108de28d4323830d14c528d61868a650b2e11b47e84a3390020e8c3ae86630ec200e451980cd14820c3451a4a3390020e8c3ae866300721f3c0668a32912708e4875867f10be456c53c48018072028c3e782530e9b101c1f38ac68d530f6c86946638ec21aa4400823f00721f3c15980b11542224c5628aab07c61d341868662958b224c55087610d52200411f825301ca00e405182f10f9e0f9c2038395158a165c2c48af10196076453b4ac5958a2aae57b830d15552b1605180b1155f0f8c0658a4584a6039453b81bd03ee1e9c43085cc91271aa45bd48658cfe2dea331caf717de165c87481bf0cc51d365858b1f15562cdc2cb867f21a51aa6400825301ca00e405182f105662a84354840707ce0b1c2ff874d02ae29123a6c253080e0f3c29f823f04ca173c431885f0fca1fcc8ab88648d532a8429f8801047e0394178826505660e54384874d0d520f3c2e7885f0fe6219656290e917791d361f386a88e1314fc11f915721de1f9a354c0390196094c3b087cf01ca00e405182f1072a0dec550853f0dee200411f8265016229dc0de846d0b9e1984431886110ca1f9445387a71126455c56486a90c8e2c5a354c7090e0e2abc3a686a895932b2c5a9859707c607da563c2c7157717c47604aaf8e5e1cb47c54aa1819a00e253bd0811fbe08bc141906122911fa63f4886a9003094c072803901460bc41328801072a055c20383e7058e17fc522c0cb14873fcc012832f06e920063ab875d047e30d429f85cf10c61f948ab8bcc8f9f00e43ab80e504a60e8488c8763080e1d743b083ef07ce0bc4132827504e6) (ReplayFast.packedGroup 6 0x2ee417c8a2e9af3379416d8f5e94232844188831305f627ca6b0cec31af20a346b04ec385320a2c761525d89261582917cbbb05f228c28a1d26b22852ea6050925c93ab275418982fb061a2732457d22f115e0c4418989ce964b2ea418882fb17492c3e592831105f60c345874b2fa4ea2cbc17a8baea4eb0bec1868b10a4e300e45fcd27106220c345904ba9975e0bdc5fc4b2597522c9417b8b14a4e701841405271965e0c245fc5027a04e01d2937cc310a7e30aa936c31313a1492e073924aa02718b48da90130c9949ae1898311141921b6316886ca07f1bbc81f526984560bc24ead26913aa0bd44fe526985f20c2c58a5267937a0be45364a1b94360be45d75265965e0c2c50d514394360c3c5fc4fd1a28a450a508cfd114220bdc4fe4ba986120bd45d4522fa45e22bc4ea52639d0247847585261847e497e29f85ce81bb004406e525d83fe034292cd25906020c644eb525b94a60c04523525993960c1c57e48bd805622f2404c2451011478e8f189dea43f004c90f5257960a0c644ef525596f60e345b1525387022952928c3c1058d493e14c8b04a48b08f4922524d87022c0a925c0a305d549261068510a15f42bc2e75247a48e0c1418b8afca48f2c0c1808b3ea48b14fc4045243845a043a433d0b710ce2142404c80910a141b6836806ea483154c24b523f96c60c145a0523d809a48a291dc6fd1f9d48e61838b48a46f007c0685235a46a0c1c18289dca46b2cfc18d89d6a4670c6c4f64a9b8dde1c1a060c6ef153502f60608003017948a60159228a463015c834522f861e0c2c592522ba456277418b89caa45b2d8c18b8b04a4570c6418d8b02a45301bc913d027112d48960728249019a043a911c0e505d548861818b46a22f445c0a1521f8032021a90ec2230456043a90dc02b009646d48de806ea4330924107521780ae10ea90ac6b9022e0caa909c02f230f461c21052118c5a1932907c6a7165d483644688172405482e124810ea2ef45dc1af8f0d2413045c8e85207862a2da28b3c04b101e20644088ff90f0a401c8b352059382276c1ed89eca36f0c045bc4411882246da8d5c4cf23552efe29b8bbe832f08fc0cb47cb85aa1f2a45ec60f11791b5630486d49147161c451516f851a45ba850c28f2141480e0178420877b08e41de421b8a66086a900c4d723f1476e11c91da908314cc420515989924562855c60b215547fe0178422a3f7183c80f48018aae2002598c3fd1661163e2c5858ea27b094489e51458a7e45128fac2d523f5479615391f482f305e48f25131852644c28c4c61f23110eee1ed83ba948b13ac52244518b5e1142875c23921d541662059058913b102c44e47d784b61f5a8f7c03723dd47f63058896a3f7025433582b6a3f3184421151f785e20b028fac6150e1a423281fc539207d47c62d591f086d31bbc1b451f38146027c17751f1894a47b28f7c2ad200147b60e7857ea3d708a411282108fc3006c0bb87e0a3d30abc04651e780b608ba8f2c27706ed478e189831b16c5478626e84e31d51477e154808ca3bb18b41364339867a0ce410951db8b16172a475c8eb0c054536299914ca3b3215441c51d78a761654750511b81460b1a421c24f1086446c35448a38a5a228c87b85ca83eb08e40fa46638486198a8eac23903ed474e06c80db0f0e02ea8e8c6b90651210611f884105bd456608c9158a39f060402a8086a39b188476051cb853e02228e4c0010845471e25d8aa0a38b0eac2ae42098412444a819c03704c5130e08c84c32065470e40991c1a0a21a028dfc2a320ed46f67fc877aa377028c162486d90da19328b7c62d22dd46e6436864aa36f047c35f915aa20707c405f5063a206418a3ddc2e30f7544162119105017d46d6316804b052609b28d9c675058d46c601780bf0f22206421051af8cea1a428d6c56722d91e6e3cd841e9007200c20151ab8d6e2a4c8154aab9556226a8d4c23f0b96356c38351a782ce08fc29a91a5a15e172a8d1d03b084946863348839201620a440a8449000610928cfc60f083946760258766a08f411c40a478d817e1e348128144a337139c214506185aa41828ccc5fd0971427e056867708ad3ffe0188fff2059037600c80d081b7036c06e87669537229c3834a9782822a4e84f86d686630dd41bb833104f2180a51eca3d15362a4c2cb8a969537162c2c88a9a9fff3ffc40c51978a8646564248810a3270b8c136519190ee21fa8c7c127096540be20c902ea2cf19348b3806ea31b07641e5518b8cd2434e30790d28d7b1af438e832aa07f16fc2c986cf207e356c382515187da0f2251eca3d22a228fa8c4c4f30851461e881864c944b1c04148864e9447288c5125185809e09b28c1c7130cbd20f641a87968fbb45b441e87dca3031bec324517f812e02ea8bec7590ac545ee0e78582a2f3025c8bc442f8c56013421751798cd2111a8bbc36d050544c63169130a2eb18ac3274fff8f3e05023e9c0970cd23ffc22347bb84da0c7c3e987baa2e706cc15781b4a2e30cac3be83db0dad200e3bb8802a2df0d84171826aa2db047c35f84a0a2d72cc44395169831601c28b3c30704d945961d38562a2c719ac3445161901622b28afc877111545762ee8422a2b70cac3ef87b2a2b3159c25051498c6e2bd288bc7670f2d43be828900ea16b42d44468688a0df)) (q (ReplayFast.packedGroup 6 0x136425f8e9e95af300456b858b17fd15fe114857ea5db108c975c59b25d321544094dfd899e37f27e2cfc5099a3ac2973c1ed0286003405c52e58c3a098a6acc0e5021d2f465e88acb1ab22f02780cf011ea14b8e5818b0b07022bfa970cb03148e0e3458552df980a41aa563c09d158d4b76171921aa5b73fc48475085823218442659084870b0e2c1c28b4ca5b304642669084a5af00ac7ed52d589d6313a90dc293243501b6026806c86ab0d540d950bf847242fa968c52f183d4a862b1855b02e614a2813c8970056409a8b2c03109c63f6a362c3a922c904c63628130a4a7494c56a8b6307ae2f7a92aca7714b1494e92983dd07a62d62929cab307a22b3a8b0c25f0049453e8b081b0a28b29dc9298a629fa30e1c3d14a87950e453c60d853118412bce92a8a5a92df23944b74a3f9d36132c73f43b7947e0c4457988090b9e3f44968885f037e0eda7e8cbc106fe29e2579cc4725a62a64579813b254107d60e0858b03e92a267e8914515113bee2938b9091cb3bec1c688e4a5a72f641bf8a98a3af04ec8eb52d194820dfc5654331872e0cc25c3c3c7170e0f22967cb770a7e296a51fca39047a08dc51f50eb8ac612a42b048c5a1d6231445452758a5649d24b7c96f11e54b36114822d015e3fc2963c6cf0a72164c814404f809e09ba956c15f25594ade29f8fd8a4eb4a3c5c8524391221cd207fc0ff0b9904c609884b6a47b054483a4a13865a4adc1e44a09809e49d2501c033010d26ce50489b3071a0e1c5014a09942626fc1bf8a08a28b06047e891450a7a305a511c181144536f66de82e31b8543ee0f889c894df29d41c08a6e9df723941c088e092df25bc1bf895a9bcb165c87d4c5183aa3792627c12702c12a466288c4f15222a62627c53f0a6e313a548c53315212f6e071806294e729cc1c08a7e954f2f6c5534a438c1e48f2292c4a90a4928e61228239047e28e20bcc17914853b7e76f82e31df53b6e77c82e31db5453e29e853718252a1e5428a870a5e2a32602c22524852f8640492c695b3301456c83db17c12e468a78b90a51f14849474ed78c5a3b5a965c97d12f214cc4ba52c7a58e30aa1dbc7f3076d4b263079228a58f0c145d652658142027c1174f5f9ebe499202dc05b08754b1608792c381ca2c22960c0a9045d496e1c0925aa4bf3fc492f8024a57f0d041e652bd88d2143a95dc07b21cd4ae61969151256f08a41ba5145a28a30b295ac01f02c13fa61c38fe8a25316a42bd4fed8e3a0f648944b478b2e145c7f687fb05b61ea45a34fed87c6145c7f687cea567162c0e088be8edb16a43b6487b88321db44d043bd8b2e21ec1de52b181d60bc2957cf870ba23e32948c46f04313fa6119853d02761b3c3d14a81953a0c445404eef807a023a6e0cdc105b20b2c7774dc19dd20b3c79b4a5f9fd237024a6c38714bd23964728387129914ee29d8a5aa5174a2c5b1525f828e06c28b0d2af036d356e11b83e1080645849514b95860624824f1cb6516860c0c4f147a382ca1bbc3d14b8783aa0b1252fc23f24be356c52f4a9ba5222daa52fc53f1535297652e8a63170e2e5252eca5f14ba2e0a957c1730ab54ab62dc8216a5571f8c38e83db11661ce2427c84f10e94aa67aa85d11eb14a9e1828aaca54b0cd41e452a38d9e1c12950ce631cba13742338e52a53f3a943538ea2a53b07348a8492d88321054496915312454a6e01d8160a5332d8c1bf8b4e8a43106420a852094ef2f1c53b529788321b1430151018a6a2dca54dc7092296440454d4a5d94be2e1c52e48dd91ba180a94ac9370c0524c64988602a52700cc045456f8e3e071c2b7528f9fea149a52fc53d0a72297a4fad28f05ee27d2948c9eb06062d224e7c9cf13cd4a2e9458b40a51f27d417c8a0ca51b073c108528b8606277a5d2c5ad0b0127d65d2830f13e9488629392210a414a2605382c4a50f1fd43d7525b87be20221dcc71d077149161ef838d080543ee87d87ce96230e3492242f596220c2417a8ba496232c4417b8b2097db0b14053810e96cf139c29449f3872a2bfa4e7cb67139b0c0c5a247a38f461c124e5cbed1396273418482f513e527364ee82fd13ad272e5f689cb139a0bdc4e74bed97da0c2c18a82ff167d0de60be83788e7b08cc2cb853f21f61cf2524d25b061a0bec524525780d2452a43dc87b0b953d7e92b830d1ebd27fe17d831313fd449e17d831313dd1bd617d831313e905ae1fd86f5224e05aa942c3131431491e4de830f14fd2f6e1c6837f17b548d62cb83e110cd48860bb84b6a177059486e50a5865a4544114837886d305941b44b4784720f5c8524b0f8b0215ec0e9907090a342ec4284a959532290489d8a949423284491a89e924422da2584cb09161e491c5b482fd168d4a0e592923fa47e2de2940ca5914a60c14530527f824605fa93ec3c3045d49ee37783870e0d2e1e29d853f170d04b6096822ea4f31c8c43852778ac612942b052758c6a10ca936c1d903a212da935c17d06ed478e00d80868f27450c8f140ff8f2603fa8c2c6352309478e8f18b78a37b46f48da5259846e48b61f08402a25f48b45bc50c78b72431a584cb0f248e2c2245dc1c1117644ba915c58508ed481e37b86609ebf49b45824ec393aa496458489e905fe2d1a457c8af24562c2490389e898a3316c54e853518a137960e88fea945f) (ReplayFast.packedGroup 6 0x3bc24353b9848e0544109495392a6454c4c545679cd239bc2b38e6aa76f07240a58212a76b092c1f782128fd308fc95b87e906d12b669708ad8964327441878b20a767277c18a8b62a51b091c94653b189164c8a9d7c3d5258d4eb62db850ea757123499146e38dc61c529d4cec30ec2272a8aac05722aa00dc044527d8a32143a8aac05722aa123402b843b0bde01f413150318b2e08e48184bf197e22c220cac53f02ca0e1c0ca4bf1a13222ba57cc6030cea0bba1b7c36f24f92b665238b0716062a8c5858b0d0a7e48d2569cad915f22b4c1f08bf095f30f4c57c53a78b6214229d0c6c3096d48ee11382ee9f9748ec7e550fda1fa4e8473284d71ce94e8626c84db1ed949261ac92489f9f3a142698e7e9f9b3f3475284d71d653f3626c84e31f9d3c0e1e482c09d470b3c171866b23ba002415b4ba785b63842507c3411e0527de2db851085ff0bfc50789f706a63d4426c8e5e941f135c2718ea293ef3ac426c8fcc85ff0d441ad93a085fb27dc17f82fd141d27de5d3831513ed4e5e33a9396a74b00c421053a387de371a9d0cf5109ae3d729cfc6b906554e76305862d230d4e6e1ad83591cd94e660f0811502854e5e8d982c3014e0bc29cac03109be42a29c9c037010d1a2e0b8868a84df1ae413750a7a14e04fa9c8cb0513be01a452d5063a0c647f258bc353068e4112512c62d14490a3e025828f162d1f163e287d1063d1ee63108262863b0a3435382db0c5a181c3b682e30f8a1ee480387d104d6192c1c0831ca67b120c9914821a67a20823d7c1210f5d4e3e13882f0a71b0eb43e6482d85a61a24416904aa71706fc1ed81f69177164445d5103812e440a9c4c4dd23fd1db617191f484cf06ec12c86b9022e1ed43b3826723a112ae252876c83a7074c255857c953b2a9c54e532d806a4cb29c3c3fb02ca1eb280cd2f720314e161ca8406a7070e8420353818c162f520abc15706d54dfe16092c1814e4b02098c13122a549fe70e86fd1c41495693f822ea17342e492a537d8c1e182c3088fd6a6f717dc2f88658a6f305d40968374a6ef0cbc1b85375a1ce083a918c48324614dce01681eb017d451631b82ad0c3219743ac865ea1730ffc8a243298e1a42e2137c62d06c20a4432788791ff206ec137800b06514dc60209000a20f441c44b45158a2a292a9b7d36f1c9e132c722536f89c6133478f45e7875a179a370c597047240a236dc6e10db6180a9b6c637086d4d762d68c4083af075c9ae536b99e633ac26f8ca4a6d30d641a383c8a6934d242c05367a02a10aa9b2c253080d438639c90e108054d8e2528c1688ab180c22a85809ab70e046ad51ed8d8647b20ecc1d907912bc631b8af0a6c322148745003a0064cea9afcd07146a31e29a4c4170c364d229aec1d30049160e0ec8582a6b716b42bd50558c2241529acc5c10b7e309295ac0132569010e02184f51fed4d5e01e80d0a69717142e0934aa6ab1374692535395ea34529a8c1ed10564d3e42b859c807f00fc7fb53498ce6180a57ac02f267640ec2104671991e4d246458c610bf22bd204ec5c50b820274338844a99ab0d1466a4af595ea3242997d341265e4d122dac5c10b7e16bc2da8c24a69b205420e534b903e4054414880f088a000c210533b8b8a170499d5349991e31f46458a4519214d162e085bf26894156265842320aa4d1e2e085c30d6e12728ecc5c10b861adc263934723b212729a3c5c10b7e1cb4263859aa68717042e184cb0d6e4d0c21253458e5a166a9a1d05509394d062e285c10cd2110a99fc18b0a852bee2e285c315f54cf64258542a677025c2225339a0aa4cca99bc1ed266647642ce533583da1672999c5c10b86046424f5331888a4cbe80b8852a65b049c012532b8b7e171460741c3809a10b204dd01101360ae40e18766a0d701dc83553298cd21122428c24510a1472e01b805523954c8e0309322a64f0fcc3a553259fbe0a12991c63b08754c76178931d05d94c862fb85f10cbd22d611d806911694c7e17682ef01d60a0a98dd31b01754c7607382c6a6371f443c451e9835e47a202dd0690c6e016c03082f0a63308d41f180b703ed4c5e0a5815b21394c561f081f4a617184c32c5023a2fe408c8bc52ff8486173a03ac68721e202f2039c075000201ca2d0c4e1205a4ba42d052bb8c221df435c8a92819f056c0678216a47b1d7c2da92ff02a2085c1f7849326264bfc12685b502a208443af821723d60fcc1f78493247a4aec04088aea5774c2c95d88aea0af415c1085313874e22ba988d10d05e14c3e012909d00aa0bc2986c417082611da985c417082617fc2fa869108ed4c2649382fb12794c1e0b881b0a60b03343c953038bf21962980c69510e14bfe3af80cd25fb1d8c3c94fc59f8a3eda97dc92700494be628885090dba12e297bc5ef0bee1a4297ac05701114bce11a83e3016e22ea939c5b70e95433e1d590ce828b04d484a413f828a001409f52038c6e197232dc6130bee1c4432d4af987aa2be2766c289052e3b32850c0292141480630792028437161c10d4369870e0da2240c69d0901474e0159200a2b718ec93950dba246436a610c09323a5304e12e915a980330046098c2d0a5a3082978c1590a21309e6158c270b162b8a977c0150036022a968c03725c9304e600853925a1300660b8c1b0a66304a5ffc8b10982)))) (q (q (ReplayFast.packedGroup 6 0x23ec48289090a5a0ff438d93008a5b105420c86ed0dde4f1a15ac6c9004217fc29b82b500d225b41ac8347058a12841e3852c8a6f171c20b8419082114d634e916a8943104c20b84190a621c7438d87170af625944cf890511da0f9c39e81371ece3dd47bd91a109410ad62838417083209141ef90b720522184435871b1122202c2bd853511d907360f986c90b7204d45ca81cd0b1218bc4cf88ed056a0f7c58842b58c5e2e542c4806912da25141f78217019a0be42e641cd826a141c49381cd216e172c4b68243047e0fbc89188ca839b2e54430886b1122202c15a823f0a6a25b49da81cd14a219fc4d5873907b21d844b3453587be49144ca899e856b2e54476871b0e720f641ef88e312da07349da41f389f607cc0af8535056a14dc317cb950b1224ba15acb950d9200842ff85370b12267c476823f0c5e0e34034896d128a0fbc9da81cd12ca0ad41628e328c5f141c20a8419177e1e8c29ec99122a6255a29bc3591cdd14d65ca86c90a0e00842ff853507b20f7c034896d058a4ed40e6896511c61c6c2c4823f1c6e172c169924310c114d61a38b950c0217d401085ff0bf6105c20c88dd126e24bc2c483531d363a4c7248e5d0d7e1f1c1c68e3700d20b1227dc50709f600720f9c6c90b8e12ec20c85210a0607cc1e78343133608d474d8e49023e14c438d87dd0d7914c628386e1205208fc46c41f38b8e105c20c81f31cde10462bd890683e71b242e385bf0a0e104c20a84170832266c11a8e9b1cfe3a4c74481f3076214c446c8905047e1c6c2e5885f10c2224420887348a63105474484171d26104c73f84191d361b242df850704720f8c2e5885f10c2224420887350e3624ba208ccb10e5619a430783471c920974208862f0c6221c20f9c4130b8e08d473f86c90a0e00842ff853111c623fc4b2823f03820f848ed806910c20b243d388911c6e07cc81c8a508a63171c11a80210bfe0f5403482c91c6e0ecc1a38e488a5b0f8c1ec88fe8a430074283c52b0a4214b4283875b12f1141e2838531134e25d2296c5c7259625d429685070a562472298c4190a56269446d4507934a14ac30085f50bfe17ec29a853111d6264c283875b279a265c29e898a8a0f26942958413083214dc283835b0a1114de29889030bfe17ec2fa860111d626940118413002e10644c5816102763f7473f84bd1cf514c64d2852b0a6e4f2c298453791ce14dc4be45358a6a25d248ec91d12e5269e4be852f12e526964d289a90b8e4b2c7e089a90a5624744d385358a6a239a7e0c9a90a5614844ba852d12e52ffe8ca841e935325e44d489a694a31cd44d5c71d0e3625924d4c5b112e614bc3ad897c8a63239c2988972934f25d44d2c52b0a41268e18d83071345247620984190dca24724d1c069128526869df8940933b1a544c349958e361ce24c2c02d14a11f1e08f83b306561f1c825491d82b21432251c5c30b82128a46dc41302b2142200ec927003a25b4187831111a612544bd401d803a234c46d891d26c90076011801d0042005c97d82f9061e257e034893c92b318ac83148db882610641ac83570a1a236c4b9491d86a20d4c46d908312e5246e30788969233105c20c8757122b15ec4d04913a06a108a488c68520a6225a47bd22700e1013e31a804e91b7104c20c84c11f5a233675384cd1f8122d68a989968eef25748a989988b9b16142cb85891199148e373874a867314ac5ff424b82e6148a11ac907134e2432034c069007225b2034c96d067208d4034876111a6236c12588d30b0a0fbc3ae8165047606041fd835f277e00742fd8415082e10643b18dc706f60e84141917b21820bc429480d3116a16fc2e6885f10621ddc47b891b24ae26a247bc3191226245448b891d219215b442048db91a6092c1f7891911e2371c1d0831911b5092e484831311f101a611a896d11a6092c20a84191222454c88c83950ec223dc48d89950eba01a40b389a90ec614dc1c790dd134523de18c93a311ed244647e83ef1b8e0e8448883190ec22562125c96d046a092c47e88e112330fbc1d18dc6849725b488c823511a6092c47b876106322422125c24b12d908d64b6833911ae08d21cec39d1f3d23a620a84190b7e170c2e2898511d2260c2a793c48a47105420c854f0a4508d611a892691df008c00e8021002e4bea11ac7610469198e20b841912be160c4bb423591a6161418980b7082e10644d583e3046a26742c1876312ce268c38e9031059e231211ac235038207dc3d388610cc61d8c4d148d78eae25b2125c24b270923364668b9511ad0ce64b68339261922d648c89a5134623bc4c9864711694f36209841902be142219cd3c9049600742fd833905064e161f793848673092c01085ff0672101c1f493cc86730084178822b049617fc1f783391fc24f3616382eca793092c1d083ef080d4c364b68021002e034498649a7a792269a9e5c41308321b9428353c791fa454c481530da78e4c342fa85ff0ec21a429e4c58b13414f1e986868d277e1d8c24b499b882e10642bd4907920e16442cb899a920f241c2c48904a78b05cc29153c3856623129e0c6e70a0d3df67be8f8b098a3da22d3c5a717291f3e1ed87cea6b7105c20c935aa77f105420b93baa247033410b4b95839e448a468cb95119e0bdc4684b95861e2e529dec415083205940b38952a777) (q (ReplayFast.packedGroup 6 0x157c00e40c18eaa03020b1c97d0092105420c81c081831d4c06040d7809225ca060c97b0182235c188892e818325e44be80490a0e035c469848d02c61a4c34a8981127e086c2c3806903e60e0485b88630d4a03020b1c04902c625ca0e0c6ed0dde254a0b1c71f0b820fe44be8507082a106410d85870b92217c43886ef129e454c4ba40d990e2217c2e440d7838e1c7c2e083f912fa0124283824325fe217c06b86ed1146036206bc0d712f9036643886930d2a26844c040d78b82268c28392ff10d6090c20a8419038214a40b187ad01ae03640f993bf0b99070628392ff10be1bbc4388695127a0c6c03441958d261a744a44193882a106437686ef0a7901264be8193032a25e402481c111ce498443188a7082a10648a985070826253c0b28387038a04d437787050d924eb20e2c23f215d07060ca8049082610642b085b7278106563aa80488327012420984190dce05649d641458c0217d42ff85fb082a106437686ef11d6454c470413781ca4e3a024c413083201240ac81370aaa4e9a09bc04902b2141c4bc909b074e25fc09b88ef12fa0c3c469824f01064c1c92d894e826f25b43b08069261225ea06fc083211d012602489790926037c4808507003a15244bf875f082610640af85b30a1e04dc473823d02731d8c4b641378b4e04dc20a8417028a04e4115848712e104e6364824d042604e41e7880511221cdc24489870cfe24a20b3c3eb223d051638d8976827300842ff93b5042625b41e783eb08060b1c45788d1221e25ba09bc5c511ce25f44bd897511a625dc0b386ed0d26036411d871b026e21cc804884510660b7c2b6847e826f0fdc1fe895e81bf01244bc81dd0042005c06f849301a1037e2fa85ff01be124434840df8826105c2d884768093239c4bf804901be04dc09c806912da141c2cb82390b96217c3f98145133e25140c98135032a259428b892e832b141c2cb82390b96218c45387e50f420f9c0e089570fd2455c0ca927b064e0a4c1ae83a1122d07061f38395065a0d720c9c5070b2e08e42e588610f4e218c3d08415083206144b281c10326469c0b2853c83830f9c01085ff06f6101c1628223079506161ed9092828b105c20c91288273141c2cb82390b9621843d38413082e106491a838d133e160c2d48969028a143a09bc5070b2e08e42e588611122217c42684090e3607042b88185026e04e40e2896d07ee0f8491a83bd0e760e3416d88c9039a308407a9022838b070438d85070b2e08e42e58861112207141f183bd05b61cea0e2c71b03c2141c2cb82390b9620942df81c483e7105420c895122a6260a0e2c3ff00d207143b0893483c318042fa85ff0bf64a520e6c5070472172c43585bf082a106445f938702ce22d44ad41858b2e070428382390b9621843d3931500d207d41f1896d079e061428382390b9621ac2df892107fa035c45f938702ce24b20c2c185119d071649083fd0d2a21cc37686ef1259061612985070b96218c3d084150832101c1bd83950326469c0b181650a522552024c0df0826106402481cd11b1012606f8413083201240e6890a809308fc4bf80df0b8e141c2098417083201243d088630b961614287815f082101264bf80df082a106402491530b8e141c2b0801c809301241bd838712de4e8c47e4049847e141c2098419030a143c2c285cb10c6229c02481950b7223f20c2c507026a057c0c9816511f9012611f85bf0a0e102420984190fca01240c281e102ca1bbc1b4927b22ae064c382825d022e1824149862d009604d4014902b0a1e1e5c2c28ff903761ed42e591dd038a217c34c87e283c3104c20c88fd039b057c2dc850e830b1aec365870480931f94283823f0092064c0b2894e8093141c11f85bf0976104c20c81350052143c2c285cb10be21ac024811502861e5c0dd818512ee071c4a781c58dde0da49cf8704830b102420b84190b0616ac47f88c711fa07148ce9156809321342c280290976141c20b8419209a25dc2c185ab11fe14b447e87e30e0e0da49c3915705ce189c08b8049052609b40a1879d0f7d037e364818511ea26b406f926110c6229c0f0837b071a4e8c4b640df830a26b447a86c9121a13ec283841508320734034896d12960ff40f988ab03c20e1c4ae91531332059c48c92b301a6037c7f2898883e7141c20b8419104a476c48a41e18a0e105420c81e0839b08fc283841508320e340e681e18e0a45343778776839b141c45588ad104a202c8ed840310f60f4c4b541858d9212ec0f981cd09f60ad40c2806903c223e4283841708320f8491a85970a620e3438d857b11d9078620b841912160f842cb85310e3615ec4cf418583e6073427d86c90b8e141c20b84190af608d40c2896d147242dc431886110d6229c448880b03c2242c4cf83e11329078628381e111b214b41c6870483c30f849168995071a23b20c2c419082e15ec25d82b50d9216fc28384a1079e1d840c288f311da236446f88f10e36476c1ed83fd0d2a217c43886ed0dde18bc47041858ec20f3c20c84170af616fc28386010bea17fc2fd823f0b96217c29b83db03c24a54283823f0b96218c4538185229a1c14377894f0c5f105420c9153072a284c4b145cd882a106449c9153128506161bd8387030a173449d8a131271173628383fd117e034c06f8fe512c2284c4a845379216) (ReplayFast.packedGroup 6 0x47bc15582a11b0e3cdc767804b04d21efc3de87830fda13043708e730dfe0d6c7ca4269a0820a1c3278f9123de361c1508ecf00960aac79b81910c4609a41af83611e1a0d1c1a28f951ce61bfc26d802909821e0481287ed1096130c1c985451efe0bdc2898ac504da12d4817918d0c4a13b48618677252d09a6025826905f20bdc03986e90721193e36d90410c46193c43c888111063fe40dd879d0f061fc435e8f370dc2361c14f8ecf0e0639cc0c6839305ee477428b84bb08511c0e1ad83451f2a3c34376c60904dd1b860c88073061e0e4a35ed04105520d441a98d871ce63e5435e84c08c9f1b6c82084fb0d3e193c79b82a906a20e9c1d083a91b0e39cc0c58a808c9f1b6c27d86e11f2a1824327862d1d9e0a7c6c383130622064403983930dd31fb43c046e18db60d6c1a38e731e1a063437087eb0fde3fe43c186e91b0e0a7c767862d06c20bec13546e9831a0c4c03946e186220e4a36dc7010df63cdc1a98f948d9b00dc3dc46c9853218b48b346bd808e01340258f711d9e18ec14e917705051aee271877d208647e2354c1f9045d0e7e1cf86a91d3e137473d46a9898a131c742439f947e3ab21b7c10d020a05c41cf90b3045e0edc9bc836f039602a40ed46a58e3a0f6c3704179872e05e234ec10b06591a663588697a6061ba2331c00d000a02ea329cdb9053e34fa328c2a71e8918c61f088508c5f18d43da46038d720d84904901b0da9180695282368bff18445de45fb937626e429989be8beb18e432e45cd83da4e522e5d19908ad172601890a68b6700c43cd45ab8d7215222d3c6d70bca403a2c6ca1f0b2628a22c1c019011115c636382368adb081c047441f8062107a2afc2ab2081152630884dd0e5a411c212453d856e06ca29bc6130d21017e02f91e68a6b16449794531849203342dc852d88260842162c0ad0cee0b12292c0ef26211486123907f041d03b607680248487090c96345178002002c0a04507859a1f148fa44fb8ca6176432844c1805245a200bc01715f1128600b91248937005c996447f802e1b6a22ac01708a9075e00b81d68833005c9ba4417802e4c3a20ac01721e5104e00b90e68823005c98b4409802e4b6a201c01725990cc600b833087ff005c8b043bd802e31420bcc01702f10eee00b925e876f005c4214339802e1aa20e5c01703950cde00b87028293005c0a4432d802e206a173c01721fd0b7e00b90788593005c44442b7802e3fc215ac0171fe9092e00b8fea804b005c0124237802e180a11ac9ff145d087608b86b91825086e11c8de4842708e41de41f5805e107a0f9c54b0a490786308938882df05bc835417582ea4dda0e2c017213907061ff83b6832b00b497340ff848603fa0b5c5c302d5064e11992b6830b094c9c14163802e020c96d41458a32443209cc2cf0f7503662f091c281af40d421040c1985e2b842c88c2480d3137c2668f4a8093130445883391199008e02693808043121c24b4017802e00844b6831111dd005e00b875912f500863ae8016803b00ac47b401780461d544bf801701ae16340344017804225e42908139003a035c4be86cf0c0217d402486e90a0e104c20c83ff002e092c47292a90ba20d44843401781ae25f43678016803b035c4be86cf082a10648a980c1002f174406b86010bea01243748017083200747e140c1882a10648a980490ab501a600b86628043012429085c70041008e29080490043105420c92a0803b25d424d8662802f01244b9801d002e124c20a8419030a454c91e85a712fa058c09c871d07fe0f544728021048208f446540218d9e141c20190e1100e163445381932545005e00b8900803b25e400e804912e625f40b1871d0c0217d402480c10dd20ec42838023004217fc3678593038a0704034833705923c9c77f83b30e72078445c401d809225cc00e81c112fa058c20a84190d9e25e406c86ef0a5205cc0a28fed124503662c281950b7e1c741fc850701b1078641285c8832b07140348415082e10640f08195090e08b42944195832a267449f41e1838a1d844b641c58e3a09149d741c1882a10648a9801d8092141c2ad801c830b48f40e04163818225fa00bc0c112fe012400b859912e5005e00b804902c608e411b81391319058e0e281e111d2005c024898102c60f6c4be871d037e0fe40f9894100d207d4349869704261ff40c2821d0f59084e0248017131e141c43585cb0ebe26320c2c3db037e1eac3fe81f7030a22a404a802d02260b3415b87c9028107d61ed871d037e0fe43a792ab0f56202c3fe86cd03ee061492c8985077507ce1ed871d037e0fe42838413082e1a743a7887310ea1eac412889103ee172c3e780b1003a263433d85d108ed078600b8049277e1234245894111aa0c1c4c741cd8b8a14d20e2c0170762012401085ff058e24ac0e2894100d20c3c85e88d4838b4ef411981bf0a2e1fec3d48b312632260424688d4802f0f6c4be871d03ba18042fa804901821ba41d885070046104c00b84190d9e1ce437088b30fe607140b081cd1f01071602486010bea0304374897d038a104c1ed86cf08323e04283871d0e7222cc3f986e103ba0ec40e6c1cd07fe0fd20e6c06912da1d8c30085f50bfe17ec4a385171261071638e897d07b61b3c39c88b90f5204d484a896d07460d5c3e640c1a6b603020e0c0490a0e))) (q (q (ReplayFast.packedGroup 6 0x1e4c12f8273050e008c14e829f04ea09c48f983ff11220ba430080cd00d30ba48f982e1011e00e4234808f01e24194249810b091a11b434e83bb02564c8c2bd88d300d20c4403986e50a1d01ce18886f70f923df435384fb184e01cc6c143118e720c4430d406980d23cbc0268d7091a70c8c79b4891a3e6097c44888d1a17a0344467d3c90f252246174827504e6180412f889127924c12448c08f0072494a3e3c9b3061e186e5e28a7c80471abc0114327833a0694117402384be22e414e80230eae101c452923a8047008c0e0d0bd2285008e139827104ea233c13082b305d219d445286011122005c30d842920ca007c0548ba50f26098414f829d04be0a1c0788c0521b2043c249848d08ce11ac124932324a6008c1ae87c7064e4a5c28785290ac62a1c0e08ad71f05008e1a281610d8e12ec25384eb17223dbc7c28f6500463602467c25f11a2426417884a1119e1fba468d1f304be09d4139889107fe42f417780d1119f089c23a93b6919b0bc4176822b07924e5a465cb1d162a2aa45998b471671206e40d814b094123267308d7b03163d4a451cf391e6a1bec79846ed8dfa1bb240dc2f10942089c8a345358f4202c4068808f079614d46e088c705f20c4c5dd8ac117462edc53681bf0b2e14fc85f453581621e8433d8475223a228c40d8534918f202c17d89b1070e27ba451c7a110160bec40d867f1401202e4e38a0b145628c45a389fc8a6b0be45dd8ac10a6a2ed23d0c80b0f420be45dd83e315811e864e383e3146101be136806f11461e82136cd8705b634fa037c06f04da009c6f347ef807a3d223d0cdf30f42379a037c04b04da01bc8de8f688f431fbc17d87a0918336e416d8ece9177028c78140a18142034245cc2f1094208ac17688a5272e0ccc8a848b5a49644d2459c8a3032922c64568a83151a0f6453748ab911222aa456c2d905ae36cc0c48d4891572f8c1ec8c06914b18748d748a385b603ec6c34601898218041ff489190d60ffa444c2d905ae49fa43dc34726d20dd458c41419f22050413446e18dc20b6416b8de28f371e6c6f94805880220141898ad288531d4434842cb88520b2c16b8dbe90d746cc300c1d10c0120b64168311248d16ce7968f330b663942422c19103123a92421cf411eae39842d9c4df0b6520ce0c88189273520b64da831314fd206e18982fb1386280445d89f890170c4c17d89c307c62802370cddb05b63cda329c6530312369a214cddb059a3ba2191c4291f2101a66b88f351e5a3944305806917a909a61348f86832b361c7c88f371ed6065430586e11ce501ce44088830f061f54039832325a60dfc5e8480783a208ba300c2bd04c218023dfd185166e1efa184c30916411eb600d841687bb0f743d68ad487bb0f7c1ee8ae68d931b2444b405d814601748894805938a0f8c50a47f38fe61f1230dc61b0e7e1a423f9c45d090d1fbe3d083132435017605188c104020174196430b9b8e1e4a184c309061628323f6cbf3061e285a3f5c04b00dd1f769918f608f9f4ec46f447c998320c445f947c78976158c87e47c5a5fa125a3dec8a5080d1eee171826d809600ac037877b0f0a3fe440c826d0bb2225a3d6c3e317f91eae30591868f43012c31682990056182c3d047a98c16484a3d1c48b086d1e86809864d05f241b23cec1a1035a08ba3cdc6fd1bed1e5e3ae930a8f1b4e344fa4781892a2c923bbc413045d1d3e5028a1d0702283239ec9dd13b20e044f5473b8eba1d843304739954e29cc54e4121824221d239bc38114f91cd642585408e5719ac416471f82b20d7238bc09703da00b43c644b985e2272a229c337004a12e406281d708a602ba299cb7b16e614cc5bb47038b2e162456f46f383aa1ba60e880248dc3062414a90268db7009c7f946d5844e1bca35ec171045d193e0a381550389151612780e5045d145653382fb14b513b65ce82fb169d130615d82ee86ab184c901429b89a2150a137c3550371065679b835b1f2a1bf430483451e1a1ae40ca8f6b25ae09bc26b84cb1d9e3e1c7bf829b028a3dc214dc6fd053625620cacf371f2a1bf431f81411f0e1c541348b7a8283011431181411ff639ca0a0c4c11f2a410414381411e6e0cec14e82a91e1a3b3c6c386b9022e012c01484ed0f0e1e5c2348df5154203ec23284bb032a3e32276c25d1ff206ec8ee832b05c20b8c1d88ef320ca0b047bb8091081e1d9a260c35b06a63cdc0a08e728133045c35c8611205a3ffc4078819102a06ec80b879f10ee48241958ac70efa1b5c0b281bf115208cc3fd88bb0442026422244b589e2463a214ce731b0e3dc41c8877b0f0a405440c84291f1a12d47b581411f0e14547bf84ed154112d68fe8d868853361c1c88785103210a46fa84691ed6137c85544298b0a361c1c8878510321dec80a829b0052062409a837b016207b48fe82171ed605047c381b709aa145459a8a3b1efe13cc7ca4391809a0a6c17b41418c4605046c38429146a12ec27384f91f2a3dfc7c686b7098237d41c8879d113e12d2260c1411b0e28d47ca86230852139c7bf86b709f23e3425d84611eee456441a8899096b1b548f78f90872300b40f6902a828305043cb8835154213fc27384f91f2a3dfc7c686b722b211647bb41418052062455084bb09ce050408c8f7e85ef0624014807084d34104143864f1f22) (ReplayFast.packedGroup 6 0x417c69e44b19af212c416d86e08963377437d8de085b307fc011874703fe008c1a582b105d209cc1f690650a461d443aa8aa10ac60b6423b8323a3e60c8c1ff42d99542008c1ac83570a6907fe0ff829f05b107fe011834b056209d413982e903fe1e4c130834106ae11b490e810f180a482c12a83f5057a0aec11b83ff026612b425885bc872347cc2b683ba83ff1e4c011834b05620ba4139827506b209841a0835703fe230c90e810f180a482c12a83f5057a0aec11b83ff026612b4257855d0e2a1d920ffc02306960ac4174827306b2097c1ab91f307fe058c1c881ff06464af20ffc02303fe0d2c1ac871505d21ce43ad855c8e730ad4085822e83ff0f040ff439185d2008c1ac835707221d9412a812b25790e46011835906ae2a84249839083ff07fc1fa46e1a1f23d4a36ec6dd09be13847a146dd9e7a138c7ac460189ba3972291c5230c021b7488487632522125a36ec75711491a766248c4d0b2e2baa33ccdaf059a38da32aceed059a377a329c4e309c23ea2326ce35059a36b230dc4d909b613547d946018bf642f43c945fb804616ce3a288a48a6b01243e44523806e0a7c45c452185760f0415b822e8a132a441898a230bf513ee4db8313151510ee0eb8580879711b4284439181ca1f242b180490647042c09542f7a72e0bb216bc675046d0b2e5e48313140905fe00f817e84d30e843c94195943a0c4c6184185940e26f43848a2a80d300dc25082f10036416a011c02300d20bd43b08023165d01a60118069092a1d8418440af85321eaa034c02324e23d7a011c0690ec202bc4fa8185032a297c01182ab0dc202bc03486570ec20a848f7825f05e2128411380a701d605d41dd87c6832b01a4057819504631d844fa4195815e008c150825f05e212841138268815f1254034c18500460aac13080af032a297c0348a11058a1d8c203875d044e196431b802083a7089c116864f03610656057818500d208c45084069815e01a20c2c023054206140ca87610caa27d412f82ed05e21284053886a832b0614011819514221d5c97b8796832b0614034c023054201a43c9418580461aac057c0230542061402ed0991649008e12f802305ae017415480af14be0b140e989f50ec64e342038761010e089c02b80208283228c0a08f930dfe3e120a0c6fd0e023e22057c05d05520b5c011825f015e0b2c0e989f50ec64f249c68757080e1d8490f875d044605e41e58235118e0be41898bae815f017401191370032074c3c6939280bb008c0e989f500460b5c0578a5f03a60e84203876100ba0ac4370875d0446089443d82350f360b6c0a08194815f074c16b802304be09844fa83a10eae101c3b082b10d22088c11388a50ce602bc0bc8b1b0fe50b5e0e9846f004627d4118c25f04c21d8c9e4938d07421d5c2038761011e0344050875d046208940528679046a0cc429a41d3830a008c3c04073a4fa1582037ca93028501769e487570ec21e82011c28700e61a7c01187530ebe017484c825f09420bc4113826910360b5c03781411542116423281d305b637c46f988c10c5a37ac33486070182193438191c110f901be02e802305ae097c250909905e2089c039875f04d2230440d82ed014e05e43a9875900d2034c170806e84db10ec21c85f70a3209b2037c28700de019415486e10e9e0c3c56a8bf717fa02dc2cb80fe85b342643c942d780ba01a417882272132097c25080730ea609a440d83dc84db0b1c199813284d313ec3f7407380ba426489087c480d30e843de405d80460a1c14e829f04e20174370806904da01cc34f87590ec209a45508141092a122c16d93231be637a43038d9d0f8e22040ac87830722369a134c69f04da065416d8df31bce00ac3d5862b0f9d01ce011805d053e297c17480732792482c3c94073804601740348a5f05d209d4139860120ca01cc550826908ca050416d8df31be21a9c3c987c50ec6442c613426995420a7c136829d0dc2099486c8493091a1194991852305ae09a416d8df31bde1a9c0c88a8a85af2a8427385010af60c8c16d8df10ca628f2039c02300ba0a7c034829d0dc209c40398793271a1d740ca82db1be61a9c6188a8b070e2f220cac8b31be901ce011805d053e01a414e8287275603c4136819505b6379c5218de880d3008c02e8a5f05d209d41398601053a1b84138829f080201a43ac87530ec222ac1ad88b10a42494a034c023053e017452f82e904ea09cc3008069119e01ca0a7d2ad154101ce011805d14be0ba413a82730c020b6416b829f00d20a7437080731542119470c814f0a4620143b1938d092e442c51e414f85b20b5c6a488ad03221404709407384c2008c02e8a5f05d209d4139860120ca0b6416b829f1a9238740348e0b053a1b841438e030f261f143b1875708f211dc8fe880f1032405c3c2807307fe024415f8447088a08dc2f0856520c616f436e888880e74194705801f058e199422384430012159417b85bd029e36ca034c039021e0924929405d84e609c414e802304be47cc1ff811100d21d643b084690c360ba403982d9092a0174068846d03ba104c9dc87c70b65186e8f982ef217a089c06884fb88da4eda039c11105d2125402e80d108da077420993b90f8e210a034d1f304be2344448827323e60ffc1388275053e0a74011825f050e0ba430080692792)) (q (ReplayFast.packedGroup 6 0x6f60118745032a008c0108033175211cc23a80ff142219ec3b183570c3a0d641a0839b07de09dc89a852b243e027c2888251201a30020cac0230e8a119c010807f0c3a148401183ef06820c4c14f83730ec6094c03c88a50d2219cc2fe835906ae4bdc1c88083020a11ac246843b242e03fc2c3856d032a0f3432a8679037a14449108c010af63f243298c18837b08e401183cf0a56158c2b085cf0976143c28d8861045e1e9c0de91d5059a3bfc77286031df90f3607f8587184e1c0c17d8bb2873746bc1e6439182120082189c3a10a41023e04780a307d20b020bfc341079a07540e883fe803300640bf402180421d8407f89f5092a0082186c30d14160be45d1430d86260bec4f84279a24e09e20c2d22f06260bec50040218a42008c1f7852100460fc40104163a4ce0c4c17d89b0804303fc0b189d50042148401183e707420d043b18359030a1d741ce9045046a14242b082770cf60b6c1c88e110dfa38520c2c5210eba03fc0b189d50a420e84158802307ce2c64132876306ae097c0108235030a44f420182b7089e125a13cca0705f22e8213bc023079e09dc40582f9176e2eec560821b174509de01183cf06260bec4e18a0113e2086c4fd416382c600842908253021e03842b8825f02f1058e2b885210eba00842498253021e038407f802306ae0d2c12f8163056209940cac587032a30c454587091791065617d84ed0a2a1c245d840218a42008c1f78521032a008c07f830d13aa4d5c04f80a507360ac413b876304f20d04822843d00410c360ca80ff018a032c0bc8b2e832b11a401e8023061a03fc4ea8521032a0eb43b1825105622c6c2c6835707761b540528020832b03fc18689d5004614841a587630eba06520c2c71b030a0be45db8ba10e1229b238dc31305f627ec4d8870913dd0c36011852107e20c32363c05f0879161e5d682fb18550c3606680c50a42094c0118359007a02c407f83e70eba0d5c1a587630812040c237846d08be12a4288858715122c6c1588ec1020e0c34465863d852a0a246b1430d81fe0bec1868a49253e2a9409d8b128b0f144407f8023079e49d42b6928f0a4604ac2598581037a15ec6198213185515ee17d84ed0a2a2ecc5d88fe91755148e288857b0092161a254c46d019a03142b185610a1e0ad425492770a4516360088ba91fbd15c607f8b2e8adb2afc17d8ae28a470c2493281da8a4303fc59244af85b2062416d8d98895b359c16788c887831bbc6ad43919bba0b6c7a943098216040c11742cba5ee4c7a121c019048503fe16580ff0ec23d7c01c82cb81fe0702136c24f01ca0f04290822f019601f460241c1861212545fc40ff83821d8407f82ef04da1ce40e9426d81fe1ce40e080ff05de008c13687470ea60fd4208875f0eb20bb4138805901ce08b411590bd22120d0414e825f06b20ffc09982cb0046083422f8469264649d48758581249207fa164c4df073d0af61cf84e3210d074e1d381d284db03fc177822b257e008a07fc1c10ea607043b080fe848700443d640ff80460b2414f81c1006e128400f82f1045a089c069801b24d242648908759055201941ab834104c20d6486f8133072206d4136875f0c7a12b415e823707ea114412190c7016214ac01183cf095e0c3c5fe8bf717ea162407f44af941a1d3c4048a18848714ac0ffc023079e1fb40ff830f17ee2ff45fd8bf50e36090a0ffc74f03fd0e46164829f006e128400d9099010d0ba62718e14859307043b081c10ea607043af80230eb20b241a582b104ea09cc1c842bd84c20af415d823707fe1b1c25782e887230d5c1a581b720fe0d6412f83410eb2125424583910a460fd412390c7229d148e13082bd057608dc1ff84ad0d8d07fe50c81ff141912b63f082e9895a156a164c02306960ac4174827304ea437c1ac835703821d1c3af849509164c8c2b8906507ea0b2429187c70ad9148e8be85610b7211dc8f58b668593008c1a582b105d209cc1ac825f06ae47cc106820708d20ffc164812b0ac2143c291457186b209841a082bd0b1a15c23a3c6af038116361f582bb04ae04ac1ff458795ba300460b913b1829148e02487ec83ff219c2c685870b1228820e0c1ff0e72148c9e481c08e730a7c176452383fe148c01183570682097c1a58359217a0bbc115822d01ce1b540e280d1026607043b1875d059743ac2b6873905b60b3c6e18da11b9234e458f8dc483ff07fc01c87630596448424b42cb83fe0b2c128802307ce41941d087630072097c1ac826106820d5c14f827504e60ba41dd82bf046e1b1c0db814500411ce638a84fb151a142e4228d5d031a366227dd0f91f950b6682f8d37031a350a165c1ff0eba07fc1d08763007244640cac19509f60b2c4a69285185507fe291802306ae0d04130825f069607fc1f683f320ca0b6414f926909420bc484c92b1116a089c1168133010e06d48cd850a85b30b643c9450b80461d1c23b4323899a138c7064311825641c216cc02306960ac4174825f06ae0b6486c91f302c50b66011834b05620ba40ff83ed20ca437c1ac83570a460b64285832309ce1d4423483110ad90c8e13983230dc316dc23b450b84c209d4139835904be0d041ab86e10ea216dc3aa850b0d8e158411b82bf07fe0ad4099846924391b861ac8357275915b62588a8d0a6b14d416d88c88a6b) (ReplayFast.packedGroup 6 0x7361fe81cc8137096c04d44b3848e415a16dc2db25c10c0e181861b1f9d0c0e7d48fad09c239f217ec2fd1646274c1818b128963004c2c144af901e108a256d15f0d050b2626482c91f4d12a66c182991f1510f621e85eb1ea511d62958efa889f45fc8788124887b3cec6ee8f531e8e183c017868521e245fa09cc04b0c5a04e220aceb9051a3cd2204c2e30a0d0af69b68bda856b421c15e8fa1073d018e15a851900c5100e5bd8b6307022d3a1ffca5b16ee2dec1cdc94d169d0e460868105045d0dde1bb8a5884370f6c10d438d95662df45bb923516c50a0652d8b4f21762dda064cfdf0501030e06180c900490e2e01082d886fb0e241be8a54870b2dc429d8b7686f32dc45bb853916f50dde53283d514ad0c4e5be83e115650c3e62c87c2861b04ac25b42fb83a20ce217cca5b22022dda17ac38516d60df45aa42db85b62dac1c48a6285b70e2c1c78a58846b104c11a42d9a59e2dea166cb03148e0dfc57f427b96c620245bb40ff80664a4c07f8024818303043818ae70b1630a2045c08b0de61e720ebc1d70af909e6209925484ef048c095850c846b1bcc1fa42318a7e46a2104d069086e00442a58ff683ff0adc0128123036905f60be837706760de20e9c2c3058217c4009826283830d041a58374832b093c1cd908e830b09ec012417582ea2ff41ec8bde82eb0f7c1e88bea81030204546873714e102065e2837f071a2f2a02ec3a704be0eea011c33724150086010805d02ea3d7a010c18500420a84176805d02ea2844011802101021d741894185810217ec0bac0810d5600820b1c0a924a10206040816300ba3d7a0b1c76103820206040875d02c5023e2738aa0810302043b18162810302040ba83a1011d058e0ba808f80ba450a040c02301020084150808f05e2039c176817507ce4dec163408f804247bc011835701020a8417886d502ea0174416808f05b202040e98020811f0174010802305421fbc1f98764810305d402e8a110ec600848f78175032a01740ba8a11074205d402e8a11011e008c1ab8081036d023e0ba805d02c6023c508802306ae0b64040c52b07de0174508802307ce0fc413b82db0101023e02e817514220e84058805d02ea08d4508808f0a561d5c040c05d030a284401183cf07de0f9c13b830d0cfe202c17c8081037e2b02047c05d02ea008c047816306ae06da047c021054201740ba8a11004607fc01e808e83ff01740ba802306ae0d042568373070e09e20bac02123de05d20dec4e31ffd05d63af876100420aac17a8175037a008436a82a105e105d6010865702ea06f40e9c02305420bc4934822d01ce03ac1664175804600840de817506ae07fa0bac021055605d401181d306ae0b620ffc1b7054a0bc4113822d22e5074e02e8a7d061e26da0bac02300ba008432b81bd23e608241a582a1007a4d5c178926909420bb41a083eb07e6083411681d302ea4194865823108d201748f9802326ae08249248a8903fd0b6616c8534837b1d844fa805d804247bc17d81bd0432125402e8bf8837b06f424a805d07210fa605482c6837b01740de43cd8daa435a1c8c66100410bee02e8f4500410bd61ab802281032edc5dd821315810176011835700ba020417a83ad11850b6616c82db0a150bd602e82fb0ec60bd217dc2ab00410bd602e80210eba0bec040802306264dec129803907ce0b0c30c91ef05420d0412f8659180a487408783370c6e038411892750722193417a84af14cd0bee3b0805c810301740408083075a0b3e06580c50811020604083a100b9020602e8039004247bc02e876304a61d740118359007a0f9c040846909510206011805d004218641f38a4d05420d041b983ef007a0d643b187570ec21d7423782fb08de008423480b10cb217e431b80c508be11b493a928f0a222c3c16783cd01020e421e6cc550d390bee1e683e9095a0e1c2858acd0cfe2b2a040c3ff01020bec76d858f18a50ffe01183cf22760ffc54a82fb14d10ffe8eb8387179d0fa656182fb080502060408a6a879b0f3417d8a36859f3be41678fc6873705541dd4313a6161d1497b405d80421254150805c85eb3b7c16d8dbc859b0d041ab83ff046343ac09940ff856e201a010c02101fe4ea401080ff092a2cba0dec75d05e900860de802101fe08c20dec4950043008407f819482ff05fc1fa41958eba2c9203dc0c308290086010807b010603fc37a839a80f70084166807b01fe008c189852107e20fbc1f38763037a0a7c1ac834106e606541e6840324de12c427d83e9174d06563b181948807316c57b8bef18be2d1c5dc43e98dfa0e1c5ec8bdd15961a945e041bd80420c4c290876300460f9c2b0829f24d60fbc1f8819503790f365208a7914da2a645a38a9e837b03fc0de8bae832b0bec07f81950a290e6e07f8a1a859b03fc01082cd010628443b18251004600cc5d480b1079e0fbc89a801f014a027c3ce81a3201a0d64236846925e21604259852287233bac1678f52859b0e44010803300462ea490f8a0310d21ec20dec0ff0b0e15b46198b4717cd0656010806501fe161c5ce914b176102061c38b9e80f703fc011819514220fc40de80ff032a284433d802100460b34040876300f60d5c30e88a502fe1a441f782770ce614ac20185e6859b03fc0ca8a110cf6008c0b1876307de0f9c13b86f524dd))))) (q (q (q (ReplayFast.packedGroup 6 0x1f40d381b1092a0e4458490bd056e09b405686e107e90ce611a8083034e12540d0878c846b01a40ac83cc8453098c2f98452834f487403e808325ca01a490e8229049e05640da81b106b21534246842709ca069c24a8083100219841a0807d00ee060411a839d212e0ce428a8021160a0a247158ed91da6421477143398cc20ce428ac0210af50ce679f8f5d1e9a421472f41a78dce16dc21340698f2e067c034854501060e8c097c495161101a63cb81a7036206bc1a9850d025e0ce40548083092a0e8c1cc851500d115e60ea8736884f143c23b80ab825e02ac2bc85ca836306c4041807d084e098a0edc6bd0252076a0d8c469049e1e0c60281b90a0206c23c1c1590f05076e05481da8f371254962478388d21e0c0d78797874e12541d192c321ad1e0e127878321a211a4087478d8a8a2c223c1c08320811cde16483e981061f9c83b85150a8a17dc1f442fb956a1cda0eac1d505f51e06350927889532c342cb8b0685d70bac2544775956e2e5c1ed8b5a8e9f00bc69b4747939a279a39dc02115351ce6305841c8d33008491c8b988827009420980d0839300844f14133826607242fd4657835e105a10dcb4b155a2cf410d8b448c9f16fc2e185c51879089e113822d0c9e06d2209c413026504e61458138872f0a347514099872e195a031c4e301310046008806286df0dbc86741398d4e04e2104c6370411105630a8698866b3b3420a40af805602ba15dc33505751cde5cb8b8b0b222ada39ad121142116065b6923317350bae6a2829905d616046f9471b80422d2c4f6830717351c0e37981f103de369237ec27d14211bd60108aad060e2ae2379ce511e6607b46ed46e995622ae418d89c08dcb0bdc50842038cea2e1c87240599fde4eec02c41fb840607ec3d846e3802a478a152c15d163503be15285f481d74c4407580ef08711b7e1d5929a8d3b0aac33042eb83da07c473841c5838a0baa254c4a91a8a0a6434e427982b609e236ec73115cd008e90e802324311b6600484b68da71bec36846bb9c6639947388d5325ba389a33cc4df09ba40720aed10926460bb20a6c80917e5008e0a6815d004509f60e282ee80b3456c13e8059090d03b634a887281d303a407642058df6161a0fec20503fa08ba339c6790ce51a76754868383d6385a33cc67909a2134c7b646799f1213747b246739f063e3c26b8f6685e70bcc1e246578732105a32ac3df0d090f8e1eb83e317d5194e7e28fa31d3a132c7404323864637f4702464d81f6408a31ec46d0569186e018802b1aa5039e073863d0082051c250861a8c7b039c36a82f10c371d8424a860380424a2a300cb3f07022cea2fdc015246d0f760ce926522250c4e1ee831281cf1d7c073416782ce446a2f5c9af17ae27722f3d29914b50f0e55983db16b1039e3ac80e685d30ba46d640e781ce00843b08af281cf039c1e144ab892a0ffe01089de81cf1aac07383c385623584107438b8dba394c3008e6281cf1d841c580e7079e008413d40e78bce0084073838b0d3e0f0c2b0926b07fd10f64d789eb13ce25344ec43c3804235dc7a98ddd1e6203ec21e807508b63d3a073c5e70ec2125434f81070ac615849909391097635cc6bd8d3d160a00bc4e584b92316122c98e80e7078612ac22b45e79e8a0e2c2f3856124d600841ff45e78d3e35dc79d8f530056008422f846d1e8e3d3c8c584df09ba396c1ad8f5487bf414c21040d9884203643d5438b8a56041c158865707150f461e88a8307b229d21e1cebf051635d21c4c04125c9041e1c48021020e1d8c89742f585ea4b8a18bc31716c50e263af810683a70f9c0e942cd8c6e121a083c107041f00845824107841e06dc08382cd0785041e10781b7068a3e7c10781b706ae1f34020826302b2008417a8379020d0b361079371036d083e0108b050bce0f7c38a86df0dc617ec0108ec106b20d1c1ad875d1e020b341ba8229044a083c1c48a5a8bcf008458285fb0bce0f7c01085eb0af63d422fdc3df00420e2c38a86e50709179e3ac85e7092a00843b082db272235da2f5ca5b071e2dea2f3c0210eb20b621efc3df0bce1cec30c865d0c720b222f3c3df0bce19821efc7590c320f7c0108495272235dc846863d1609179e3ae88ae87132d8c1c4838c87bf008417c82d90eba1d647a286190cba18dc2938c05115d0f461ef83d114f5173e1f380391499163e30c85f487870d6c38a42f384560bca0edc3c303b5163640a86fb0e69161e36c85dd0da5160e072928885770f1c1e482bb0dd114e62fe85388b0307bc6d8457d983e308c2c48c1c85bf04a416f439f83e207ac73f42c9892a4264584412d806242a2094c12902590ad615a839f09c20b222bdcb0516f6191c5bc456d8a2a488a290d2630ada14822b8d0bd161115b693191e109be3f4a1c1c52705f10df670781eb1d410b361be82cc80eb1ccc0f8807486fb0df45a6838314b101a60348b08862f0c5c5bc450b89262dda20bc03725de450428584170a4514ee2d885108a7317cc348431386262d8a29ac0390a4700845a091b7160914867db84e11f5d145602a87e701ca42b2285c495011914263eb877515a1141e1cb90de89f700c435d441f89be107a276c4e3257513060108a4e864b0084192432180420c8218fc021063d08e611c8fd883e7039c260417782ee07ca25bc02b220d) (q (ReplayFast.packedGroup 6 0x1ccc344419f8e1a10520cec19d092a006a0cec0110c3a067400892e5002646cc19d861d235e454496890b1243906768d78757115d004615482ab06a20d4c008801a81df16ec10b401b833a1ab400d849708ba03bc1aa866127760e9450840ef8c2603bc1d0873480370674356801b033e198200dc19d0d5a0ea49bd87550a6d005600a801b011102361d183a1011906760ce91df074e4b42070c0e11dae3eea0cec35300e5066e21a852680e711bc35781b1033a0d440cd849708d6117423381b3074e0e8403941b388ba125c02c8395115d066e134819a83631abc0d8407380e64eec50841b183620e841a5833b119a28420d8c19b092e4484761419d836206741d1835107560dec233849108d61a3428884b3062600840a941b1833a0e8c989419d8d5e0d440d881b307420e94010819c83670d2c233846b0a22085c010838502621ba20d8c34b0ec622bc3b1833b053a1d5445283c70dc9067e1d288ae833b4e442bd82d91b2d066e3b188ae82db301408780e526fd01f6097849509260d2c0b68395033a0cec0cf817100fa00840cd419f825e05b40ce8395033e09243cd419f892605b41ca812f00921254010807d15b106760b683950696124c24a846d0e961d920b6c12f009205b41d7419b80922c0c5858a4715462c1c58883d3160248748a841718b761d2a0b7c835093d053627e850108ed04be1a8812e82733f841604083849208540a5815b010504c6098840506f904c67368def03da3e0a097c2ab0021041623984710e9503365bb886716c501ce1d480730d89032e00f8333236501a60108068818b149421f406980922d3c5bd8b770e12296a008c02308de0ea4011803d053a01a4234810b020611b4288850f02560042034c02306960e8419d8aa1053a01a406280cd07420c4a062c46d0e9501a60788069018a42648dd80a3058222ec2fe926d0c79031635d81b509c63b447ca8d891dea04e47c94077804205c4558401182060124062802500224972034c49500d1008e1d08049092601dc1a580230042487414e837b092a0ea419d82d9213204bc06540e38042012424a928081c318ac31a8edc81bf19a42604077a43a01dc1a59218819700845f08b6280ef2a841bd804907520e841a5833b00ee124c5448563019501de90e9151092601da065c31321fa04c203bc02124a6054a034c02116ca2e1484c83051685012602480cd0092054403b806880fb008418b4077849e0414024807700fa10640e586bd00920fbc06f406980d20382041c33703f901a606680498196020c8aa80e3225601a455080cb020a0534041807d01c601a412786cd04c617cc1888049049e020c03e816f03fe068c1ab80a90f9a05ca024c0e3009201a40bcc02116e1032e0a680e3049e06e40658178832b1c5409781410ce6306a0bcc14d01c64b7a0a6c3a7029a067c1c883a3033e0e642bc415396ee2d8c1bc8808829b0e8c24987970206038c034824f02f2066c091803b24ca1b7c0a6839904de11b4237874b00420de40a9417981c606cc3cb414d869a14f2098c14d182d038e071808302621d74164808300fa098c2f79097219a0dbc85e41318926038c0d081af00d2156c0bc848d026105e601080e3010601f413185f320821b3408281a9034201a41648757076e05e42de82b516e105e6034824f076e0c320b9c4950ae104c61c8810500d24c8c0ea83b707d204c482240e381c61d7424a81a702e603840718551007a05e4070803d004205cc071875d049e125415882cf033a49941dd8273247d05e615082cf033a093c062848d057a0eea0b9c3ab01c703840b980e326ca0d5c16741738746038e24a80e3034d05c69538ab881c7124c12780e1074e00f4034855b02e649948a7835b0a5611b4237835702f21f343a5802102a503863cb824f021e038c0708c05032903fe07f85950b262af20a9cb71169e2d8c5bd8ab307822df2094cf331e123b2c7c786ed1f150406030802481ff2e5c2cc8ab681174c1c83f932480d3022c03b806902a601f4298408b846a0334034c1b1049e01a4045817124ca03fc03b807d020200940948375035e0d4c13b40ff82b2022c12787c0811701a40458101010601f403b824f0452028c07f82b707d247da114c08b092a020c2b6852283b74df40ed8fb70c1a3ed20edc60703b506d60da8f6a83b718247dc41d38c1a42d20dacf691afa3b2409c8ef081170564034808b0367093c06581b2834f0084897412f8792494a065c0c501960ada045c06902b20b3c1d183a701160d4c034803d25ca155c2aa849524e61d92045c159025e022c041816d892a14d20a4c54d02e606d2097c08b01bf020c84b82c881170d2c1678069811608b4034816d01c603840a480df01ca4d94097408b811601a412781a702e21fe20d3d0d7010601f4034808b02de05b412784950d9a098c0ac835d0be60b7c3e68b088117125486b8083034206a403e816d00d2093c04583b726ca1b341ae832f03b609f4584408b892a435c041807d02da01dc04581a100d24d941f48bf0833306641f18ae707b22b3a0ccc3c316f905b60cc8039034e066411a839100fa020c136824f020a40340b681a300ee06c41ac81d304521432136c235034e06841c8419986721254136846b046a020c03e81a7036211741c8816d02e6066497c8b092186436a136c2350106) (ReplayFast.packedGroup 6 0x29c04580131e560d5c1058f0f1e4e1d2c399817f004216020bfc0732745029e0538163811604be0398f0500263cac01e80d1a0023ca4054c297241d029e7778ee7007a0284068808b00263cac053885d1e1e0f141698ab323e628443b187570eea1c6c23685971e4d029e039813506ba004c795808b1dde00f406880a51e3a103c773825b00422acc8f98a1107ce0fc43b1871b014e1a9c79482a108da3adc79382e30b221422053c02113d22d7434d8b92811701cc0458e4f06ba029c77780dd01521d4c3b0817e820b35bc78c81b3015e3ca2054c03d01a2029406e85fb175201cc7828ec1208217bc30285f31e320b2c6b7810701ce062414192d9208a2f4c78f40a780e6022c1ae8e4f0d3e004c795820d07d63c9c0538f1d08c2419478c8ee70062137c335802121a5029e039808b06ba08347938e4f0d3e0c440098f2b0062137c010918a811700f4039808b03f208040a5815f018e00941738fdf1542039a045c76100263cac1ab8f0f222a3b9c1698ab32226024401e80a1078a004c79583571e1e0b4c0458471020a3c9c39982eb07a62db2045c0131e563c3c169866b0d3e3c643078685110a404411a83db07a61d4c5b6401f9e1e3c149b2906e8027004c2378dd88027008405480a7003e004c773867b00e63c140458f0f080204bc07d8d6f053e3adc06582e314221f343b1875d078e1d5c9d182d9043504be4ee83c70eae4e8c902408b803e02a405380131dce01cc782835710ba04bc6b780fb012a1b541778a1113ae0fc412882e325ee022c75b412f8cf60a7c75b80cb05c628444eb83e707e20fbc3b186f5167a1c6c1798b448153029c0098ee700e63c1485e80a906ae2174097829f21023ada097c0b11ade48740c4846b01c63c9c9da81ed156502a600990bd014e3b9c05880731e0a3c3c1ae936508022cfc1718eb7053e487460283c501062d5c55983db03e22db43a18f26814f007c0398f0525a20e246b78e4f06ba06240538049052a291a053c8af07e2032200fc073003e029c968829f06e5029e3b0801f092a01cc7828d6f01f627742008f0f10ba3e7c04a401f8ec2007a04ac0fb151d007e3ac849500263b9c0398f0505ea1cf407d8d6f053e3adc17180cb0c021cea009c0731e0a0084009825f012a024400f80a9014e04bc0b18761092a1a7c14380731e0a08a46b791ef053e3ca41b9875921721cec3ce82378e023c82114c0731e0a009c07d80bb0f121da43e8832508023c3c42e8189214201ac4d78eb7009a3e7c58d8f1a82c71a7c14382e109420a7c6b7802701f64c6c18f412f804218748d7812f10ba0fcc3a48ab303da3c9a097c46b00e60d74787861d235e3c1401080130cea02c479381f1156605447f38757066210a485c4095804218748d98095235e4a741f68ab31e1e07c42358f26812b46cc89b80731e0a0084009825f0cea187424a80cb053e09d413882731ade08dc3ac80fb05760f9c39e40138cea1874972838900260d748d9816307ce4544348875905ea3e7c16d4073861a0d2c78780731e520aac8588dd9012a0b440ce8ee6812b0d2c78783511c9e0c340398f29055642c46ec81eb012a125411480ef1565025618689df01e2006a039c34b1e1e0c34182863f025e42c46ec834d1e32182c0ce8ee705a202541aa80f100e50d5678c8dd9060a12dc6b7434d88ce0c32097c30d060a04bc039433985c63b9a186c1ab1ade3cac1a8834b1c9e3c3c1868dd906723c641aa834d1e410d567278f0f1bb207ac7958aa109f23c9c10b874b18050d361a684d508ca3c9a1a6c18b03d60b7409f87990f1603ec05e433986a2393c1a58f0f061a37640f58f2b05ba183c72791b1001a025c2e68f1d08b63c9a197c18b09b2172218dc619055618dc8c143178c1e1952186c30d1e520c561558f44861b0c34188c4691e310c3679581ab1ade0d447278029015f1a9c3038021015e178432a422ba74a393a0d5c2a9082e06ac0248037211208ac15484170092472c1d184b8860b0aa496842f79e3a0b14773412f855204ba175c67b0e661d2c5b042cb80662ea4258886921110b2616489ca81934bdc165846f049e487401082eb01920bdc10c912e85ef2c241298304819305cc85e825301910bae84c852285974bdc76188af00360b2c3e683e705ee1a2c1c4861d206644f2165cec3115e083c00d875d203200849d18ab308d611bc97b8539082e0e2430e88a505d6005c1658341045a0dd2182c67522722fb2179c71d07b640c2167c421112e1d3a15ec09723f643c487641b3855606ca15cd11b02c6084215ac489213d09de974842284df025c8d8426d9d8645549dd4269806218448d5423d8eb228420e8c02113be2c1418c831516f21d845b140cb85ee032c01b804503a20d2c1f680e7114a0bb20e8c0cb04be011401b81d101ce1ef445741d18676067417940cb85da12840e880cb22a21abc45241c787ee008411e89e914c22e045ae8b53171a09040b285c506fe071a11ec02107ee0c6c4d789e113b227942f589db02ca08f42e281c7838e200a037c6b9022e01ba12bc53f047e4692127c049082d08d633582b88453196c29b42159c0a1cbc6f341ff8042012414041d580920ab420b41cb8c2a1a5a0dcc25724a906d630687d90fb606ec82885ed11321a0432086d08113105c024808883670a8415680e68363))) (q (q (ReplayFast.packedGroup 6 0x3aca00ac4170092272c20b8049006e472c00a84a0803f00ec1a88345029602842fd911301ba027c0528085003e058409485530a960504886875d06e606e20a0c4870eb24902094c0850baa052c889803b010a007c96a85fb02c213f41a2835706a20d6c0a080a501ba075c04f80a11dde0f142b09045029a125c237927302be0664060812882bf18640cb414d892e0a9424341418296444c04f8eef029902160a5803b010a1d7c3b18eef0bf61bf2042c35102960d5c1ad834502be1c7c042846900763bbc2fd81410e2a06cc3ae86fc8283052c889809f1dde05040a6c2ef0ec2180a0a0c46f02be0d6c1a8814b06ae0d1438f808504c2444c052809f0076028477783c524e6125c0cb814d0332050461a414d833205045f48c2d029a0bcc5724197859a19620cac75714210216042810682bf2a840a59113256a06541288351013e00ec05081a3068a0d5c77785fb06b6057a0cac35706a2101c0a59113013e00ec05092b503460d141ad80a11dde17ec0afc27d1422041c0d9846d0329052e0fc834506ae089c1e4835102a20714105835b040e4c9c0af813502962a846e38021047a1cec50881c901ce1d7c3398065139e2974114819706e62f1a0a5c03b03f2052c100820c840f0d44103803b2162052c10081f904560ac4106cfdf0419081e1a883571b8e07e41a283c921620a8435586e4838b0d441ab822d26e20a845578235029608040fc803b0822081c19681c4846b06cc6e38a1082eb05d45be422d86a24e8c1a8803b0296031c01281f904023f7c115822705620b22115c1f90296080406382e684530f441bb4227840207e40a5803b040e08360638024840f3f7c95841c79fa6366c057c02b015d0706157841682ff00bc882416d83521b8c50185632536014c028824d0d51058e30992f70e1d053e2728aba829b30d44328c30825f3e947dc84cf1d05041630886d681a719ac41d90e88033006496040d180924ea201fc61f09fe00fa062c021249d02a615085f4814f0a8c20b409989aa07bc09f40958cc242340734083813246fa039c03503524b5202ec0330111007e0d2804907b9004e00f801320823c62009c0a700ba37640418d6f00263cac0398f0501f60252053c0831ade007c0398047009a012c78d8eb71fde456c31d90450189025614a92c88107020c8f78f288107004c7958083003e01cc0548f04810700848f78037003e098c041876100263cac794860700e60d7434f8037003e01746ec8f050c463c64115880f1022204c7fc900720a204943e186851e3a3b9c2f080ad058a0b8420b82b7012a3adc0e09096812b0a44135924d0c95020e04a86190ec2020a04ac037003e098a041cf2906ae3c3c00f80731e0a105c3ac8401052e06a411b8b26803f01746ec80131e5601cc782801f01063c3c1ae876105ba02548f7829f0eb23ca4200837316d642e438081a91e41025602e8dd900263cac0418f0f05ba007c6b78027020a1194793874b0e6607c40a78abc810701746ec885d005a007c34f828700263cac0418f1903660414794829f273a3ada041c46510ba0d5c00f849500ba37640398f051e4e07b43ac8021156647ac3b080831ade0a7c1b88459154229dc78e84bb0e2d020e010806520ea025200fc01300ba01cc78280a723de0a846b78eb701a20124602921d2132034c1ae9365003e020c0718ee703220b147818f21029a4ad2069c0491ade008402e80731e0a21740c480e314a6094c1f382e302da3b9a068c05d1bb2029c8f78d6f01f6009c1508eb70042004c79580731e0a03441ab885d214202543bd877f0daa40443c582f10eda45fc17b40d180423c14787840113ba1d8c3ae83730f9a10f2053c02100ba37640098f2b00e63c1479486a7014e27a407d8d6f053e0344787840116d21d8c3ae87bd06e61f345c9869916a6253453040d180ba37640398f0500263cac79486a70042029c4f480fb1ade0a7c75b831d1dce03448458b5301a628445b4912105e20e0424b82270ab22e62069c02107de0f9c1f8876315662d745cd88c5172503469c9921f04860b041f38a10814f004c79586a70c0e0084143805d1bb201cc78280f100922984053885d005a06246b7829f1d6e42642048ee7058a113c78e40a78042034c782405d80263cac0398f0500ba125402480a701a20a8414f8f291ade00843538a6103122174069cf0f26ca10045b440d180ba125409740a7814e217475b805d00e63c1484c80d1031204246b740d1804201240718a530b9e0ce2053ceb700ba012424a80131e5601cc7828f0f014e09849b280210802296484c8b69003e1a9c7738f29237607542fb8d6f0e1e064479040a7892a00f403980d11e09022e307891080bb00f40098f2b00e63c1404580a702c605fc727835d17520fbc1038a1101a60a8414f8fdf1e5235bc01086a7031247cc02e8a6081a7022c053807302fe0d741f78a1105da05fc72780731e0a08a46b78189014e0d7410383ef07d608341e78163011600f452680a30572114495891f722421284010805d01a644b40e38a5884533adc12c80a700e605fc1ae820d1e4e081c1f783f307d600f45d483cf02c60a1c04580131e563c148f787b11e52008450886070d4e18b4178924b0a0e0bb44998b9b16d22d745a9822d08260acc15c872907720d941c084990cca1ff436091b882ff) (ReplayFast.packedGroup 6 0xd4400e834b067638fc35c825d0c1a369c06582a9006e0654732802f0a9239bc044805700aa399c7139201101e046c334845b1cd10656065818f855205ce311903282d3015c044411b881a18ba079c6fb1cd9032e1a8834b02360d2c1a88da701e638cc3358d53004e0d4c00e833b1c7e1ae412e80210c1a102c07d80af171e032c73887870d3e0aac30c817281e70d2c1a88da71aa603cc732840b004e0d4c1a8801d06960cec71f86b904ba008430680fb015e39c4155861902d239a4334917f089e1e1c34f81738f6a189432e41698d72009c2a4845b1cdd03ce1a98351003a0d2c6a980f30042369c01380fb023a4194734411d8cd245fc3c8888f0bd20472079c35106960ec4079811b9cca046c08ec4651cdd046e1a8834b06a60074010867b0b0a1cb407cc74b16f903ce1a583511b4e354c0138353003a0cec71f86b919463294010860d0a920b3c407881903761e44195800d0236198c08e90ed01e603e486a41618dae428c44e415f8c1a137439686d682a300849d98b04829b1bdc2c3414b853e050620b8049239504a68c886488243045c35c8a9681ff183c09240ef8c16367206cc1d523d1005e24a80168153054413c40858c0e036203dc24900f5020630486d280eb0b7403a4079837e0ff445f82e5118901de30184952505016e3c98017892618748d7874501de11ac30e91af00b619d42378085002e01dc05482c280ef093c03c807f021a419c3ab81d50e2a160c02483bd22a24ae495282df068a02040508076810b18748d780ef00ca005c02d804906f602143a88417054642649cb8203214a0cf423389f7151207fa042c08507da4392077c61d033a46bc3ab92830cea005c083858301de08941988249044616cc8d78757009242643a8827505ae4a94246932324a611d40408f3081df11bc08740858092105c1519098802f124c45280ef010a039402482f108de0864602868f091a005c0d340ef914a0214024841701ca0bc413882650ea201a2054c049082e0a7c84c401784ea1d4499180170ac615842538528810b021445240a580422aca050c7030de6377c0f58e5c810b1d5c941405b8e7e2292027cab301fe2e242cb8b8280474e4c158401d8142008c759801d1d62013c052401d80b647bc6af801d050e0a2c2c78e2e803b47bc6af8021009e3a140118eb30c1e00746da80fb0251007630c8085009e3a140118eb30c1e108440c87851d8247bc6af801d1d4e021415082ab1c5e0a3c7314085809e3a1401580a0803b008c759804f1d0a016c0428d5f003a02a4717401d810a357c145804f1d0a008c759852b010a357c00e8eb10c32012c077860f00b648a407880fb1b6a3bbc76082ab27461e4a00ec04b0c1e47f4149862d101e48a400e90631ff208ec7e8913081df38ec0778e2f05c6008c75980851abe013c74280af1d62016c30c860f1c5e0a2c3df8e8d0c6e1c3a077c0851abe008c759804f1d0a016c054c0af1d62022e30c80a8804711bc04580851abe00846da80fb01de008c4ef40ef80b6022c1bd802101920d2c19d901d033a004c1e38e3b0766276c06ec75702e5022e0428d5f1cc60a54107846f1b6a022c042802100b60a8406e8e3b114a1d143a18e7501de3ab40f88ab281bb38bc6af8db501f6398c14a804f0f763a12045ceb1010a357c73182950042013c742846f1b6a03ec035c60b0251013e02782872081013e2338eb308b23a5c334840f011611a46da809723de357c01384651d5a32ec65c81411d1a013406e90410242398c15085df1c5e008407d902322fe11f43c387891ff2405c3b38769009e4ca482e806b06c20d8c2b5818f0f5d050604591ef1abe11a46da802708b23a5c2338eb30c2e016c31b865d0cb20aac1508e631c5e012c01080fb204645fc23c878904121da4753819100d504862338eb308b23a5c334840f011611a46da809723de357c01384651d5a32ec65c804d01ba398c82082a11c5e096431a802101f6113c8bf86a30f0e3fe480b87670f6a013c994905d02d21bc41b085690ad6048206ec55f0117022c050c0851abd022e04584691b69022e758808b08ce3aca045c6a70c0e03ec013802101b9016e34f80851abe02847598021011636d401380fb00b63ac430380af1d0a037622c844f1d2d016e0508eb30042022c6da80851abe03ec02d8e850c1e0374094c6d92451037602d81b3010a357c742828b052a38bc7318639069639d40458db501423acc30780851abe03ec01380210d3e0b3c32a84b7101e206440985e5001a06ec3c887d520a202f434383db07c20cac190801305c20db413f40cb8c1e0c3a02dc0dd010a357c0458db501f6009c01080a11d66125434f846508b2122c2488ead1d2e016c03a80970cd245fc06587870f121e4480b87d1111e112419286870b121d1a06ec0851abe3a34026808b1b6a03ec013802101423acc34f84651d5a01d422c80cb1d323a5a065c2952039022e23480a11d66117c74b8669004202146af869f01163a12052c0af1d090286050846f1b6902860428d5f01f612aa042c037010a105c068824301110216010829f1c5e021471d82ed2101027e14f88a501960652042c0850552398c14f8021013e2de43b087590c06437c201409f8042277c8f78eb10d4e0c1c75980cb1681021614f802123de3ac424a9099247e2de43ab86a7114a)) (q (ReplayFast.packedGroup 6 0x1c940e692090fca46d41b540df869603140d5833b01be35a47838121815e3c2a06fc34b018a001c35c876b113e226c40b9051205a3da406f8f6281b307b40f780dd1bce37dc6fa85ab1b95029606281ab0022001c1a5833b06a60d44550846908b2119425d80a51a8a046c01480d903de07b46fb8df51b9637ac304872d0d7204843b5818b113204c441a808f235a37b206cc011000e0cec1a9816903d6023406c8e091c32374c304840f0cd2097435c81b50dae485444d83d721dd05a600381ab06960d446a2802900220d4c6f88f751f1e3e34304802102531a9c07d844e814b2a841a58469255a029208dc11b03de07b46f9411b8d063e2a06cc1eb01b103e66e8818b1a75038635c903681bb00b406540d99c321cbc70d40cb805200c46a040c58d620312064c28b25910316388869c817b128417e408d83de07ac70d40858e5e18342d34075810617940e9406d8c22045c35c9170803712540e84007800e01b41d48075003501b600383a90119001e042846906a201b400380111aba3a0c015804506a600747578609017a0a743648e2c817b0044046c351000e01140368d5d018a3aba042c35306a2001c02280111d5e01b46ae834b1b66008414c80fb00fa0214232806b1d0502166d98e73003a3aac3a582170e6243ea008c01103a201d600b849501ba0322036c2a902e60aa432b82a9008a001c1a98351003a0d2c19d83051d4a39347398eaf1d06076c35c86fb1f9a224c7ed8899000a00bc0dd832b1b6640141d8874d1c710116022806d0d561a72036c04505560d2c19d83a50d56022c4668b08808b0114003835306a2007419d8e4d0d72157c741806d0dee0eac03a81c11ab901b61a880070c320aac330908d092a01b46ae808d002901d67e692d680db38b424a82ab0516274407d806c808b0d44003804480db0c546d940458e26036430c82ab0cc21ab48468d5d1c5a00841458b04800f0d4c1a8801d0c1a0084065872f00da01d4017800707be1a1a003c08500da0d4c1a8801d01961cbc02280750106001c1a886a708b64782042c69f06a60d4400e806d01961cbc0228075005e18341558421102a21dc90386d08107183436b90a320b101d60368045000e02141a98351003a183422d8daf09ba42440af406d800e02141a8806d08b236a2036c00708b20d440418e8100da001c06581951aaa03ec353807508b639fa041c35100da03646aa87130556001c0428353003a032c397867b0696198424a80fb08b6085c3a5839f139101b6036835106a60d2c33d80cb003a1cbc042808308b6001a041c2170e960c0c1cf851115d901b622c8006808b001c042835306a20074065872f0042183419d85e50d72368c344888d102e011482c84591c8101161a98351003a0cec35c84bb008a2a8472040458bca00841a98351003a1834065872f0676021435c8da3241a1a22003c08506a60d4400e80cb0e5e0084306833b008a001c2f286b90d12368c9068e40800f0d44042804506a60074065872f0042183400386d7113e226c40b90510d1219a46d590591cf1001e33d8085008a48ac1a88085008a0d4c00e860d000e36ac73c819709ae132c7488e8f00da3a540ca80af1aad01b606c87130636053c6ab8e87030203ec036400786a202140228353003a032c39780210c1a0cec20786690d122214446878f000e36a4720809704ba1b6c3db8d550c4a0aa48aa80831cee046c714400786a60d4400e860d01961cbc0428045004219a4344888b10ee1b4437b8885202e4d0444688170f1e4144207834b06760dec05e8097057a038407c80070a42194c17f86db029e06bc6a340f9803a135c7248e471c964dbc8fe814f035e353a070c33b06a20aac30c865f211a1894437825904ba388a05ec35306a2007430680cb0e5e00843348689111621dc36886f7110a405c9a0840f010a0cec6d1825d000e1edc6d8862501030aac87a404586a60d4400e80cb0e5e008407c86b9008a19a400e860d154212ec55586d6808b0d4c1a8801d0042032c07c80450d720214397860d1b56355c07d819d113e1e3c05e81f108ca3a4a022c2a923de01140b4835306a2007407c86b901961cbc0108417035e03843068e951d0e3a44353862b01021bec09440e18cd2103c35c825d0c1a1edc3448625110a222c041901510ee038436b86d1010214bc74587711c5503e6311808506a60d4400e80cb0e5e0084306833b1b46390c33480970d12223444588870f1e21dc80380f91c961a9c0d185e30d6e391436d8d4f2336460472341a38c1a06768e386d681f347bc6a7802722061194724408588da03e2003c40b0d720974397860d0cd247ec0da87b7110a222c3138629202e21dc36b86d10996190c3208085000600140038449273e0fec1da884f0add06661d9872a81f300841a98351003a032c397834b0cf603e20cbce7909ba3a4a0cac2a90cad063e30684ad0dad032e065834b06a2065c734818f06a6007419d8e3f0d721184732861b0a9206520cbc669081e063c065835306a200741a5833b1c7e1ae412e860d032e0a1c14e82ab1c4e39c4353886c832f4104732861b0a9211b4737418f8552032c01e835306a200741a5833b1c7e1ae412e8089031e015c02a8e651cce389c31a824f218a43f40cb866908be39a20cbc40b0c1a1ed4407919e832b118c73740cb86a6) (ReplayFast.packedGroup 6 0x1f7c0079209009a0d7c7f78f6080b3001c0d580a500c6004c014806703ba00441a980c503b60d2c19d80590e963d9c7d78fb31e263ec46ff872f04ba1ae422f8f99081e19a40cc81b51dee48540518eef07620f5c1e98b6d00720b0202cc0070356029403180130052019c0088353018a076c1a5833b08da116c7028e031bce38046e68dfb042a097435c840f0cd206d4904921506be0f5c3db862d0c5636ec02c8df8805b36346be846d03d63502014c02d0052032c2368d8c80cf0d4c19d834b000e00440d580c5014a018c009806d03b60d4403e8f6b1f623ed46c88f1708da116c12e81171c063e6c207809700ce208c44188a1145a3eac2e8806f0e4e023488b80e1009601341af8ed51f2e016614e8059264502361bd84bb025e1b3c0468519238a156a046c40f04ba36447cb804d22ea18ac218889508f61dbc149816b0fb64742037ca2d1f561ae48d5806f0da23e9425d86f70ab6144c28c8a4b1f2d01f61a9833b0696001c00881ab018a0294031801300da076c1a8807d0e963d9c7d78f130e5e097435c808d08be3e642078669033206d477b92150762446c2f88ec1074205d2046cf671bfe085c16e8ab280fb0d4c19d834b000e00440d580c5014a018c009806d03b611b422d807d1ec635f47838f691bce103c04b866904ba045c35c8067105e1ecc8bc862d0c5611e43ee8ec880fb00841a9834b000e00440d580c5014a018c009806d0e5e2acc0b88b7c80db076c7b68fb31f6e3ee46c9846d08b600a47028f9d05ba04a2009c063014a03140d58011000e0d2c19d835300da004c12e8117011a02cc03e8353000e00440d580c500c601b419d801304ba045c1a580a5011a02cc0e38353000e00440d580c500c601b419d801304ba045c1a580a5011a02cc01881db06a2116c05a8e1f1a9647f4197880f103204b417490150f3e12ec19185d1027a06042ae85130a32292c70340b586a6004406281db03560d2c05a8d891b2a0b7413740b5800e0cec1a98013022e097400880c503b602d40578fbc816b00c4205809700ce206444b40678f3e1e4403340b38062102c7eb8fd51b3e47f4236845b103238847df879f0f22025c033c13d001e019c05c408d811a3e547ea81eb08da3882046c013022e0974018840b03b601f4046845b016637dc6c48f79274a025c4078819001e405c025804d22f23b447b98479264502ce0f58e1f015e352a046c08d1f1d01f623681c680db102c031801106a6031405281db000e0d2c271902d101e206440a81bb0f3e21dc03e80b108da117c059825d022e1ae43be9209242a01b444981bd020a33cc7c58f751f1a1bbc1198669271603543da40b3802203140d5833b1e463c940578d6c80fb001c816881510ee20643cf84e30062018c00880c503560d2c19d8351018e01f409f877d205606040598dcb1bae03e46e7872f029a053a059c00709c640b440c879f0062050c0068791004243b203ec007205a205443b88190f3e203c0dd84e30062102c031801106a6031405281db03560d2c19d80b3016a097408b86b9242a01b444981bd020a0bcc6c38f911bea1bdc37d80d900fa4abc50c40b59e1a07ac6eb40b386a20cec1a58007002206ac06280a500c6031c22d835303b60dec05980b51baa02bc69d40b5800e03140d5834b067607ac0908d68816740b440a887710321e7c40781bb09c600c4205825d022e1ae4904921500da224c0de810507f61bbc1198165016619f43da80db016a0b5413381571151036e0df81f7190e37cc06ac7a50c4e1f8a059c233037e02cc0fb8c871be637ac3d28781231502ce119871d037e1e4420580db016603640078c691afe361406a90090d42462a06dc1bf01762e3c8bf8093115233bc94340d98166019c00740c7a05a204c828881510ee20643cf880f0376138c063877d00da351408d80af1f19031e7928f091ba6021616e808480c700441a980c5014a076c0d5800706960cec1a885850e96018c06380dd042e11dc22080d909be108c9ca8819102a045c08c81150f3e21dc42b8013027e036c396815f0b42161c2d186b50ae643dc93040db8dba3c3206cc0dd0b0a1d2c0ed80d909c2036c7b58f170e6201ba06dc72d15cd03662c2874b1eda300c7dc40c780c60d2c00883530b0a1d2c06280a503b6001c19d845f01b2031c0098117272a3ee4399802116f9031e052806308be036401e834b00220d4c2c2874b018a076c0d5800706f6138439880db01be00c421185a104d2203c40c88150aca405480b879f10ee215c9cc8143027e1b5c2c385a3001a044408985e50d6a1acc29f85c724c2210489f886310be1f944538831109a0da438385731496111c573857d179a1204063817d030a2eca06fc007002206ac06280a506a6076c031845f01b2138439880db06763c547888d6b1e2e19a401086a7053213040c788870bc62d7a06dc4ed00de1ae401486d71b22362c6c7889b0cd2414426040d980220d4c06281db000e0d2c19d835106f6036406f8f6b09f63c3206cc0131eda045c33c812c80c70d2c0088353014a03140d580070676078c0f781ed03ce036422f80631f263db46c480af1f29018e0088353018a076c0d5800706960cec1bd84e101be361c7b58f911eee33d47868cf70052102c9d285ff00c6097408b86b922ca203c0c180db02c21be47fc81bb0f2a)))) (q (q (ReplayFast.packedGroup 6 0x324398835719dd034652285190bf21e8c29c409188ce117423780930b8216fc04880d319fa138c06840bd8b8616fc05e40d3812611bc22e84670122035430480cb01b2035430480910196034a06dc5c10b7e4cd2048c5c50b8216fc6448c8d09c611ac8168c93101e20540dd901710ae027422284430b3a3204048866503de0b1c64383b1077e485464140d581b603546448c8d192a184c356846b205a324c06ec80f102a405c42b809d016a320439091ae81ab036c2e085bf01aa33f4068c46b205a345c068881481b7138c06cc4e108d6340a06ac0d30c22031a069c5c10b7e11ac99d93511a0503460f6934e8197138c06340c98b8216fc0f084dd25d5031e99d903b23fd031637f8540818347e405fd03515f502f62c691f88173135c2ea8d24816b17042df859a816713742718cb28127024c69a84671a1200840498d3508d611bc22e8d2f1932347404b802f267620bc3c880bf220607b467c83570039024e04980b31a3a120c2e285bf016a31ec8a28d33181e1a9c3af8c10816b024c0598d1d08b2342405a8c9901f6018c99e8ccc816b02cc22f8d1c816719a401080b31a1211a464c9341012e20bc80b8791110a1b6c2608c7b23de34ca059c02101264d0404d90170d4e203c699891b228a31ea052c0210c99026e9a08ffd01fd024e688809318f647bc0498c7b0136405443c80a5199a18d4699860700224122052c093029631ea04dc0370b8a170c216877115f6011c6668d3305420222049c5c50b8601342169015101e246c04d80931931026e2e285c3009a10b480a880f103e20a401391791a3a40f404d409f8b8a170c0e1409b88b23422049c4691a1102362108083a0764d02033c48500ae019a03dc07b241501f638684e9039501d689984a50afd01c627f90e280df00845a089df060e2de2036c29505123532033c2470eed00b646286cb0dd61f2a014c5970c61005629f823910c6229c34a882510be165c2df83870fd21bbc0b2870924f61f8c382802904ae18b43228719043900460038287005a05cc016803700220a1c20b8049002a0a2476980671c5606a41ab835b02b2051c76e87cd1dc6135c05e406780220a1c016801505123b4c01b841703021ee406884a11dc6012e08881bc802b0044143802d25a2019c00a8037082e3cfc6f087b901a212847ae81471cbe00440108287005a105c0c084e3037a012c08b8a0f0669019e7ad82891dc10056143801500590046143802d052e0a3400880071b6e005620b8049002a0b2c3e6401180220a1c0168417000e1f3400a4011805a0a1c968828d052e0a1c016915500420d640038ec71d8a3af465f8cbd0c121a9c033904106ae0d0475d8e2500223ad2033c62b081a0d64763860904b60d6476383411d6a1ae4069404b8e5e01d2016c04b00ce3594144802c80cf0a5c016404b852a00b60038d60802f0b748074013802639940168e7123de354c01080171ce611a42328da708b22a8473780fb004e39a4334811d22fe00743c384f3202e4174735404589e60072016c0131cca00b42348da6805b00b46a980171ce6181c01080131cca009c22c81291cd100b600b8e730d4e181c01080131cca188c0168459239611a42328e691c4e369c3348125012e0a343168885110e405c80384490c96159c8c4919b01e60072009c0131aa6011401691ca808b005c73980451ce21a9c713828d0c1e012c719921110f2016e8088ff9072d012e0228e711c4e18b400b8e730d4e0a3430792110f524e7443c887d1b4e00047fc905123ba130417086652375011600991ef1aa5004e00b8e73002602bc73840138042005c739860f112e20643c880131b4e03ec36d800925920a540228e508027011400b8e730c1e225c40c878500560084407881320a2016c0098e270516012c03880fd01ee019420d802d1946329472880e7030e11b473780671c660c2c77740679ff2183c205866b22c643a48c9809b0e521a8c319900880c7012c064405b804200b44ef4059804e04a2016c021002e39cc0168e650c1e03c402c8d5303aa0424127829f1ce2369c14390991c4e1a9c0178409089e38cc1628e6880b300b473280171ce602bc73880071ca20a5400b8e73092a03c4964804b0116389a016c49500422de4010849501e2005c73986a71ce207542348d531b4e009c22c8e691542022c2af811d213239449b2801d01c613fc419401788d6119c00b802d1cde00845bb868d16fa165c559846f042d00b63af8017802e1d8c0168793217a01da016c0170ec6016a00bc0171cca39bc010846f08ba125c6d382171cd211e404b8ab3005a11142c58b76805b39a404b8021105e405c3bc8791101e1b6c0f08d53003a09b48f7809f23960d1c80e8e711c66389c8b78e3e802f3994737802101e2005c719846f08ba369c10b8e69005e2e3c3c38791202e206456881e10aca007439f80c080530ff4076401385423d12008c4e30062102c35c8117010641640de812d0e46203c40a823303be06ec43b9209242a224c0b288a90dde1fdc3fd87f50fca088443a836b0126199c133400f85ba19a404b900f21e24dca003c0c503560044003834b06760d4c05281db00c6004c0148067005a01640f58f671e0e3dac7b68f6908b6097408b86b91ec6103c04b86690ee63b2414e800f105e1ecc8bc862b08f21f72007c11704ba) (q (ReplayFast.packedGroup 6 0x325c6448c8d0cd24d0480b880f110a40b463e8357190e008480740178092007a007c0930086183400b800f005e4d0c21180c7102a215c9a280411a26116c68f4041802e003c04980430c1a031c020808508b632ac278808f8b8a16fc60b848918110216017860d0846205442b93451096203c80a80c71a2e32cc2e185bf010a34941a880c519c901060498043002e003c017860d0846205442b93451096203c80a80c70082345c042808e8083024c0218017001e010409a841b0b8a170405593590ba2122429d8c36815716fc2d285a90b5e02b4574848b091a032c5c14041805e1834211881510ae4d14425880f202a0104042845b011f170c2df8d2501c234ac047933f18e9023e8a281d52396343406a8cc6810b017c22d8d0d0182027c06a8d2b18ea331c0ea91ca808300bc3068423102a215c9a280c70b8216fc68b80411a2a13942e88c450b5a312a020c02f0c1a108c063881320a2205443b80850b0e33bc37f834b19c1003e00b80430126003c02080ab08b2119468b872d268a216c42c879f113e02c40f6808f1a2a081468c91ef18de062c09f40b1801e010422c80ab195613d455040ab8082003c00b8043012602ac6899347107221549a284651a2d02ae22c8041801e024c0218cfd0082003c67e80170086024c2e285c30156340c396934510ae222c8308ccf01620ad43aa844d187e129461d40b1a6b21134056c5c50b7e193c2528c388157003c05c404199fe476405a400f802e024c02185c522f220ac42b9345001e340c22080b1000617042df80410dc216e42d485b118ae2bbc620848b091a032c5c540418b8a170402085a5091230da020c5c50b8216fc61c8c45091616b46238c4b0cfe2e0a007c5c522f220ac42b934520164d1c0078465011e347a007c4650b8a45e44158857268a402c9a388770c1a349468f8aa109ea32cc0078cf30682001c66c8ce50dfe224a00bc093097602b4020801701be2a8468140178082010c04980ab016e119400b80b988b633f200bc5c50cd245e480b888506ae005c67540b7815602dc26d8465194d02de2328d008157183426b845b26a5010604980430c1a471c06880b90082171422d80ab19f9010606880b90126010c30685c5005e4d0c27180b708b601040558caa816f174406b80d90b7617142e085bf08b612342d68d13144e2bbc05b87d281b317442df8c2e81ab17142e18a088083034405c84bb01b22b2428d80d500824b5206cc5d101ae049c2e885c10b7e055407483270aee309206bc5c50b8216fc9ae8c4281ab049c2e881fd01aa056c07440d58b8a17042df85af188102e606891c7015a024c021860d1a0602cc01793431a3e035463a807300064c9c68180930b7e008405c8b9681ab00bc57a84211a2e203c02f9015013e3432068d1c7015a024c021860d0162000c39780d11a0602cc679802f2686347c681847700be343406a849301b231d406b809e81b301cc0d4921f03f6126a06ac5c10b7e4cac2268c2481a317142df85d1181e010c246848b0b6a17442df8ae116ee032e33f80b7145502b625d809309ba131c27080cb015a2a8467f40cb89a6137425d8aa11a0102b602180930b0a02c40568aa1000633ec02f8476815b1cb42c280b10b8a17042df8aa1194e03542cf885310ae405480b888b20c2333c056917919f902b60658c6b00e606a40568357068a105c7f18139053e0bc2065c04d0b8a170c21784331a0a18d466086b1011502ae01087d28087000c0558d07238e010a05ec0970b8a170499880da8087000c0558d0708b2346c3118097000602ac68380930b8a1704222882b2016215c9a38d23008632dc06d84651a5902ae00180930c2200bc0558d2909ae02440638d311a36032468780bd20aa348a064c0030126024469884d70b8616fc8fc880f102a4054425809f0a82150c63c86ff0302070467440bd8b8a170431b8483086e30342528c088157024c3088003017a343c0648d230a32017c68d80c7019612ec26e8cb720e634b425a85f9159215dc0d286c680bf146424184390c9e02ac2eb805e8193000c04986110996031c9a38d1b2016116c40a81e11a5902f600180c91a6200bc04986110b8a17042e185bf15ea415468d8d23017a34b40f084dd101e205480a8857013e10b42ce8c79008e07b40ea8bc3196d02f62e085bf0179032601780930c22000c2e085bf01822bd482a84dd1a36348c69680bd8ba215d461240b588b6340a048c4d70179000e23380030126032406c846f19120244653846b1a064cec41588272016207405a8cff098e4d1a05ac61d016a33ec2e285c315f610b421587711a0a01343128cc10d5a19741538c6a816b13ac28c80d10ea217542ad40038192024c3088af501b20324048846f012631f400184dd08d6324a001c5bf0006324c2e884fd00422e0a001c5c50b82170c2df8003101e205480a9017106a215c2228443268e166c00485e1191e1c8421980d11915000e30885c50b82108c0018357088a321c415873110ae02d206cc0c90122119c23780930c3a11ac06c861101be031c6488c9301c2325435680dd23a647bc63040e18b8616fc37d8541232a1ce206fc4d726a903662e085bf1912329c6808d0309a64cec41588570b3a03560f8835719d5034e8e4842c81930244233845d08de024c6468cfd195603242358d168193) (ReplayFast.packedGroup 6 0x318c8f28c9a80bf017c03e40bd8026182c007802f017e108205ac00300e2004c65980a5195e12ec20d85c10b7e067c390859f017a0d649b540a580e202cc009407d80e2004c064807d014a02ce26c84d11965029600780a52676405c40781f50025029603e852b019201c4009800f0b8216fc68b8cab016a07b42ce8857102a203203ec0c900e2003c00980030b8216fc0528d17195634540f684df0166167442b88152156416468c8d1b0d5a1cfc03e40a5819201c40078013005e000c99d882b10ae032c0688043014a031c356873f02c5031e009800f018e182c0388d2b01b632d2068c00f2676405c4078071002612ec06880d3196a182c57a40d38192004c20d80d30005034625d80c90026106c00184df01a234ac069c19f0e7e11da068c0130c164e92065c0710026003c6928caf09be036a064c0c10b4a022205ac071002602d46554089811203062df802116ed02f6038800f03d607c465940b780e2004c65b84df1a5902d626c8d14804f17142e18026814b029465b40b38b8216fc68b8cab266e344a052cd2d017a346a009c5c50b8616fc0098c1f004f1224605401380e2004c653800f004e029405b8d02814b17142e080a50912169460640a5804e16fc001801300e2329c0078ae103d60d6467540278b6a004c00185c50b8216fc01380a5184a303c8f681cf090610d49a48476814b01c4052402780e217142e080b3049a08440e78026816701c48f580030b8a17042df8c25181e47b40e7928d0c4211540cd852909d21c2c2b140a5849a08440e780898b8a1704013c4891819004e03884650166003c2e2846708b211940648027002602d40f68d2d014a345a009c46508b2119c6598cb719564cec41588570112004c5508003097613cc65680c1019503262328459000617040648c63196632ac5199189267602d425d8cad105607c4805801322da032e1a18c9c8193119422c8003019228cc05b8c748193000c25d84f3016a07b468f8d1720064cca062c4d5008103062e0916d107220a422c933b195502de0f680b58b8a16fc56d848915c102ce0018359042d02262e085bf03e21ccc2cf40358b8a170c06a809f085a33046358047054e00d4044409d95f6027c63b40938bb24d9c42340738d7e047c251407186b6000a007c003001e0d6c63e400f800617142e08071097601cc64480310126325c22e8c8d001e32442748c8f266620e48058829102a110c2ed8422801f01cc644803100e212ec0078c93000617042e185bf083e20544258857053616740c681ef190a0d3c643409380e6322401880710976000c2e185bf084a203c40a883510964ccc64784e91922150c0388003097601cc6448031084a203c41a9333191e13a4648818d06a63212046c60b084501ce03884bb000613cc6479333107220a422c8c8d2682119c64b4071800601cc649808d00e232540cf87210e7e325c0488aa1191102462e085bf09be00c430792ec80e301cc64980711916024464484df0109024600185c5146631842338459085e325c646881f10524d02038c08d00e6324c001808f0992137c6478c890d8614648108070811b32440398c9309aa023a039c07308ca3222039c073000600c426c8c91011a32543a0819e811b182c235845b192e02346464085817e42aa039c465191200c4007404b831600ae5ff8542801f116c646846b0086325a001c00f0056012c00184651925000e007804b00e631f40018c970056024c270932f08b23232039c04b001e01cc6478003192e00ac049846523b2324a039c02b09ea2a84015404b88d200aa020c5c30b7e062c410809e8057003c049804101ae00ac0258c891a06138400f8ca680a34d0467e404b8056035c020800f01261374059801f192500ae0208051009600ac05b80d7003e0104028804b005602dc06b8003012617042df8073012202140689017106a4d1c22f80c5205a346c6968815013a215c669859d03ba3bba048c051009600ac0498611095d01ce0018093196602d465b40518082003c00180931912341c0398d028097010400780030126012c6448d071a060144039d32f00a7117c67e4051809631ac0208d03001e322406b809309a613842638d01194e014467f404b81ae010404980d90096137426580b301be31d468f8051978601cc0298051209d012e06c80d70082012c048801f1965024600180411a5a00c402180d28097036406b80030126037401880b518f2012c69880911a5203248a28d0e8123000c0498031016a035c0258d310ca2332c01981350122343c06580d48123035c02085c10b7e48c48a4805715e2143c0eb80870a9e3112025c033012600c405a8003012203046948d0f00ae021c0c081a1035a4994025802481bb036406b800301ba007c65b40dd812618449a288572699036604980d70082003c0018c971926318426e91d9268a02dc4298031202a405c9a08c8d239631fc06a8671191603849188c9481af17142df802109262dfa069c45f1a2d02d630880b481a3027c065d0352059031604986110846205442b8043268a347c68b8d0d00be349205cc45f18dd02de0498611001e000c64b8c93016b09dc9a240b199c2100467740ad805600c463140ab8b8a170c2df8543108e212c80a881501a5021627185c30b7e474c0c591968087468c9a04041801e000c049846d08b6))) (q (q (ReplayFast.packedGroup 6 0xae00780210056334c22f86a701363342015c021001e1704171802b08be142468d402b8042182c02d86a726c1009e26693391139007e001803f001d004e002800f08d23402005c00b001d0016002800986a6000a002c005026a004c29581b700121364018800306b2007c6338c69031a2a140138c71266620f426140278026001400484d9000617042df84ef18ea02640f7879910aa167200fc0050012136401885c30b7e012a009c01f001e004c002800909b200c408480170302117c01380050012136401885c30b7e465c04640279a32010c2378d30803f4514009c001000a002426c80310006170c2df835319be063401540098002003c004800f0006014c0098c6b0066042497a8017050e060401a882f0fe20d648a2835319d6341466e84010e020e4a009c05300263414010800f000a062c03281350a560c540db8a5a8027014c01a80050316170c2df882b1096151c380800719b900160078005001701c402f400988d233ea002c0050012003c00184f70d8641cc005801e801b11b4686400b824e00ec0248c4f03f20804061833702f608ba004c0050002003c0018ca90012042c081812b0042002c00684bb01662f949d085770a3e0c22006c5c10b8616fc60f93631849002e2e2848f16dd0026002800f0b8216fc0138009184a12940058c16801300246318027000a17142e0800d181a129460485d3016500360008ca9001e120c655846f196e020c48d4009800232a40049145196900260078009001711b405940098c16003c0008ca9002e060400185c30b7e150c425887f06a6472c6508a2519350016000800f0b82170c2df8071195a32a425f800d0012005c0c0800b0a8600140b78846801301c465684bf000232a42e185bf015a318c0098cb50016002431b81910a82328437b8080802701c463180ad195a12fc00580130322328200bc0571405004e001889d101e20d4039833f193900360388cad001e000c08480ad18c6002c0c883531941002e2e185bf097e150c004c5c10b86211c4258835102a457424e40018002002c004809c80170004005800f0b8a170c0198017001a348465a8127001210b402388b70049003657d8009801a004c007807508da117c0044017801a0004009800f002e349c04284df011101062378d28802f003400080030b8a170c2df84d9010a0d4c673818d0a86024c055400d8002014c682804115f500060098053001e11b40008d011a0600d4413881d01aa00346608ca7018a19446354001801e117c236807500260004004d015101e005c0048d14802f207c41485c50b824d2c2ed84428013346c68b860f09a21072000c00f08be17142e085c3013e0354216842b001200042ec8421101e405c2228c6f0ca2330a009c0530026005c635809f0083207c4148035801e11bc22f80511a0d005e0098053001e000c237845f1a0e33f49a08827103a035457d8cc123ca3412009c003001e004c3058afb2696405440793a506b6117c65540138026207c80a8829101e005c03a8041268200d2020c00306b632da01ac003006a0d6c655403588be003a00bc5c50b824e942ed860f088601d4007845f1a35004e00785c50b82170c04f80d5085a10ac0048001008e1764210880f202e1114009810900ba472c1568cc8802702e4007400b801e11a400580130006340401a8ca70a06005a01ac0350016004c680800f0b8a4ccc41f88370f3e207406a8cc1009a01046828109085e31aa020c0d5198217142e1804d1a0a010431581810a2e10ca026c0030c2a1c34150908c8083035466085c51a0a10bc83e8c6a806b004c00784bb002e01f42648034802f002c0098d01001e33540398837103a035466080170082023c6354041800617142e1804d149610cc68286250c2a1c3432c84910ac5005e00b800e8017004c007800b097a11a401ac46d1a05002e009800f0b8616fc0058837103a212406a803500a6329c660804118d6150c0198109239d014e234800e806b20dc40e8013001e11a4006cafb006a3412005c013001e000c2e285c10b864ccc24f849d001a002c2f285e30866207c414844b00fa1414029407d801e017e2348ca6802717142e085c300be12fc03e849f093a0014009407d8b8a170c41b900b103a2054215842d0bb2472202fc00f00be131403e808988da349203ec05f098a133403e8073106e2074044407d801e01f423680030692336203ec00f08da32ca02fc07d101e405441a809f01aa2bec999805e80fb17042e1807d093e1274002915c80fb20dc40e809f01aa01f457d805f80be022657d80d5001e000c04480a50e1a47940ea8c9b0a0605b2052c00f196a3324047c10918b9022604f807118c501f641b881d01aa027c20d8003010a017c03e8c7718ca18543868639211a06cc32c407d8062021441b881d01aa003c084807d2396332203ec0d5001e194403a8425199501d6237800e80bf003c6398cc50ca2349a009c00b0bba244c216400f80fa116c009800f0112009c03a808e804f009c06040138baa0302007c013014a02d426f84cd1a4a347c02f8d0d001e02f4695400f802602d426f80a51a4a133468f805f1a1a000c25d800f005e067c39f80b7017e4054407903c817f000c04f80d518ea479466340b5814a01c40098003196632bc2628cad00be32a405e8cb5016a214c80a809f01aa) (ReplayFast.packedGroup 6 0x4dc02480210a560032001c75d009200842469323000600362f3838c800b012484c80a70026075403280010eba09d485e813700420434002824b02ee0be400b400580320afc2a580048003004c3ae909904e6039409b8049004200040068249015201ec3ad8065070a005e2f38280801b004c09b80e5217a4264139800100924ad400b82550042013c024875d070a0c4c006401782460cb4125810e800305e4009909904e604dc00b922500422acc09d875d0092008400385e70001005e009875d0092008403f80a716c6179c000813b021a0424559852d083216141e788510a1500460039364801f0de429981590291001623f87148003000400284651ca50016000800508d63982002c001000a11b46d24005801e397c000802108b6395c3348004801f004c8f78d510542389407d8062800b00bc3538316800300146d28e5d004200040078e6108b2395c04b8669002247bc5508d510db61e1c3c89017111e41742f480451cb1004622c8e571cc2008472f801b0c0e01646a8400f88ce00060028da51ca600440008d5101f6009c72f86ad011600146d28021002200046a88e5308ba395c04b86db0f121da407d802f1c4a003c3f540119ca6398400b8287003a397c00880af0282354200ec01723de1864143800f012a1d6404540179ca6398430780051b4a008400b8d5101f61b649644017802e47bc72f40179cc200146d2802f0c7e02bc3538d51003e093c8e5939d1c490016237802d08d2394c72e8e610042117c72b8005002e19a4729860f203e06c4396801c802f223440b91ef12363542002c03d1cbe1a9c05780231aa222144438109239640447fc90071c4a004407783971caa38c400b8eef000a068491e8067092d00b62348e531cba39840168e5f08be395c334802123de354445e872d0e66007600e83591ca100b672e84691ca6396c2688e610c1e1074409905100470084353802280570a1c009402780420a6403540058d3e0004730802100260a1c358875f1cbe1d4c245801f1b4a00cc236845f08d2397472b8e5301fe221444390111ff2401c0778e55053e015c00292171c4a10ec2fb839705f638c412381668003119c7298037004e000472f82ad25c90006010861d08de369422e8e57012e00bc2358e5d0816327c305842302fe203c40c8815014207a40f2879110ee0d6405d8013003a03d414f83411c4a38f412c862d0d72224c3da86d70df21994336866f0e42165c000869106e60d9c2488b50804f0084235846f07160d6410b80a11565008e07f845f1cad007e143801b1ca600bc7308e5f053e3894353939c8037397c730860708b2119472b8e5d0cd241041438aa1053e389435384c10c5a22144439017200e41743258e592312139c00e86fb1cb5004e009875d00422c1400d80270046006c00980210092094c20b802b080e041c3ab852b003e292401883011692191c1c780211696247c5a283cf07de0f9c5598b3d043606fc10985970d4a183401682308063012400d801f1492105c01581070a56004c1298407079e1d5c0118021121e2c2c5838afd161a08fc1f783e715662c0400a81bf0952064c38e8aff00f2217c10f800a80570124011801b0026008401c8a490062099401a8301168a2d24384802a806b004c01c803104ca012400d8a49004600845858b070e1227ca018c021160a006c34f86610021009e18c83fe8037006c013402b872a2cea013c02116f1008e3b18012803f00e4009c151092a069a007c06d1aa20a2c712400d8bce0332002c6b1092a0014011400180024022005c001222100260008870800b015c15840038a560e0a000c003001218540008637000a004c386800d0cb10016002800f00160224002800b001e010400180050016183c007802108be34549a08669202e22140d8835919e1003635880088017106c00480010006185431b870d0cb206cc194400180060004007846919f601d4687835900e233b4654803b0019002600183590012009c009801f19d6337400580c91a0607bc0158035105e008403a84010ffe0f949af402b80060d64009801f19d6002c0648d0303de33740388065031200842008ab31b8e41ec52c402780560024007800306b200140138d2719e2338c0388caf00860222013c0c9005601940388031001200042e1803f1966343414c80271a3e14640a282b11655010e3058042807f00ac018860b0012000c1ac800100e200fc6548ced19be010e0c484df03de172201fc02b00ca00242e285bf0086057401f801105622cb42448b28808701c400480030c42003c01e80a31d820d1c02182b101d6051499181010a3a1234099403f807e000a021c009001e000c8e682b1007f18ec8868061162e0a12018c031001d00ee39980908057003c015803180e2117c65a8d19006201d42368d311a56137c021402b801e0014015845f1a2a011c020402b801e0004015803b18da31940a2807118e24cf40568c63099a31bc021846f18f100ee015800f00ea00ec02a829f00b900ee0078ccb08be011c661402b80ea099400480030c42003c1ac803d004200ac0518ec1068e0ac401d8047007e4194162867703b2448422b403b80420994000800f1a1e33a467b8cdb06e6015c08484010075011e01086a7013500fe1328001001e342c67080b119ae0dcc02b810900770d8404387cd1699)) (q (ReplayFast.packedGroup 4 0x6400180490042296c003876316ee08fc0008b410eba2dec3ab8b7d05b212545bc8925079e08e400a885f169e0f9c5ac871d118a06fc172800a800700140018012800b1e4c002801280071d4c3af8021000a01dc2838003001e00140108b6316ee2df400b8021000a01dc2838b4f07d607cc3ac8fe108062dec199903f001a2dc42dc80ce801f001403b85070042003c5b18b7d16b20f545bb8b630eb2100c428827b02a6162429991f116e9003e00280770a0e0084001c7590806000a002c761000a00843b18b76800b1d74002802100de296c5bd800722320e6a002c021271a0eb43b18757000a4e8c1f38ab300de2ddc5be8b5927864422002c7570ec60eb4128938d0eba00841f3800f00de2de45b78b7713be2df45bd8b5922321a4c97f83f90e3a00145a7400380062aca002c6ef000900669e48ab2802300440044017848209144f3400d804a09cc2504009800201da002c00910bd000e5be8b7700522d8a000c013026e42641328001000601a2000c7510001000e3aa80018002004c84c8265026e124c0344001804200040248a5a80031d6c00280010026426413990bd01ca000c6ac832d007a14c4234800301ca00140098d5923e6426413990bd000200f4012812b065a00341e54003849208940099099026e000a006c0130eba) (ReplayFast.packedGroup 0 0x1580030022000c0048021160a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27080 : (runProg 6 (evenMask 217) (s27080,get4 s27080 0) p27080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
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
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h82 h86 h88 h90 h100 h102 h104 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s27080 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z708,Z4812,Z708,Z708⟩,⟨(R u24 Z1617 24),Z5734,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2537 113),Z6998,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z181,Z3799,Z181,Z181⟩,⟨(R Z966 u81 81),Z5010,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z2002 u40 40),Z6043,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2774 u38 38),Z7134,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z380,(R (R Z4152 u36 36) u100 100),Z380,Z380⟩,⟨(R u24 Z1189 24),(R Z5196 u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2177,Z6551,Z2177,Z2177⟩,⟨Z3091,Z7573,Z3091,Z3091⟩⟩,⟨⟨Z565,Z4624,Z565,Z565⟩,⟨Z1401,(R Z5394 u86 86),Z1401,Z1401⟩,⟨(R (R Z2345 u111 111) u125 125),Z6834,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3355,Z7722,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z741 15),Z4888,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5777 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7036,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3849,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u82 Z1000 82),Z5056,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2108,Z6123,Z2108,Z2108⟩,⟨Z2860,Z7163,Z2860,Z2860⟩⟩,⟨⟨Z429,(R Z4256 u86 86),Z429,Z429⟩,⟨(R u24 Z1206 24),(R (R Z5258 u36 36) u100 100),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R Z2236 u111 111) u123 123),Z6663,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3177,Z7626,Z3177,Z3177⟩⟩,⟨⟨Z600,Z4708,Z600,Z600⟩,⟨(R u90 Z1431 90),Z5440,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2373 u38 38),Z6886,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3434,Z7755,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3716,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u15 Z766 15),Z4918,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,Z5828,Z1871,Z1871⟩,⟨Z2652,Z7097,Z2652,Z2652⟩⟩,⟨⟨(R Z273 u38 38),Z3882,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5099,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2139,Z6255,Z2139,Z2139⟩,⟨Z2935,Z7338,Z2935,Z2935⟩⟩,⟨⟨(R Z483 u26 26),Z4344,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R Z2263 u36 36),Z6721,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u128 Z3215 128),Z7650,(R u128 Z3215 128),(R u128 Z3215 128)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4752 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1481,Z5595,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6935,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3506,Z7836,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 (R u82 Z905 82) 90),(R Z4949 u86 86),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨(R u102 Z1957 102),Z5955,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2698 u100 100),Z7116,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u79 Z328 79),Z4072,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1129,(R (R Z5153 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2155,Z6463,Z2155,Z2155⟩,⟨Z3005,Z7395,Z3005,Z3005⟩⟩,⟨⟨Z507,Z4484,Z507,Z507⟩,⟨Z1343,(R Z5362 u86 86),Z1343,Z1343⟩,⟨(R Z2293 u100 100),Z6767,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u128 (R u127 Z3299 127) 128),Z7688,(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨Z677,(R Z4791 u86 86),Z677,Z677⟩,⟨Z1516,Z5660,Z1516,Z1516⟩,⟨(R u49 Z2514 49),Z6979,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z714,Z4836,Z714,Z714⟩,⟨Z1659,(R (R Z5761 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2543 49),Z7012,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3813,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 Z975 24),(R (R Z5017 u36 36) u100 100),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6063,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R Z2778 u38 38),Z7141,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u104 Z392 104),Z4180,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u24 Z1193 24),(R Z5205 u86 86),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2184,Z6567,Z2184,Z2184⟩,⟨(R Z3097 u64 64),Z7584,(R Z3097 u64 64),(R Z3097 u64 64)⟩⟩,⟨⟨Z579,Z4648,Z579,Z579⟩,⟨Z1411,(R Z5402 u86 86),Z1411,Z1411⟩,⟨Z2351,Z6838,Z2351,Z2351⟩,⟨Z3373,Z7726,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z747 79),Z4897,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1762 u100 100),(R (R Z5782 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2596 49),Z7058,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z1010 82),Z5070,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2113,Z6135,Z2113,Z2113⟩,⟨(R (R Z2880 u40 40) u64 64),Z7167,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4284 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1259 u26 26),(R (R Z5269 u36 36) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6683,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3185,Z7631,Z3185,Z3185⟩⟩,⟨⟨Z606,Z4724,Z606,Z606⟩,⟨(R u90 Z1435 90),Z5461,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u102 Z2379 102),Z6891,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3456,Z7759,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3726,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u79 Z786 79),Z4922,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1896 u38 38),Z5848,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2668 u36 36),Z7103,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z284,Z3966,Z284,Z284⟩,⟨(R Z1075 u81 81),Z5123,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2143,Z6283,Z2143,Z2143⟩,⟨Z2965,Z7343,Z2965,Z2965⟩⟩,⟨⟨Z489,Z4360,Z489,Z489⟩,⟨(R u90 Z1324 90),(R Z5325 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2269,Z6729,Z2269,Z2269⟩,⟨Z3223,Z7673,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z645 79),Z4767,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z5614 u36 36) u100 100),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6945,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3524,Z7845,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z158,Z3763,Z158,Z158⟩,⟨Z938,Z4961,Z938,Z938⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5987,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2706 49),Z7120,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4092,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1167,Z5174,Z1167,Z1167⟩,⟨Z2165,Z6487,Z2165,Z2165⟩,⟨Z3012,Z7423,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z524 15),Z4508,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1364,(R Z5370 u86 86),Z1364,Z1364⟩,⟨Z2303,Z6807,Z2303,Z2303⟩,⟨Z3318,Z7694,Z3318,Z3318⟩⟩,⟨⟨Z686,(R Z4796 u86 86),Z686,Z686⟩,⟨Z1529,(R (R Z5670 u36 36) u100 100),Z1529,Z1529⟩,⟨(R u49 Z2521 49),Z6983,(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z719,Z4856,Z719,Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5765 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),Z7028,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨Z979,Z5044,Z979,Z979⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6083,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R Z2801 u86 86),Z7147,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z406,Z4204,Z406,Z406⟩,⟨(R u24 Z1197 24),(R (R Z5212 u36 36) u100 100),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2188,Z6599,Z2188,Z2188⟩,⟨(R u128 Z3115 128),Z7589,(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨Z585,Z4676,Z585,Z585⟩,⟨(R Z1415 u26 26),(R Z5411 u86 86),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2358,Z6846,Z2358,Z2358⟩,⟨Z3380,Z7730,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z758,Z4902,Z758,Z758⟩,⟨(R Z1789 u36 36),(R (R Z5786 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2608 49),Z7070,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R Z1021 u88 88),(R Z5077 u86 86),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2128,Z6153,Z2128,Z2128⟩,⟨(R u128 (R u104 Z2902 104) 128),Z7171,(R u128 (R u104 Z2902 104) 128),(R u128 (R u104 Z2902 104) 128)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4300 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1265 90),Z5303,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2246,Z6703,Z2246,Z2246⟩,⟨Z3196,Z7638,Z3196,Z3196⟩⟩,⟨⟨Z612,Z4736,Z612,Z612⟩,⟨Z1447,(R (R Z5471 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u102 Z2385 102),Z6898,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3463,Z7764,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z790 79),Z4936,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1905 102),Z5860,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2672 u36 36),Z7107,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R Z294 u86 86),Z3992,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1084,Z5134,Z1084,Z1084⟩,⟨Z2147,Z6319,Z2147,Z2147⟩,⟨(R Z2987 u26 26),Z7352,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u90 Z497 90),Z4440,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5348 u86 86),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2278,Z6736,Z2278,Z2278⟩,⟨(R u128 (R u127 Z3291 127) 128),Z7679,(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4774 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1502,Z5635,Z1502,Z1502⟩,⟨(R u104 Z2491 104),Z6966,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3546,Z7849,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3769,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z948,(R (R Z4981 u36 36) u100 100),Z948,Z948⟩,⟨(R u102 Z1968 102),Z6007,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2719 49),Z7125,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z353,Z4112,Z353,Z353⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z5185,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z2169,Z6515,Z2169,Z2169⟩,⟨(R u63 Z3031 63),Z7434,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4560 u36 36) u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1388 u95 95),(R (R (R Z5375 u36 36) u86 86) u100 100),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2319,Z6818,Z2319,Z2319⟩,⟨Z3324,Z7703,Z3324,Z3324⟩⟩,⟨⟨Z691,Z4801,Z691,Z691⟩,⟨(R u90 Z1539 90),Z5706,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2526 113),Z6988,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z723,(R (R Z4864 u36 36) u100 100),Z723,Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5771 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7032,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3842,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z989 24),Z5051,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2083,Z6099,Z2083,Z2083⟩,⟨(R u63 Z2821 63),Z7158,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4240,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 Z1201 24),Z5243,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2217,Z6619,Z2217,Z2217⟩,⟨(R u63 Z3126 63),Z7596,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z593,Z4692,Z593,Z593⟩,⟨(R u90 Z1423 90),(R Z5415 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2367,Z6876,Z2367,Z2367⟩,⟨Z3415,Z7744,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3701,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z762 15),Z4910,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1813 u100 100),Z5819,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2624 113),Z7080,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3878,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1048,(R Z5085 u86 86),Z1048,Z1048⟩,⟨Z2135,Z6165,Z2135,Z2135⟩,⟨(R u49 Z2921 49),Z7332,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z470,Z4320,Z470,Z470⟩,⟨(R u90 Z1315 90),Z5311,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2254,Z6716,Z2254,Z2254⟩,⟨(R Z3200 u64 64),Z7642,(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨Z616,Z4745,Z616,Z616⟩,⟨Z1469,Z5506,Z1469,Z1469⟩,⟨(R u102 Z2392 102),Z6921,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3500,Z7768,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3747,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4941 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5868,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2694 u100 100),Z7112,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u15 Z309 15),Z4052,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1091 24),Z5145,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2151,Z6435,Z2151,Z2151⟩,⟨(R Z2991 u26 26),Z7385,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u90 Z501 90),Z4460,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2287,Z6744,Z2287,Z2287⟩,⟨(R u128 (R u127 Z3295 127) 128),Z7684,(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4786 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1509,Z5647,Z1509,Z1509⟩,⟨(R u49 Z2509 49),Z6970,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3557⟩⟩,⟨⟨⟨Z173,Z3793,Z173,Z173⟩,⟨Z952,Z4999,Z952,Z952⟩,⟨Z1977,Z6023,Z1977,Z1977⟩,⟨(R (R Z2750 u119 119) u125 125),Z7129,(R (R Z2750 u119 119) u125 125),(R (R Z2750 u119 119) u125 125)⟩⟩,⟨⟨Z364,(R Z4128 u86 86),Z364,Z364⟩,⟨(R u24 Z1185 24),Z5191,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2173,Z6531,Z2173,Z2173⟩,⟨Z3073,Z7479,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4576 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R (R Z5379 u36 36) u86 86) u100 100),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2339,Z6826,Z2339,Z2339⟩,⟨Z3328,Z7711,Z3328,Z3328⟩⟩,⟨⟨Z702,Z4808,Z702,Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5714 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z6992,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z709,Z4827,Z709,Z709⟩,⟨(R Z1629 u64 64),Z5750,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6999,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨Z184,Z3800,Z184,Z184⟩,⟨(R Z967 u81 81),Z5011,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u104 Z2004 104),Z6051,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2775,Z7135,Z2775,Z2775⟩⟩,⟨⟨(R u104 Z383 104),Z4168,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u24 Z1190 24),(R Z5197 u86 86),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2178,Z6555,Z2178,Z2178⟩,⟨(R Z3093 u64 64),Z7575,(R Z3093 u64 64),(R Z3093 u64 64)⟩⟩,⟨⟨Z567,Z4628,Z567,Z567⟩,⟨Z1402,(R Z5399 u86 86),Z1402,Z1402⟩,⟨(R (R Z2347 u111 111) u125 125),Z6835,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3357,Z7723,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z742 79),Z4890,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1736 u36 36),(R (R Z5778 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7055,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1004,(R Z5057 u86 86),Z1004,Z1004⟩,⟨Z2109,Z6125,Z2109,Z2109⟩,⟨(R u24 Z2863 24),Z7164,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4264 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1207 24),Z5261,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z2237 u111 111),Z6667,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3182,Z7627,Z3182,Z3182⟩⟩,⟨⟨Z602,Z4712,Z602,Z602⟩,⟨(R u90 Z1432 90),Z5451,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2374 u38 38),Z6888,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3437,Z7756,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u15 Z767 15),Z4919,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1892 u38 38),Z5834,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2656,Z7099,Z2656,Z2656⟩⟩,⟨⟨Z275,Z3885,Z275,Z275⟩,⟨(R (R Z1071 u81 81) u86 86),Z5100,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2140,Z6263,Z2140,Z2140⟩,⟨(R u113 Z2946 113),Z7340,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z484 u26 26),Z4348,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1321 90),(R Z5320 u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2264 u36 36),Z6726,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u128 Z3217 128),Z7651,(R u128 Z3217 128),(R u128 Z3217 128)⟩⟩,⟨⟨(R u15 Z630 15),Z4753,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1490,Z5597,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6941,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3517,Z7839,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z139,Z3760,Z139,Z139⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R Z4950 u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R u102 Z1959 102),Z5959,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2699 u100 100),Z7117,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u79 Z331 79),Z4076,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1130 24),(R (R Z5154 u36 36) u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2156,Z6475,Z2156,Z2156⟩,⟨(R u90 Z3006 90),Z7396,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z512,Z4492,Z512,Z512⟩,⟨Z1349,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1349,Z1349⟩,⟨(R Z2294 u100 100),Z6774,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u128 (R u127 Z3300 127) 128),Z7689,(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨Z678,(R Z4792 u86 86),Z678,Z678⟩,⟨Z1520,Z5661,Z1520,Z1520⟩,⟨(R u49 Z2515 49),Z6980,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z715,Z4846,Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5762 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2544 49),Z7014,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z191 u100 100),Z3814,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u24 Z976 24),(R (R Z5018 u36 36) u100 100),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6067,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z2779 u38 38),Z7142,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u104 Z394 104),Z4184,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u24 Z1194 24),(R Z5206 u86 86),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2185,Z6571,Z2185,Z2185⟩,⟨(R u128 Z3109 128),Z7585,(R u128 Z3109 128),(R u128 Z3109 128)⟩⟩,⟨⟨Z580,Z4652,Z580,Z580⟩,⟨Z1412,(R Z5408 u86 86),Z1412,Z1412⟩,⟨Z2352,Z6840,Z2352,Z2352⟩,⟨Z3375,Z7727,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z748 79),Z4898,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1786 u36 36),(R (R Z5783 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2597 49),Z7065,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3863,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z1011 82),Z5071,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2116,Z6139,Z2116,Z2116⟩,⟨(R u128 Z2896 128),Z7168,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4288 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1260 u26 26),(R (R Z5271 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2242,Z6691,Z2242,Z2242⟩,⟨Z3186,Z7632,Z3186,Z3186⟩⟩,⟨⟨Z608,Z4728,Z608,Z608⟩,⟨(R u90 Z1436 90),(R (R Z5466 u36 36) u100 100),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2381,Z6893,Z2381,Z2381⟩,⟨Z3458,Z7761,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z787 79),Z4925,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1897,Z5849,Z1897,Z1897⟩,⟨Z2669,Z7104,Z2669,Z2669⟩⟩,⟨⟨(R u102 Z286 102),Z3976,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 Z1078 24),Z5124,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2144,Z6287,Z2144,Z2144⟩,⟨Z2966,Z7349,Z2966,Z2966⟩⟩,⟨⟨(R u90 Z491 90),Z4368,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z5326 u86 86),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2271,Z6730,Z2271,Z2271⟩,⟨(R Z3228 u125 125),Z7674,(R Z3228 u125 125),(R Z3228 u125 125)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4768 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z5615 u36 36) u100 100),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R Z2477 u64 64),Z6960,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3525,Z7846,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z162,Z3764,Z162,Z162⟩,⟨Z939,Z4962,Z939,Z939⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5991,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2707 49),Z7122,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4100,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5176,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2166,Z6495,Z2166,Z2166⟩,⟨(R u63 Z3023 63),Z7429,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4512,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1366,(R Z5371 u86 86),Z1366,Z1366⟩,⟨Z2304,Z6808,Z2304,Z2304⟩,⟨Z3320,Z7695,Z3320,Z3320⟩⟩,⟨⟨Z688,(R Z4797 u86 86),Z688,Z688⟩,⟨(R u90 Z1532 90),(R (R Z5671 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2522 49),Z6984,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z720,Z4857,Z720,Z720⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5768 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2568 113),Z7029,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3829,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z980,Z5047,Z980,Z980⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6087,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u63 Z2814 63),Z7148,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4224,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1198 24),Z5215,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2189,Z6607,Z2189,Z2189⟩,⟨Z3117,Z7593,Z3117,Z3117⟩⟩,⟨⟨Z588,Z4680,Z588,Z588⟩,⟨(R Z1420 u26 26),(R Z5412 u86 86),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2360,Z6847,Z2360,Z2360⟩,⟨Z3395,Z7731,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3686,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z759 15),Z4904,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1791,(R (R Z5787 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u49 Z2609 49),Z7071,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z249,Z3873,Z249,Z249⟩,⟨Z1023,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1023,Z1023⟩,⟨Z2131,Z6155,Z2131,Z2131⟩,⟨(R u49 Z2914 49),Z7172,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z455,(R Z4303 u86 86),Z455,Z455⟩,⟨(R u90 Z1267 90),Z5307,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2248,Z6707,Z2248,Z2248⟩,⟨Z3197,Z7639,Z3197,Z3197⟩⟩,⟨⟨Z613,Z4738,Z613,Z613⟩,⟨Z1452,(R (R Z5472 u36 36) u100 100),Z1452,Z1452⟩,⟨Z2387,Z6899,Z2387,Z2387⟩,⟨Z3465,Z7765,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3742,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z792 79),(R Z4937 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1906 102),Z5863,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2673 u36 36),Z7108,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z300,(R (R Z4012 u36 36) u100 100),Z300,Z300⟩,⟨Z1085,Z5135,Z1085,Z1085⟩,⟨Z2148,Z6343,Z2148,Z2148⟩,⟨(R Z2988 u26 26),Z7359,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z498,Z4444,Z498,Z498⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z5349 u86 86),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2280,Z6737,Z2280,Z2280⟩,⟨(R u128 (R u127 Z3292 127) 128),Z7680,(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨(R u79 Z657 79),Z4777,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1503,Z5637,Z1503,Z1503⟩,⟨(R u128 (R u104 Z2494 104) 128),Z6967,(R u128 (R u104 Z2494 104) 128),(R u128 (R u104 Z2494 104) 128)⟩,⟨Z3547,Z7850,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3771,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z949,Z4988,Z949,Z949⟩,⟨(R u102 Z1969 102),Z6011,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2732 113),Z7126,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z354,Z4116,Z354,Z354⟩,⟨(R (R Z1181 u95 95) u119 119),Z5187,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z2170,Z6519,Z2170,Z2170⟩,⟨(R u63 Z3036 63),Z7442,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4564 u36 36) u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R (R Z5376 u36 36) u86 86) u100 100),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2321,Z6819,Z2321,Z2321⟩,⟨Z3325,Z7704,Z3325,Z3325⟩⟩,⟨⟨Z693,Z4802,Z693,Z693⟩,⟨(R u90 Z1545 90),(R (R Z5710 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2527 113),Z6989,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z727 15),(R (R Z4865 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1712,(R (R Z5772 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2572 113),Z7033,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3845,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z990,Z5053,Z990,Z990⟩,⟨Z2084,Z6107,Z2084,Z2084⟩,⟨(R u63 Z2824 63),Z7159,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4244,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u24 Z1202 24),Z5254,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2219,Z6623,Z2219,Z2219⟩,⟨(R u63 Z3127 63),Z7604,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z594,Z4696,Z594,Z594⟩,⟨Z1425,(R Z5416 u86 86),Z1425,Z1425⟩,⟨(R Z2369 u38 38),Z6880,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3417,Z7746,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z763 15),Z4914,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1814 u100 100),Z5822,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2636 113),Z7081,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3879,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1063,(R Z5086 u86 86),Z1063,Z1063⟩,⟨Z2136,Z6167,Z2136,Z2136⟩,⟨(R u49 Z2926 49),Z7333,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z472,Z4324,Z472,Z472⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5314 u86 86),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2255,Z6718,Z2255,Z2255⟩,⟨(R Z3201 u64 64),Z7647,(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨Z617,Z4747,Z617,Z617⟩,⟨Z1470,Z5507,Z1470,Z1470⟩,⟨(R u102 Z2394 102),Z6922,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3501,Z7788,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3749,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4942 u36 36) u86 86) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5869,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2695,Z7113,Z2695,Z2695⟩⟩,⟨⟨(R u15 Z315 15),Z4056,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1092 24),(R (R Z5149 u36 36) u100 100),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2152,Z6443,Z2152,Z2152⟩,⟨Z2994,Z7388,Z2994,Z2994⟩⟩,⟨⟨(R u90 Z502 90),Z4464,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5359 u86 86),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R Z2289 u100 100),Z6745,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u128 (R u127 Z3296 127) 128),Z7685,(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨Z669,(R Z4787 u86 86),Z669,Z669⟩,⟨Z1510,Z5650,Z1510,Z1510⟩,⟨(R u49 Z2510 49),Z6971,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3559⟩⟩,⟨⟨⟨Z175,Z3794,Z175,Z175⟩,⟨Z960,Z5001,Z960,Z960⟩,⟨Z1989,Z6027,Z1989,Z1989⟩,⟨Z2753,Z7131,Z2753,Z2753⟩⟩,⟨⟨(R u24 Z365 24),Z4132,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1186 24),Z5192,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2174,Z6535,Z2174,Z2174⟩,⟨Z3085,Z7481,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4580 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1394,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1394,Z1394⟩,⟨(R (R Z2342 u111 111) u125 125),Z6827,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3351,Z7719,Z3351,Z3351⟩⟩,⟨⟨Z703,Z4809,Z703,Z703⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5715 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),Z6993,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z710,(R (R Z4828 u36 36) u100 100),Z710,Z710⟩,⟨(R u128 Z1645 128),Z5751,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2541,Z7000,Z2541,Z2541⟩⟩,⟨⟨Z188,Z3810,Z188,Z188⟩,⟨(R Z969 u81 81),(R (R Z5014 u36 36) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 Z2010 104),Z6055,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2776 u38 38),Z7136,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u104 Z386 104),Z4172,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u24 Z1191 24),(R (R (R Z5198 u36 36) u86 86) u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2182,Z6559,Z2182,Z2182⟩,⟨(R Z3094 u64 64),Z7577,(R Z3094 u64 64),(R Z3094 u64 64)⟩⟩,⟨⟨Z568,Z4636,Z568,Z568⟩,⟨Z1403,(R Z5400 u86 86),Z1403,Z1403⟩,⟨Z2348,Z6836,Z2348,Z2348⟩,⟨Z3359,Z7724,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3661,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z743 79),Z4892,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1737 u38 38),(R (R Z5779 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2594,Z7056,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1005,Z5058,Z1005,Z1005⟩,⟨Z2110,Z6127,Z2110,Z2110⟩,⟨(R u24 Z2866 24),Z7165,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4275 u36 36) u86 86) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u24 Z1208 24),Z5265,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R (R Z2238 u111 111) u123 123),Z6675,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3183,Z7628,Z3183,Z3183⟩⟩,⟨⟨Z604,Z4716,Z604,Z604⟩,⟨(R u90 Z1433 90),(R (R Z5454 u36 36) u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u102 Z2376 102),Z6889,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3451,Z7757,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3722,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u15 Z768 15),Z4920,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1893 u38 38),Z5843,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2658,Z7101,Z2658,Z2658⟩⟩,⟨⟨(R u102 Z277 102),Z3886,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5117 u36 36) u100 100),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2141,Z6275,Z2141,Z2141⟩,⟨(R u113 Z2958 113),Z7341,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z485 u26 26),Z4352,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5323 u86 86),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R Z2266 u36 36),Z6727,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u128 Z3218 128),Z7655,(R u128 Z3218 128),(R u128 Z3218 128)⟩⟩,⟨⟨(R u15 Z632 15),Z4757,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1494 u95 95),(R (R Z5598 u36 36) u100 100),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6943,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3519,Z7841,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3761,Z141,Z141⟩,⟨Z917,(R Z4951 u86 86),Z917,Z917⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5967,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2700,Z7118,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z334 79),Z4080,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1132 24),(R (R Z5155 u36 36) u100 100),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2163,Z6479,Z2163,Z2163⟩,⟨(R u90 Z3007 90),Z7419,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z518 15),Z4496,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1350,(R Z5366 u86 86),Z1350,Z1350⟩,⟨Z2295,Z6776,Z2295,Z2295⟩,⟨(R u128 Z3316 128),Z7692,(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨Z680,(R Z4794 u86 86),Z680,Z680⟩,⟨(R Z1526 u26 26),(R (R Z5668 u36 36) u100 100),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2518 49),Z6981,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z717,(R (R Z4849 u36 36) u100 100),Z717,Z717⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5763 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z7026,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z192 u100 100),Z3816,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u24 Z977 24),(R (R Z5019 u36 36) u100 100),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6071,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u102 Z2793 102),Z7144,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u104 Z397 104),Z4188,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u24 Z1195 24),(R Z5207 u86 86),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2186,Z6587,Z2186,Z2186⟩,⟨Z3111,Z7586,Z3111,Z3111⟩⟩,⟨⟨Z581,Z4660,Z581,Z581⟩,⟨Z1413,(R Z5409 u86 86),Z1413,Z1413⟩,⟨Z2354,Z6844,Z2354,Z2354⟩,⟨Z3376,Z7728,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z751 79),Z4899,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1787 u36 36),(R (R Z5784 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2598 49),Z7066,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3864,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 Z1012 82),(R Z5073 u86 86),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2119,Z6147,Z2119,Z2119⟩,⟨(R u104 Z2897 104),Z7169,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4292 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1262 90),(R (R Z5273 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2243,Z6695,Z2243,Z2243⟩,⟨Z3194,Z7633,Z3194,Z3194⟩⟩,⟨⟨Z609,Z4732,Z609,Z609⟩,⟨Z1437,(R (R Z5469 u36 36) u100 100),Z1437,Z1437⟩,⟨(R u102 Z2382 102),Z6896,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3460,Z7762,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z788 79),Z4933,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1899 102),Z5852,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2670 u36 36),Z7105,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u102 Z288 102),Z3980,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 Z1079 24),Z5126,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2145,Z6291,Z2145,Z2145⟩,⟨Z2976,Z7350,Z2976,Z2976⟩⟩,⟨⟨Z492,Z4428,Z492,Z492⟩,⟨(R u90 Z1326 90),(R Z5341 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2272,Z6732,Z2272,Z2272⟩,⟨(R u63 Z3241 63),Z7675,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4769,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z5616 u36 36) u100 100),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6961,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3528,Z7847,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3765,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z940,Z4963,Z940,Z940⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5995,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2712 49),Z7123,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4104,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z5177,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2167,Z6499,Z2167,Z2167⟩,⟨(R u63 Z3024 63),Z7430,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4516 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1369,(R Z5372 u86 86),Z1369,Z1369⟩,⟨Z2313,Z6814,Z2313,Z2313⟩,⟨Z3322,Z7696,Z3322,Z3322⟩⟩,⟨⟨Z689,(R Z4798 u86 86),Z689,Z689⟩,⟨(R u90 Z1533 90),Z5702,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2524 49),Z6986,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z721,Z4858,Z721,Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5769 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2569 113),Z7030,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z987 24),Z5048,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6091,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z2815 63),Z7149,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4232,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u24 Z1199 24),Z5219,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2191,Z6611,Z2191,Z2191⟩,⟨(R Z3121 u123 123),Z7594,(R Z3121 u123 123),(R Z3121 u123 123)⟩⟩,⟨⟨Z590,Z4684,Z590,Z590⟩,⟨(R u90 Z1421 90),(R Z5413 u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2361,Z6862,Z2361,Z2361⟩,⟨Z3403,Z7732,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z760 15),(R Z4905 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R (R Z5788 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u49 Z2610 49),Z7077,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z255,Z3874,Z255,Z255⟩,⟨Z1025,(R Z5083 u86 86),Z1025,Z1025⟩,⟨Z2133,Z6159,Z2133,Z2133⟩,⟨(R u49 Z2917 49),Z7320,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z459,(R Z4304 u86 86),Z459,Z459⟩,⟨(R u90 Z1268 90),Z5309,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2249,Z6711,Z2249,Z2249⟩,⟨(R Z3198 u64 64),Z7640,(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩,⟨⟨Z614,Z4740,Z614,Z614⟩,⟨Z1454,Z5500,Z1454,Z1454⟩,⟨(R u102 Z2389 102),Z6900,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3467,Z7766,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3745,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z793 79),(R Z4939 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1911,Z5864,Z1911,Z1911⟩,⟨Z2680,Z7109,Z2680,Z2680⟩⟩,⟨⟨(R u15 Z305 15),Z4024,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1086,(R (R Z5138 u36 36) u100 100),Z1086,Z1086⟩,⟨Z2149,Z6411,Z2149,Z2149⟩,⟨(R Z2989 u26 26),Z7360,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z499 90),Z4448,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1330 90),(R Z5350 u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2281,Z6738,Z2281,Z2281⟩,⟨(R u128 (R u127 Z3293 127) 128),Z7681,(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨(R u79 Z658 79),Z4781,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1504,Z5642,Z1504,Z1504⟩,⟨(R u128 (R u104 Z2497 104) 128),Z6968,(R u128 (R u104 Z2497 104) 128),(R u128 (R u104 Z2497 104) 128)⟩,⟨Z3551,Z7851,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3773,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z950,Z4991,Z950,Z950⟩,⟨(R u102 Z1970 102),Z6015,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2733 113),Z7127,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4120,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1183 24),Z5189,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2171,Z6525,Z2171,Z2171⟩,⟨(R u63 Z3037 63),Z7443,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4568 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R (R Z5377 u36 36) u86 86) u100 100),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2326,Z6821,Z2326,Z2326⟩,⟨Z3326,Z7708,Z3326,Z3326⟩⟩,⟨⟨Z694,(R (R Z4803 u36 36) u100 100),Z694,Z694⟩,⟨(R Z1550 u86 86),(R (R Z5712 u36 36) u100 100),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2528 113),Z6990,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z732 15),(R (R Z4866 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5774 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z7034,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3847,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u82 Z998 82),Z5054,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2104,Z6119,Z2104,Z2104⟩,⟨(R u63 Z2826 63),Z7160,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4248,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u24 Z1204 24),Z5255,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2224,Z6627,Z2224,Z2224⟩,⟨(R u63 Z3128 63),Z7611,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z595,Z4700,Z595,Z595⟩,⟨Z1426,(R (R Z5433 u36 36) u100 100),Z1426,Z1426⟩,⟨(R Z2370 u38 38),Z6881,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3418,Z7747,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3704,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u15 Z764 15),Z4916,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1815 u100 100),Z5824,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2645 u119 119) u123 123),Z7095,(R (R Z2645 u119 119) u123 123),(R (R Z2645 u119 119) u123 123)⟩⟩,⟨⟨(R Z271 u38 38),Z3880,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1064,(R Z5087 u86 86),Z1064,Z1064⟩,⟨Z2137,Z6245,Z2137,Z2137⟩,⟨(R u49 Z2930 49),Z7334,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4332 u36 36) u100 100),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1317 90),(R Z5315 u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2258,Z6719,Z2258,Z2258⟩,⟨(R Z3203 u64 64),Z7648,(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨Z618,Z4748,Z618,Z618⟩,⟨Z1471,(R (R Z5588 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2397,Z6927,Z2397,Z2397⟩,⟨Z3503,Z7816,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4945 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5870,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2696 u100 100),Z7114,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4060 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1096,(R (R Z5150 u36 36) u100 100),Z1096,Z1096⟩,⟨Z2153,Z6455,Z2153,Z2153⟩,⟨(R u90 Z3001 90),Z7389,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z503,Z4468,Z503,Z503⟩,⟨(R u90 Z1337 90),(R Z5360 u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2290 u100 100),Z6746,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u128 (R u127 Z3297 127) 128),Z7686,(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨Z671,(R Z4788 u86 86),Z671,Z671⟩,⟨Z1514,Z5651,Z1514,Z1514⟩,⟨(R u49 Z2511 49),Z6977,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3560⟩⟩,⟨⟨⟨Z178,Z3795,Z178,Z178⟩,⟨(R Z964 u81 81),(R (R Z5002 u36 36) u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1990,Z6031,Z1990,Z1990⟩,⟨Z2762,Z7132,Z2762,Z2762⟩⟩,⟨⟨(R u24 Z370 24),Z4140,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u24 Z1187 24),(R Z5193 u86 86),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2175,Z6539,Z2175,Z2175⟩,⟨Z3086,Z7483,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4584 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1399,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1399,Z1399⟩,⟨(R Z2343 u111 111),Z6829,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3352,Z7720,Z3352,Z3352⟩⟩,⟨⟨Z704,Z4810,Z704,Z704⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5716 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),Z6995,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z711,Z4835,Z711,Z711⟩,⟨(R (R Z1653 u88 88) u95 95),Z5752,(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u49 Z2542 49),Z7008,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3811,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z970,(R (R Z5015 u36 36) u100 100),Z970,Z970⟩,⟨(R (R Z2029 u111 111) u119 119),Z6059,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R Z2777 u38 38),Z7137,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z390,Z4176,Z390,Z390⟩,⟨(R u24 Z1192 24),(R Z5204 u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2183,Z6563,Z2183,Z2183⟩,⟨(R Z3096 u64 64),Z7578,(R Z3096 u64 64),(R Z3096 u64 64)⟩⟩,⟨⟨Z573,Z4640,Z573,Z573⟩,⟨Z1404,(R Z5401 u86 86),Z1404,Z1404⟩,⟨Z2349,Z6837,Z2349,Z2349⟩,⟨Z3372,Z7725,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z744 79),Z4894,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1755 102),(R (R Z5780 u36 36) u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2595 49),Z7057,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1006,Z5069,Z1006,Z1006⟩,⟨Z2112,Z6131,Z2112,Z2112⟩,⟨(R u24 Z2872 24),Z7166,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1235,Z5266,Z1235,Z1235⟩,⟨(R (R Z2240 u111 111) u123 123),Z6679,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3184,Z7629,Z3184,Z3184⟩⟩,⟨⟨Z605,Z4720,Z605,Z605⟩,⟨(R u90 Z1434 90),Z5457,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2378,Z6890,Z2378,Z2378⟩,⟨Z3452,Z7758,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3725,Z88,Z88⟩,⟨(R u79 Z785 79),(R Z4921 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1894 u38 38),Z5847,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2665,Z7102,Z2665,Z2665⟩⟩,⟨⟨(R u102 Z282 102),Z3902,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5122,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2142,Z6279,Z2142,Z2142⟩,⟨(R (R Z2961 u123 123) u125 125),Z7342,(R (R Z2961 u123 123) u125 125),(R (R Z2961 u123 123) u125 125)⟩⟩,⟨⟨(R u90 Z488 90),Z4356,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5324 u86 86),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R Z2267 u36 36),Z6728,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u128 Z3219 128),Z7662,(R u128 Z3219 128),(R u128 Z3219 128)⟩⟩,⟨⟨(R u15 Z634 15),Z4765,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1495 u95 95) u125 125),Z5605,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2454,Z6944,Z2454,Z2454⟩,⟨Z3521,Z7844,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z146,Z3762,Z146,Z146⟩,⟨Z937,(R (R Z4956 u36 36) u100 100),Z937,Z937⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5983,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2701 49),Z7119,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4084 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1148,(R (R Z5156 u36 36) u100 100),Z1148,Z1148⟩,⟨Z2164,Z6483,Z2164,Z2164⟩,⟨(R u90 Z3010 90),Z7422,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z519 15),Z4504,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1355,(R Z5369 u86 86),Z1355,Z1355⟩,⟨Z2300,Z6781,Z2300,Z2300⟩,⟨Z3317,Z7693,Z3317,Z3317⟩⟩,⟨⟨Z684,(R Z4795 u86 86),Z684,Z684⟩,⟨(R u90 Z1527 90),(R (R Z5669 u36 36) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2519 49),Z6982,(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z718,Z4852,Z718,Z718⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5764 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),Z7027,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z193 u100 100),Z3817,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z978,(R (R Z5020 u36 36) u100 100),Z978,Z978⟩,⟨(R u104 Z2065 104),Z6079,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u102 Z2796 102),Z7146,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4191 u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u24 Z1196 24),Z5211,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2187,Z6595,Z2187,Z2187⟩,⟨(R u128 Z3114 128),Z7587,(R u128 Z3114 128),(R u128 Z3114 128)⟩⟩,⟨⟨Z582,Z4664,Z582,Z582⟩,⟨Z1414,(R Z5410 u86 86),Z1414,Z1414⟩,⟨Z2355,Z6845,Z2355,Z2355⟩,⟨Z3378,Z7729,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4901,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z1788 u36 36),(R (R Z5785 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2606 49),Z7067,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z244,Z3866,Z244,Z244⟩,⟨Z1016,(R Z5075 u86 86),Z1016,Z1016⟩,⟨Z2125,Z6151,Z2125,Z2125⟩,⟨(R u128 (R u104 Z2899 104) 128),Z7170,(R u128 (R u104 Z2899 104) 128),(R u128 (R u104 Z2899 104) 128)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4296 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1264 90),(R (R Z5274 u36 36) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2245,Z6699,Z2245,Z2245⟩,⟨Z3195,Z7634,Z3195,Z3195⟩⟩,⟨⟨Z611,(R Z4735 u86 86),Z611,Z611⟩,⟨Z1445,(R (R Z5470 u36 36) u100 100),Z1445,Z1445⟩,⟨(R u102 Z2383 102),Z6897,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3462,Z7763,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z789 79),Z4934,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1901 102),Z5857,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2671 u36 36),Z7106,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u102 Z291 102),(R Z3988 u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1080 24),(R (R Z5128 u36 36) u100 100),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2146,Z6311,Z2146,Z2146⟩,⟨Z2977,Z7351,Z2977,Z2977⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4432 u36 36) u100 100),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1327 90),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2275,Z6735,Z2275,Z2275⟩,⟨(R (R u63 Z3247 63) u64 64),Z7678,(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨(R u79 Z648 79),Z4773,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,Z5633,Z1500,Z1500⟩,⟨(R (R Z2479 u40 40) u64 64),Z6965,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3531,Z7848,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3767,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z941,Z4979,Z941,Z941⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5999,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2717 49),Z7124,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4108,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z5183,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2168,Z6503,Z2168,Z2168⟩,⟨(R u63 Z3025 63),Z7432,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4548,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1381,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1381,Z1381⟩,⟨Z2318,Z6817,Z2318,Z2318⟩,⟨Z3323,Z7700,Z3323,Z3323⟩⟩,⟨⟨Z690,Z4800,Z690,Z690⟩,⟨(R u90 Z1538 90),Z5705,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2525 113),Z6987,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z722,(R (R Z4861 u36 36) u100 100),Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5770 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),Z7031,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3841,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z988 24),Z5050,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6095,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u63 Z2820 63),Z7151,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4236,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u24 Z1200 24),(R (R Z5237 u36 36) u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2212,Z6615,Z2212,Z2212⟩,⟨(R u63 Z3125 63),Z7595,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z591,Z4688,Z591,Z591⟩,⟨(R u90 Z1422 90),(R Z5414 u86 86),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2364,Z6875,Z2364,Z2364⟩,⟨Z3412,Z7739,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3699,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u15 Z761 15),Z4906,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1812 u100 100),Z5818,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2623 113),Z7078,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z261,Z3875,Z261,Z261⟩,⟨Z1046,(R Z5084 u86 86),Z1046,Z1046⟩,⟨Z2134,Z6163,Z2134,Z2134⟩,⟨(R u49 Z2920 49),Z7331,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z460,(R Z4308 u86 86),Z460,Z460⟩,⟨(R Z1287 u81 81),Z5310,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2252,Z6713,Z2252,Z2252⟩,⟨(R Z3199 u64 64),Z7641,(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨Z615,(R (R Z4741 u36 36) u100 100),Z615,Z615⟩,⟨Z1468,Z5503,Z1468,Z1468⟩,⟨(R u102 Z2391 102),Z6920,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3498,Z7767,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3746,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z810,(R Z4940 u86 86),Z810,Z810⟩,⟨Z1923,Z5865,Z1923,Z1923⟩,⟨Z2691,Z7110,Z2691,Z2691⟩⟩,⟨⟨(R u15 Z308 15),Z4032,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1090 24),Z5141,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2150,Z6419,Z2150,Z2150⟩,⟨(R Z2990 u26 26),Z7365,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z500,Z4452,Z500,Z500⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5352 u86 86),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2284,Z6740,Z2284,Z2284⟩,⟨(R u128 (R u127 Z3294 127) 128),Z7683,(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4784 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1508,Z5646,Z1508,Z1508⟩,⟨(R u104 Z2498 104),Z6969,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3553,Z7852,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z172,Z3774,Z172,Z172⟩,⟨Z951,Z4997,Z951,Z951⟩,⟨(R u102 Z1975 102),Z6019,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2745 113),Z7128,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4124,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1184 24),Z5190,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2172,Z6527,Z2172,Z2172⟩,⟨Z3071,Z7449,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4572 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R (R Z5378 u36 36) u86 86) u100 100),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2328,Z6824,Z2328,Z2328⟩,⟨Z3327,Z7710,Z3327,Z3327⟩⟩,⟨⟨Z695,Z4806,Z695,Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5713 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),Z6991,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z735 15),Z4884,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5775 u36 36) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2575 113),Z7035,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3848,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u82 Z999 82),Z5055,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2105,Z6121,Z2105,Z2105⟩,⟨Z2859,Z7162,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z426 1),(R Z4255 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u24 Z1205 24),Z5256,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2230,Z6659,Z2230,Z2230⟩,⟨(R u63 Z3140 63),Z7622,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z599,Z4704,Z599,Z599⟩,⟨Z1430,Z5439,Z1430,Z1430⟩,⟨(R Z2372 u38 38),Z6883,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3420,Z7754,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3706,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z765 15),Z4917,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1817,Z5827,Z1817,Z1817⟩,⟨Z2647,Z7096,Z2647,Z2647⟩⟩,⟨⟨(R Z272 u38 38),Z3881,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1065,(R (R Z5092 u36 36) u100 100),Z1065,Z1065⟩,⟨Z2138,Z6247,Z2138,Z2138⟩,⟨(R u49 Z2932 49),Z7335,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z482 u26 26),Z4340,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1318 90),(R Z5316 u86 86),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2261,Z6720,Z2261,Z2261⟩,⟨(R u128 Z3214 128),Z7649,(R u128 Z3214 128),(R u128 Z3214 128)⟩⟩,⟨⟨(R u15 Z621 15),Z4749,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1478,Z5593,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6934,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3505,Z7817,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 (R u82 Z904 82) 90),(R Z4948 u86 86),(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5872,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2697 u100 100),Z7115,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u15 Z320 15),Z4064,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1101 u18 18),(R (R Z5152 u36 36) u100 100),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2154,Z6459,Z2154,Z2154⟩,⟨(R u90 Z3004 90),Z7390,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4476 u36 36) u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1341,(R Z5361 u86 86),Z1341,Z1341⟩,⟨(R Z2292 u100 100),Z6747,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R u128 (R u127 Z3298 127) 128),Z7687,(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨Z676,(R (R (R Z4789 u36 36) u86 86) u100 100),Z676,Z676⟩,⟨Z1515,(R (R Z5653 u36 36) u100 100),Z1515,Z1515⟩,⟨(R u49 Z2513 49),Z6978,(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3561⟩⟩,⟨⟨⟨Z179,Z3797,Z179,Z179⟩,⟨(R Z965 u81 81),Z5009,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z2001 u40 40),Z6039,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2768,Z7133,Z2768,Z2768⟩⟩,⟨⟨(R Z375 u40 40),Z4144,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u24 Z1188 24),(R Z5195 u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2176,Z6547,Z2176,Z2176⟩,⟨Z3087,Z7485,Z3087,Z3087⟩⟩,⟨⟨Z562,(R (R Z4588 u36 36) u100 100),Z562,Z562⟩,⟨Z1400,(R Z5393 u86 86),Z1400,Z1400⟩,⟨(R (R Z2344 u111 111) u125 125),Z6831,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3353,Z7721,Z3353,Z3353⟩⟩,⟨⟨Z705,Z4811,Z705,Z705⟩,⟨Z1606,Z5733,Z1606,Z1606⟩,⟨(R u113 Z2535 113),Z6997,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3604⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27080 ok27080)
