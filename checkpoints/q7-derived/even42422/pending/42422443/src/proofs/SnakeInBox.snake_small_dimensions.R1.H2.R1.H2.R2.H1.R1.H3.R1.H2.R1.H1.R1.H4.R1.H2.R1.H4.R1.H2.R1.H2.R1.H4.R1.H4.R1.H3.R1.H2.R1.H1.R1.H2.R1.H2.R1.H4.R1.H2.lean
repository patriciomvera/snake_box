import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s34138 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 8560117989505461846028) (lf 57349)) (node (lf 15101075617) (lf 837753097467265048) (lf 1044942872669454404) (lf 15101075617)) (node (lf 127556839325892) (lf 837769591349788726) (lf 127556839325892) (lf 127556839325892)) (node (lf 1908841) (lf 9932890132) (lf 1908841) (lf 1908841))) (node (node (lf 13624369291) (lf 3178813) (lf 8117450179329202356244) (lf 13624369291)) (node (lf 1071961176664260750) (lf 8265105198911463276568) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412361) (lf 1008911876090331200) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911023) (lf 14966784056) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981046451145187332) (lf 3490145) (lf 9003074048749571244070) (lf 10182981046451145187332)) (node (lf 31339772715033) (lf 8855364982673246896156) (lf 31339772715033) (lf 31339772715033)) (node (lf 12618104422856248672278) (lf 1080981565829988428) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 120959097602128) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944730714125) (lf 107214866432040) (lf 8117450199120411656248) (lf 15944730714125)) (node (lf 869299194305118368) (lf 116553870311464) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1135030266232471708) (lf 860268901815189512) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067245805) (lf 7305757404690416893960) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 872488965) (lf 3178773) (lf 945832893065330700) (lf 872488965)) (node (lf 127005875364007) (lf 8855220865286147522584) (lf 120959567364166) (lf 127005875364007)) (node (lf 129207314800843) (lf 1008906378532192310) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803273) (lf 14966636582) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3154239499) (lf 3342661) (lf 9002956945263654748180) (lf 3154239499)) (node (lf 12282388627) (lf 85767007567900) (lf 12282388627) (lf 12282388627)) (node (lf 102158438020456222141603906) (lf 9150548936441364922432) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507124990184) (lf 12819333180) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5838675991) (lf 3260781) (lf 108863060230186) (lf 5838675991)) (node (lf 33539064487979) (lf 9298275991627431346204) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139091) (lf 8043744299713359953998) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926621024313) (lf 16376127604) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 121506840682645) (lf 927848737299611694) (lf 115461069619256) (lf 121506840682645)) (node (lf 55531042054213) (lf 1135023662652096552) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345474209) (lf 1098983321566609416) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445872510601273245884) (lf 891787498379329544) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 8117315071340380995604) (lf 11208351879)) (node (lf 57728185999369) (lf 9150422813661565763608) (lf 1062964968028782672) (lf 57728185999369)) (node (lf 59929625469003) (lf 7600923351756606799930) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943787) (lf 1098983323848310826) (lf 16040943787) (lf 16040943787))) (node (node (lf 87970460827784) (lf 3359055) (lf 7231952430489609371686) (lf 87970460827784)) (node (lf 16443138197) (lf 7084369465202851627036) (lf 16443138197) (lf 16443138197)) (node (lf 8929188018558074372242) (lf 1080973869248512072) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 13154902084) (lf 16577880243) (lf 16577880243))) (node (node (lf 31338296188949) (lf 3424633) (lf 8560118010396182773810) (lf 31338296188949)) (node (lf 68723839311931) (lf 927841584031383592) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398294605) (lf 9298122900026426048596) (lf 51133398294605) (lf 51133398294605)) (node (lf 1121531563521933496) (lf 7748263089678137262088) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 86441664369572614215221262) (lf 1008913531800387648) (lf 891816085681651772) (lf 86441664369572614215221262)) (node (lf 98531217821732469624815622) (lf 7084387489496965791790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 1004418175020449804) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 8560280116893024223240) (lf 2056383) (lf 2056383)))) (node (node (node (lf 109961364447366) (lf 3244337) (lf 7748434233061047418900) (lf 109961364447366)) (node (lf 12684976269) (lf 927825091357147160) (lf 129757136912476) (lf 12684976269)) (node (lf 44535523139655) (lf 8265123232001670463546) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484331) (lf 1044940128856637490) (lf 16980484331) (lf 16980484331))) (node (node (lf 12013707411) (lf 3424599) (lf 9002893904764476096550) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 9150449837458353291292) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206611) (lf 9150666034429723279432) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936103172250566740) (lf 1098987173548294214) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1946378251) (lf 3506559) (lf 115460666966066) (lf 1946378251)) (node (lf 1548445) (lf 105558217064488) (lf 1548445) (lf 1548445)) (node (lf 105181121531399715726983244) (lf 9298167939321234718810) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9298289549712696230074) (lf 6936741458422261956616) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1318945) (lf 1117005970372755534) (lf 134153036005436) (lf 1318945)) (node (lf 40136939708425) (lf 963865983540887598) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 1004400583371014164) (lf 7047274535) (lf 7047274535)) (node (lf 8657969217) (lf 91268860657676) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 90119) (lf 3178761) (lf 8707709956493916209164) (lf 90119)) (node (lf 1368103) (lf 927825091356852248) (lf 9002956971651933814852) (lf 1368103)) (node (lf 127556839309448) (lf 864791189114060854) (lf 127556839309448) (lf 127556839309448)) (node (lf 66528037642341) (lf 1004423673115541524) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42333143932939) (lf 3350935) (lf 7748542319452104507412) (lf 42333143932939)) (node (lf 7583834159) (lf 8265123213309972791320) (lf 7583834159) (lf 7583834159)) (node (lf 62127843418185) (lf 7822347334334842257472) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 1062954527768805432) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537312403) (lf 3228003) (lf 7231952432688632627242) (lf 10537312403)) (node (lf 66524816023593) (lf 9298113862040845713436) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804116066455) (lf 1080983764853276748) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130743) (lf 1044950569250971730) (lf 16712130743) (lf 16712130743))) (node (node (lf 33537319477269) (lf 113254932480035) (lf 891813886658396216) (lf 33537319477269)) (node (lf 1153027620231119008) (lf 131948912148520) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 778327) (lf 860288693024784392) (lf 778327) (lf 778327)) (node (lf 139105067049149) (lf 8560136001704948105224) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630618117) (lf 3293461) (lf 1062926485121794060) (lf 4630618117)) (node (lf 126455515504774) (lf 7084369463003828371480) (lf 8707854103567829532742) (lf 126455515504774)) (node (lf 1053962173398212802) (lf 8043708257722201391158) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136355080093896) (lf 1004403883382341674) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5301985295) (lf 3260743) (lf 134150351650836) (lf 5301985295)) (node (lf 16308920467) (lf 981870486713860124) (lf 16308920467) (lf 16308920467)) (node (lf 120410953392339) (lf 9150566950839874437184) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 990895278490615868) (lf 1990771) (lf 1990771))) (node (node (lf 12282175639) (lf 3285391) (lf 11409162282) (lf 12282175639)) (node (lf 67623924949035) (lf 900815587817930792) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855819) (lf 8265123242996786741326) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872496543863466164280) (lf 1062972122370768988) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8117288054694580748428) (lf 878307492667850806) (lf 129754720993336) (lf 8117288054694580748428)) (node (lf 97926681115941660810297348) (lf 1117010363385823272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564941984) (lf 1004400582834143244) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007711) (lf 8707773004689676255240) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13356032135) (lf 3162407) (lf 6567806583544469602324) (lf 13356032135)) (node (lf 10994736881380318601250) (lf 7822284261949826400280) (lf 16375513168) (lf 10994736881380318601250)) (node (lf 59928820162629) (lf 9150449853951027707962) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 1004406082942500914) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10738581640) (lf 3490127) (lf 9002839861568947552294) (lf 10738581640)) (node (lf 1515669) (lf 7084387479601361141788) (lf 1515669) (lf 1515669)) (node (lf 51132995625029) (lf 8855365006862502707272) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056519836713138) (lf 1044942878508122180) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330428900450345598984) (lf 3187075) (lf 107764085456946) (lf 10330428900450345598984)) (node (lf 1423205656064114716) (lf 1080963973643681832) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 51133398229021) (lf 8265123247394833252438) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389615707) (lf 6567707497755597504520) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564833) (lf 109964249628744) (lf 909830484191166524) (lf 1564833)) (node (lf 127008023060679) (lf 7379562416274619760686) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990851) (lf 1004423672578670604) (lf 1990851) (lf 1990851)) (node (lf 1958111) (lf 9003074032256896827400) (lf 1958111) (lf 1958111)))) (node (node (node (lf 5033271307) (lf 3277107) (lf 7231952420594004721684) (lf 5033271307)) (node (lf 1941645) (lf 1080947480969445400) (lf 134156257230956) (lf 1941645)) (node (lf 100949364644900102929432590) (lf 9298276008120105762874) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211047) (lf 882810542673657912) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013756563) (lf 3391835) (lf 11140726822) (lf 12013756563)) (node (lf 101717107957911) (lf 9298059818845317169180) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470319253) (lf 1008919572671742028) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576213) (lf 13556768842) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6107127827) (lf 116561319460899) (lf 134152364916786) (lf 6107127827)) (node (lf 1564735) (lf 981890277923356712) (lf 1564735) (lf 1564735)) (node (lf 139103053766869) (lf 9150666047623862812768) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727732084797) (lf 8117333079141820743688) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 4362346521) (lf 1008926176385433690) (lf 9003056046445689634876) (lf 4362346521)) (node (lf 57729796874309) (lf 1135002771931103278) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 1004406080929234964) (lf 7986798631) (lf 7986798631)) (node (lf 17249050849) (lf 93467883945996) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 8117450174931155845132) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 1080947480969150488) (lf 134153572876356) (lf 30239724199943)) (node (lf 58829979623499) (lf 8265006136212335362102) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500509225) (lf 1062972117538930708) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1207006483456303114) (lf 3506497) (lf 8707773011286746021908) (lf 1207006483456303114)) (node (lf 167133284139048) (lf 9298167903037351002136) (lf 167133284139048) (lf 167133284139048)) (node (lf 12396644407632502292552) (lf 8855365002464456196160) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8657969261) (lf 882810542942093372) (lf 8657969261) (lf 8657969261))) (node (node (lf 117108525703317) (lf 3178857) (lf 8707691958588081111082) (lf 117108525703317)) (node (lf 12953526455) (lf 9150548916650155622428) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553853078) (lf 1135030259721961548) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781943) (lf 14967079004) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569869) (lf 131954482479144) (lf 111063023042616) (lf 51131384569869)) (node (lf 614467) (lf 963883575726948392) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 882810539452432392) (lf 1827031) (lf 1827031)) (node (lf 139104664527069) (lf 7453367386077380771848) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 129751768203276) (lf 2617319431)) (node (lf 2751782921) (lf 7822239225953552613400) (lf 1062960569982255178) (lf 2751782921)) (node (lf 8634058124478159274122) (lf 8265105215404137693238) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 1004418177033715754) (lf 7315742795) (lf 7315742795))) (node (node (lf 1695887) (lf 3424585) (lf 8707908119275567382548) (lf 1695887)) (node (lf 1515699) (lf 1134992876326158364) (lf 1515699) (lf 1515699)) (node (lf 120410819158163) (lf 9298167925027583557696) (lf 120410819158163) (lf 120410819158163)) (node (lf 7852679219) (lf 1062952873400983612) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159239) (lf 3195253) (lf 115460130095146) (lf 12282159239)) (node (lf 138001260044443) (lf 1008901980485435432) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956933029675162) (lf 8855446074954330406990) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775456441) (lf 1099005865245966440) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8117414157133615890572) (lf 900827140743299136) (lf 9003056044246666379320) (lf 8117414157133615890572)) (node (lf 14228693186) (lf 1117012562409111592) (lf 14228693186) (lf 14228693186)) (node (lf 942181) (lf 860290892316508172) (lf 942181) (lf 942181)) (node (lf 2105595) (lf 1062924286098538504) (lf 2105595) (lf 2105595)))) (node (node (node (lf 22541666164741) (lf 3162411) (lf 7748398204264028389396) (lf 22541666164741)) (node (lf 11745452171) (lf 8855301930079440338968) (lf 1099005860212703312) (lf 11745452171)) (node (lf 59928820162573) (lf 963872580610654266) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623630630988) (lf 1004413779524010034) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1812111379) (lf 3162451) (lf 8117414160427787976742) (lf 1812111379)) (node (lf 2007229) (lf 8855274910680699322396) (lf 2007229) (lf 2007229)) (node (lf 46734814781461) (lf 9298113886230101524552) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329415253) (lf 1062972120760156228) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 101715631349897) (lf 3416479) (lf 7748524321546269409330) (lf 101715631349897)) (node (lf 12685107357) (lf 900822184887795752) (lf 12685107357) (lf 12685107357)) (node (lf 53332555767837) (lf 8855446079352376918102) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599019) (lf 7748299118475156291592) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564827) (lf 1080973874818842696) (lf 990895278289190972) (lf 1564827)) (node (lf 8486466157489772093634) (lf 7896071250339426730030) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047258181) (lf 1062972117002059788) (lf 7047258181) (lf 7047258181)) (node (lf 8658067577) (lf 7453151215494289850380) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 80396297311661228071944203) (lf 3424567) (lf 8707691946493453205524) (lf 80396297311661228071944203)) (node (lf 3154468903) (lf 8043708241229526974488) (lf 3154468903) (lf 3154468903)) (node (lf 1071978770998051014) (lf 8265042170506912530496) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 110620845065368920025317422) (lf 909832140437930040) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 3539291) (lf 115459861659686) (lf 1220629)) (node (lf 9076653869361651925158) (lf 981870486714155036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 963886874261880908) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980582645) (lf 1044946171204460618) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550643867) (lf 85764591607836) (lf 7305757431078695960632) (lf 12550643867)) (node (lf 516143) (lf 1135012667535654952) (lf 516143) (lf 516143)) (node (lf 123709890928797) (lf 105015709261880) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727329366077) (lf 801715505831755784) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319069) (lf 6862891440528599253016) (lf 909834882237677636) (lf 1319069)) (node (lf 12101532530700077023300) (lf 8265105211006091182126) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15638257863) (lf 891794096455729172) (lf 15638257863) (lf 15638257863)) (node (lf 17249018049) (lf 7748434228663000907788) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 8707754992490189996044) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 7084333434206809341976) (lf 9003074065242245660740) (lf 88859811120685952419553314)) (node (lf 99739700883462732043010058) (lf 900819986133090358) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807751488355205353373736) (lf 1004413778718703654) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1155211) (lf 3195205) (lf 1044916484390387732) (lf 1155211)) (node (lf 11289668611578869858322) (lf 819740897712603164) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1728595) (lf 8855392024062220468288) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 103360469008444) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 3342697) (lf 882798990822244394) (lf 1237015)) (node (lf 12953526425) (lf 8855446047466539712540) (lf 12953526425) (lf 12953526425)) (node (lf 67626072694859) (lf 8043735292514105196622) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528440393785) (lf 15571083368) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85837127663780156267462668) (lf 878304193596047406) (lf 990893079265935416) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 1117005965339246632) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600452128) (lf 9127583752) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 9445872513900345131196) (lf 8117450172732132589576) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9597689991) (lf 3440925) (lf 6567788569145960087572) (lf 9597689991)) (node (lf 57727112241161) (lf 9150404799263056248856) (lf 129755928952906) (lf 57727112241161)) (node (lf 44535388921869) (lf 8855446061760190873654) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846266603) (lf 1004423674591936554) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706439) (lf 3244363) (lf 9002776811174164250662) (lf 13892706439)) (node (lf 12685041813) (lf 8264925057125391384604) (lf 12685041813) (lf 12685041813)) (node (lf 133605092909203) (lf 927851479636213832) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846332147) (lf 891820491177246788) (lf 16846332147) (lf 16846332147))) (node (node (lf 1253401) (lf 3342709) (lf 134151828045866) (lf 1253401)) (node (lf 9224227824150619963546) (lf 837769590141796392) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555817045) (lf 9298239990318203011150) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956185273) (lf 6936606350433440595976) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 778273) (lf 927848738507571264) (lf 882808886426894396) (lf 778273)) (node (lf 47834057990151) (lf 1117024657037197352) (lf 47834057990151) (lf 47834057990151)) (node (lf 942187) (lf 1004410478438940684) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 9002956938666584981512) (lf 2105535) (lf 2105535)))) (node (node (node (lf 79791760605869319544422404) (lf 3309867) (lf 7231925398996240449556) (lf 79791760605869319544422404)) (node (lf 1053944579064422538) (lf 8043681219631762702360) (lf 129756465823826) (lf 1053944579064422538)) (node (lf 59929625468941) (lf 1135009369000869946) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429788191944845590604) (lf 11945893938) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5570256915) (lf 3293523) (lf 882796791798988838) (lf 5570256915)) (node (lf 1499191) (lf 7600923335263932383260) (lf 1499191) (lf 1499191)) (node (lf 64327672045589) (lf 8855419050058031251528) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250681444) (lf 13288333382) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 828746454143238280) (lf 3359103) (lf 945853783786258482) (lf 828746454143238280)) (node (lf 1581245) (lf 1080966172666970152) (lf 1581245) (lf 1581245)) (node (lf 68725718556749) (lf 9298239994716249522262) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846315707) (lf 9002677715489687502856) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826967) (lf 123158389325900) (lf 115461338054716) (lf 1826967)) (node (lf 8486466157489704943750) (lf 9298023799943902789678) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 860280997248581652) (lf 1892455) (lf 1892455)) (node (lf 8658034801) (lf 6789149493632830849036) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13624254603) (lf 3391803) (lf 7453367392674450538516) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 9298086838244058185752) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092016033906830) (lf 927847081589702720) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 101161445752888) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182728842672787832836) (lf 3375457) (lf 134151559610406) (lf 10182728842672787832836)) (node (lf 1515577) (lf 1134992876326453276) (lf 1515577) (lf 1515577)) (node (lf 1098995421161226388) (lf 1117009263874179148) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2023543) (lf 1099000918181838922) (lf 2023543) (lf 2023543))) (node (node (lf 12550627467) (lf 900827138327379996) (lf 8707709980683172020280) (lf 12550627467)) (node (lf 1564847) (lf 1008916274136809512) (lf 1564847) (lf 1564847)) (node (lf 1008927827197329564) (lf 120959097626716) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792889672658419772) (lf 828737103596027912) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12953329817) (lf 8855139800492854706200) (lf 9002920942854914785348) (lf 12953329817)) (node (lf 128106595147973) (lf 9298167915131978907694) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 1004413777510744084) (lf 16577781959) (lf 16577781959)) (node (lf 3162371) (lf 7453313345080875483148) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90117) (lf 3293443) (lf 8707691942095406694412) (lf 90117)) (node (lf 319523) (lf 864774695634141208) (lf 1062957271447371844) (lf 319523)) (node (lf 110514207752328) (lf 8855274924974350483510) (lf 110514207752328) (lf 110514207752328)) (node (lf 66528037642343) (lf 14966489108) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624500363) (lf 3244349) (lf 8707745989688981749780) (lf 13624500363)) (node (lf 1071961176664227982) (lf 8855401009271242670104) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843434569) (lf 1080969471202000960) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040714415) (lf 990896933730746424) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321931657363) (lf 3514795) (lf 801734197529428010) (lf 86321931657363)) (node (lf 66524279136297) (lf 7896161312436369653788) (lf 66524279136297) (lf 66524279136297)) (node (lf 12618104422856248573974) (lf 1117010363385823308) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130803) (lf 14094426194) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537051025429) (lf 107215269134376) (lf 8560172056890246201400) (lf 33537051025429)) (node (lf 1153027620231151800) (lf 117653516156968) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1826911) (lf 1004384089891045384) (lf 1826911) (lf 1826911)) (node (lf 139105067245789) (lf 846751502105542664) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1409359877) (lf 3195157) (lf 9395896332) (lf 1409359877)) (node (lf 127005875298439) (lf 9150368770466037219352) (lf 127556637229126) (lf 127005875298439)) (node (lf 120410416439435) (lf 1080963973643862070) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117024664621465800) (lf 1062972118746890278) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5301723147) (lf 3162439) (lf 120956211920916) (lf 5301723147)) (node (lf 16308953267) (lf 927827290380107804) (lf 16308953267) (lf 16308953267)) (node (lf 102158438002440724053245970) (lf 9298122889031309770816) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663541484) (lf 12617244732) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5838921751) (lf 3309933) (lf 8707755008982864412714) (lf 5838921751)) (node (lf 67624059232307) (lf 819750793317302312) (lf 67624059232307) (lf 67624059232307)) (node (lf 121510733439131) (lf 8265105228598277226574) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710259515496) (lf 16375513183) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 121506572181645) (lf 954870335063883822) (lf 8707809059874974351416) (lf 121506572181645)) (node (lf 97926681115943860034904130) (lf 981902372551442472) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 140752589668572) (lf 860268902083624972) (lf 140752589668572) (lf 140752589668572)) (node (lf 1056887) (lf 108860778528776) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13355835527) (lf 3473695) (lf 8560036929110215540756) (lf 13355835527)) (node (lf 1400875) (lf 7379562404179991855128) (lf 14764703824) (lf 1400875)) (node (lf 51132458688525) (lf 7896071256936496496698) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250187) (lf 1099000916034355242) (lf 16846250187) (lf 16846250187))) (node (node (lf 87970460827784) (lf 3408207) (lf 828753596270444582) (lf 87970460827784)) (node (lf 1548473) (lf 819740899189112860) (lf 1548473) (lf 1548473)) (node (lf 8929206032956583854226) (lf 1135017065582264392) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315731) (lf 13154115652) (lf 16846315731) (lf 16846315731))) (node (node (lf 31337759285257) (lf 3449251) (lf 8707691962986127622194) (lf 31337759285257)) (node (lf 68723570860061) (lf 954863182198259752) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605909) (lf 8265123246295321624660) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153058410315186360) (lf 76974940848136) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1319067) (lf 1080971125838446656) (lf 7748524327043827548220) (lf 1319067)) (node (lf 118211393167559) (lf 837765193303277614) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892547) (lf 12818939916) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 8707854069482969071624) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1138699) (lf 3326257) (lf 97866467393556) (lf 1138699)) (node (lf 15906201741) (lf 954846689524023320) (lf 134155183489116) (lf 15906201741)) (node (lf 61028331806791) (lf 8855446063959214129210) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980517101) (lf 1062972119552196658) (lf 16980517101) (lf 16980517101))) (node (node (lf 14161191059) (lf 3490135) (lf 108862791794726) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 9298023790048298139676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330785941) (lf 954876376337989708) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028083) (lf 945866978798223434) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3959660571) (lf 3539327) (lf 120958225186866) (lf 3959660571)) (node (lf 2072765) (lf 927847081589604392) (lf 2072765) (lf 2072765)) (node (lf 123709890978005) (lf 9150666044325327929434) (lf 123709890978005) (lf 123709890978005)) (node (lf 2072701) (lf 7231889363602151653384) (lf 2072701) (lf 2072701))) (node (node (lf 2214830105) (lf 1080980471888609364) (lf 8560280145480326545468) (lf 2214830105)) (node (lf 57729796874311) (lf 1008901980485681198) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 860288693830090772) (lf 7449927751) (lf 7449927751)) (node (lf 8657838145) (lf 8117315066942334484492) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 155655) (lf 3211529) (lf 7453367388276404027404) (lf 155655)) (node (lf 30239724216359) (lf 954846689523728408) (lf 120959433146436) (lf 30239724216359)) (node (lf 1663051) (lf 7822284278442500816950) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 1044940126843371540) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1206980094170578948) (lf 3408193) (lf 111060607123476) (lf 1206980094170578948)) (node (lf 7583834153) (lf 9150566928849641881624) (lf 7583834153) (lf 7583834153)) (node (lf 62128917192781) (lf 7896134310629814681664) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211053) (lf 1062950674377728056) (lf 7584211053) (lf 7584211053))) (node (node (lf 117108525670547) (lf 3260771) (lf 828755795293700138) (lf 117108525670547)) (node (lf 66524816023577) (lf 8043744272225569259548) (lf 66524816023577) (lf 66524816023577)) (node (lf 1108007568553951430) (lf 1117012562409111628) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880279) (lf 1062972121699680338) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537050976269) (lf 113262784528424) (lf 108863999754296) (lf 33537050976269)) (node (lf 1597507) (lf 136347495530536) (lf 1597507) (lf 1597507)) (node (lf 778319) (lf 846751500964691976) (lf 778319) (lf 778319)) (node (lf 141304224719069) (lf 8707709954294892953608) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630683653) (lf 3326229) (lf 115458116829196) (lf 4630683653)) (node (lf 126456052375686) (lf 7379517368183718068248) (lf 13556645962) (lf 126456052375686)) (node (lf 981897982089117834) (lf 8265069186607118663734) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355549880520) (lf 860290894329774122) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 1171595) (lf 3293511) (lf 8560280123490093989908) (lf 1171595)) (node (lf 133602945163411) (lf 1008892084880736284) (lf 133602945163411) (lf 133602945163411)) (node (lf 133605092925651) (lf 9298140903429819285568) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986913395) (lf 1004423675799896124) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429659287) (lf 3457393) (lf 1044928579018293290) (lf 14429659287)) (node (lf 94905178124558541550665754) (lf 95662612267048) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410684874907) (lf 8855419053356566134862) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710259417144) (lf 1099000919389798492) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8117414157133615939732) (lf 878307492936286266) (lf 134152767569976) (lf 8117414157133615939732)) (node (lf 97926681115943859833552900) (lf 1135024762163740712) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 140752589668512) (lf 860288693293219852) (lf 140752589668512) (lf 140752589668512)) (node (lf 974959) (lf 945830694042075144) (lf 974959) (lf 974959)))) (node (node (node (lf 7305658333200028598407) (lf 3211559) (lf 7231889370199221420052) (lf 7305658333200028598407)) (node (lf 10994736874783047434250) (lf 7896071238244798824472) (lf 1062970465587003472) (lf 10994736874783047434250)) (node (lf 44535388872717) (lf 900822185156345914) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 882810542271004722) (lf 1941613) (lf 1941613))) (node (node (lf 10738565256) (lf 3178833) (lf 7305757421183091310630) (lf 10738565256)) (node (lf 2007225) (lf 7379535384781250838556) (lf 2007225) (lf 2007225)) (node (lf 64327672045651) (lf 9298086864632337252424) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 1044942872669577284) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345582600) (lf 3219847) (lf 8560172053591711318066) (lf 10330428900450345582600)) (node (lf 1423205656265465884) (lf 1116992771199516712) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 68725718605853) (lf 8855419057754612645974) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 6936642379230459625480) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826977) (lf 927851487487967304) (lf 111063291478076) (lf 1826977)) (node (lf 118210990497927) (lf 864786791067549742) (lf 118210990497927) (lf 118210990497927)) (node (lf 133056612319426) (lf 1044912086343999500) (lf 133056612319426) (lf 133056612319426)) (node (lf 1958079) (lf 6272559594774731063308) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2885804043) (lf 3309875) (lf 828743700665794580) (lf 2885804043)) (node (lf 15906349197) (lf 1116976278525280280) (lf 8707908158857985982556) (lf 15906349197)) (node (lf 131405532717255) (lf 900825483691229248) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 882806688410271800) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161240211) (lf 3440987) (lf 1044926379995037734) (lf 14161240211)) (node (lf 101717107859607) (lf 927827290380402716) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 1080977167783411788) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549875) (lf 14966931530) (lf 16980549875) (lf 16980549875))) (node (node (lf 6107389979) (lf 107212584583192) (lf 8707908135768241799218) (lf 6107389979)) (node (lf 532543) (lf 1008911876090232872) (lf 532543) (lf 532543)) (node (lf 121510733455517) (lf 9298240000213807661152) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889558125) (lf 8560054936911655288840) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6509830169) (lf 702645107438092312) (lf 891820483728162884) (lf 6509830169)) (node (lf 44535120437257) (lf 7896134300734210031662) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 882810540257738772) (lf 6912794663) (lf 6912794663)) (node (lf 17249050817) (lf 7231925394598193938444) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 8560172032700990390284) (lf 1138823)) (node (lf 56628540203047) (lf 1116976278524985368) (lf 9003002007648207601732) (lf 56628540203047)) (node (lf 58829979639883) (lf 8855301946572114755638) (lf 58829979639883) (lf 58829979639883)) (node (lf 108807751488355205487820872) (lf 1099000914557960212) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9887797112474035109892) (lf 3522881) (lf 945837291111841812) (lf 9887797112474035109892)) (node (lf 1466419) (lf 9150666008041444212760) (lf 1466419) (lf 1466419)) (node (lf 12396716465226540220488) (lf 9150512907644345892928) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7584194641) (lf 882808887433527356) (lf 7584194641) (lf 7584194641))) (node (node (lf 14295441557) (lf 3211625) (lf 846770193803214890) (lf 14295441557)) (node (lf 12416639129) (lf 8265123215508996046876) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 1117024657037197388) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 15570108479) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127537679366701088780) (lf 136352529055784) (lf 8707773031077955321912) (lf 85837127537679366701088780)) (node (lf 680003) (lf 981897974504865832) (lf 680003) (lf 680003)) (node (lf 1827023) (lf 1004410478170505224) (lf 1827023) (lf 1827023)) (node (lf 139104664527037) (lf 882780299124572168) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764803079) (lf 3490073) (lf 134149814779916) (lf 4764803079)) (node (lf 7046766631) (lf 8043600154838469885976) (lf 115462277578826) (lf 7046766631)) (node (lf 44535388921925) (lf 8855401025763917086774) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742763) (lf 12819185706) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745222795) (lf 3457353) (lf 9003056024455457079316) (lf 11745222795)) (node (lf 12416606357) (lf 6862972507520915324956) (lf 12416606357) (lf 12416606357)) (node (lf 133604958691475) (lf 9150666030031676768320) (lf 133604958691475) (lf 133604958691475)) (node (lf 8255332403) (lf 1062972120223285308) (lf 8255332403) (lf 8255332403))) (node (node (lf 14429642887) (lf 3228021) (lf 120957688315946) (lf 14429642887)) (node (lf 7010609527555859234970) (lf 1080959575597105192) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029609626) (lf 9150593980134220103758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283625) (lf 1099008064269221996) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 270363) (lf 105558217064483) (lf 9003074058645175894072) (lf 270363)) (node (lf 1630279) (lf 1080987063388209192) (lf 1630279) (lf 1630279)) (node (lf 827427) (lf 1004406080392364044) (lf 827427) (lf 827427)) (node (lf 2105591) (lf 1098953083654373384) (lf 2105591) (lf 2105591)))) (node (node (node (lf 40134926082057) (lf 3195179) (lf 93468420816916) (lf 40134926082057)) (node (lf 15772016811) (lf 9150449835259330035736) (lf 1099008059235991632) (lf 15772016811)) (node (lf 59929625468997) (lf 1008908577555447866) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788193594314408036) (lf 97862910869554) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3422724115) (lf 3195219) (lf 8560136018197622521894) (lf 3422724115)) (node (lf 16443220117) (lf 9150422815860589019164) (lf 16443220117) (lf 16443220117)) (node (lf 64327135158293) (lf 8043744296414825070664) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 1098986074036666436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6789122479188201341064) (lf 3441021) (lf 108863597101106) (lf 6789122479188201341064)) (node (lf 16980091067) (lf 102259682132008) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057741) (lf 9150593984532266614870) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980599003) (lf 81372987424776) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826971) (lf 113262784528460) (lf 1044938474622943292) (lf 1826971)) (node (lf 7896134315035445444742) (lf 8265006131814288850990) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852630117) (lf 1098983321835044876) (lf 7852630117) (lf 7852630117)) (node (lf 8658067569) (lf 666609716033650700) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9597722763) (lf 3522871) (lf 103364025614356) (lf 9597722763)) (node (lf 3154468879) (lf 8265069170114444247064) (lf 3154468879) (lf 3154468879)) (node (lf 999912930287337614) (lf 8855337980866691924032) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194347) (lf 1004413779926663224) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944596496403) (lf 3195229) (lf 120957419880486) (lf 15944596496403)) (node (lf 9076653869361651925142) (lf 1008892084881031196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364932) (lf 981901273039798348) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114389) (lf 1062960575552520266) (lf 16712114389) (lf 16712114389))) (node (node (lf 14698127515) (lf 85766403588124) (lf 846777890384609336) (lf 14698127515)) (node (lf 1581247) (lf 109956263641128) (lf 1581247) (lf 1581247)) (node (lf 139103322218653) (lf 105015977697340) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329235005) (lf 97865662087176) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12953329821) (lf 7084252369413516525592) (lf 111063828348996) (lf 12953329821)) (node (lf 12101424440460528091144) (lf 8265123225404600696878) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15638257831) (lf 1004411578487455764) (lf 15638257831) (lf 15638257831)) (node (lf 17248952545) (lf 97865930522636) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1597579) (lf 3260685) (lf 909804095912099852) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 783709903146827800) (lf 111063962566726) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 8043681236124437119030) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803303) (lf 1004418176765280294) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10537246859) (lf 3227973) (lf 1098959680724140052) (lf 10537246859)) (node (lf 11289920813158002606098) (lf 837755296490520604) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 50033618231379) (lf 8043744292016778559552) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303419347177) (lf 945860937725395004) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1677910035) (lf 3178861) (lf 107763548586026) (lf 1677910035)) (node (lf 16711688377) (lf 9298167905236374257692) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357961242) (lf 8265096221399022469198) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621122665) (lf 15839256684) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85837127663781805736230924) (lf 878307492130979886) (lf 1044936275599687736) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 1135020364117164072) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450695200) (lf 14966390792) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513900345000124) (lf 8560172030501967134728) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10134560903) (lf 3490077) (lf 6789149498030877360148) (lf 10134560903)) (node (lf 3825541129) (lf 9297978751853001097240) (lf 134153975529546) (lf 3825541129)) (node (lf 51132458688581) (lf 9298239977124063477814) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726091) (lf 1044940128319766570) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892968591) (lf 3293515) (lf 97867675353126) (lf 13892968591)) (node (lf 16443220147) (lf 8855220867485170778140) (lf 16443220147) (lf 16443220147)) (node (lf 133605361344659) (lf 963880277192048712) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662547) (lf 909834889686761540) (lf 16443662547) (lf 16443662547))) (node (node (lf 13745439023113) (lf 3252619) (lf 8707854088174666743850) (lf 13745439023113)) (node (lf 9224227823600260169882) (lf 864791188308672552) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555817037) (lf 8265105231896812109908) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153058410315284712) (lf 7231754255613330292744) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 221207) (lf 954870336271843392) (lf 107764756545596) (lf 221207)) (node (lf 98531217821735768226848834) (lf 1135039055815114792) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 876611) (lf 909804096918732812) (lf 876611) (lf 876611)) (node (lf 2056439) (lf 127552476479496) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10268778631) (lf 3326251) (lf 7305712375291212873748) (lf 10268778631)) (node (lf 1548459) (lf 8855337958876459368472) (lf 134154512400466) (lf 1548459)) (node (lf 100344237589254090412032012) (lf 8265069188806141919290) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788193594314358860) (lf 12819251250) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5570453523) (lf 3342675) (lf 107763280150566) (lf 5570453523)) (node (lf 31339772796967) (lf 7896071240443822080028) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 9150566955237920948296) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250681428) (lf 14966898758) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 828750302635278472) (lf 3383707) (lf 11946033202) (lf 828750302635278472)) (node (lf 12953559197) (lf 1116994970222805032) (lf 12953559197) (lf 12953559197)) (node (lf 51132995575837) (lf 9298276023513268551766) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846250203) (lf 7231871349203642138632) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564815) (lf 138551552344140) (lf 120958896275516) (lf 1564815)) (node (lf 1646665) (lf 900815588086579246) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 765693306889125908) (lf 7449944167) (lf 7449944167)) (node (lf 8658034785) (lf 7231871351402665394188) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11476787339) (lf 3440955) (lf 882786896194338836) (lf 11476787339)) (node (lf 131403384971431) (lf 7896161310237346398232) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523156041) (lf 954868679756578880) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943823) (lf 945860937456959544) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981046451145187346) (lf 3408225) (lf 8707854085975643488294) (lf 10182981046451145187346)) (node (lf 35737953558569) (lf 7896134290838605381660) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098999269653250196) (lf 1135023662652096588) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147479) (lf 1564752) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111115) (lf 107212853313564) (lf 7453367412465659838520) (lf 14698111115)) (node (lf 1581121) (lf 1080973869248479272) (lf 1581121) (lf 1581121)) (node (lf 9298167940976811344028) (lf 127556167467103) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 114852675792889672658288700) (lf 101164197019656) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15100813465) (lf 9297861658262689251352) (lf 945863679390908484) (lf 15100813465)) (node (lf 110514274869385) (lf 9150666020136072118318) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 945860935041040404) (lf 16577781927) (lf 16577781927)) (node (lf 3187075) (lf 828739302619283468) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 846753701128798220) (lf 155653)) (node (lf 352291) (lf 900803493189976088) (lf 115461874925636) (lf 352291)) (node (lf 1044945627757707400) (lf 9297996782744185028662) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66527500755017) (lf 990896931314827284) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7453250302387237781643) (lf 3277117) (lf 9002893894868871446548) (lf 7453250302387237781643)) (node (lf 4362461225) (lf 9150548914451132366872) (lf 4362461225) (lf 4362461225)) (node (lf 62128917192783) (lf 1116998268757835840) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 1044940129259290680) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268876947) (lf 3539297) (lf 97867943788586) (lf 10268876947)) (node (lf 66524279136281) (lf 8043735265026314502172) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804116164807) (lf 1135024762163740748) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 14093639762) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537051025421) (lf 109964249595944) (lf 8707746009480191049784) (lf 33537051025421)) (node (lf 9445602264933595545760) (lf 119852807847976) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 794719) (lf 860280996443275272) (lf 794719) (lf 794719)) (node (lf 139105067180253) (lf 103363220307976) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630585349) (lf 3227925) (lf 990868890010124300) (lf 4630585349)) (node (lf 100067236438150) (lf 9297942723055982067736) (lf 129755660517446) (lf 100067236438150)) (node (lf 129206509461643) (lf 1116992771199696950) (lf 129206509461643) (lf 129206509461643)) (node (lf 136355549880550) (lf 1004400584847409194) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 3154239495) (lf 3211591) (lf 127553281785876) (lf 3154239495)) (node (lf 12550824083) (lf 954848888546983964) (lf 12550824083) (lf 12550824083)) (node (lf 102158438020455122562727954) (lf 8265123235300205346880) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541480) (lf 14966816828) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10268893331) (lf 3342701) (lf 111062083518506) (lf 10268893331)) (node (lf 67624059232299) (lf 837765192095219752) (lf 67624059232299) (lf 67624059232299)) (node (lf 138003542139083) (lf 9150548944137946316878) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955258445950943288) (lf 16376389748) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121508719730829) (lf 1080971124630487086) (lf 120958627840056) (lf 121508719730829)) (node (lf 97926090784102505085681668) (lf 1008923970718318632) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709958095008) (lf 1004384090159480844) (lf 123709958095008) (lf 123709958095008)) (node (lf 1056863) (lf 8560181037701221892104) (lf 1056863) (lf 1056863)))) (node (node (node (lf 11208417415) (lf 3490079) (lf 8707610881700160389140) (lf 11208417415)) (node (lf 32438747488267) (lf 864774696439644184) (lf 15570108496) (lf 32438747488267)) (node (lf 59928551710733) (lf 8265006138411358617658) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250155) (lf 1004403883919212594) (lf 16846250155) (lf 16846250155))) (node (node (lf 9530605704) (lf 3440975) (lf 101166210285606) (lf 9530605704)) (node (lf 12685090965) (lf 8855256896282189807644) (lf 12685090965) (lf 12685090965)) (node (lf 8929206034056095482002) (lf 8043708267617806041160) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 14966882372) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330320810210796666888) (lf 3506553) (lf 103366038880306) (lf 10330320810210796666888)) (node (lf 68723839311901) (lf 963870381587218472) (lf 68723839311901) (lf 68723839311901)) (node (lf 51133398294557) (lf 8855419056655101018196) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058410180968632) (lf 8117197971152999383048) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1319063) (lf 1116999922857476160) (lf 108864268189756) (lf 1319063)) (node (lf 127007486189767) (lf 8855274920576303972398) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990891) (lf 9396019212) (lf 1990891) (lf 1990891)) (node (lf 2023647) (lf 9003001974662858768392) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1006739467) (lf 3162419) (lf 8560090972305744085012) (lf 1006739467)) (node (lf 1548429) (lf 963853888912982040) (lf 129757942218856) (lf 1548429)) (node (lf 44535523106831) (lf 9298167921729048674362) (lf 44535523106831) (lf 44535523106831)) (node (lf 138554573168874) (lf 1098983324385181746) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 12013723795) (lf 3539287) (lf 909818389563260966) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 900805692481929244) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319301) (lf 963883575726948428) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641320661) (lf 1004418179181199434) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 6107144219) (lf 107215269134371) (lf 127555295051826) (lf 6107144219)) (node (lf 16980091037) (lf 954868679756480552) (lf 16980091037) (lf 16980091037)) (node (lf 139103322218715) (lf 9298239996915272777818) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732084845) (lf 765686708812726280) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 4362346525) (lf 1117009268907638868) (lf 8707854098070271393852) (lf 4362346525)) (node (lf 44535120453641) (lf 1080959575597350958) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 828743701672427540) (lf 7449927719) (lf 7449927719)) (node (lf 17249050873) (lf 9002758782482003574796) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 155659) (lf 3227913) (lf 882782498147827724) (lf 155659)) (node (lf 30239321546759) (lf 963853888912687128) (lf 127556503011396) (lf 30239321546759)) (node (lf 50033081294923) (lf 7896071254737473241142) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642281) (lf 1044916484390510612) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887797112474035109892) (lf 3440961) (lf 8117477200926966628372) (lf 9887797112474035109892)) (node (lf 1369155863667130408) (lf 8855446045267516456984) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 62128917192777) (lf 8043708263219759530048) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 1062972119954849848) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295408787) (lf 3309923) (lf 101166478721066) (lf 14295408787)) (node (lf 66524279021593) (lf 8265105201110486532124) (lf 66524279021593) (lf 66524279021593)) (node (lf 999917328870719638) (lf 1135026961187029068) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880247) (lf 14765514844) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237020685) (lf 116561319460904) (lf 8707755016679445807160) (lf 51129237020685)) (node (lf 565315) (lf 138546787221544) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 860290892048072712) (lf 1843423) (lf 1843423)) (node (lf 141304224653533) (lf 9002857859474782650376) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1105927) (lf 3375385) (lf 120955675049996) (lf 1105927)) (node (lf 1035927981531652230) (lf 819738700165857304) (lf 990902974870585418) (lf 1035927981531652230)) (node (lf 1053955576127045770) (lf 8855392018564662329398) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925227) (lf 882810541734133802) (lf 1925227) (lf 1925227))) (node (node (lf 1171591) (lf 3342663) (lf 8707854076080038838292) (lf 1171591)) (node (lf 1089973376620322962) (lf 1080949679992406044) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 118211795902611) (lf 8855446067257749012544) (lf 118211795902611) (lf 118211795902611)) (node (lf 8255348851) (lf 1044940129527726140) (lf 8255348851) (lf 8255348851))) (node (node (lf 12282159251) (lf 3482023) (lf 1062942977796210730) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 954858784151683112) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675210) (lf 9150566958536455831630) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710125199416) (lf 1062977068226936936) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 8117414157133615939724) (lf 900827140340645946) (lf 8707854095871248138296) (lf 8117414157133615939724)) (node (lf 116561655931074) (lf 1008926169741606952) (lf 116561655931074) (lf 116561655931074)) (node (lf 843877) (lf 828739303625916428) (lf 843877) (lf 843877)) (node (lf 974943) (lf 9127460872) (lf 974943) (lf 974943)))) (node (node (node (lf 1122313) (lf 3227943) (lf 7453250299084138692628) (lf 1122313)) (node (lf 10994736881380117200906) (lf 8043645190834743672856) (lf 1098999263142838352) (lf 10994736881380117200906)) (node (lf 59929625501773) (lf 9298059835337991585850) (lf 59929625501773) (lf 59929625501773)) (node (lf 62129722712141) (lf 891817741525762098) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1204243) (lf 3211601) (lf 846767994779959334) (lf 1204243)) (node (lf 16443187349) (lf 837755297698627612) (lf 16443187349) (lf 16443187349)) (node (lf 51132995624981) (lf 8043735289215570313288) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867123) (lf 1062957277017636932) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 101715094462601) (lf 3375485) (lf 9002893911361545863218) (lf 101715094462601)) (node (lf 12953559227) (lf 1135007169977434152) (lf 12953559227) (lf 12953559227)) (node (lf 53332555767885) (lf 9150566962934502342742) (lf 53332555767885) (lf 53332555767885)) (node (lf 8255135803) (lf 7231790284410349322248) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269911) (lf 954873085252239432) (lf 8117477222917199183932) (lf 1269911)) (node (lf 127008023109831) (lf 7600923345159537033262) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315726437) (lf 1062954524816015372) (lf 7315726437) (lf 7315726437)) (node (lf 9445859000902036996286) (lf 6567707499954620760076) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2885902347) (lf 3326259) (lf 101165002326036) (lf 2885902347)) (node (lf 129754989936780) (lf 1134990677303197720) (lf 9003056064037875679324) (lf 129754989936780)) (node (lf 113813078204559) (lf 7600959383852160712768) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 1004410481391730744) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161436819) (lf 3473755) (lf 1062940778772955174) (lf 14161436819)) (node (lf 135802102669479) (lf 954848888547278876) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 1117005965339246668) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662549) (lf 990902975072010314) (lf 16443662549) (lf 16443662549))) (node (node (lf 10537361555) (lf 878307490654584856) (lf 9003056040948131495986) (lf 10537361555)) (node (lf 516155) (lf 1080969471201902632) (lf 516155) (lf 516155)) (node (lf 139103053766813) (lf 9298276029010826690656) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889558077) (lf 8707628889501600137224) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 6510092321) (lf 6420169582758764707864) (lf 108864805060676) (lf 6510092321)) (node (lf 57729259970569) (lf 8855364992568851546158) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 882786897200971796) (lf 16040927463) (lf 16040927463)) (node (lf 17249018097) (lf 7305712370893166362636) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1204359) (lf 3457291) (lf 8707745985290935238668) (lf 1204359)) (node (lf 56628003266567) (lf 1134990677302902808) (lf 8707908145663846449220) (lf 56628003266567)) (node (lf 50033081278475) (lf 9150449851752004452406) (lf 50033081278475) (lf 50033081278475)) (node (lf 108807456308923179341512744) (lf 1004396186532397094) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1207006483456303108) (lf 3547567) (lf 9932767252) (lf 1207006483456303108)) (node (lf 32439284424723) (lf 9298239960631389061144) (lf 32439284424723) (lf 32439284424723)) (node (lf 12396716473473078771784) (lf 9298086860234290741312) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7584161873) (lf 909832140706365500) (lf 7584161873) (lf 7584161873))) (node (node (lf 14295474325) (lf 3228009) (lf 103365502009386) (lf 14295474325)) (node (lf 16711622839) (lf 8855419025868775440412) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 1135039055815114828) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 15570821224) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280084) (lf 138551552344104) (lf 945857082321141816) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 1008919572671741992) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 891817738707189768) (lf 1843297) (lf 1843297)) (node (lf 139104664395965) (lf 7748515291257270468616) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2617368583) (lf 3375389) (lf 8707854071681992327180) (lf 2617368583)) (node (lf 31338833174537) (lf 8264961083723387158552) (lf 120959835799626) (lf 31338833174537)) (node (lf 51132727140427) (lf 9298122883533751631926) (lf 51132727140427) (lf 51132727140427)) (node (lf 7181262891) (lf 11409285162) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706443) (lf 3162443) (lf 6789167522324991524902) (lf 13892706443)) (node (lf 16443187379) (lf 7084333436405832597532) (lf 16443187379) (lf 16443187379)) (node (lf 133605361377491) (lf 9298239982621621616704) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 1098983325056270396) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429905047) (lf 3277173) (lf 127554758180906) (lf 14429905047)) (node (lf 9224227824150620029098) (lf 1116988373152940072) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 9298167932724164952142) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283577) (lf 1099008066416705644) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 270359) (lf 105558217089088) (lf 7305793462074738245692) (lf 270359)) (node (lf 47834058006599) (lf 1117015860944044072) (lf 47834058006599) (lf 47834058006599)) (node (lf 876647) (lf 882810539720867852) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 115457848393736) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9740205143286557491204) (lf 3244331) (lf 8117333085738890510356) (lf 9740205143286557491204)) (node (lf 12550758539) (lf 9298023787849274884120) (lf 120960372670546) (lf 12550758539)) (node (lf 51132458639373) (lf 1080966172667117626) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429734148749317144652) (lf 122607492530226) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5570207763) (lf 3227987) (lf 9002857875967457067046) (lf 5570207763)) (node (lf 2007189) (lf 7379562406379015110684) (lf 2007189) (lf 2007189)) (node (lf 64327672045637) (lf 8265105225299742343240) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306045013) (lf 1004418178912763974) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 720660063086346376) (lf 3506557) (lf 8117459203021131530290) (lf 720660063086346376)) (node (lf 12685107357) (lf 927843783054671912) (lf 12685107357) (lf 12685107357)) (node (lf 53332555702301) (lf 9298167937122211463254) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980598971) (lf 8117233999950018412552) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237135) (lf 116561319460940) (lf 1062952873400860732) (lf 1237135)) (node (lf 8486430125394151096454) (lf 8855301942174068244526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 1099000914021089292) (lf 7315693637) (lf 7315693637)) (node (lf 8658067553) (lf 81373255860236) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10403029131) (lf 3277113) (lf 8117414150532183326740) (lf 10403029131)) (node (lf 3154436111) (lf 8855364980474223640600) (lf 3154436111) (lf 3154436111)) (node (lf 1071978770998050958) (lf 9150485886046581620800) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194343) (lf 101160438980664) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944596496389) (lf 3244381) (lf 127554489745446) (lf 15944596496389)) (node (lf 9076653869361651826838) (lf 1080949679992700956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990909030104334484) (lf 1008922871206674508) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980549845) (lf 1062960569982378058) (lf 16980549845) (lf 16980549845))) (node (node (lf 12550627475) (lf 107212853018652) (lf 103366441533496) (lf 12550627475)) (node (lf 1564859) (lf 927851479636181032) (lf 1564859) (lf 1564859)) (node (lf 139103053717661) (lf 107764958093380) (lf 139103053717661) (lf 139103053717661)) (node (lf 68726792364093) (lf 8560090965708674318344) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15100813469) (lf 702645109854011416) (lf 8560199085085080240196) (lf 15100813469)) (node (lf 12101532530700077023240) (lf 9298140893534214635566) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040911047) (lf 909832138022010900) (lf 16040911047) (lf 16040911047)) (node (lf 17248952513) (lf 8117369110137863028748) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1597587) (lf 3293453) (lf 111060070252556) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 7822203197156533583896) (lf 13288210502) (lf 88859811120682653817520134)) (node (lf 99740291233316286277107722) (lf 8855337975369133785142) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132506789404873) (lf 12819152934) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1286285) (lf 3260741) (lf 115458653700116) (lf 1286285)) (node (lf 11289920815357025861650) (lf 864776894657396764) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 47834460741651) (lf 8265105220901695832128) (lf 47834460741651) (lf 47834460741651)) (node (lf 1153054011731837160) (lf 1004418178241675324) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1677910023) (lf 3195245) (lf 8560172049193664806954) (lf 1677910023)) (node (lf 16711622809) (lf 9150666010240467468316) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357895706) (lf 8855392031758801862734) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926621122617) (lf 15838576735) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 86322065875085) (lf 900827139535339566) (lf 1062950674377605176) (lf 86322065875085)) (node (lf 1613893) (lf 1008922871206674472) (lf 1613893) (lf 1613893)) (node (lf 106390194929471084095471648) (lf 1044940126038065160) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445872513899808129212) (lf 8707745983091911983112) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208302727) (lf 3522845) (lf 7231871355800711905300) (lf 11208302727)) (node (lf 7046897705) (lf 7084387477402337886232) (lf 8707854105766852788298) (lf 7046897705)) (node (lf 59928551710789) (lf 9298276005921082507318) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 1062954526829281322) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722761) (lf 3342667) (lf 8560090982201348735014) (lf 9597722761)) (node (lf 1466517) (lf 9297942725255005323292) (lf 1466517) (lf 1466517)) (node (lf 8929206034056162730178) (lf 981894675969966152) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662515) (lf 909834883244310596) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759301653) (lf 3375481) (lf 828760193340211250) (lf 31337759301653)) (node (lf 1548349) (lf 900819985864507432) (lf 1548349) (lf 1548349)) (node (lf 68725987057755) (lf 8855401042256591503444) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812360888) (lf 7453115184498247565320) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 778267) (lf 963877535526600768) (lf 8117450201319434911804) (lf 778267)) (node (lf 98530627489893313900199942) (lf 1135043453861691432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 106994141370981130044981282) (lf 1004413776973873164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 129751499767816) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13490004103) (lf 3359023) (lf 7453286327881157722132) (lf 13490004103)) (node (lf 1400973) (lf 9150485864056349065240) (lf 9003002015344788996178) (lf 1400973)) (node (lf 100344827939109294114897932) (lf 8043744288718243676218) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091627) (lf 11946156082) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10134659219) (lf 3424597) (lf 8560172046994641551398) (lf 10134659219)) (node (lf 31339772698647) (lf 8265006121918684200988) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544200348022960848916) (lf 9298140907827865796680) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13724918087124272316500) (lf 1044943978019749958) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 828750302635262088) (lf 3408255) (lf 1044932977064804402) (lf 828750302635262088)) (node (lf 16980123837) (lf 1135009369000722472) (lf 16980123837) (lf 16980123837)) (node (lf 68725718556701) (lf 8855446081551400173658) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 747672310303211528) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826959) (lf 954876383787122766) (lf 127555966140476) (lf 1826959)) (node (lf 44535120453701) (lf 8265042160611307880494) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 1004396185324437524) (lf 7986815079) (lf 7986815079)) (node (lf 8658034753) (lf 7453232280287582666764) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13624270987) (lf 3506491) (lf 7748515297854340235284) (lf 13624270987)) (node (lf 855780147877691534) (lf 8855392002071987912728) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412365) (lf 963875879145537600) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943791) (lf 12819300408) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981044251920580612) (lf 3440993) (lf 8707908129171172032550) (lf 10182981044251920580612)) (node (lf 35737953558553) (lf 8043708243428550230044) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426781003847) (lf 981902372551442508) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147447) (lf 778320) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698373275) (lf 107214061027368) (lf 882806687403638840) (lf 14698373275)) (node (lf 4362575929) (lf 1117002666804314152) (lf 4362575929) (lf 4362575929)) (node (lf 1135030266232520860) (lf 129755190755423) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672121417788) (lf 8707691939896383438856) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1581217) (lf 783709901133512728) (lf 13153992772) (lf 1581217)) (node (lf 128106595147913) (lf 9298239972726016966702) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 1004418175557320724) (lf 15503777959) (lf 15503777959)) (node (lf 3195139) (lf 101164465455116) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 286725) (lf 3326211) (lf 103363488743436) (lf 286725)) (node (lf 417827) (lf 83567984312344) (lf 8117513256112264724548) (lf 417827)) (node (lf 127556839325832) (lf 7379562420672666271798) (lf 127556839325832) (lf 127556839325832)) (node (lf 66527500754985) (lf 990873288258060308) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1155085) (lf 3326269) (lf 108861583835156) (lf 1155085)) (node (lf 7583686697) (lf 9298122867041077215256) (lf 7583686697) (lf 7583686697)) (node (lf 53331750395977) (lf 1135012667535753280) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 1044936275599810616) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235091) (lf 3162467) (lf 6936804527508742930474) (lf 117108257235091)) (node (lf 35737953443865) (lf 8265096193911231774748) (lf 35737953443865) (lf 35737953443865)) (node (lf 118211661586583) (lf 1008926169741606988) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 14966997074) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888187405) (lf 13086851112) (lf 9002893914660080746552) (lf 18143888187405)) (node (lf 1153027620231151776) (lf 123151745384488) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 778331) (lf 860285394489851912) (lf 778331) (lf 778331)) (node (lf 139105067180221) (lf 8117414143935113560072) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1409392645) (lf 3277077) (lf 1044912086343876620) (lf 1409392645)) (node (lf 126456052433063) (lf 6863008534118911098904) (lf 134153707094086) (lf 126456052433063)) (node (lf 129207314768011) (lf 7896134305132256542774) (lf 129207314768011) (lf 129207314768011)) (node (lf 131957033582792) (lf 860288695306485802) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 5301723143) (lf 3227975) (lf 129752305074196) (lf 5301723143)) (node (lf 16308986035) (lf 963856087935942684) (lf 16308986035) (lf 16308986035)) (node (lf 102158438020456222074355730) (lf 8855419045659984740416) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663525096) (lf 990896933999181884) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10268893319) (lf 3211631) (lf 945849385739747370) (lf 10268893319)) (node (lf 32439015923739) (lf 864786790262095912) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 9298122896727891165262) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710259515448) (lf 1062970465587028060) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6936696433977169445004) (lf 1135014320159031342) (lf 127555697705016) (lf 6936696433977169445004)) (node (lf 97926681079912863791333380) (lf 1080981565829988392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564941984) (lf 860280996711710732) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007735) (lf 111059801817096) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13355901063) (lf 3522847) (lf 9002758786880050085908) (lf 13355901063)) (node (lf 10994520702000933650442) (lf 7600923333064909127704) (lf 15838576720) (lf 10994520702000933650442)) (node (lf 51132727140421) (lf 8855301948771138011194) (lf 51132727140421) (lf 51132727140421)) (node (lf 15772246187) (lf 860290894866645042) (lf 15772246187) (lf 15772246187))) (node (node (lf 10738581644) (lf 3457359) (lf 8707691956389057855526) (lf 10738581644)) (node (lf 16443220153) (lf 9297978754052024352796) (lf 16443220153) (lf 16443220153)) (node (lf 1744981) (lf 8265069196502723313736) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 990899676537126980) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330428900450345598996) (lf 3539321) (lf 882803388868755506) (lf 10330428900450345598996)) (node (lf 1423205656265465914) (lf 1008906378532012072) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 68725718605901) (lf 9298167936022699835476) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056315) (lf 8707493781512778776584) (lf 2056315) (lf 2056315))) (node (node (lf 1319055) (lf 1135014321366990912) (lf 8117459208518689669180) (lf 1319055)) (node (lf 113812943986823) (lf 9297996778346138517550) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925315) (lf 14966423564) (lf 1925315) (lf 1925315)) (node (lf 2023615) (lf 8707908112678497615880) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2885787659) (lf 3227955) (lf 8707664924895688933396) (lf 2885787659)) (node (lf 1941693) (lf 1008889885857775640) (lf 134155988795496) (lf 1941693)) (node (lf 100949364644900102929465358) (lf 9298239979323086733370) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211051) (lf 860290895269298232) (lf 7584211051) (lf 7584211051))) (node (node (lf 14161207443) (lf 3359067) (lf 111061815083046) (lf 14161207443)) (node (lf 101717107957927) (lf 8855337961075482624028) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 981897974504865868) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712114419) (lf 13557555274) (lf 16712114419) (lf 16712114419))) (node (node (lf 3959644179) (lf 13086851107) (lf 129754318340146) (lf 3959644179)) (node (lf 16980091037) (lf 963875879145439272) (lf 16980091037) (lf 16980091037)) (node (lf 123709890977949) (lf 9298276025712291807322) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732084829) (lf 93467615510536) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 6509830173) (lf 1008923977362178134) (lf 8707908141265799938108) (lf 6509830173)) (node (lf 57729259986953) (lf 1116988373153185838) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 860290892853379092) (lf 7986798663) (lf 7986798663)) (node (lf 17249050865) (lf 765688907835981836) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 548875) (lf 3260681) (lf 107761535320076) (lf 548875)) (node (lf 56628540153895) (lf 1008889885857480728) (lf 129755526299716) (lf 56628540153895)) (node (lf 58829174317131) (lf 8043645207327418089526) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129453998121) (lf 1062930883168428052) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1207006482449645572) (lf 3473729) (lf 8560199058696801173524) (lf 1207006482449645572)) (node (lf 167133283991592) (lf 9150593950447406153752) (lf 167133283991592) (lf 167133283991592)) (node (lf 101553901350691461298487368) (lf 8265069192104676802624) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584194665) (lf 1098983324787834936) (lf 7584194665) (lf 7584194665))) (node (node (lf 10537345173) (lf 3342691) (lf 8560118005998136262698) (lf 10537345173)) (node (lf 11511056563710617518104) (lf 8855401011470265925660) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1108007568553951382) (lf 1080987063388209228) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781975) (lf 14764728412) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569877) (lf 123151745089571) (lf 909828285167910968) (lf 51131384569877)) (node (lf 581699) (lf 954876376337989672) (lf 581699) (lf 581699)) (node (lf 1827035) (lf 846751503112175624) (lf 1827035) (lf 1827035)) (node (lf 141304224653501) (lf 7305793433487435923464) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1006706695) (lf 3408153) (lf 127552744914956) (lf 1006706695)) (node (lf 3825541159) (lf 7600878297068635340824) (lf 1044946171204337738) (lf 3825541159)) (node (lf 1053962173196812426) (lf 8043744286519220420662) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449976939) (lf 945860936517435434) (lf 7449976939) (lf 7449976939))) (node (node (lf 1433743) (lf 3375433) (lf 9003001981259928535060) (lf 1433743)) (node (lf 12685090995) (lf 1116978477548240924) (lf 12685090995) (lf 12685090995)) (node (lf 133605361361107) (lf 9150593972437638709312) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679251) (lf 1062954528037240892) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429642899) (lf 3178869) (lf 1098971775352045610) (lf 14429642899)) (node (lf 94905178124557991190806554) (lf 963865983540641832) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8191345281055680184474) (lf 9298140911126400680014) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554793) (lf 1062977062656868447) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8117414155484147122316) (lf 107214866579514) (lf 8707908139066776682552) (lf 8117414155484147122316)) (node (lf 13423386818) (lf 1080983764853276712) (lf 13423386818) (lf 13423386818)) (node (lf 876645) (lf 1004403881369075724) (lf 876645) (lf 876645)) (node (lf 115457138689183988937637950) (lf 1044909887320621064) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 40133852209159) (lf 3309863) (lf 765693305882492948) (lf 40133852209159)) (node (lf 12550791339) (lf 8265006119719660945432) (lf 1062977062656868432) (lf 12550791339)) (node (lf 51132727140365) (lf 954865381221695546) (lf 51132727140365) (lf 51132727140365)) (node (lf 68727060930637) (lf 1004411580500721714) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1543675923) (lf 3244369) (lf 103365233573926) (lf 1543675923)) (node (lf 1548437) (lf 8264979100320919928860) (lf 1548437) (lf 1548437)) (node (lf 64327135158341) (lf 8855392028460266979400) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306159701) (lf 1062957271447494724) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 101715094446217) (lf 3391869) (lf 7453376416366379712562) (lf 101715094446217)) (node (lf 1548475) (lf 864793387331960872) (lf 1548475) (lf 1548475)) (node (lf 68725987057749) (lf 9298140915524447191126) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599027) (lf 666607517010395144) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269903) (lf 1008916280780783688) (lf 12617121852) (lf 1269903)) (node (lf 118211393151111) (lf 7822284274044454305838) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852597349) (lf 1062926485121916940) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 7231790286609372577804) (lf 2105473) (lf 2105473)))) (node (node (node (lf 5033517067) (lf 3359031) (lf 8560117993903508357140) (lf 5033517067)) (node (lf 1433647) (lf 7896134288639582126104) (lf 9003074085033454960744) (lf 1433647)) (node (lf 131405532717199) (lf 8043681241621995257920) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449731119) (lf 891817741928415288) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 3490139) (lf 1098969576328790054) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 963856087936237596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206549) (lf 1135020364117164108) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028053) (lf 1004423676739420234) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537361547) (lf 1116999920173121560) (lf 7231970454783723536440) (lf 10537361547)) (node (lf 516151) (lf 1116998268757737512) (lf 516151) (lf 516151)) (node (lf 139103322218709) (lf 105013293342740) (lf 139103322218709) (lf 139103322218709)) (node (lf 68727329366109) (lf 7231925392399170682888) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805813401) (lf 6715317487938654404632) (lf 8560181070686570725444) (lf 10805813401)) (node (lf 57729796874249) (lf 8855392014166615818286) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 1004410478975811604) (lf 16577798375) (lf 16577798375)) (node (lf 17249018081) (lf 801717704855011340) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 108861046964236) (lf 1597575)) (node (lf 56628540137479) (lf 6862972505321892069400) (lf 9003056050843736145988) (lf 56628540137479)) (node (lf 99740291233317385855918146) (lf 9298023804341949300790) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 108807751456828358694338600) (lf 1004400584578973734) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10537246859) (lf 3178821) (lf 990873288056635412) (lf 10537246859)) (node (lf 63225878470707) (lf 783712100156768284) (lf 63225878470707) (lf 63225878470707)) (node (lf 12396716473473078755400) (lf 7896161332227578953792) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 111225898279995991999184976) (lf 1004413780195098684) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 954848893111279762) (lf 3309929) (lf 7453367404769078444074) (lf 954848893111279762)) (node (lf 136901614297241) (lf 9298140883638609985564) (lf 136901614297241) (lf 136901614297241)) (node (lf 51133398278219) (lf 7896161339924160348238) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440393833) (lf 15570108511) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127663781805736280076) (lf 878301994572759086) (lf 12348686392) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 1080977167783411752) (lf 1630403) (lf 1630403)) (node (lf 12987084341976450695248) (lf 12818907144) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 9445872513900345131228) (lf 107761266884616) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4765048839) (lf 3391773) (lf 8707908114877520871436) (lf 4765048839)) (node (lf 57728185999399) (lf 8855256894083166552088) (lf 127556905664586) (lf 57728185999399)) (node (lf 59928820162635) (lf 8265123229802647207990) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040960235) (lf 14966669354) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222791) (lf 3195211) (lf 93469628776486) (lf 11745222791)) (node (lf 1548467) (lf 783712102170083356) (lf 1548467) (lf 1548467)) (node (lf 120410953375891) (lf 9298276011418640646208) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896691) (lf 1099000917242314812) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026202252887867526) (lf 3309941) (lf 129753781469226) (lf 7896026202252887867526)) (node (lf 9224227824150620029082) (lf 1135002771930857512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 9150666037728258162766) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 5460866824533992112136) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 270351) (lf 107215269232704) (lf 7453367414664683094076) (lf 270351)) (node (lf 47833655336967) (lf 1135030259721961512) (lf 47833655336967) (lf 47833655336967)) (node (lf 942183) (lf 882782499154460684) (lf 942183) (lf 942183)) (node (lf 2105567) (lf 8707809033486695284744) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9740205152082650513412) (lf 3260715) (lf 8560054943508725055508) (lf 9740205152082650513412)) (node (lf 15772115115) (lf 7822320290746845429784) (lf 127557442535506) (lf 15772115115)) (node (lf 59928551661581) (lf 1116994970222952506) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314408012) (lf 1004418177570586674) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 5570224147) (lf 3277139) (lf 7453367402570055188518) (lf 5570224147)) (node (lf 1098981675520901268) (lf 864776895462899740) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 51132995510293) (lf 8265123239698251857992) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329300565) (lf 13289119814) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 828750302635278484) (lf 3539325) (lf 111062620389426) (lf 828750302635278484)) (node (lf 16980091067) (lf 1008908577555300392) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057693) (lf 9150666042126304673878) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315739) (lf 8559955857719852957704) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564823) (lf 117660831105100) (lf 1098981670956695612) (lf 1564823)) (node (lf 8486466154191170060422) (lf 9150449847353957941294) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 1004393986301149204) (lf 7852564549) (lf 7852564549)) (node (lf 8658067521) (lf 8707529812508821061644) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11476770955) (lf 3359035) (lf 7305793440084505690132) (lf 11476770955)) (node (lf 61026049777679) (lf 9150512885654113337368) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978770998018190) (lf 9298059838636526469184) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194319) (lf 105015709139000) (lf 16175194319) (lf 16175194319))) (node (node (lf 46731190542357) (lf 3318163) (lf 129753513033766) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 1116978477548535836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364884) (lf 1080980466318344268) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135043461982863572) (lf 1062972121162809418) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14698111123) (lf 878307490923020316) (lf 8560136028093227171896) (lf 14698111123)) (node (lf 1564855) (lf 954873077803057192) (lf 1564855) (lf 1564855)) (node (lf 1135030266232520916) (lf 1564767) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792889672658419804) (lf 6936804508817045258248) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319065) (lf 8264843990133075312664) (lf 8707773037675025088580) (lf 1319065)) (node (lf 12101532530700077006856) (lf 8855446057362144362542) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040911015) (lf 909808494965243924) (lf 16040911015) (lf 16040911015)) (node (lf 17248821441) (lf 7231952416195958210572) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 106662426919046) (lf 3326221) (lf 8707773006888699510796) (lf 106662426919046)) (node (lf 100617059360903) (lf 8264925054926368129048) (lf 115462009143366) (lf 100617059360903)) (node (lf 99740291233317385788735498) (lf 9150485880549023481910) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835915977) (lf 11140849702) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 3293509) (lf 8117513229723985657876) (lf 1171471)) (node (lf 12550856883) (lf 900805692213231644) (lf 12550856883) (lf 12550856883)) (node (lf 50033618214931) (lf 8855401031261475225664) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153054011731837160) (lf 12616982588) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3691192343) (lf 3244397) (lf 9002893906963499352106) (lf 3691192343)) (node (lf 1116998273120780440) (lf 9298239962830412316700) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 121510733439179) (lf 9298113889528636407886) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528306077753) (lf 15839518828) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506572230805) (lf 107214061273134) (lf 1098979471933440056) (lf 121506572230805)) (node (lf 46734412161093) (lf 1080980466318344232) (lf 46734412161093) (lf 46734412161093)) (node (lf 12987084341976450596896) (lf 1062954524547579912) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9335178535360133824700) (lf 9002893888271801679880) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 91269397528596) (lf 13355786375)) (node (lf 7046766601) (lf 8264979098121896673304) (lf 14093533264) (lf 7046766601)) (node (lf 42336231399437) (lf 864793388137316410) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 1062972119015325738) (lf 16040943819) (lf 16040943819))) (node (node (lf 10805682313) (lf 3391821) (lf 6936804525309719674918) (lf 10805682313)) (node (lf 2007219) (lf 6863008536317934354460) (lf 2007219) (lf 2007219)) (node (lf 8043744303020015894674) (lf 1008916274136842312) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880275) (lf 1004418178778546244) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143619751945) (lf 3408249) (lf 101167015591986) (lf 18143619751945)) (node (lf 35738222026781) (lf 100060658843688) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555816989) (lf 9150548947436481200212) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315284664) (lf 630578719991365640) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 778263) (lf 981891934036115520) (lf 8707746011679214305340) (lf 778263)) (node (lf 98531217785703672605851654) (lf 819750794793762862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 945860934504169484) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 134149546344456) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13490135177) (lf 3211569) (lf 801722102901522452) (lf 13490135177)) (node (lf 1941675) (lf 9298059816646293913624) (lf 127558113624156) (lf 1941675)) (node (lf 1695823) (lf 8265105217603160948794) (lf 1695823) (lf 1695823)) (node (lf 16175177963) (lf 14966734898) (lf 16175177963) (lf 16175177963))) (node (node (lf 10403094675) (lf 3359063) (lf 8707745999584586399782) (lf 10403094675)) (node (lf 30239992635415) (lf 8855301932278463594524) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785989) (lf 8855446071655795523656) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724936101522781798484) (lf 1062972120894373958) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269787) (lf 3441023) (lf 1062947375842721842) (lf 1269787)) (node (lf 12953559197) (lf 900825483422728232) (lf 12953559197) (lf 12953559197)) (node (lf 68725718491165) (lf 9150593986731289870426) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846119099) (lf 8117315064743311228936) (lf 16846119099) (lf 16846119099))) (node (node (lf 8191210140627507527822) (lf 1008919579315667022) (lf 129754989428796) (lf 8191210140627507527822)) (node (lf 57729259987013) (lf 8855337970971087274030) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 860285395295158292) (lf 7047274567) (lf 7047274567)) (node (lf 8657969249) (lf 747674509326467084) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11476885643) (lf 3522875) (lf 107762072190996) (lf 11476885643)) (node (lf 1071961176664260774) (lf 8043744270026546003992) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843434573) (lf 981890277923455040) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 12348809272) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182981046450943836164) (lf 3473761) (lf 9003056034351061729318) (lf 10182981046450943836164)) (node (lf 66524816023607) (lf 8265069172313467502620) (lf 66524816023607) (lf 66524816023607)) (node (lf 47834326425623) (lf 1008923970718318668) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 1826896) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286173) (lf 107214597963816) (lf 107764488110136) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 113254932774952) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135028616763703452) (lf 860264503768612872) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792886373586534460) (lf 7231970428395444469768) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1843361) (lf 819738698689347608) (lf 990899676335702084) (lf 1843361)) (node (lf 128106595131529) (lf 7084387493895012302902) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 12819005460) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3219847) (lf 8117396131735627300876) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p34138 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aca9d4c12b20814e9e0f2833f274b058c0ca520789a6481a9d1c17b0156077a41ec89510794e860b5874d0936146a9cfc7550669167e2c2859ea73b17cc314539ba07e433c0c58fe0a73319d433985ca8e47079c2a885850fb6166c391939791fa25064a18940a72b16140f385510b354e4e9c9939514060bfc4ff539586160c1459d5393861a0c0c1848a2892d74e4c4b5830b13054e4e186830912d93d2e04e81ae9e6f3d2c9c9818f03223cda9c9cf5503163d129c8c5f30c493d2e7a58f39031a3e1a9c7c5cb0c4a1d3c980525d8536032c44b5213a15e484c268925c94a70e3401580fd12020ea2260c6c7098128e65298a38a71b0e6c1ca84f8813705bc04d81a6a7174354823818b1fc943463f386630f3141062c8870f07921442260c0ed098125be4c989c5060e25ba7f1c3990c8e172a60ad0411fc6062c8684b4b8b86005c115433786ea0cda42dc88910b5294e529830705fa2d2a529cb6f0602305251cca3914260bec529538981c6130a9c3d381270b00f411553838b1e164425e53818bf617dc3e6429b840e0a6a9bfc755066d315e6428af7067e315a9bec633040a4b82980c7e726014dee3f58384a6f30e6c2604a2b94560bec52153778cc2172a9bac5df0066185c02c9373922e204647b8810a6e343840148fe4a6df17cc113536d86e607e41ae838486730dd419c536b86ea1d5419c536983e20274063428386f20a0a9b3c37303e60e029b2c5d10c2d091e1028067048d4d8e13f93618d0219f42e543a5871a0e929afc20500ce09322d5c7f30b554d761f683e124454d6e1f685d107514d6694f8816a6af1eec3d88742a6ab342468a853d1a1d4d4e3e9877aa6a304ac287534f86ea1ae435e833aa5330e4431a929926914d360149346a697070c0e68154a6930814037824ca68f17541d5489f91ee227a414c8f710514c0e18686dc92032284415c88910551d862df85c10ec120de3f1833f03ca05ac1b688f911f624044ad8951120621dc41b889126060654938829301e20be416b52878bfa4a1a9a2d261087a0ec490544758b1a02c423a420186e61fdc1008384a6871fdc1008386a68302bc063533f8fd60e1a99ec7d706fd4cee0fe8386a6730e3422485d5074d4cde03392e4a5c7174c971533581962082999c74f0fca1f32998c3970b2616441ec502983fe40a20aec7f702b91ce639887390f994cbe037824a90cb0944129842e8197252443240c58196071c062415d8b1a08042d5415982b207140ae532d822613ea995c0ed09890b8e1b782e2a65300941d35327872e010c05d83d8a20708141039102a64b0b9c9435323803e4a3c15582f2a64347f422b9022a63f01e4215531d8b224a4400f816d03bd21764ad885ca63716142ce8193263323ec98bc951106d4c560fc812b02b51d3e3a8874f0b95480e0fe9029815e032280dc0790859403680d9203201a47c280dd01b087e10f4814501ba462115c80d53138c8610a43ab85ca87130dcc1c4531182ca1472806c445087a4032954c59301764aa2987c079085d4c363ab84af0a614c2e1b3879ea61302bc062530791224c164818900a6071d340b5832aa60319cc3e652ff8b1e0dd43af87cca5fb187c39d52fb8dde1e6a0d8c1fd018106be0d781c303614b862de92e10cb14be626d80d301fd4bde183830118114bd62f5803707814bce0fb815aa5e301fc2e185bf04b24bbe0ba801e9017252c40552ed8cf21a8a3a2c63123211d063a287b30e814bae3f38796a5d3237c4ad882ca5cf1dbc22c8658a5cb0084228808ea5c71dc432c52e19236252448352df8c62195296ec6330ca9209e3b8865690032274400882701fd4b6e1d3865925b3226c48fc93b123d4b5e138910ca5ab4aac8c852d38ee21b7a968c801126a1b7a967c713026a0bca45ac8b51292225a966c5d70056136c1d552cb8d361a643e652c989a6035407f52c78e2604d428752c583ce07042cd883f12b623e2961c929104d4b0645a8949102d4afe39787330f994af60c6845901294aee09086fb2573052439592b79066240c4a252b58cee1a8a959c67905054ac61b7811f0dfa0b94395886f12b624f2957c7530a614ab62c685aaa5570e6495546a785d6196e022822a8caf196c2d786568d431a843da86a6a557191c041842ca54b1d7419a4007800e001495240dd81be03740ef52a98d0611d2953c3790d060a0a3d0c37905011e7e3cf87b10f414a96358829aa54704a418981529177164c23a48ab91ee22aa428c8bb10a1228e4a488b48ff71fec45152a1800e00042f0821a89e30e54278529f92922142452c8a5116d4a7600380030c66092a94dc12b03bd445e3198631222d235e40088d69227177c1df47ff8ffe244a434c80110d122963ff88a4a533106c4028858a52f196494ac8b51177252448d484b9296212a278c4f1076109f61bc827c900b201445d484992922122949c86710ab24ec42a5291825e04cc00f528f826204b400f528d8b1e02c4056801f096214c4297864308594a2e0938125003d0e1e1b98386a5131d4c0b98530a50f0124115528590ee256c4a65283a2fe13248d052818d2a1a4c8d7527f82de05cc217527da4fa464c22b917aa4fb111421f9184a4f7071c0e781aca4f31ee43d88171066d49de349869523cd49d6246848319d149ce244848b08fe331a938c1ed06fd) (ReplayFast.packedGroup 6 0xbd2a18c0a908d150be3af8534a85b03dc0a3542b8132007aa14c5350a6612a42c054278246140aa12c1f70181508e09482f2a84302b4064541f815e507612787a0a7fb193c3e9855f02ca1d24206877d27fa1472a0dc8391062051aa0cc77d107b20f44ab541782d61472a0ac0af26d1504e1e285caa82300f4114540f87fa0322a06d3a30b39502e2f98228a81304840a454078cee02c435293dd08ed50160b98532a80717f41eb5401839e030a9ffc1650a961d2428e53fd911225529fdc0f703294fe61e184770f8614429f4c0af0f4115ce2b993e8a7ef4c640cb53f5815e4f8a9f9d3070b394fc63a98532a7df1fe444b482fa62e20ba9f6c1ff25594fae4198890a7d307d42d453e78936146a9f2c0af049e4f8e33c87a0a7c31a0c3d053df8be64e129eec5f10c514f6e3a4851aa7b34f5c9d1c77d274324a447d537590b621129b1c90911f14d6e0f98388807300e401d81dea69b17c4312534783f20e2299ec1c112194cbe33b8476a653175c9e053238786144249ac74912694c6e33b86a4a6271f54988c55727ad4c0633c827ea5fb21fc48252fb810e031297cc77b0ba61df2946c0ab251920de29f8836a5cf0ddc99152c58b0a4b1296dc38d25b54af61bc9362a5630f9c9ba529983ce4c6a938d09d2421166e3ed859a9473009c95e496f8ba64b9a4b5c3052561169e2c685a692c7163c9d149618b0e4e824afc45726992576012935a8ea31d44980495b80de4a624acc96b12dd25469c98a38929f0dac99e494b871a4d1a4a4c38d2651250e31a932e92771fd435148658732219249ac5872621244e1c78912925b0e64989490380564be247bc70525f923be3f292fa8533081c14c4249840a0922126c2050499092e102824a883f0e4420f459d8b0a16721ddc38f07750f061c783c085cb0dbc172421d8406087210cc2030431086e101821a88370e4420d42e186de0b8213cc37104f10a76103829c912b0dac938437f86d60dfa1d3c38d074d0e8e1c683a287570e341d544a38726128a1dec38f07790efe1c783be89430e4c25044a78726129a28ec5870a39119e2c58466907f225441f4893912a224a43fc89510fd21ce44a88728383240c0e0483b920620ea464c9031191222648188ee9067240c419401191120042443c889110d218e4448862903f222440f48139112204a436c88910d9200e47b8802903b23dc40e48d991ee2362038c92d00e124ae496892a918f24b446348b3925a22ca46ec94311b923864a188e09163250c458492992a2253a474c95111d122fe4a888be90f3254443c490992b62422403c95b100d239e4ad88e691bf256c46f48c192b6230243bc95b10ed21be4ad886e924f24a449a48859252221243ac92910e923d649d88f4919f24ec46748b9927622e2441c93b1105218649d8860903324ec40c4671929619c2466c94b1199217e4a5885e908f252442347f992921fe2468c94911a11ebe4b187ae921f25743d7490d92c21eba485c95f0f5d24264ac87ae8ce3249c33845bd921616f2483c9090b79211e48385bc908b243c2de4843921a16f20e0c8450381210642181c0907f211c0e0481590820702403c83f038101c640a80708023201c0084803900600423fec7fd00211fe63fc801089db13b49db432f86da0cba195c36d06550cb61b6832c8a37161c28d45018b121402281c5890a0511a62c58468a4eb122493a44198722106220ec3910839105e1c88416894b0e4c25253d78b0a166a2cbc5850b2d16662c28598a75f07b49d7539f86ea4e7a957c58f255d16ae2c685aaa6f70dcc9bd53518b224d429bfc37526fd4e261cd9388a6db0c649b653258bfa4c929a4c63526914f560fe9340a63f0e6498f532b8d8e4caa987c399261d4b361c692cca0370e6480d52f5871e4bd2986c58f26194a961ba92a4a51315b4944427f86f209fa23cc59308f10ec61cc83b0875f0e541d7452d8b1e14b29dbc39507610eb61ca83ac88630e64218442b873210aa214c399085111ce2c9847288e3164c23844778b2611da178c37705e10bd61bb82f485ef0ddc17b44bd873612f219dc37506750cd61ba833486670dd419944c58736131225fc39b097d0f5e1cb83d68a27164428945118b221442287c5910a1d0bbe1bb82ee85e70ddc17943d9872e0f621eac39707a90f461cb83d087a70e5c1e9442d873210b2217c399085d130e1cd84c28a171644285450d8b2214321c1c37307050e161b9838487030dcc1c045358b1e14d2298c58f0a6114be2c7852e8a67163c299527f873249fa2d2c58d0b49168e2c685a28b5316342d453b1872e4eda18bc31727614e0e1cd9382a58f164496352cf86ee4b3a99ac0d305364cd407f53d38192010411453d1828e4f3e47e8831928620c2140c225045617dc14053cd815e09f29e5c02b07514f2607f93c792020ea2471c90311c521c64a18870a78b19e434f53c383ee03229e0c6dd277f0ea49dec89f126d4eee0698a52a77320a449b465d8cba172a9dbc0490bfa0f629dac0b70166007a1d4c38d07514ece2e1801704514ec61bb870902520bca9d7c5850fc6166a2d3c56f0b4d4eb63f1855101ee4e5498c93a6a13b427426984cf20fd427684e84db240928ae9d68a2b140a0bf459e4a2b860e28aa9d6ca43180e0c045af44c1873613029d5d0db09b640fa959c379015e)) (q (ReplayFast.packedGroup 6 0xdcc09c814312a237ac6cec2d50e7936561ef83ed1b2927c64f88ec90bae17547988f2d0596367412f8e3a9b3b27c476485d71e6255ac76e95351b3a0f8401285b11d0a36740eb837503920ddc1b982bf05a20b547308ead1c16054c190814301a628f4513829d05f621ac408958c93e354d40eb8375039207441bb83790b9a17442e78ecd1da63644112822705aa55a413480130b7e0b2c1688deb02a6392c6da81a704b239a47488143031638b419089f0ab3711842198cb8ab3316fc33255978dee17143325595824253acac9d2b7028d564631d901aab1f1e4437b53bb89b64eeaac6c03300b113a635d80e309d24de2ac4c8ab2b1210b2ab4c37506ee0de41128227002a55a2ac5c07704b1562622f83beab0f019c047558586ea0de4ac1c64701060962ac0c68f0c2955fe471890c9de7177c1c78ef2aafb10dc32a4ef38ff6211c48986350c66117c2168ef2aaf718cc42355798c6a106aabbca6b2aeb309417e8305190955a62e082ac91af55a470e48a991ae22a2ab9c2cb0e760c7aab8c58b01520702ab7c059101e4b0c07e5569aad60ddc1bc9569075d55b63e081d109ca13ac298556b86ee0de42fe8049045955a69b79535080d559e31d930eaacb131c9db43bb8bbe0eeaab1c51f261d558601f83d6a5cb01a4972555f8d761bdaaaec4eb276d556e1ba83772ab303b436382acaaaf18ec3325555923e194aaa9c003000a0934aa8d2930539553e3b18664aa9b1ac40699549053621ac0658829125e03f418586dcaa930bfc17e9548aa971ac4069954b053621ac0658829125e4c0e98180fcaa970c04181954981fa4ee436e55478b9a1a3c32a554580ce024aaa1c32126bf18cc9af43c180660f02aa0c6b501b6128aa9fc3ff075d54f635886dcaa771ee43e3873aaa730c74a9bc11302ad54d61bb83792a6700f411246c586da1d2c48446c18d8a1b02a98c74b0ef9529600f93b5294954be3da92acaa5b073429a545f8152517aa09c8bb08ee1084a09552b8f661f0c34f55298df60484281552783f20e02a92c17d0ebe14c2a91c7e50dde1cfa439c7d510e554863f7873eaa3f02ac056801e82df05bc0b6951d80b6007a9b5c1630e960caa1abc35726d5546e38882f6a45b14ec206847d24595466380950382460b92a6ec1fd015e540ca6e87a0aa2f155c0cb551582421bec28055138c9e281aa88c1fd29f1543e18d87f1071152a60b18343295150661a19418a95352a4a24550d86b251c2a61c3432985542e47e88ff128224ac3d5c7ab0e55542697e93d68f571eac34b5507a51e007c15082f2a9bb1ed4a6e5505854a0cdaa81c25d27a954069488510865f0a4c19754ff8dfa0c1439253f783ce059429f93f727ad536e18294daa9fb4a4428754fb860a047c37e82e4a9f30d641c054f7807a0182a7ac93d29a3058c1a1874b29a1528e3a494a2a9e704d428954f18e925032a77c1eb029153b60f59408a9d71bec39354db823e536aa74c54f15f1039e07580e703bd539e258857ca9cb48e4818843f241d538e30783f4962f154c2aa853b162d29b6254850a93f727ec2a9855713e927ee536855513f55386086801e8573508c09482b902ad537e2a985550a9a2c22a6ec359070d536e3ed943783d650daa6cc35d267d535e0b88351034d53560fa85710b49533e1ba817103bd51fe05c867728fd35a6a678d68a9a71a0c05d8476a96b048ca5a54d190ee0cb2a0bc74d282d533e689847d1a6d52a6a548196a99b02dc10f8282820f041c00f54cb8952143aa64c031043952de34194b6a98f1d243be541ba836066aa62d4a90329530e3279418a98304b417754bf918e23fa085c16d021606a2a5ec1350a2121ce9eb93a10ef51ebe43987aea81b1f54a0654bba76a0a0aa5cc39b073214baa5bc0bb050552d638082e2a87350e446254b382ee077aa58c7b10f6a52be29994ad839e22eaa55c83d032d52a641d887ca833058c3a59419032d529e41e877aa94b09443d054a382ca146aa50c1cf0a6521664148858a93f12a4963544d869a51329f0c0bb27c15276047949b903e2282a4cc80310b1525e3ff8898a92b098c9765491a4f606b4a4880c2a927017400f544583ea5112a48c05d28dd523e01c801ea91b478483984db2375522e9d093d6a913073c064548783fe16aa417c6630d45052e0f180f7029620bc0c9546b83ce03dca359394a90b02ac063548383fe1fa4956548191c223f2a3fc3c708ed51f608f8806a8f703dc0c9547991d223eaa3bc19728eb20ec448544f8fce198c976544da89e093c1c381c3038e5132a39c8df11f2167a081c1f1003e05b408181a6a8e31fd499d45738fd215caa23c163288d51be0b6816f003d51b60958510a88f0d0ca23533f83fa4cfa461c8e9118551ae9e7814aa8d31ecc3dd879ca8cf1964a32c81f1249518e38587cca8c31034a2fc66f08cd1b0636087cca8bb1fd41c3545b91224c142cf48058836201442154598ea615943ce545782c60cfc0cb545591620fd2a29c29305c551462ab87d50b39513e12787b10f6a0ce40e7941ca89b5074a25c7bd067151260b194478e960cb2a22c7f30b514a6e2c8929aa8871fd435254418efa50fe494888aa87b222428d48b3916623faa1dc103003d50e64708502a86f167c9e78148923b1ffc48e54358e9a103428e53eb86fe4fac0a45433a51e) (ReplayFast.packedGroup 6 0x23ac478887110fe20fca7d8035289120564708814a80300fc99853c189ca3b829dcc5910b264ee2968d2d111394ee601f83fb07a54e4e21f83aaa707139c76e4ddf9bbe22825fac28917e94dfe167879ca6e7163c2c980830c8e10c29afc58d0b1e1d8c2be4a7588fa121453440a794c2122c53a40a38146029c3fc52d392821caa958d43f0ef14a5e2c8858f1d993cce07e8f31a7721b7a796c11503553bce07184c49b5316442c780cd01aa034c6e08da90d8e131276ec5910b1e3b72770c6bb27053b7607184be9b7f1ac406983a9112e228444e80cb105636fa769cdc11b523b361cd932a9d93163c2c98ebb8c7610a275cc03f07a51dfe3ea877e9d371d7c0be83389d230d141a18a3c9b1318c42ea8d889d1f2a749a18aaa8d671acc3a5829c9d130124a014e858b0a153c369859b272e1c9a741c35326fd39ee3f687429cef525c30a4e71847e5602737c1c3280139a601b821a9ccf1a1caa74e65853a4a4c9af4e618be20f52726c0ff2586206a725c18b259139063a9852c9c7b145c6794b098ee62c22717c63b085938b62df82289c57191c2174e2788a21a3432a4e1d80ca0702705c069088a023a702c1730a6937ee318868d2af9378e03486311bc537d62ef83e700660efa6f5cd87031624dc41492c890971784a6447fd90961ff26f1c4450835377e41580fc9bb31c4ca794dd387a20f6401f84089b9b01a43188445252e106a430c25502f20cca426c21b051e21844264dbf924e0a744818db586861b7a6cec7dd06fe36743934dab81b61ad42524da7aae224326d1c43d0c6219626d0c00d0539367e13882489b3b224c4a34c05924e2482422c29d10da2112600c0cb110100d6101806b006a0042561c37506ee0dcc5ff8c05068a2afa420cac318120cfc600407180e221026cac89f259936466ca82bd1b22556c15b82b11b3a367c7348de31cf6399c6c38937113e4b342248e769b3f367415b8d95057e0af46c8955b1b3e36d4748825d13e238b26cfcd9f1b46379c12e89f11bb1367e3dc864b0f821e646cf8dc301120dcc12e8da11c561dc4117837d16e1368606a86af09b600ac044837906e608bc1388da12a922c9a6d0c37706f22c8a6cfcdbf1d3609744f88e2e9b3b0ac415b82bf1ba63ad4747825d13e239026cacd951b9a0ac474482b71d5e097471e89f186fa0224117837906e627c26cac2691b2a0ac46d54d95856e097c6d3808906f20dcc6d8822f04e20df45934d919b22175c2e98db504d23b326c8cd910baa0afc6e982691e65364615f8ed29b130eac96c86549b0f134c35792d29b0b18cc329428d84e20a326c0c37506f2562a6bfc71f0db927c61388b269227177c489491d80ae4dcc30a491387c6235e34a8614915b01bc31a8461083522961909552852f247432a4241914a106a044ce1d06ee0de49b788d71c3a022478a89f12a6a55ac1bb8379044a089cab4802d002600542df85c10bb209046c88d891b0e365416482cb1b02368401580d309b622b409c8a5284830dd41bc8377044e16fc112801304b21764016956901123c544f8956b04823ae47348e4b1c5a0e3c1f382c905960b0c1038deb1da63a4406986b10642091414e8ebb2b1221aa120c0891e2a27c412082971cfa0ddc3dc87c706e655ca456c8ad040e0e341ba837904b20ddc1b986b112260b0c18f87152782131c26d84d5099e379c7028dfb0986147c6fa8dd906420912489c6cb06ea0de412c8e6f1c4e378c16b84db04ce0ea47798896915b081c1c6837506f2096416482d5059e39bc7138e8f1cce1ac419082451ce210b4217845f122622b43fd886d112e0a741d480db09aa39ec28f8e82852f081c012956b2a6a36541c6837506f20ddc11385bf044a004c12c85d9005a075c0e48139052e39bc713815305aa0b3c7478e670d620c841228e71085a117c48988ad102608fc02c4297aa6a075c0e4829585920552122c63526ea4d22120d5691cb5022678a89f12a6a55ac3dc83770f8e0de41b982f91c1608941139569005a004c2df85d9011239346c38025048209149588139028625446ce8dde848b0be40eb81c906ee0dcc38f93931cc23992044c37506f209646ca82f903ae07241bb8373040e35fc01282411b0a367c044824500b22024409891926ca1c7c9c982ff02a62d3c16a82971ba63b8472082691de509161208025040e0e3417c83750f720ddc3e3837906e604e40a1830505fa25449b28b27169e1cf4488829505aa1fe41228dd89b3f0ddc2028b3c811309040128207071a0be40eb837503920ddc1b98d9f00b22024409891926ca4e4c17f8153021e2d3c54e829501121fe26cfc241004a081c1c682f906ea1ee41bb87c706e604e40a1830505fa25449b28b4f0e7a244414a82d50ff2019c6ec4d8d84820094450889910261ffc02c830526c93616012837706e60e9c5b08b3f11420bf440980589aff36147428d7f06ea0dcc11e8d9f04ce36341be8ead86422d3a6cfc7cb0f721a7c6cf868f08ae2e22742c3750f961ee413482650d3e367c6c6868f064208f45ac4e0b9e2a54d46c882412ad63ae41f380330bbe27c41ba837706f208941139569002616fc7258259040e38b47058e850c2e4ac44888023004237ac6da82d504d23b4c3588ef29d0b0be40eb81c906ee0dcc38f93931da6398616a81529c170be43dc83770f8e))) (q (q (ReplayFast.packedGroup 6 0x516aaffc89306fd57f69e8859eabf707b4a2d55f983aa0302983d3af260e2252a2dc7e328b62252afbc1fd071157d638f9268a837078ca0d55f38f6a1f0c39d55f190fe167aaf7d5bf015e1a1204ac6fd0e55024604a8003012139861fe803f1cc157b60b8833691ff525c395469791fe24ac34b55eb83e2069aaa3c5b52a8d57a601f83d4a54317841f486151222245c424889f25420e9aaf3c6b101a60a7273bce77074d36260148d88abcb03fc0068092abc707c406055e181a63caa946c1cf251956c61c995b0a807134ca01424587220912973c5c925cd4b6e2ea92daaba71c2cae94d7f8b9e35fa4b0c53912c1553e2ea954e843308cc10c4e4580563912742c7d11d0937ae2e98dea9c4f17347134d89887a3622738c5cd1ce153c629e94f0aa2f079ca8b42b986260ae29c3d535270d577e2f68fa0a72700a49c94eb78ba23ada725c0271c95368e2ea8da29bf717346fd546181525182a1ac16b2869166e2c2859aaaa7156caa9484b8472212a9b5c34326d551460f394508b4f1fa42d3495f871a257a4aec38d12b9250e1028942912b1f8c44a4bf581e22fd2997c0b1265d4db63f5936ca513163c94455dda25609c487555db8386073c063558b8ba2562aaecc0670c66092aaebc51f085d5756034808aaba71724948801f07961442a48c1f12921574605a8472a97b1c4ca5e55cf8bda17bc3e655c78ad6571a171c6fd05c557361278e9aab9701dc03987a0ab931674a5f8468ab8f12a4ae2c1730a61570e0fa85a4a6bb014c18094eea3d71f0c3de86c927313e8e7d183eb07ca47b27d1cfa307ba3e5a7d2c1cd038a06a27d0c6370b953e6e2fa83d49f27010c0ef4f8f9f1e3e4c9ae83e71f493e4e7c78fa11f260f8c7cd4f8f9f1e4d748f58fa49f1f3e847c751eba6ba0fbc8f555c1862a089a7d2cfa5240147be2f0821a9f4b0fbc1f291ee9f433e947d783df1f413e961f483dd1f4956fe2c980b103bd56f60f48146ab770e5c2fe874eab7323d446a55b7ab6e114c21e91ccab6f46f422091b6ab6b16142c48d52ab67154485155a78cf6172aad2c7bd117556063358468aaf71ed43de8796aad31f9439d496383ee258ca8e94b38b1e52caa7dc1ff018d51ce379874092c32584a3c8598a8af079c0ca53c183ce065a9c1c1e528ad4dfe21b846119d54cae7888ef989be4eda721cef926e6390a795c6b105353bce3ed81eb28e6545275bc3df2795145e28b95aa9acb0afc72f45179aca4f04783955d1e2253cc77585172ad6163c2c98eff08c23ada6b2c6011aca369272bd31f1dd5359615f956b1de63b1474b8d650ba2294c0668f2b01aa034c72b4f2b8b22163c794c6bb09893bce7628e972ad635947794e8d85963a32779c5d100560ea444c87ff1de61a5477f4ef3ab5e184c30a830d05963a02777c0d50d6a294c180829a9da3237c49e4eb7886a339a759c24f06ad3aae23f8b949d2f559474b8ec509b63c9274bce97098e55a274bd56509a23b12739c2f3070a2542722c4d1272538fe5d98481172d38f601583a9112e032c069829b29f6294a71cc89b123e1942711c1a30af138261028271128537262c885931d713706264843b1c7936e64838843123e227c32886d3074536ce6fe8ecd1bc136967018bf5ab5609a45fa95ab03461efc3db858d0b1e15e42be84ef2b01359e3cc857c9acb0f7c7624cab840a1734abd4bf58f7e1edc6b38da526fe2fd210cc5e104e20b6c10c4bf59b4a359c5fa82d519563cd479587751d6d32ae655876f0ee65692655cf290ee20b3c7554bf59b4a359cad68f190f921efc3db81cb03a61a7c5fa8db31b923ca4132825d0d1e0e1c7558e39067232d4633837d064239125fac7c903ba1edc0e5858f1aca1a3c6e8826504ba0e1c3d08bf5195536ce2c8858f1b721a3c6e88e2304ca0974a798eb31c7e3bdc6d9820507220e6c99593831de6398c76886a9064217441224db98b1a163c6b5853b26a936ce77b85171e1536bead38b1e9b4b38246b38e112b5a369478c87c90f7e1edc2c6858f0b264c7c6fc844104ca1e7434f868f26a9359ead68e0305aa359c1678f190f7e1edc0e581d30f8a0af41648337070a1cf41348db3035a37546d7871f18ad359e6b382691b91359e16a82cf0f7e1edc3cd8e7308763c643e2858f05921cf41348db91b6637546d793830ee61c7c6e085171acd39ce76482cf1e321efc3db858d0f8a163c7778e9705aa0b243cd8ef90e7a39cc3b9871f1ada14ec6b355b181b61ad44224ee189c23b82ad7c5e10bbe55aaad6c0872b5707740e580c6ab5309c44264e238b22164c2f085df1c45569e6b2853f1ad556961678eb2ab47036c14e55a188c25122acfc34305393ade1678eb6ab3b0b5479a558d82fe1d8c2bd558b87da2522ac4c5e1006208e410d537d8d5e1dc49be5581859e1e6276fc5d12b01388e76f93b11c4536361f68d8cab030e9c1f48efeaafb526c1d35573834e15f224fc49f07721fe2ab8c82d11be140a722c2bd05923912ab5c5910b2638849d88eda9de716442c78ef2aaa716342c785452aa555a67708f06aaa71544683554f8eea368aaa4c801074953ce2c78593263d525e4a0890aa89300dc2f583bea8071abc79892c891e307ac3ed93d710ff4e5c39546b38d6220ac2eb838d1206034c36f86dd03c60594359829d0536152c28d8343023e) (ReplayFast.packedGroup 6 0x574e3e196870a1e4e6425c95d2ae432b74622834319615c7e29f8c7eae3b5c7457c8acd86822b32b8ed64f067e3162b8dc0e3022d5c663de87b50ad25c5e37a879aae2b401c8e59713887e46ea54ad64f15290b8608f82e095970d0456557118bea0f62b87d1d50d1e474ab85c43f210553c632794f0ad5b5c2c29a518d8c9e50328a1c3992d5a4446058847292b746348c29179232644448a1846108660c844ad570d8fb61f7465652d38fba4b4ab85c53309621602b84c0ad00955c1e3de8261066e5beab6bc0452dad5c16256850eac23584434a869324c92c562aa853b162930ce37d86fd18655c0e0f681e703d627cab80d0f704e244dab7fd13304e243cab7ed1dd23760fb47c256fb8c820962b19c085003d3e8e7d196331f595be67d691fd07da4912b7bc14321295bd60f8809d01815bce2fa83d0abf30714afc56f1996a2b7c1a18c46addf0d8c37590d0aa035a1ca8042ab8b960aaca1556b9838a5ae2b76c5e121c55bae52781e315b95ba613480c4adcf48ac8fe923f1b82490ab72c26d066e0962b0ed61d2dca323c23f8c80adcb12142458c789adb1f5c6b649d9890211f44e449cf93b2277c23d89ceadc702a4ae456e18f7a1f0c2e486c90966007ab56c5c32d595b5e3e587bd0f921ed4b6b56df8c7e10b203ac07500e6077ab6ec4e7276d010e02183d4adb718445b656d98aaa2e02affd5ff11c95b5e9c0822cadab13444ae56d3a7860754979548983865222b68c1cd05e559a6b68966918f2120463556d1991e320423d8c70ad9f27044db847d13715b361f68f42acb70c14b2d56cb8616155498356c98616593ab53c0f70aba1f54b5356b7838a5adab60c30b2c51545eb60882ca50b4a14a9849458aae2514a8b56c7890a2f32a0dc0f70ab6506aac9d5930e55596e3e881e301ee1b4cb2e52998aaa4a62af6c351054e57b243fd65b0df621fab62d6c51bb20e5c9b056c587364d82a8cc20b2a3152fe24083b5297e167ab61c5ed0c4d52fea5f9430907b02a4240883cacf70c4cb3d56c182ca201ab2fc1e90fba1ef43da811f2cba56f4365965eac5303dc0f483450aba253c4468891106220ecb14565d823e1bf4b2e56bf838a143ab5ec569261930066008348ad770bcc178813104515ae60ea80c8ad6f075406356b58956143a0cac55d03295ace08f93d0ad63073495756af8de21cfab56c5c70d0956c610395b0ad5703dcb2e56a982e20d449cbc29f066d1ca69cb8728ad4f078c9eb88fd11f620c498b9629ac52051a474c8e9121d5a9615b8798ad4717b4312419f8f961f240cf951f03bd53169b5834302c65312b50c5ed0c455a7e1e19674ab4f19fcad3569d8d9613e2b4dc2a7066d5a66b4385caa10f41fc84383e11ea55a5e3e587c901ba045ab4ad0a70d1e429222ec68f08b9597eb2f8798ad2746a48bf84571ff95a461658798ad1f1ef43e184ab0dda1b22b46c4af0a595a2e25596898a1e142c09983d4ad0f0e6c1cb850aad0b04d417b92c72d070e6c36385caad030c4ca11567f85460bcaa5ac70102461ef43e188e110e252d2b3ec31d0e7d59ee1519422a7a307ac07b93d12729146e3a6816b0a3559e625a8578a96b1404a5a84990f470a4c364472d89564d42394c72d0f461ca2b3bc6fb0e5559d6255850aace71f542a98596ac97017c062483390661662665c5112c96142a661ccc3090e12046774cc3998611f46655671a48a47f41ef921c9187230ca30566f8a6a0734289535d823e4d72a1cc0a9107b048ca1c41958ef620f40ca566d97ae1b4c5e7566b82424faab34c47d090e31b2b33c47d2b91522ea459530a8b70c2ca2d5439876a1c04a1c56658242598e3ea9436acc31c7c92253d3a8224f4ab2fc831067a22341bf54058ada5012b2ed5930e4d596e3ed859eacb3064c98c8598acaf0a7c9675655a2560fb488c53c1826a0bda3bfd48b0efd4d1e18c9346928b4c649eb4833a6324f0204ac11f0fb2536ca7786951066251404a47af86de1c043d79518aca71f542a793d6a87350e4234565189361402974d2e90291593e2ab8345260d1a5e24281eb0d2d59361cf83f6ac9704bc2614e83853e3a0ab24c11f05c5591e299852d02ee4de29f9c7e327e62252b22c6fb0a05590e3ef859eac83047c0a3563f8906323ab1ec6fd060a1caa34bc7df0d2e167ab1dcfbb0d1e3ef2b1cc3c30d0958de3f19436ac6b03a40ef527d8fbe1234a1b5003890a536a7d4d27d20063fdc21e8ff89f4f3e9c7d4843f1e8d3e9e21e8fa6ac6748741f091fcac6305f40ba84c2ac5f052495b8726ac5b04d417a5127899e449a734c5eb1cd158ae0f2952f868a253aa63c8e9111552ae0b294ab298d06ce7de920f07c248920cdc1ff2a5d06660cc81b3033558a60dd8194a64f4ec4993827cac4f586402486831f3558963ee93eaac474a048ce868f2335586e5cb961b176558861868a50ac3f28445b682fd169157c63ed95f0ac3b320c656847d1921586e23e8b88ac3301241145617992212046564e3f9c7e2deab0ac121023e30cab09c80900ad5846922868f248d4b4e1bf92d31119583e3da87c30e8558360098060ac171f44b04c6fd023e4cf2b03c03d00760bdab02c7db03d6167aa2ac43d129122ae08f9436909f213c45592f4918b515446248b39166167ab01c23112d54fae0f493eaac0301340a4545b83d2)) (q (ReplayFast.packedGroup 6 0x5dd4bcb8c46930758fcbb9978f16d91a16021825f0c6e1ef43e487b5130617b4b518685062a4e1c9e649838562010c134805f0f865d7c18f89832f425adc17b49838086017c3e1975f063e18dcbb182cb1306097c02e93cd08023ee61ca8ef91f71260e1fd85f5072e01743da93ed2d8a1a14151941513055b162fa8dd32d8a1a12639d09523fa586c9244bdfa71215b4b8d4b2996525eac5ef828518e55eae143828b17915ea693a97a31a1d5e9e2448bb2af4b0a145f257a3a4ea121c23d8d30af4300f47ac579f8a9215546a1577b82f25d3ab0dc5d70056136c9df86e09d57586cbbd848b1d552fbe142828b17dd5e761428becaf370d8c8684a8f86122a3abccc2b105ed5e5e142828b260e2aec19f8bc4af2b02bc0604c53867e314abc9d1a72f2308cc86245f78bee089a606c121181930466088301149d329e609830114a1311ebc78bd51826311c6418c9f15be329c10581630e9a52d47f088eb08721472bc7c48b0fbe31f460493d7296a23f2bc6d1a7047e3deabbad775050a0a2c5fb419f83e2067c0d653758c6a4dd44a1578b8c8209b2bc3c7c32f0d5e263e1895112b25e1eb3f82f50bee4dda0cfd5eb13b2067a5becb7d2ee65e045938a9d16da2d3c5b58b6306de047c3ef816301524b125beca0f13d6280c500833f2bf52ce659c833f15312cf65af8b7d05fe2cf2bc2cb5f16fa0c2c502563fac7e2daabc1ca1114060a244fe578196762c8c1448b48a73f0a7c9cf5771aee22db2bbfca0716c20bf459f577d97162d8417f8b3ead4b1ef43da82bf2d495a463de87b505865a42bbdcb87090a2dfa9acc451086e407299bd33726b25762a0dc45128355d360fb9749abf2055265cccb9198155e603795788087010c062537b83fa0d749bd567999ee33d42428ce28087010cb3c8b1b2ddd2cb65968b6505122e7ab9fca0717160c2c5b0568f81aa13445295679ae9a1bc4b5186f5276e10240215627924e215a7dcc7bd0f8617dc1158f592e7e4d824c1c7bd0f861a0c9b097110d925a3cb3c497f932625fc17f89829eb317dc1144f519f723d347a884cf1eb13ee6b1384db09a23ee2b13cf9f09a63e52acdc4e32e3535a64938a2b8d5e1b7a021c043145617b43de836321a2296e378862894575b0c021c2690d4209a4a44819b013a010c33e868320365d22021c7bd0f6a09a4a6c83af1ad20d8c3cc809d01325ae43e191432ef25b7c02182cb05aa0afc0ac82f31456566c8cb40438f7a1ed4a6c83630f321bc437a96b90f9617d4b13804303ee0b2c15f82ef2c2228ac52d4d69833609a4a6c87bd0f6a3e3c1cb83630f325bf437896112df24734bb2837d1ad238fc1658611234d5de61b197649067079c4195777850e2862bbaccad050e2f4abb9d63f260e5dc41448a97067e2c92bb8cb59067e2ab2b1fcbb305122cc24d2d63f134a270c143899a934b0a2c14289a4ac7f26444be82891305010eb5c9489019256fc0214b2996522d7c1448b7a99c31ef43da879919bf1bac9cc4ccf99be32fa60ecb6b15560cfc5ab4ae78cf64c3c8884a5b98e62b9c6678a5b19c258fc60e576f93a24d82664c47d19915d7e3789568acab18443078d129ed759547b18f6b07d23d92b2ad65507de5d7abb6c5cd0baa4832bb5c7b50f865ababb4d269099e4962a33c02928cd5d9e01584db26515d163639744add7009ca33c63300ce519c04749f793ee5baabb2c7bd0f6a1e6437595a6a39b4734bb28c81091a31aabb2c48b091231c2b9bc1e72e6d5c0e29f8cf2acbb0c14b2e56ebae065baab2fc0e7097d58fe07b965ea4e71f0c2fa96892de5337e9398cdea13f427c2679080a8af059429f945698db585c6388c6d18e5585eb0b848d2c7d5d8e3de87b505860b2c3cd4cb9890a32e2bb0c2ff061628b209bc2f1026d5d7e1f5911c98db121463655b381ee56ca8e6cc8318e6121c65651bd83c651ea8dbc7b50f861bc439e4c6598ca111c21a91b698cb473421991bc96370e5c1ca840293ef5c0c0f481e513ed2b3e58d8341068a2b3a58dcc65067e2c6abaec0ed09f15d261b187bd0f6a1e643ce96ad0dea0e6cba4575b917e23eab56c3630f7a1ed43cc86eb26c14bf6a2892fd288d31a6a65857c964305dcb56484d8bd62132569cb2106820d145694b2196420cfc63456fb895e1602b4cc43f231d58e62fa96388e5b1cb4b4c407b8f961f2432082592df601ec0ef57598ad21e5aa84c5570faa5422babc03704394fee2ae93faa6231f4498857558c9e54c2942d285288d5cce3ee9732aea70ecc6ec5661acc24922ba8c6370cc95d3e1a78338ae9b1ef43da826904ca1e62ba5c9290eed5ca6b94801eae9314d42bc56ef8f7a5bbc9cc57478d26506243fc7db10fd5d1607684c2ae871ef43e1834f2da30a7cb688336ab931f54ae454c38fa6530ab9ec11f2e795a7e3e1969f2b4d5d068fe9247087a48aab7bcfad2dee465ab9fc2a30d91568e35895a2ab37462cb97917f2b3646424ecc3610212069a4e7c9cf13b2272c24389d2acdf1ef43e1966eae7b0d149f5573b815209e2b9cc0992d6d5cde0b18832ae6b593c57557338fa232c2b98d18b234e0f7c8bf572fa32e5cb68bf83dd2315213601b884ca917155ca45572b869e0a7c43057298f961f240729634ae4f07fcb92c0b1018d5bee03f96fa916722cc1fa57238fba0dfa8a1c3972285) (q (ReplayFast.packedGroup 6 0x9c412354c98042015a6c6c5e10062225c6c6884929915206b2194810a055f8e3ef859cafc31dc42e98652a6eb08149ba53f383da4fcabefc65f0b9538ae0418e2aafab0124bea57dd83f61692bedc61b0b955f660e38476afaf403c80b83df205d5f562fe83d4afa71c3c28850ad8b7e18a2841d0ad210610ec84846bf8d861afc3e640b39c5e4aac05987a0afa317cc11557cf919e226abe6c6b90d6e1f32bc4cd550682317aa2bc33701de1d7c3ac84bc9d030d14a2b4e7d9d0239f40ef5495a7ea1fcca4a9788af97198c35057c98e0a1c0c2e5535b8fe20c6c9ad57c7863a18aabe2c56f0b455f0e383873aaf831c1c991c3c326465efe0ea8476a583382c9608de2af7b1fcc35257bb8786101abdcc7f12bed5ede5a9828b18a95ed630f874ea4fb014c93e57b38dde55a23cbc7e50f2d5ec60589368af5f02c4a07932eaf5b1c1c28857978bae240c3588f30af1302bca7d57878bf21f32bbed5cf0c453a2674482830d065bcabbdc01f276a00f41414f2989f63ca427a57798f860bd2bb7c1c7039e02744ec951eaed71ec43dd873aae7f1bc4b99c3630f3d5c863de87b10d455c6630d874eae1b145c78c56eb83f604063f792ac81f7040400280faad8f16fc31c87390c495ad6019868f0b9a08fc2ef83e712395ab6755847f2bda2e62b52ca97155a0a2454e563f847a08cc860550586822a6a806c39720192d465a88a9f067e2d7a93ac0832b06541400f4a35860e0bec51a51b795b231041a18c94a2872a745b88343169d33861a08b1e959f2b3cb904cb584f65e8260fc7df0faa32d252dc2872d8d0ae65d68bb70a962aaa0cfd7752c7d010e02187bd06c6307c67081f704da5a9432080c72bb602bc05596e480871ed43de8363183e1e6437a879d033e296c67080430f9602f4350809d01324fb42bc82b922861a1694589628573067c3428c1f19c207dc15c937b06c6296c8db87b50f7a1e6437a86eb075a1a84b5a93ed2d5a2cf4a699274ad5b5cc4b5656b5833e307c02183972ef2575ab56d6232ede2ca280fc1f7021e05bc0d34c1f8cc2198c67081f70d0a09a4b5b8c1f0b86407ab3fcb3505122dba6c3c5d31b0d37ae0138dea84ab0954bbd559b8346566ab3dc7db2e6559d638596b4ac931f64b86562d8e1a59fab0cc3052c9157be3859674a86319bca1855ed8fde4fb2aeac70d2cf554de3ac95eca80b1d4ca0254678e2658b2884c5fd2c3136e61c68db8a0d30084aea4eef89a23bba24fc38f093d211610388448207016c0814ce18d0a067c1b18a5b236e4dec02187bd0f6a1f0c83487990dea0eb4b5280612c0e005c01f895119c25ab4b988b28a0d3067c02183af0cc60d8c52d8685236e4dec134825f2d6e0184bc4803d007e4f34b978b2894b71ef43da85ed12b6296c3cc501f83ee5adc0638157020a547a15cc7bd0f6a1f0ca1181290572055c160879886075df480f83031909407e17d830918490c0e1818c08983f1f2caed95ef018d2cf659e8c1f06060c246034c1f983e0bec63a4cdfad6e54da4adc6992d85067e4ad87bd0f6a067c1b187990dea4eda4cfc28b05122caa4adc19f00861a14bb5805f26f61f0c4ad895112b25ab4b5297a105e1256e3da819f0d0a5dac9bd87cb0f7a1f243e183630f321bac4ad969319be17b4b51938f0cf2267a66fc19f0d0a256cb4987bd0f6a0d8c3cc82d50dd60f6c3b18401072e17d42e5862d0c8246a488485cd20d24b6c0148ffc92b7067cb5287bd0f6a0d8c3cc86eb0d0a5dac9bd87cb0f921f0c12e901f080217b4b51938f0cf2337c4ad899f270f465c21b9190933f267c4c38285136d407e3de87b5033e0d8c3cc86f527da1e7404e8579008602fc05e805d0f960e5cbb2942b2e2204bca59500d8bea172a805d00d203e11242288437201529aeb9f938714d632129c3c309061a2912884d1830baa44224adc95b23394426800910f28ce460a834cff722125bac8344cdf8732337a7dcc6511f434b641d14b7d886e45ea0cfc19f0dea4edc33186852ed65a8c5be8400988f482c816843f24692df60cf86eb072e17d47d04983845e08f487a419f8f6a4fb412f82690f7a0d8c3cd85370cc6010c342976b2d46017402f937b0f86576cb5b974f2f123ee49e682f52286067c4fb898307f64edc2889719232e2df462395a6930727dc33196a30c6e10042fa96391f42465c8d390c50466260a7dcc7bd0f921ed49c38fb92f0e0e5c2004b7daf2e466c861823316f95e5e755961d2f2e5dd2bd5c455088e3fea535c30714d55a4600a80608d0b1a1433196908d0b1a14b4851f7a3ee2a82bd4cc8318aa0cfc57a51f796a60cfc5b0501fa03e10e422591f6a03f4054219901ead8b2dec5bc848b16e51a1602186850f965b140fb814d2b7e09a4aed468580861a14aeb83af2d861ed4bd593ed24e95e8e8ee8233219d49d6b388cebaf5249d4bd1848119d55eae3de80430f6a1f24b628313270e1a14a6c825f2f1f4f3459456c5a9b21f0c34296c32ebe010cb62831eaee747f4bb1c45520455b16158960700c1575e01f8f9a8d0b53643424c73a04648ac21f91fc8d0b010c3da93ed00be0f6c31b82f90ec61ef43e1826905960ac41649763058614dc12f83350d0a1a0c058867f22865e8406396b726d23e840f082f726461b2418f87152ad20ff41ff91112bae108c6398c479306) (ReplayFast.packedGroup 6 0x3c8c1dd8bf30b4e32f40ff858b0786161c0ae8c8d0b5634ac1458b92997b30a40ff85a50b56040426f8625080130a60ae858b0b0e30a40e281c703f607d428897ad0f8611dc68c8c8d1a5a29c457e80f7257130a608092ad0f661ed43f485112f7e5b5a2d3c5c1197a4ab43d985a7097a0f2466545a7997a4ab43da81010b5616fc0ae858b0b0e169c3328cc520820f249d481d5026a11dc6148ce7191a34bc5388d2b05fa0c7c3278e8a998b17042df858b0b0e162469084c5078a00642178470997b162c2c38589038a071c8208d21097f0f1433f8476895712fc5f996dd07360eec2c585870b125fc43da87ef0fe61fa4bff8cd3198a336466e8cbd095611d423b864f079a188c2e5863b1e5d5ffe2c585872ffa188c2f8847719ce122469557fd87763c5abf8d3ed17e512fe5f996dd097e3c8a93fc57f0b4512fe2c193ed03fe1ed43dc87ef0fd2169407396d70afe12fc261847508ee1714283927f03bd5b760e392ad0fe6387ab6bc58b0b0e125468c4e1f8b16161c70f96d701623312b6bc58b0b0e12240588ce69c3f162c2c380b11a552fce2c585870b0a34a405896d70b0e16142c48d491c3e14142c58d29079a2fcc66b839b1e4622ec68384891aba5b742e5863b2fe26022bf9c3ad1d855b762c385851a0e335c2c48d490b0612ac36197f31a860eb46af839f0fda5b72bf9c5870b0a16246a484ab1a86160c3698d611aee1f9c35f56d78b0e1614454cbf30b1634a41dd867711523c5a70fc5850b0e2fcc66b858b1a52387cbf984769c3f16142c3858b016234a25f9c5850b0e162c694980d29a62fcc2c48d49297a30dc05884770f861444b6b8bad0416387abfdc0b11175123e263848eafe719dc47a57eb88e211cc3e197d983aa144abddc7530a69528623884730f7a5282a56c52d0a5e1ef4a56542f82fa50ba6ddc5850b162bfc2638a731b7603dc08b8decadbb35d43e64eed9d7a111c7764ef1886610d47634ee39de210cc76544958b16161c24a4dbb888e133c225843309b63bb46dd8df72b363b8ab37d66f08e11d6e3ab875b0b95567e33b88baab27193c79352b9861635ea784c4db09b23b1a6bdc7ad037206fc3d2959291e702c423b48a98b0a161c2c58d290162189cb6188f2877b00cc25088a9077933f62c585890b0a33fc6918cd509124cbc6a84ced8b0617c42fc8d7b0f99333666b88f59a0e12246ae48f38be211da46dc081085d234e3d681b9037e1e9495c48cb8f8611ac28948a7999a33743698cda8ac317bc38585ca89cf33bc3698cec892b34b43698d2e891f3c241d684cf1d950eee79184e70776123c76184951e1e11342b08f04892b123c46784e70d1a3c8c2c585851e0a13b470084d30942234c4668494891f3c8c27383bb1d86123c22688ca891f229c79184e707763b0c24788cb9df23c3a247cf2309ce0eec761868d0b16161446588f3119a123c467c3db075d232ec0a97f2914f3c8c27383bb2dba3b0a1ddc68d0b9e0fa422497fd300e232c46687fb11320eec96683a32672252426780291b8a3ba41cc80791db238046cc8f0501c600fc00f486d8b16161cbfd43bb87c60eea273d80b30223c7447a93b71e46139c27684df098e33f42e78e011e0a0ebc35784a101aa0fec46d88d11b3220ac436892f004635fc73f82c305623a8c72e92c92b3e28aa273c4e7075e0fec76c83bb114e233cc074ce58172007a65dc7ef0b45139e1ca86011e463c3c6e283af080e33942738cbb086a3ba4ab380791c5e12c41e3801e99cb131c27b8f050d5e1284468892f059235fc73f48f5b016604478e86011e46162c2c288f5276e0ebc263840719ca3c3c22797bb09ce124478297ff119533969db84c71e46137c78284a111a62334c0748f5872a3c8c1d793b707f6131c47a8ce51e1e137c67eced930263c12672c58b0b0e16242c28537089e13dc6728ce719fa341cb4f97d90b4933962c585890b0a12bc2548cff19ca1694ad397d891eb4edc2638f2309da139c787844f2fd6606447a84a11e09606631c863b0a595eee1ca8f230b16162429b844f19760eb4c0a8cf12f76338ac0ac4d91c0132ee2c585870b12161427b8cbb302a33fc6728cfd0b460f1425794b1302f18ec2e558158b16161c1e184a919cd32ee2c385891975604e1dd88a909416046c058ec31e3a60442259812b0236044014981384d23712c08cf230b9e162c2c283a71132233434a848eaf9f5f3c1d3580f8b16161434a8494883f162c2c3806f0c6a107ac06c58b0b0e16242c28d49078634a2c05c3db07d260261d78ec2b00f162c2c28437082e123c45bc8cd116d601601f83fb00c1600e00a8116997732ec2548cbcb003159cae157ff91a21282bfec58b0b0a1124346848eaff7229c3fd88b9112e106400183a6afdb162c2c397eca713138c9c457f38b0e1614bf944a18b0e162435784a0aff33b0c1f48f16ab7302fcadf45618b0e162435784cb0ac256e425045618b0e16143b784cb0ac15fde03c801eafeb01dc00f57f38ede1582bf8c4491e395fbe03980791175105e2c585870c62105a1ddc58b0b120eeabf6c06908315fae2c585870b1216146838ce719fa0ebc2d283c3038a1432733c70726a123d62c585870b0a234c46a88cd11ea123c7338560afd30c1430b4167a53e01b412681670ff15f9e35a829aafcb1fac1c142478642))))) (q (q (q (ReplayFast.packedGroup 6 0x141e1dd83bd0b1233c49f687f30fd234f46a083cf8c9e11d4aab8f1c877b066c1ddc48f1e460f3c28383bb077a2f7c3d1886d11760f0c2c485850cee35445ef92a917e20a1c5d2486d8162141a3d1c5071e46123c1dd83bd17be44421dec3bb0a0e0f3c24785890b0a0ef4436839707860f1c1e28d3b0eb613cc27c84a10a6e15a42b580f11aaa2c343d1842329c11e8e2c48585037250bc45d8c5f0f86569c3d194c490db0ef4283848f0b1216144538d3b10da108cae8486d891e0f3c28383bb080616142c488a713ce13e44368757016211dc3e186c901c2524a436d5a711e50ef61dd8507079e123c2c185890b0a0e6c1de840310da34ec25884af2b4e11c423b84230a56071c0ed948e877b0e6c28383cf091e16242c28ce48777141c1e7848f0b1216141ca956507760ef4672c3c3078e34ec25884af003e569c21180b511750ef61ca85890b0a21b469d84b1095e137cad394a108ee108c67243bbaaca0f3c1ed83bb1e46162c2c48dbb1e2e0fe46cc8f05077a3b626ddc3ff1e2d21b625a94408a0f0f3c24783bb0b1616242c28d2313be141c9db8d1907f23c5a283c86d0b1216142c58d23079e123c7918409080617c41e58dbb1a36141c5efcec3099e1354782851f1e1d141e2c585851e46123c43683cf0812100c2f885891a460f2c6dd8d1b1be214145ef85071a6a1b4c69986211a622e546fb8a731e120c6c7714f098b16161439f87f1191e0c1c73f4df7863a0562283cf2317be162c2c2848f10da0f3c20484030be2162469183cb1b76346cc0a8f0f1be2141c25b968903ee05525efc58b0b0a277c1e7886d080610242f885891a46123c6f884b50a0a141c25b8f23079636ec3ad8df702f614cc7848d3517be57bc3f2967c9e13162c2c28d1b0da634cc3108d31172a3c2418e92f29e13162c2c2811726b63b8e1458c8e9bef162c2c289df079e21b420185891a46123c6f884b70796007a6f8c58b0b0a123c43683cf0812100c2f885891a460f2c4ef875b0a6a372e0bd8177003d36ee2c2858b13be1d6c2c48d23095213cc27c95c70ad236ec29a8b2102f6007a6ddc58b0b0a15a469a85371b76162c2c289df29c136ee2c2858b13be1d6c2c48d232b8e2bfc07884a90372109c2e585610d920a4c15394c518b521b62c5858513be162469183cf091e0eecaf4886d19d234641fe8ecb1dc611242258f2f2b22372a436cf230776123c1e7858b0b0a277c2c48d230b06346c78b8e611b7621b4286850b039a07140eb812f0ac214d4213948e90db3c8c24783cf0b16161468d83bb2bd210046dd85891a4652f461584b513be41040e6812b252229cc4368f090a66109c2e5861f17e634ca6ddc58b0b0a277c3a9875b1a6a187ca96486d8b1216142c58d2313be346c8209291025607540e68f23091e0f3caf48401297a12d425b851f2d1234d436986d71a66187c2e5865b10da025c674900b0c7a0212436c58b0b0a29cc68d83cf07b63c8c2c48aff022e36ec07b93ab1bda37dc6f8886d25e95a262478f230b1616142b68dbb19d14106791848f079e57a420085890b0a162c69185112f5a41043dd8d330da634d4af7d79b0c4957a62c5858513be162469183fb2b4b34649db552d8da634ca68cc4a92bde29b428687bb0e1e073494885cb084e14d21e7c58b0b0a0f3c6638d191a8b0ebc95c4d2b896a351268ccd2b1a31351638596889a570eec6a24d198b0a162c1e78cc72bd234621e7c48f079e0e6c69584b52b4e51d6a2083cd0b961084bfd5441ab4e11c423b842103aa5f4c2e552b99d860f7476c527f8be255846694d2b8b12161466a83bb1a550f3e1dd85890b0a0f3c66a8d2b99fa34ac6a2c5f11e2d34aeab08d19875e334e76183eb1b3132f60e681d52b4a14d21e7c48f114e0f3c3e188a98f7a11aca96850e879f229c454848f03aa22ec211812f079e30a61cb801e9153229c1e68397091e143c3dd870b094222ec255c4210b9512860e7846d0a69123e2c585870b0a123c69484ab01621282255c585091e161c45444a18b0a123c2c384ab0b1235242c58d29114e603466b83cd094227a41dd88bb1852143c3d9870b0b9618ec68384890d463572614c5870b0a27a42c48d490b1634a41e6874f301a160c0eb850926661f343f386231e2d229e286850b03aa1f0c23b44a18b0a161c247858b1a5216246a489e909563c8c6b088a709426034b4f97bf0a192e4e2c385850b1634a433b96a11e2d128679184ab091e161c2c28d61114e0eec2c48d49258e30dc2508d5f1726161c2c280f102262a245f9c3051af52e4e1d784f8894312ac38a84c71e463c1435784a111a224bc1d78ec30bae1b72453c5870b0a16246a48d430da6357c383850b301a3c1426797f2891f123c24ac5890b0e2e4a247d48309560eec79188a7098e30a4538849507860f3424786230b561fcc0fa927e94e3040438396be914f520c0ae84ab1e461ea42c5858703721e945f9850f26a2142c0e285a502024ab429b87f3114e15c465e8c8d15fa29c46968d2f1a56339c18583450c9e3316a20837e997b2fcc255850f038a4ab43da81d52d0e22ec65e8425252132f69879726914f161cb6b8d4519e60f0c24488a697e71ecc9f64ba3a8ea0dfa32ec65d0d4512ae2c484ab0b0e2fcc5c9d3ed02ba326c2c485870fe6352c1458ba28b4f1fa4be244ab8956) (ReplayFast.packedGroup 6 0x11b44f4848f0576350cad3847703aa11bc1dd88a72fa613945c788d51a0d11be9f6846d0b0e0aec2c28d4307761bb49f6846d0b0a161c4f495a72ff511b624783bb08da52b4a5086bb0a0a11bc69b88ba88df19ec806446d891e0eec2c1852b03b611bc23697cd1b3114ae210848f0776107c29586b9107514ae2c183bb091e14ac20f842110770e642e5452b8d7614c40e681d111965f32247d3ed05760eec2c385830b1216146a489e71a76123c2958d550dd21d4cad394af0842172c41d8477078a17e46768cd50f9a0fa4ab68d74907716142c493ed13ce0aec69d83bb0a56355437485871a92123c3a995a7295e10842e58583039e076c23685312b9e33f427284008cff16142c4867f19fe122466a8565878a23ca295c48f05764fb42c285891a76161c6a4852b161a05cc08a81f106c206aa295c3bb091e4fb42c285890b0e352429582d10b121614754855f19fd123e15d93ed0b0a162469d85871a920eec2b4856b1aaa2c34247852b867a0d141a18c9d18be05f43af8337056a0e0a247c3bb27da0aec2c285891a76161c6a485690ad6123c3768b0d19fe355427585370d961ea40de81b90f4a1dec4aa883b032e112c2288439265e4c6c7678ebd0be22e3a247d3ed0b12161415d8d3b0b0e352467f85691aaa0eec275853713ce1b2c3d487a51aa2193c3bb8953016225042478421174a14acada86e52f92569caab8d1c8a571eb43d285890b0a1834392828b05f257dc64e44e98aca168a273c5870b12326c1858a7e877b03dc27442bba7da0aea1d8c8a91e390aee15d8715077a131c1dd85870b1216146a483b10a56139c58686f70dd71ae435d95c489cf16242c28d55098e160c2ae8d790dd619dc27346eb8b1216146aa8d5119fe565cac9452b877a0ec415d8715098e0eec295958f0b0216142c485832a6e565c33b83612f9a35cc1b99789193914ae1de85890b0a33fc26393b70b0a16241de83b11aaa0aec38a84c719ca22e433b8d510983193c78e43b1877a131c1dd8ec309820ec4bfd85890b0a0eec3c884c71d86279cbb243b18b0e16142c483bd1a9210841dd84c71d86130467f879113ce1bacbb285cb0762161c2c285891a9234742fc88f289d30eec70784492aba37b2260c5870b0a16246a4875313ce131c2c18ca1084233fc7638b0d0ab63aa426092af2a4a070c62f833f193a4db41c28a81059a03dc70044c19d52161c2c285891a921d4c26384e9098214ac703833701ee317c540833f26da3272763c75302e64a2435d84e90b96569c0d581c703925e1c23b4ec38b0a16241dd87950f2633fc9db88d49943591c35d94ac962305f43af833685774fb42c483bd0b0a2c445868ca1150256d41dd86f1063a35542ae82bb1d860d1464e81f907093b0e1de93ed2b6a16142c48ca115022c4458683bb0de235542ae82bb098e160475442bb8b1216141dd86f11aaa1b2c3d487a5067a0aec3bd831712ae30c44498ec306b23272761c1b90f4a16242c2837f05f62e92588d3ed0b0a0ef42c495b513ce0eec37886e726b6569c64e8b1106c23a8a650c3bd27da56d41dd85890b0a328458689e70d961ea40dc87a50de21b9c9ad8d552b4e32745888e5d12ae224c4a78307174939763bd855919fd2c462c4858513ce161c6a4833d16225e22650c5890b0a279c2c38d490d961ea40de81b90f4a1bc43738d552b4e322419e834318be2c4674d82572f924bfa542cd4d150a328458885651ab638d61a28c889be34ae493f97f89b9f17c4ab043bd81620ef26e2d3b7080136ee2258dce9b330e64a204d7d9e1e111c1d88ec29a731eec28284a09a6f076c0ea85830f9a34dc1cb83cd0eb534de289852908e1342e48d92dc91ab23546854d1d8b06235467287cd0a4a342e76384491e4d33966ba84491af9123e45d8ce50cee5d442474c898aba529c9fd48d5888e113476748b98776160c273d7cd0ded107e33f83cd08ed10662448d0a877b0eec2c585870b1216141de8c890f8619dc34184e70d521af435d88a70a1e0f0c23581cd038a4ab466b8d5d09123ba47828e5d01b6129c46a88b9083e1064bf68e3500c65c1c6e24c89877a0eec2c188bb08ee0f3c1e183cd19124fb432585870b0a335c649cd0709124ad46ae4c898732605c78e4b8f8732605a1e7d7cd0d7632221dec3cf08ee0f3445d842107320eec2c18b8f0b960ef4644c6b703ae143a5c7c3990d76172a454c4490d1a3b2a1e7c3bb079e1aec273c7c32d0e569a255cce5091f3bd42198ece879f1f0c45488a6877b1d6c3e688bb0e1612aa1ddc3bb27da123c1dd83bd0f662fc41e787f302ba162c2738c891a3a0a2c5c744e78b163c8c1dd87ef0fd20f3c3f98d3702ba139c64a828b1735139e2c58f2307761fbc3f483cf09ce1fcc69b815d0da6324c14596ac9a6f34e43698d3699cb10dc2248ebc97e3158ca658bdf838a16921e7c3bd079e21b63da87b326450f3e24783bd0f665a1c28383bb0fe61fbc1e745078b820f34a2043cf8c465ff21dec3bb0b1616241de85070f6a1fbc3f987e91a4a356c6ab83cf1a05141e9f683ba877b0eec2478f230b1616241de85070da62f7c2d192ad0aca071c693886d11752f7e79185070da60ef41dd848f0b1616243f48d2708ea21b6ab28bde8a0f0eec247858b0b12141c4368d168a0f0eec247850710db158c3d1c1ff0b49)) (q (ReplayFast.packedGroup 6 0x5fe473092b883df11442248db6835306a40d6c58b0b0a07ec4ef85891a46161c69483af276e571c68c83c90eb506a61dd81fb0b16161c2c28d290dd605cc4ef85891a461ea40de81b90f4a0f3467488d505761c3c0d482d303e206b20d4c1af03520d5462d41a98c961b2c0d481af1f4a07bc0f9833d0f2629cc6478d350ef225344ab887711260cac1bf829305f20bf41798c2a879b0eec0fd858b0b0e161469486eb02e60f321e7c2bf066d0f362c5858503f6277c2c38d2919d2235477882bb0b7e406c77642bb8eb62e3c29941fb85761ecc1e6968703f60f3c3da9474832b065419b8ace879b16241e6858513ce07ec1e782bb0f6a0eec67f8419083e35442448cd50162504a20fc7ed0fce1bda20cc5890b0a0f344f381fb079e0aec20c94b10842172c33f8d510fce0aec1e685890b0a33fc20c81fb0f620eec20f81f102e6571408a84e5035606a413588d4883f0f3c1dd82bb079a16242c28cff0832279c0fd94b10842172c33f8d511aaa1fd464e8b0d0abe0d141688ea8883316241e6858513ce07ec1e782bb0f6a1ec41dd84eb09c2128421085cb083237c466a441985761ed42b243cd83f60aec3fb87e90fe61fbc1e783bb0b120f3420c841f1a0231f4682846f092b158c37b446f87761b2c3d481b90f4a1624bee95c314ca2bbc18583450d264ac4b91441f83f60aec3f487f30f620eec20f85632962169421081c30cca14c427288d4883f0aec3f487ef083d10661e681fb05761fa43f987ef079e0eec2c48d571ab6340c32781ff0b4a158cac78f1c879b07ec15d87e90fde0f3c3d983bb17e21bda171c3450a0d07ee1e782bb0f660eec2c384190e2a0b8c1e687f30982125443681fb08de18acbfc44c185760f343f484190e2a107e1e786f7077507ee3fb82f90f6607ec4368a59061631ba1e6c2e305f2161c2c485851a920f342608c37259e5d1496343cd8b0a161c15d841905c6107c66b85891a921c543d983bb0a4e2a24a369351079a139439690ad2ff1149e2c28587061a2eb2273c1fd070113062c2858705761064171841f19ae0bfc2938ca4883f161c2c2858910da3522171c2bb0b0e16242c2841f1a920b8c4368cd685c7107c15d85870b0a13041718d610fce1a4c6ae42e38832139c4a38893127a21bc20f82bb0f62161c0dc81bf0b0a149c65282e32e45149e15d85870b0a1fd447a44c18832139c20f82bb07761b2c3d48587037e1e942c288f50fce1fd46b084c11949139e1dd86cb0f5a1e9439344c18f6224f449f886f12521de4171c33d068a0d045898c6124f25aa414982e3186d107e24a82bb0fe6161c20f84c110da3362260c2bb0fd21fcc20c8715079e1ecc1dd83db0dee11bc95c97f9079a188a237c4e509d62f7c287441f8576106438a886d0fe6387c20f862308dd10661e782bb09821fdc273841889830aec26087b50b0e16146af87ed2f823332273c2f909821ecc2c387ef195207ec5458307176107ee09581fb2fba055c9c4935088330aec20c84c18b0e16242c28d490fde353220cc41905760eec2c385851abe1cd473f44198576161c3f787f31ac621b420c8cda88db11b418582ff146511b65268305181d0f3e15d84c10fee1fa43f987ef08da0eec35e87b30d961ea42c381b90f4a16241e78d4f1936353427397dd0a6e149c28382f905fe508c61745278b0e162419e834506822c2c93c8c5c8a0f1deca1f972289cf16242c38d4b1a9a326c6a783bb0d961eb40dc87a509ce11bc3008725128e224c4a7834506822c2ca9b8c5c88df1a5478b43cf857613043f487f30fde11b41dd86bb0b821ed43d983cf0786143c96393510c4607142d2853708de141c1d697f88a0f0eec36587ad0f52161c3d28cdb19b2337460d8a59060a1c9c78b893f0d1a5d2a260c58508da161c15d87b507761aec2c48d490b8a02c445d930f0f665adc287446d87761aec15d87b50f621284236846f1afa130415d87b107761aec2368531039a1ecc2c485850a1e33fa260c2bb0f620eec35d846d091f14c40e185a488df1bb41dd446d87761bb415d83bb0f161ea40dc87a50b121614236846f0b02123c6aa8d3b0d961fb43fa8d53193a54dcbc48e5d12ae224cb91830b05fe2a04aea8c30894311c425088ba891f16242c28d511aaa171467f8665098111be15d87b511e60aec1dd878b0fe61fbc2d087f708da1aec2e487b90f6a1ec42c184a11176149c21181df25161714332856707761b2c3d48587037a06e40df87a50b1211bc5428f1d0d262a0c64f8d01161e35641a2830b283511be2c48d411a7e34f464b8cf1160629ec327834506163ac41638e8a88db0aec1dd86bb0b921ed43d887b3079e128445d842329f90f3ebec847685770eec15d93ed091e11b423786bb0d6e141cbf583c3079e32f428743cf8776161c2c185851a86335c27586e5079e5fe43008b928a0f0eec23786bb091e160c1e7846b114d11be247846f0a56160c283452b87360e641cb966e8a0f569c28394410eb6172c21088bb03b634e43e6446f88da123c9f682bb0776161c2c1858513d2350c27084eb114e0f0c1e68cd72ff2569c2e5846f0f761f1c383977d256a2e3cbfd446f8a1e07540eb88bb0c861f32236c48f27da0eec2c385830b0a11b4237852b07860f342358cd7079e2e3c649452b891e0eec29586bb114d14ae2c393ed0b0a) (ReplayFast.packedGroup 6 0x7ec214931f0c7607ba0dec1fb0776162c2c3879119ce12ac98f81ee835b1e8c0ac419582b260040d4815d03f60eec3d4858b037a06e43d28589032a1ae435d81ad19162bec0df8563091d06b61dd86b702b22fc40d641bf9a4e345c365855d1c6a0d1453796eb1a4a575428382ff184d06b61dd86b70d761ae42e28159035205740fd86cb0f52162c0de81b90f4a29c42879351039a07142d585350a62159c80d959703de06b457541a98fd213a20cac3bb02b206a40ca41ad98f233bc5308e3519c506a60ff8158832b4ab42d281010f1612520acc1fb0b16161c2c485851a52348c4ef81ad03e60f2c6e5858b0b0a07ec1dd81a903e6162469181ad079206541fc8aff079639840ac81bf14e604ac0fc850f0d6e1c1c37b936d191e277c2c38d290eb614d42988b8f1fc63c741ab879519d2112462d833f1d2507e62c485850b1607ec69183bb035207cc0d683c9032a2bfc1e58e6102b206fc539812b13be160c35d850503f21bdc97982cd02aa07249c741f98b1216142c581fb1a460eec0d481f3035a0f240ca8aff079639840ac81bf14e604ac39b92f2837f162c2c28d1b15fe277c2c38d290d961ea40de81b90f4a06fc39b81f90d76172c1aa86f11a6907e62c485850b16348c9638c2b057639fa0acc58b0b0e161469489df0eb6162469187a903721e940ac8a730dda0b4a0acc4a913be1b2c09593510e0e34cc19585310a6e13bc2b4815502b234d40fc82f905c6323a195c17b020e4d2a169c5850b16277c2e585891a46161c69484a9258e30ac300875b0d961ea43d282bb05a634cca7f893d127e21bc49496190526372c4ef875b0a6a14c47f185370ad20cec69a8c5b06861dea169c4a90b061c1c39b94cb1ae2073495f863f0a6906561dd832b0de60cac1dd86e70b1616140fd8d1b03e61624691832b0e0e06b41e481a915fe277c2c38d2907761b2c3d48583037a06e43d285cb032a29cc07b82d31ade38341aa8d3526661d4431b8d310d1a383a1aacc89067a0d0c62d82571d350b4e5398d1b15fe1b2c37882cd1a6a1d0c64487f1068a323a0cac58b0b0a07ec68d81f30b12348c19587070b0e34a44ef81ad07921d6c1e581a915fe0eec36587a9037a06e43d2835501e20d7c6e586f1063a0b041698d35262a06521afc0f11a362bfc4ef86cb029e372c3a186f105820b4c3f881951a690d560f9832b00be37da195c1ad0b1216142c581fb1a4607cc1e589df0b0e34a46e5832a837f162c2c28d1b1a66162469186cb0f5a06e40df87a501ee5aac17c82bb1c0230ac16092ce8657162c2c281fb0656346c2c38d2913be162469181ad03e60f243ad83cb03522bfc1dd93b706be1aec25b85cb003e1024674842706aa14cc53981172b1e0ef21afc3bb03f6162c2c385851a52162469189df035a07cc1e4875b06564edc0d485310a6a33a42c087910f160d7c03c81ef83de36ec767435f8b1616140fd8ce92dbe1a741d88d3086ab017c0f9432b83f6162c2c385851a52277c2c48d23035a07cc1e4875b07960eec254835508120cac02f8a7286ab13ac6e58530865716242c2858b03f6348c0f985871a5206b41e589df1b9616242c2858b03f6348c0f985871a5234cc1af94cb0f861eccb3a84a9258e30ac15d89df035a0f243ad81a915fe0eec29885350ad22e3c7f18ce91a6a1a7419582c71a623a6c454835518b50d7e2c2858b03f6162469181f30b0e34a425492c718560aec4ef81ad07921d6c1e581a915fe0eec36587a90f4a073409785310a6a14dc275856919d24aac69a832b2fee07bc3bb895310e25864149833b0dda0b1c62d8b8f06ab0d0c758432b83f639ac224844b1d1656446d641f38b0a162c0fd8cc7075e07ca0d6c58b0b0a07ec0d68d45198d06b62c281fb0b16162469183bb035a1aec35b850a835b16140fd858b13be162469185871a5256942c281fb0b1606a457f89df0b12348c2c38d29077610040d6832b025651b4bd687b30f863464312865d0ded0cae0fd858b0b0e161469489df03522bfc20081ad0eb6100c02685891a4652f46158601077629cc15d832b0e0e234c699432b8b161614539860115fe162469185871a52160c2888a6d038a07540eb8d1b01ee35ec6998737257e5a5c6f242bb86022e520d6c58b0b0a162469194bd185618042c38d290e1e4ea430f8a6d14e634cc68d80f717e506a62c485850b1607ec69181ad03e6331c0d485c107920d520d4c2bb035a162c2c281fb0b0e34a40d48ce90ada34d429b817313be162469183bb0d961ea43d2875b0b961aec35b8e05258e4d44287901b255630ac53981c503de4d3c3bb8f1d18b6255c33288930656323c1af945c865706e43d282fd06820dfa15dc58503f6162c0d681f3198e161c69481a90ada15ac1dd85c50dee4d6c647835505760cac20443558b1616140fd83bb0b0e34a40d4856d0ad61bdc9ad8c8f035a07cc663840106571884698828b17290aee026858b0b0a07ec1dd85871a5206a42b6856b0b8a1bdc9ad8c8f035a07cc6638ce91a6a14dc2c48d230d961ea40dc81bf0f4a0f2c15d84490eee254c418805f14e62e5418381488577162c2c281fb0776161c69481a90ada15ac2e286f726b6323c0d681f3198e35d42c585870b0a34a40b989df0b12348c0f8805f14e62e541838e6b059a0b1caf58097017a4c720f9c1fb19a6))) (q (q (ReplayFast.packedGroup 6 0x76c0e481d1059227c473e4169806a3c6c1348dc2806b00d47908169057e396a0b4c0351e4205a4719836910ae21a41688ea1064202240eb81db0392074416a82cb1bfe39f406982db05310da60b48e33006a3c8410b82d11d41085e3198089042b0c846cf4169806a3c840e481d102d2085c10a825d05aa069a10bc02904ba370a10ac0351e420b540b48ea106f20dd4ac18ee71bfe034c12e843d0c62370c034818b0126205c40d881f11464b0c492841d01fe368caa78515098e1d8c2bf8f0c82d300d41688f20806b00d42678f032ab6396c26d8dff09aa3c34365864b0112075c3e081db0f7207240e882cf0f323a840b48dc304ba068c71982c9064239f416d8ac282d300d426d8dff099e3c0c1678ea10ee2556c72d85d508ae05a477395851c660eec428954282d300d426d8dff059e3a8401484570ee201a46d18923103a023a01ac5d5071a0dd41bc80351c66560c7738631087a09746e1802912be01a444b88a1113a228c4158927083a378c22f81691bfe23443188089040635dc1b482131cb6556c78186af01aa128c5158519093e211c36e80fd0df654a43b585e52afd084e06582030d62034c42387f9042e3caa0b4c089040635dc1b482bd1cb61ac442385eb0bc217a42f28ed71e2a39846cb80310022036c0b486dd0dbe1f443b2876f287a243201ac03509c63c0c47a8212806b18cc2ea8d7701120da46ff893d12be00d410a8e5a927b37fc31985d5073a35dc04483691b22396c01a88f5259900d606986b100560e341018897114222740658847105600d44938f2b053a179448180fd0dba1b7c0b1832903c6582a47ac4491df5138e07188f508ae10f42298dc31dce3c3428f84e32ac6171426148f58baa23d404442138baa022410988f5927a0eac138929d253e246c47a493d9136247c47ac63325c60b3c7504213842a396c06d84990d6218cc36585d5073a0e34044820306f20dcc6ff84f900564b3444b88a1113a032c423882b124e5f9c2f085e9120603f46c386dd1456084c16d81e30e2a4b4cb3642158c6617541ce838d0112080c15e955b1b2237fc781802900ce257c06a86af112e1fe494f8847042a576246ac5c10c5121b680b83dd201d14be2c894628a1310343a6816b286a21b447681b7118e119a0bbc177096214ba23ac50907b1066e03c819b08e9234e1a795cc919726e44c5830913c122e631884370cb120fe1b7811f107d22a624594f0814f029c5468a6708fe29ca053ca75014d07360e68336914f14ec206886c90e71c3415182f690db1674a3c851c90771fc418d83828ffb1fd41c147ef8eb25a6a3c9c7932a1a29f23d6c1fd2a1d1ea63e997548f4b1fd4afb4793a9ba28741438a0a8eff26dc00f477b98ca56dc8ea477981b65f9a39acfdb1fbe10cc7ee472d8e5a112c22b924e8e5b485422892008e4b1c947fb8ffb08663fe2392c72522fa10e48bd472588965a62376c6ed16c22f2c1438c828ddb267cbd28b888d7b5a1c28781df01c6547a09bc3e9089604da046c09d03ea521404645058baa17442eb926e811b02740fa92ad0f660234b439501007e51bc080c9d9003d02360fa92ad0f6a570c2b89487020215cc282808d276e124435e84008dd74914225902e8d7b521caab866508ea16fc6e944918b421992157c5d10bae499a09bd57d0121023628283db03ea4ab43dc95c30ae2521cc00817f0b1a165409b83fd07f61af4157924724ca483c2e8808d206202f40d1965f079a584467b408d80520e9c4508899103e2334046849100c601a422f842b24710abe282805f02ba07d408081370d7a29ac1fd83fd00ba0f6c2ca976d013a0abc8cb917f234e3ff434680290da35f3c24b42af872e07d495687b302ba040418f86d103aa02bc88482f705660abc23746d183ea031a366d17f2342134483646bd87f61af4923920f0896027481846bd813a19fe99084510892403a33dc3092c4119765498623860e32ca09bc1f5255a570c08094870ae214142c6805f00ba37142b2939128de02743dc87b306c257acbb789d905920af409b81de8b8f171c9ac922b088a408a2e3d247206210e491c45a18b7e189215dc2bb23d915b68e291cf08c2472a2b2c5c30c49141604e85048a57547c0634527aa3e576c4ec45118b8e1992282c1f5018e576c056836100c2043caf5416fa51605bc0ef44e9a58e4a1a272c3d307ae11d42df842e898352f4884946689570ddc096963509431c24179449585420bba247c5f107f218a2237d46f034d086e3fe821a842308443fc446d81120dd41bb8a9b04162afa213c20b18111066013818b01250f461a18c3e879b429c90784d124b10f2e3379438877b4ddc3cc43bb8c6619621d8caed19f6155c67a435f8b7216dc1af86130d9a1b3c7dc435f8b72245c48a889f123e0e8c368865086ab178416d82370c2e244442480cb043a002c14d432b840a019c3fc42e389165f8a169c7d50efd0aee91384cf243d07ee06a84d303f31abc25241f382ee03ba0f7c55703ce21ca0dfd517028d06f637285ca83734e6435241adaede4da20cac5f107a105660ac83bb2aba06b20acc15903f60eec3d4858b0b0e06e43d28589032a34840d681bd1a5e07fc95681010b561ecc69681ef03f60eec2c5858719ce565c0df84aa83df14dc0ae8c8d0d96535427092c715fa4d4423682e2837f) (ReplayFast.packedGroup 6 0x48e2139c433087a491a10cc28d04e505062239762819f2dac17f8b4680c705745d9400d801a1c7c03180d106fa08f4400803f02820b5415f89e708ea418c067903e8283003438f806301a208f419285d110020ff41ed90a92cc20af48b4814124d2279c87c85e10c2a2444424821904be44e20a0c5d1089203ec1d3802920660a6c30a8915123e4b740a0429b8b6a16dc452814184ba44e207dc89911361ffc48f95470c29034606690a9059e4782066c2d505a241ca031c00d00c61c7c06682bf056e4782066c325005603c438f823d0ba220041fe83db019a45a416b966101a6034499c826724d103461ed88971132032c3ff86150b6e178414d90f905b24a1a066c02b047a17441ed82d1228a473c4f390cf0bc2185448889171092227c10c9339222a097c8ef4063801a08f4192880107f60f6c38a803f072e0cf41be8063003e27bc06680f10e3e174415f80ed24b61344529830501f5033e16d86b680fb174409b4063864a00ac006871f047a174440083db007e0e5c031801900fa0e9c44b88a111324a7c40f87ff083218542da85e1019e5fdc03b80d102820afc89c90f9128609bc884414193ce42ec85b83210499033e81980cf1fc101f61be800d0e3e08f4192880107f6050433f828d04e6020c03e80810e32111c225902d206240cc7f48791057e555c1998ff30ffa3ab238cc00d047a0ff4b309129057e0ccc8ad89e7064243a413e827116490a36219843f204509ce915844b2039050600c85d107b600fc1cb97f700ee05042f086151232216c4318273051a4492139c4331c1244a20a0c0d1086610f409ec269248d034691d90e7019f0afc4f3400d864a20041fd83fd07b600fc1cb89f1248a0afc15b82bd24ce4774852871d0bae1c641be802b09b60ea444b88a1253e228c415881f001a0c140a0813d01f6007c06880cf0dd610ccbfb9236819f018c1fe803f072e106481797f7019e48da068c18301a203fa07dc0ed054213e460587fd1859033e7898f1700c601dc1399134801b00ac1d4889711464a7c7898f1714a603ec00680cd019e03440c4818b003e40bc03c8077246e44d421982738c6a106c126824b0cde09ca4f8c3fd22ca0c941fe83db13e2287451985d70d62429401584db01a64eec1d4830524b928ce93382d123b9287616791dc93e30ff4400833d06fa27c411789e721e927c638a89ef87fa017c2738b6d13de1a8413496b693df25444f382ee8f271e4c52447f58f661f0c35246b7867a1ada192c3fb07fa48341fd87f522fd09ce192824b04e64cf24f4c3211b4209323fac80107f600fc11e871f24220afc168914923760df44f390db05b611d435bcb3b2fca0e0c1c093670f621fd40e18ac5066e300c1a18c3a88eb0e5c17782f103aa4a3c3e185f90d6e11d42e58425884a22ea4f3c3970bfa4a1c884895704a2094c94789e1ac5a172a4cfc02900ce023c40b881f253e228412585af074d255e884928727c24b3c9d8480187f60ff44ab899f1001277e9b094a4900358441ed8687248a47f4b30860905aa0afc168909522b6473c06982692046062c40092430f22277c21f95572455277e01583a71142207caa2825f22512006015845509ae20041d3499f87fa0fec4ab96110e2a1a54906899f04ce017c2738a6a933f09a43754957a32e1a548d3495582424ba4a94494f8cee5c4249fd26524ce1dc48ee493d815e0a0a47ac0b12b3d22fe383850e90bf1234b2188fd11621234a7148538c165b6a428c1290cb50d56358835481f74f1c07d45e98e264f02292c3c311e5146612992bc89d313a49d8428f90a6217c14744e3885e11b4716449f8c861494217446d9c564f84215445d84564dbc02087a087ef09c410d436988a2456a10bccfb1a222be42c085512485084632c88512691075e0b18343032d05a62a594aa81270e7c2a693d711fa23ec45888bf08ba0fda01ac0931cb600d415e8dfe806b05a475080351e1a024c72d955b1e061f043dc81c903a203c40c784cd03560afc790879b09ee2c2201ac2110126396c01a8ec103ae076c3dc81c903a20ddc3e3837309da138a108c0352aba3b02049c0351d82024c2768089039207440eb81db01260b2473e82db0f8e1ee416a873f1e4205a475087c106ee0dcc786879b0ee630f460b83091699024e0b48ea10112080c3e083750f7207240e8837706f237fc06982171e1a06ac0c783691c66560c12f825d1dce3c6c3ce8dc3072201a43ba802701262b1c55e8211102d0da6044837506f2127a10bcdff01a600d476081691d4202241b4825d2aba4edc7198f21098e137c19086b11e060a74435886711b221546d582170a2a3c6cab38e091dcd0da66ff81691d4207240e88dc3034e062c1b481691d4202241ba837908da097c719849f864209c4559446d9e423a8404487c10f720ddc1bc8f1b0f321dc45588ac704162af21b4cdff02d23a846e1818b039207440d3808903ae0dd40ed837706e60b2c73e815705b627bc56083071671024e03481910886024a0b4c1d703b61ee40e481d106ee1f1c1b982d1059e0b0c24f4035806a3c6c13385191cb60da46ff8169010e00d478d825f1c660dd40e481d106f23a840d3818b064211b4559451986d2075c0ed87b9039207441bb87c706e60afc271c2b1093f39f40ab873f12a10da601a8f1b04be38cc1678ea103ae)) (q (ReplayFast.packedGroup 6 0x185448b889f14da40c4bfb807714e25c049504a71886648e2536c44b0e6b00a41d347198e320fec907472d807e0e5cbfa47198e5a0d7c03e868f0b9a0f6c38c85e10c2a245448f83fb007e0e5c00f91fd010637ec8f9472d80fa0d7c34787190b9a0f6c2f0861512224a7c424871d07f6446a38ec2710c6647bc004824a8e330fec86d435f87f60ff438e872d0e6a1c6403c80770d4258441af924f24025774917843d17c90d7e350807900ee43d4932913504e20d7c5f24735807e30a238cc29b0d421c62396c3972a3d1c761cb93b504fa00fc1cb8251003d1c6606381fd0dd9125e1fe961085371cb481b872d0536409a1afc4490e390a6e3968449202501f603e83fb07fa0f6c295835f092e1c6490a90fd045e0a6c16482cb05860ac4858926f23ce45ac0158dbe8e330fec03e83fd06be125c29583db241a1c6439a8a7114da4944165919a94db112434983a3112e228444d80cb1056207c48f8a6d05920b2c15890b323d245b401580d301fe195432b83430b720a72538c22f21e929b634991b122ee0b5483792dd14c2443c12e90008e6b0b0c16890ff045e46c238cc3fd07f601f4295835f241a125c1ed8735001a1c6411790eb08921a4c1d1889d1136249c48f86dd104e1ac486982b721791c668cd92810e320e8c44e889b124e247c36e88270d6245dc15b91408e6b0b2416182b10e6a1a4c22483a31136247c41397a28e6b474c84c915d0ee200ac35893bf0dbd125e24b85d50ba61cd224bd21521fa141411782cb05350d7e03e83fb04660d7c2e685d121bd0d7e03e823314e20d7c11e83fd07f614ac1ed8a6d0e6a125c01583a91142226c40f891f14e629d487790d50892298496e8fe504ba42e253ac07d047a08cc1ed83fd07f614ac1af8a7114da29cc39a849700560ea444d891f11321ffc165800d0e32551c3094a73a18e0b2c8804a718d2a1a3c8764a6d84665e8c86d90e921ee1dc422489f19f42195a1afc233047a01f41fd83fd07b60b0c16882cf001a58fc861903b13e2432486392810e320d7cbb34a618316024238ec43723e914ae38e899f0a564eac87a82c9047a43124cfc71d10b243749d582c92c7d2166119920c8e3b1c7439ac735045e08cc8c182cb242d1cd686e90e1059658fa38ec52b21ea43e411e82cb2189125e24b823d0e3a432416490468e3b0b54165903a8a5708bc11986ea80fb0fec1fe83db0a56091c12f826704d201f41178233241a1bae375871d24ce0b2c8d3471d89b64292375c2c9234d01f603e90f4892f410c16a90fe80fb08f403e963f1fb2125c85a85d100520e9ca4d871c80fb0b2416593ab26e24e2c7f2807d21c1091e12f826704d2091a295c3fb07fa097c13382690a56091e123823321d114ae01f825f10b209a413383fb07fa1bac119852b133e29844a786a50fda29b4164823304d2099c1fd873514df08cc7f04a6d847a0fec1fe800d2c7e125c642828517cd2986134803f07f6099c12f88590dd608cc4cf8a6121b529960c58321159129861198fe108961bb24cfc4e705923f8439ad0db273600a403e452b807e097c42c86eb0d2a08cc134826707f6267c32f863b0e6a1bb467b852b095a043427382cb09f11cd639a844b0872435a4cfc26904be00fc25a452b872e07f4295435b86320d6a25ad6b72bb612d242cc39704fe4f8413e85190f865c4425c93b4848f480481390eb23a644ac117919b05920b2c158909924a245740c5824710b2240a375c26904be0fec1fe83db241a43d481791350dd609c44cf4a5997de2f3c1438c98949b0574af693ed063e1ecc17b4a1f8b0215f428f84f8943b539c2c049e1964215f238ec0292b0d1c2e2eb93ba8a33171428c449793c208cc861844b1fb1003602f800c86b70d64a93432584d23ff209bc35b26cd003624b800d064a00fc3858137013202f405f826504ba139c38e86ed1003465c22491a8826f1c2c006832510020fecb4983fd07b6287412d9197234e3ff48ba91a90ba200a409b9339031603ec8368233057a279c8624a1d87f65a4c1ed826d056e279c7fe8a17a21a216e524899e8e17125c006832504d21c2a38ec39727d209f4b9489568e170fec12f82670e16139c31b863b27d21c94376470b84be099c42d84e7279a1c743764497892e003419283fb07fa00fc02686a10f4a2874134825f22125adcaed865f0cc612d44a786a50f625d3c524870a93db02c4055842c8e170ecc1cb89ed2ede02c405589f71c5e1c2c3928a1a93db59ec32580c726d207843858a17143e27b45128e9129151c2e4aa91971ffa112c5f044b5872e0f241e185cb0e1612e4287951f003e12d475d808494934b5c86244b9872e0f2409784b880e701cc45d4a1d807e0e5c33c8a1d0032529250ec3fd0cf21a943d986a1007e0e5ca83928704be09fa4f8c5d70ba246c24f7c6b1053912e628784b90b9527868cd844b2001216eb5b83970bfa2784943471da32e112c7fe46d18fce1a9224bd4870b2a0034192880107f60ff41ed9197234e174424b8ffd0052112c3684497a34e17448cb859510b6125c46688990746216c263871d234a570c26b92832e3641b242dd197086611248c891a90c764c3c0d495568e3b469c2e891970b2a125c4668899074e00ac83682d52b3646ac26791a08e330a6c22486b7a33608cc861429ba35e08cc863428d8892) (q (ReplayFast.packedGroup 6 0x19dcadf944303e22d9cb648aa68847521c25c92b300be276403e83fd07662ed45098bbd17162cd40f587d50aa62b0c5cc83c3016223d455f80c70106108c0f8857d2dfd2b0e054866f2ccd2afe5da87d5142607ac01f804d072e2ea44a7812127ae1a94a2188fd0f6620c4a7782f92a0e2542544c01900e5276613480fa812b12e407d8a89012a4f3413193d4812b2a240fe805f02ba0dec25c807d007e01341d98397157e139c99f838705f21ecc04a8bb5176e283c561942b0132027474781e313b225549488ba49587283c5da82f9009a0ecc1cb96b7018e547c4ec976f1d1d27660f18955174a143c48b84ad168e596c5ce4095951207f455f933f00be0dcc25c807d01f60ecc1cb8095177a2cd4509866d03d609a4aed96b7018e56fc04f8b99090a572429b855729222aba04aca8903fa2afc99f805f06e612e403e80fb012a285413489fd07660e5caed96b7018e56fc50484852862230447c94512ede27aa04aca8903fa2afc1c387b70f66139c17c84b900fa00fc02683b3072e07ac4aa80951586576cb5b80c7013e07f41b995bf03d64cfc27383b3072e547c1888b23169a2d044ec866d090a57242ab8a98958707f41b980bd0132007c073831129fa2d1255fc359151312e45448a9b81f6097c9e64a898d0e12e403e804d076659fc02f97831536003417c8a8912aa1cd415885e8953712e403e805f2cfe2a2e18f800c951307ac0f1819f011a5a92542c3970bf20bd4b9c943295030bc417a82ab2d6d0f261e487132d0922265dd8b6d11122ab2526c57b188e5e7c58b8b06897300fc07d83972212298452684b9003e52941288683096a4ec225cc0fb221212e453fc25f27d112e688480fb14c21f0c34184b8949b4a1c884803f072e50ac0968a4c812f51bc0f881df018e025c9474a7d98ca47448dc8455200929d6384952294e31f943a14a618c6e18f49f44a4d807e17f49988019015e0de405f94b301ce138c95484e893cf5bc44ef8ad1068a319a4efc33f19c11b8ea5b96df0dc51d9e2c28a111692047c1b782f90fb61bf40a4962f29b220b44188bbb121223f43b3859a88eb04bc2c880e708ea4ab248bc5e901da4b1a488ca1105f22ee44aa82a10bd22e9a031c1e903d6018c5b6472d887a463a371d2ab04fd01ce01f8397003e5fdc03946bbab060d3c93a44c38d76130a311c7072e09109605a8424892f1b8c2e5435fabea499210ec10502ad03ee1fe86a1072e087424b80fb09ce57dc3d987f129ba442403e835f0e5a2ee4599801928662d24182825b149103ee24b805f043a0ff435080fb0e5a01f40068a9313ce0afc3a044758f66143a07dc497043a0ff4350803f072e003407d8bb900fa442494389e705420a8c4ef40fb87fa1a8410e84970c460fec01f804d0e8257b4a3982bf13ce11d403e8b4916da2ecc5cf811f0fc650dc8bf91a9234e1124bb680fa8c47017c1fe803f001a188c3a082bf13ce11d403e961e8c47188c5dc48658e1250ca30ad4b72555087610e86150bfa1a9c4888865122b0b0c13648658c2a32d410e928705da00fc1cb8253294a219425cc4b92761219610e803f0c2a32d41cb94a5264a17f435389112bb6094c95489150b9612ec4324915859203ba488c03f0bfa4cc40578379072e02fc03a81df003e03ac274825d27c12226963849903d25b04a978b9f112213eca4f88890a6e528c5d7471da4ee5c3a30ac21d015e00fc1af8283254e1f0c33e84b92e21087616583fd0d420fec01f83b3072e0134884807d06be006416482b10586017c30a97830e3a1cd4413831f251e546c17b821d07b1209e17c83152bda5e040cf811f03d61c04ab881488e6b2e9c597828916cd1c7635082f9025e17a4526831f033e1c1cab486a12c2206b45b68bbb2c9e5a9230ac2f907fa1a841fd83b3009a057418d831129b258445d98bbb17721cb45a481eb0dfa3a144aa8b9f174e12b427c4355970e281c5c58b7f167e400c5c4421d8f661eec3cc87c300be4fb405897b1267622ecb52819f2f06287c10e4297abb65b9210ec4fb2b662cb207dc35f00fa0fec1ed80fb043a038407190db241e48148a485e107261ad430a8911122a32ac48f911b04b646ec41382d5242108761ed920f21b641fc2f086151222245c94f8849103a1c7488d821d23760b0c8bf82d1242249c438f80ed06aa452210eca6104ba403a07dc0fb052e087430cd0a709b649a210ec35f07f603ec14b83cd01da01f41ed82cb001a186448889171092227c1d380010056411483390710bc20b6c10e429786be038c16a976881f70f6c03e80fb06be0fec14b86151222245c94f8849113e0e9c01587350e3a29c40718a7505aa29ee81584cf206529d60718a7504ba0b5489c4a75899e09748984a7187b60e9c0158fd504ba414a39aca7114e90a5e1ed807d0b6a1cd414b86188e6b0fec1af85e114e20f6c39a83a7005629d681f82d521f129c626793ab01c643c239ac5e10b6a226c48f86510da61cd487c40fb80520e9c44c87ff0c2a178407d90f68e5b017c5084719801a2ee21afca710e321cb4224835f0d1e0ff4350807d171129ce2fc870707b11cd6165800c8e5b43a41af8a710d1e1c642e8807d07b6178430a8911122e4a7c424889f0e3a0fec1ed91290e5a408c33f873494e3491c87b835f0d2a0e5c01f801f0e32174403e83db0bc2) (ReplayFast.packedGroup 6 0x50c446088f92ce62d820b7c2b3001a05bc16981012f790fce01f839703350b4e0b7800d007e0e5c169819bae4e066ca158397251602c40fb803f27da1ed43dc847512c61392169c37b0dda00340b781f7007e0e5c75c83d50b7e06d61d792ad0f721fa433281b5018e11d4a1541b5817a27b4805416f86f606d40b786ed05660034169416f836a0acc006816f05a704043524179868254c20b7c37b033e00d41d9804d00c60dec0068b29090e0b4c1e481ed0fc622cc305859f11f223045999431172e02c447e88b107e623ec98b88e711c207dc6e4803f072e05bc0bc929b03be1cd408c964482f30dec0af8dcb28de05e458a8baf08465a920b7c37b03ee05bc00f928b0d0a5a940ef8b15175e057c0ba842396b24e0c3a6843f0a390f26b3f8bb885a71f8c0f6828b050a2fec15cc611116506d600687b30f6a1ee40da8099057202f445d81f71b920e5c039868501ce4c3c2df93512ac10ae600680bd03ee372401f83970791085e29d85550a9a2c120dac1b5001a1ecc0fb803f072e031c05880ab1d720f5400f85bf06f607dc06380b101f602acb5b850f096e12b421883ad18e61bb20dac423007e00340fb910905660b4c06380b107aa16fc75c83972a3e5adcaed87e70f621ecc4f683af2852278421282f90a1e12b425a81b5042e12e41cf899f0572311a25ccbdd050a2de210bcb17188d06d60da84b91986085a25cc54f2c9e490c575848115c912d652681b515da593c67d442583ee0acc16980c7001a02c475c95db2d6e1ee43d98dc90d7a055a211c1f705660b4c06383970a4d0b4e350800d017a1ee43d981f71b9200fc1cb82d311ea0f2675c812b078701d400f80e726a10b4e05e87b9072e01e415ac6852acd0ace031800d27b909565ed8bbf26ba286a0dacbe3050a2e1a0a2c55703ce50320a0d29b0f9a05e43b040cf807e0182031c0cf0f5a018a067c00d0fda040406786a4820319dcaeb40cf8fda00346e4803f0be23984ab080b1256a23d4383806103ee399c06395670a5200d49654063801a00fc03181f700c1018e0068dc9007e018c06380b11cc229cc1ea8f9b0b7e033a07dc19f16521204b0b848d17da0a1471f40cf83b61bb44f683af201619943f295690f021f32031c0cf2bda067c0068b290dda121c04e8099017a00fc0308dc9072e50ac94580fb2ac2018c311854d14b103ee006803f00c244242f883af0a5654e452c40cf81f657b40cf800d16521bb4243809d013202f401f80611b920e5cb5280cf28564a2c2aa85f500c6558207dd5ed033e003459486ed090e027404c80bd007e01846e483970b7e5584a15928b00c6188c2a6855514b22a92067c6ed001a2ca424385951b9200fc1cb8061017e02f404c809d28564a2cb52855500c63ae4bfd930f012f00d4a5940639cce188c25b80e70af23c02006c063001a0ff404ac7ed00fb1a943e1873b0596583a031c00d01f60ff403186612ebe0e5cbe4406389722a6c031800d097201f407d83fd009a0ecc02f9783012a18dcb079639104e1cd204ac03f072e02540f8809d26d2576c0558100812b018c00684b900fa57b40cf80950faa017cbc181eb01f6192c1fe804d07660e5cb528557012e2db4593866d019e209c5b383c316c61214b7140cfabda067cb5280950aae07ac3a0935728e61b2c5b280f72ca60b4c47e9143106209540a28865023e5e0204bc4b900fa017cbc1800d007e0e5c04b82f905fa5e0438482f528ce2a14540928f084a0f6204bd5ed2c9e067a04acb3717760a245b840638f5a003625c807d007e01341d98397012a276402f95db2d6e033c5088bb900c6025c1b981fd018e56fca8f800d122e2e9c1ec895505f22a12006c4b900fa033c04a809706e62764b5b95db03fa56fc5cb93d5166619bc0ae8bb300be28440318bb9009a1d9c0064097828212e403e805f012a033c508806317720fec01f804d07660e5c5b6830b12aa2e9c2c881b5063e0ddc48885e92a3e0acc15a8097111106d60678095097201f438c4141897201f402f8095019e28440318bb913b203ec1fd803f009a0ecca6c8b6d061625545d383c30cc22e241e484b5063e4aac39240cf81f6198ca4384b913b2017c03e80fb07fa00fc02683b3084605045078bb7019e253c5d2944316d607a41858954819f1f44a438b8700be283caed83fb07fa00fc026839707862b140638ac703fa07c40678b4716d65cf45554141884612e44ec805f00fa03ec1fd83fd007e050450a8a070aa64acc4fe8a070fb65adc5098a0d129e1beca218a03275e23e446f83b3072e140ca1381b513fe2b0c4398a09078a5f7a509d2b313fa281c1d9839707862b1450480c703c22b0a0a0c4230fb612e495989d900fa0fec1d981eb14262cdc5c681410b362b0c47e8b9b11c20f0ca948baa82830504bb9844f201d284e01a89d92d6e576c25c807d072e284c29b854f0aa6155c29e8b8115422e140f8858f251a077a509c1eb13b2576c25c807d01f600fc02683b3072e166c47e883111c254a45098b8315162cfc48b951f158d2a2e08f830529dd284e1fe84b900fa2764aed96b7006a0ecc0f5859b11fa2384a948a130fb64acc02f80fb07f600fc1cb8abf158a031c0fe8a8b158f0e5c1e489170c7618f4b194ac5ad6e02aca8f8e2f2ba6245c10c944312a20c7c8bf4abf965e2b0c5c84a138786)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ac4de812109fe048c4b689a900be4a8c0788193087e1372095c3970736376409583c2836f069cb6789b9081a0e6491541a781ae520c4e3417387320e6cbdd40d98dea1e7a06bc3c901ae26dc1cc864b072a402a06bc4b5138607d406b82b32d9d035e0fa89c1136e12d44e1827d12ee035c0db89bf07320acc91689b881af1d8c0fa80d70a2a15dc4db827d12ee05cc08a80d882e707d4b3989c081b307d44e085530faa0b4c1ca839b11f624a4b4e877681af09f44bb89bf0ad626ec1cc839b1c0a1ef43d881f5138226dc2a984b513861f541698093133625941cb847113720f2406b81e103d625b406c877d2c96031435289531362013430088b12c99036613e897702e60cf408781a681af02a433785530faa16141b8838b072a0e6c2ce8ac311f223ec46089091252119c2f38777081e1aac36b884311b2035c8fd843f2041035e27e84a701ae036440344b58d0e024c4d243c984fa02744bb41f584fa25dc0fa85ab04fa25dc1e48571136e1d8c4e185110c9e26ec13e8977072a0e641cd83cd034653921e4c27d12ee0f244df89b70a8e07d43b18397073216a4a2287b513861444238864f245226e4925846124790f0e4d4811f12d90b4e1cc839b0e960b4a13ec27d07aa27040f387d5136e157c049899b07320e6c4dc96cf0b3a23e447d88c1262e24a4a30945f137e50bc4d581d7088a0f0a1eac3970732444213ec39707320e6c13e8343135650bc1ea89bf136e157c049899b081a24d447688c728c211fc25a427d936e09f425ad48713850ace1cb8399056509f61cb839904fa0f5688889b884fb024c4cd866d0fa6157c1cc839b0b164ff44df942f13561ea44a683d50d89024e15c9415012653744dc8977138e162c27289c30cd61f4c13e84b513561d2c4db855f0c9e1ea423f894d028a1b144e083d587aa57b44e244b584fa024ca0a94dd138e13944e182b9137225dc00e801700360e641cd942f096a26fa13ed415012653744e38977015e0cf41a189ab283e093c13e87bd066a0a7c5a544e5a82a024ca6e8977292a27049fa8243138e139497e93e513551396a6e949505725b3a25ad3fd0efd024ea6e8093008629fa049d483003a005c00d877f08ea26aca0a89771382079c15c89b9072a0e641cd855508fa12d44d8859911f2239ca1a89bf07e61d4c2b48535137613944e18093010e402a272d41512ee15540f3847513560ae44dc847d0b3223e44739435137e0fcc2b489bb06c6010c3a9858f06f21f9c9e290d10f9a180436592bf0df21c8c4e240938fbe52240268092896b0ae44dc847d282a25dc2aa84751356058c0f3839507320e6ca27900b1386021c33587df05c6142447d89bf262e0fcc3a985690a6a26eca44947b00be25b223ac043283d0bb6176822a884b0e541cd925f24ae132490644238b921eb437b43f58f620e1a1f9c399073639021eac39707361bf437d89a91bb226f21e4c567036d0f0e1a1953085731a0c15c42d393561d24a1789be85730e5c1cc80bb08f10ad692a920b099e498a095c397073604ac28642b38cee11c20dbc1732971050614f84a0811b1bec18595151da21c9a039c08d170d018e94394b6801b00340318dc9007e0e5c03080af1d1204ac0a080732fa90506a5b8f9b050501ce9f08683250e0504039850e836b1e343c287cc833731a42c0416f86864a120a0c37903ee077c073807f2ef504069ee86a480c7003401f806300c10236550964f171901ce2fc87132ac1018e006803f072e05bc046807300c60d6c0cd8bd280c70d6c031859500e60234080816f001a01341d98b2917aa47340a097b1156901ce0318073011a04040b7800d009a0ecc143835b16520fccbba9649239a0ae40f397b115bd018e031816f020201cc1ad81b48283079c3ef860b116501ce04680b1020205bc0fb82b300c6003401f8397018e05041eb85bf0bea01cc45d8a89024a06dc594837312c64c3a0dbc5bf03ee02c4063842f0d0a0dcc0448d81164e0f2442982711c7505060fb808d0162031c080816f05660e5c0a087b30f861f1c45d8a8903ee02c406382b52c224d1c5b64141811a04040b7800d1b9200fc1cb8141036e2ca45b684890dd906de0fb80b10845050609581f7011a02c4063800d1b9200fc1cb814106e60f0a0a0c1f7011a02c4063810102de0acc0319109001a2ca459383c910a60974aee408d820205bc1598063001a00fc02683b3072e3ae41ea85f90282547c04682d3001a3ae401f83d50bf205040ed81cf1b9204ac0fb86bd0632055a07dc48516e902361ad81f7036a03ecbba97dd011a4d4495684b7095a1fa42bf40fb965218442ca80fb2489050601f800d07aa17e47cd8eb9020205bc0318dc9009a0ecc1cb8425028211d41ad8b2901f606d4b2482b90c2206dc1fa88af118212d45ea9431192112d61439581179906d6659828717ad05062df81f7028206d4376447586b6067a212c03f001a0f542fc8eb9020205bc0318dc9009a0ecc1cb82d303ee108e1b9812b26a2039c00f8075018d05061b981f70fee4d0c2d481410f121f32169cb2916da2c9c1e48b6310a6120c4629430828304ac0fb87cd2536258c3b0814125dd04060fb82b30d420404058824784d2031a080c00d02020acc35287e70fe6510c0b7910907660b4cb3486a1075e091a169cb6b164e2dc45af8b630902) (ReplayFast.packedGroup 6 0xe2c1ca8397073600442d785b30bae1754934922524b20b5415f83cd22ce11541ee92468023007421f8397036e0044912924707ba118453689d3112e0ae43fd9449276643da008c01d087e259c034802907160e5c1cc839b04fa48741b58de313a622f445197eb112e275c9c983a7093a0edc008436b872e09f490e801d087e0b4c00b83950b860e6c1b583db2ce20ed403089d71cce18a21b5c43f00d200a4a4e83a684fb0074034843f005209f41b5949d14d90dae22f85c3072e0f6c1b589cf290e189a13ec0292581024e1ee8461012629b20dbc029072e0e6c90f9259247e0f742309339012722d46f1401d872a0e5c1cc839b04fa09a412e801d2466487c9029259247e024c898401d84fa06dc1328269072a0e5c1cc801d23e6486c8e59239247648ac2ea84cf0ee21abc1ee844925a20e8a00ec27d036e09741348395072e00749089227249249a489c80938baa09cc230869325ba4a54abc401d802e0b4c13e81b704ca09a41ca839b0566007404989371266227c48f83df04e60e8c1ed806113aa044c27c43df8566483c8fe83831171007600e83950736131c26584cf213a482c8dd82c90346045c253917e81270e5413e826905661abc049826504ba170c1cb8a2b0dba1c54314856507b61a1c1c182730746225c44d88a3123e4b7c9129247115a44da1c1d20f0ee246ea159c5d70ba6483a049c1b704fa09941348093072a0e641cd920d246e495c932893f055e499c6d184cf1ad224820dbc27d04ba024c1cc839b0d960b5415f81b7246e495c5199135214a459406a832126921ad4aa841b7857e0b2c16a826504ba09a41ca85c307360e0c2b287fd00360acca2787e70dea1a8c1ef87c30d9a5aec0db828505f6265a159c2cb070615943fe801b05660afc1cb8399082226544c5856d06820d144c08975083f05c4199441185960e0c2b287fd00360acc15f841f0f661ec419a8423050a1042211d30127c62d2c0ea82f288230e5c1cc8410883f1ff400d82b3072e0e6497686a30f7a0cd414284119342269c4cc83410ad90f7e2e4841f13ca263497683df276629244d1438385aa1bc437987330846006c066898d08224bb414289a2819b0b2c1ca839b0d9a033426e84d10706476226ec39509b903361658383019910464c6828b13c509f6049902f04fa0b2c1688ffd200e0e0c7fe8399203a0e5c80b85650ffa408c1598461119509f61cc901d072e405c049902f09fe09f438a84110aca408c1598461131513fe1cb839510da408a208c395201e0e6c53d8399203a0e5c80b87150aca0f7c81182b31ffa11844ee82c909f10f7e17c83090f4a006a13ec395201e40cc2eb839b14f640ac1ef8399203a1b74bb39329125e24dc7ea800511a2227c16782bd094a0e8c8038ff30822402c452825f1fd1024e1ca83970736180427f80932fae405c815827d1ffa140c3a090330e3e08f44c945038bbe174416a82bf1faa3fcc26880d51d6e294c44b889901961ffc77797e90ef10f7e35786b520660afc7f9427d85a6170c16582c90a0605cc9c6938514de2632049c4ff04d20974132850901260b2c1648173271a26340b9938d12d217441cb8399073608cc87390f721c643c487c903f0c6210f434785df07be1abc6dc976681271804350851113221a3cb80827d012625f2288c23d2f211426132825d04d20e645a593b304de024c28183c304fa1424886837d222909f613e91a88a1317443478943087a4a7c68545038c020b4c00b8395072e0c4c200806089ff18041c58395072e0e641cd91ed23e6481480785df04d20974132920f223646ecbb6868f09fe4ecc137809326ea0df4357917f0596484227fc3952236436c119827113224c044be44fda71a2752272d67106d70f741f4922285770e541cb839b05760f7c92b84cf24cd0c3e1b7836b061d129e19e84a689bb0e0c8dd44b5900245fa207cc47081e47cc221900e894f0df4a93801a88ab036c1d28897114623443fc841b07725502169c395072e3e8c1698395072e47b41cc91f3163611544e5846988c247f222ac39705724cbc4ce89d1050e2612207c43b08aa40721f9c7d512890f5602193e885a7103c58d839507320fcc234801b130a0f54145828513a226749f293f5015e26b412e96f512f2272419f82d3239511a658d83f307aa139a207c395072e3e8a1c1c33d06fa006c3f88382839b0a7c17882ef0f7607321f9c39507360b4416784f902e627321eac2c9059605cc9c689cc87931754a2a43c3a3220df48e542d3887e0b4c1be8ffc85a75c4c80342ad872a0e641cd91f3099e48ca13ec37d23bd08b63dd87b10e7d07d63f296ae836f0be43d2897e834f17acbab4173872a0e6c095d09d242242a4268925a81af1eec3cc401b8036069c4e080d7138e0e541cb8399222226e424089b7025625dca0289bf081a48b48f88575073e26ea095c9b7034e270400d8397073244444dc84810126266c054866f0b0a035c4e383710b92007400b83950b860e6c0f385550b3223e4460846928c20ed44df89bd285e0fcc2b481731bb20ab44dd815f045a26a41cf880721b20b7c8a3401b803a005c00d89b107aa1dfc0d389c10b0a035c4e3809313360dc41cd89b92d9e19bc05481b7137e4a241f9856902e625dc29b89bb02be070c0f3859911fa23e447d88dd1182201c98b846908ce)) (q (ReplayFast.packedGroup 6 0x10d477544599d9211622a0c031006655aa0d5c365035510d621a8efe88b3163c2c9931f1e3e11646e344fd8b1a163c27e8b0715e6150458944fd8b1a163caa984fd19e92496058940f08ed20be3f3882e922f237439f491195962b52476c8012ebd0f3e16883ce91bf154c9f948dd8dce172a1c1c7e70cc60e0a465c2f90f4a2542463d1092979231635885d30ee218cc36f892f253e032c4f444a381aa134425148c38bae1354229876f25a2252a45ec7070e7d1dfe2a5877e8d0b047c09086849177230c00e48b58d6a0552023c0471f2522ce30f85ca915f05f43af834f272d0d763f586f506ba1e6a456c0b9003d095e12b85ca914b12a4a6585692d61002e00595228eff05949ed94c72c55002ebd986ef0e721dfcabd40018002002c07e428f851e5762252c0d5094922267de920f07d6491a025c5f30be2012c00f486d8ea61e622aec55d1a212196337973a90a72ad45608ad907962b6a36ec5d70dba5d9c49b84891b29213e3e187b50e791a1642781a6893717cc39992bf2f9a19142e5408d89360232008c0110d091aee00886ba892f004424b4845802252ea28cc0110a3106f600881bc90870044bfb43bd80220ef23adc0110eb515860088560907b00446e5446f802211ba0dcc0110371209e008977a90370044bb7480180225ed23fec0112e311fde00897c88fe70044a1947f180225f6a3d7c0112fbd1ea6008901e8f1b0044b7742ab80220aaa3c4c0112b4d1e1600891ea8eff0044aef477d802254723bbc01129491d9e008951e8ebb0044a83474f802250ea083c011020d1cd600893608e4f0044a1541038022040a391c01127311c7e00892bc8e3300449bb46d780224d12366c01126651b16008874e8d7b004494746b580224a2a359c0112521007e008801e8b9700442e54085abb6021234bc1212c6d188e49392c32605185651c876f1036207c49389250dbe16e44b745ff871a29b401493ee8acb034c358884483a31ef4352401b83a2006a2a3c1e70ac90fce0f383f2803b151c00e40938baa024a2fcc2351b1917d62e08d2a8b931d4cbac407780ee5c1a28ec7030a39050618a8140892b04b424a45c38fc6307a1a9c353273d05660ac8e528b5f056473c45ab82b23bf22d4c0112769162e2c386b28acf0dbcb0445658faa522a295cceb199d14a657388f28a4f078c9fd451d8b825a2a288c5890f5d142633586968a070c2cb124245840a091227fc70d25cd13f62ad979e89bb4f8499344a78fd2516224ec447237d0fd60ac8e9883870ccc0e183f5066911a600881f708be016ca8e942b2909117e00880c5278602b4a15445583ce4c42212c1e32a124daa211c615279906b600881ac883f1a0cb6f44118056175caa5440d80221bbc3dd97b52ad10f7e05880c8879b59dc7689528878700cc2f582312b510ede2da8e3887471c142ff43a180221d643ae97da87372e745528b652c9e2e821ccc5d707510e5e337883c872b1c2417a438b8faa4f5a0dfc58701ee06fa1c1c0430d4505e60bc93a1275d0dae84d84cf20f50b4e021893c857707acafe42b9a79e166a159c1f1013a5e52157c1212b790ab633794be84fb0c24b27421986864e920b9c66f1b4d034698b9382819b1ad4157401d881a24d200dc1d30f9900461ca801100360b2c168917f019a46ea00dc39b072a0044902839923e64844357801b2376007412f911b055e4524158917f019b129c26e84e712b100760088395073247cc1cb91ed003a483c159838308d2373200dc3950022484400e826705860b3c15b8359056645fc0b9907f2292006c00bc0272a99004600e83990052004400b91cb04ce0b4416182cf056e48e491d919102e64e3484591570ba6552c4c6401780220e6419e801724760b2c1e1827c802f0e64008801d0052021c15685d7002e08641d540178bae0044156839b073248cc357833d003a021c450889d1056249c725908b059246446bf8a2b0dba48dc3b887152472159415e821904be0ae2008c01d087e033400882c905a500461b5801101a2097c13380cd002e007421f80290b860aec9c983a702e60f6c15e82b90c4d0dae008825f04ce033400b801d07160e5c1cd91e123b2471488a86af099e081431a9393112e4a7c42389430bd609bc9d990ce85a705cc27e40d1803a10fc0348029002e0334a4e80d08577007401488a1103e01a421f808e81a310fc014939305760e9a066c2d10d96005c00e80690052021c1c5839707360afc16a80cd01a247648e2914501aa13447228207112e228406587f910561de401b80ff05b22d2c9cd40cd85aa0afc165801105a2005c00e8069087e00a42e4825f05720b4c40f88a127260e9c26380cd0aca563c2129655130d0b4e047801c85731ff4331801b13b60d141a0897b083e26ba13ec4e70035005e2eb85b100220e6c12f8267002e496c89c91e1055e45a415e817304f90abe06d81b786420a749499348802f0074014843f00d2005c0db801104ce172416a827d098e03342b286630ded09f600e8029087e01a400b949d074906de2e885b30b5e0e2c1cb839b055e495c91182d5057e42948b284d108a9005e2e885d70b5e0b4c00e8069087e00a400b8395072e0f6c1d08061011e205c451841b08be06dc1578a330596129cb9841b78b8618a43139487139e492437989d480230074034843f0052) (ReplayFast.packedGroup 6 0x17fc70e887c830f06542eb84150056136c1d488a11056225c468889d02c218040918059009a035435792c92d1e128cbb38623030e4aea123c1d9048d0e262dc86de848f06542eb84150056136c1d4889d124e2284415889701961b2c2c9805902c2398477f83851db6024c27793df05b2578449f9373046f25bc71841d9832a175c20a802b09b60ea4450881f2b0d0586091819500563c642e881611dbe228444e889b1056249c48f81d908164dcc7648389046e10a436584db070a091a214c1950ba23bfc24284291d1a3cd2242ce43059638a21c4c1d91d92102c77f819500563c640b08edf1136247c2e8970d07123cd472184298d1a4b721c4cf191d2e5c34ab581d91d924dcc0ca802b02c23b7c44d891f0ba2048c1c48247848e183478f92dd1c6d091e0ec8ec91dfe06540158f1902c23b7c44c87ff0ba256bc20a86130dba1a34358891083b33bac77f819500563c640b08edf1132233409184150d2a08ccab584610925074e0ca8eff0896112476494f31ba1048e0918415032a00ac0b083a5259a13440e5c1ab1e223c947708f068247048c0b0c1951dfe112c0b0412381e207740ec87b70396074c3e28123048e1c5479282cb057e0b440ab8e731cf9091e44c87ff082a06541238f192b5e4d92123cb8b082a2dcc31085931dfe16347554123824607740e582471e3d069e3df86252f3606ac788858d0396074c2c7826904ce55ca091c4eb032a175c44d891f082a048c2da85d90b6e1954bb386870e2a1892091c1950bae226c48f8eff024616e434986548247192c0ca85d70d962284415889d124e1054275838511321ffc2148edb09b6225c42487fb0b065d9c36f87150fa21d9424286310c5e18cc27e84ef1cd2069c97a837102461bf448688e30a0113f63e487b70d464e42277ce1926e63852242c89b123e225c77f8195071a16342c98655108e2624242898e89d7105444c87ff08523b6c0ca85d71dfe244c78c4429832a175c77f8059280200fc4ac85d911ae3c6220ac1951dfe01642c8859307b60f7475c8eda8713065426785d11d6e228444e882b124e0e160ca84db005603c41ce81ab1e2216342c78499259228ac27c958c861f00f4a054195832a09a4ad541959d8a0164a9f8f192b5e1f243db869d277206540d5858f0b264cac7928edb1e0e3c7c77f838f0d5e1a349bf8eeb26e653cc2148e371b8e18b4655891b1c4d0bfe2e0862685b717ac423419592ca3b120b0cdc70b1e164c2198e5682b74d3420141538b22163c6d940a19d3a4a5c724405992ee02840a9805912ee1edc3e2873f02c2056c27e41618f8a25dc3db80590e7e366c0a981d90f6e072c3e2838912a208ec1798a03056e25520adc1d90f6e072c3e282bd059e39ca0a9c97703b2072c0ad40a183ba07640e581d31cf901664bb81dd03b2072c0e98e7d02c206ac7888ee112ee07640e587c505aa0afc0a982f31cbe366c7018f0709fa008c02c83db032a3b1426880a105b628c20cac161276d01664bb80591e3213f40d58f111dc23c1c70181cb03b2054c0b08195075a254c76284d114ad05866cd897703ba07640e581d31cfa06ac7888ee102c23c1a16ec30915a5058602c8f1903563c44275897509de258c4bb84c702c200c411a8e0309fa0354ab7416192ee06ac78884ef09d6258c02c8f1912ea25a426380a18726163c2c98e0309fa55ac06a8a53006603f42d985b10b5a17544108f1f0ff623443fc8ebb077e129420a8eea80b325dc3008da50bf225a44bb86011b4a17e40d58f1100b255747364059839607644bb860117ea054c6d285f902c2259c0d58f111dc201649db8ebe80b3145c11c86011b4a050c2a0802300b2203c96181ab1e2216342c780d501f202840bf85cd0af61e4478f416187b60eb476240a181aa0e4c0a185170472150401182032b5e06ac78887b70b1a072c2c780591012203c40988490ff24b0c43a89191096562405080f9061e185c16e82ff02fe0584390857b258a1e541c28a4e92cf25dc3008da50bf206ac4b38f108bf3145c0d58f111dc2366c0ee81d90396074c73e8f070bf25b521fbc391040601bc1fb49799bde37e421e8e1092ef0b0c16581dd039603043df87b704d21e640ee81ab1e2216342c796f50af925d61ed819512a7254c76d496fa52e38924b6c1ab26be3c424b4c1ab1e2213ac7624967aaba364a4b2c1ab2aba3c424b1c963005600946c149639bde008c6c949598b22164c1ecc5f107b125561be8ea489fb07740ec81cb03a613f24a9cd9b07c23b124a7cecd1da925362f98626929709743d041958b22164c0ca49458056552249fc5910b1e39447668ee4922316442c78e631d9a3c2a3cec6df0b724b8a307c60b0c1e2aba2a5c91115d1150e966802b1bbd13f673e8d9b0286380a21ace511caa118472741ab83560d8c1b0854a835706ac29b81cb03a610d4796854a886b1efc3db9716835713f40d5843486cb5c7c56b41ab8a6e072c0e98365035510d621a858d0b1e14e46838d110a8633d21b2c5370f7e1edc2c7859306ca04543ce8edd1d764edc7628f071b823baa29cc93f0a9e14e4686493f99f614f467942bb82420aea2a5c4350b1a163c29f8d111a0e152c579453f8a7e2be429e8af08a7f14fc2ab8d0c89fb10d42c784fd126b24d42a89702926b2bc429c8aec88b3101c1d7443588b2))) (q (q (ReplayFast.packedGroup 6 0x136c2a14945ad72055249fd6fb0af9247602e942092334e74a8d4913806a0652488c7c30f6a1cfa486c5f12fa5238e086801e91af28145bc8a9f2b662dda466c7f70e7521d65148a4b14320e5c523484380f2210c35980e70a1d07463d881d090bf028455c8be30abe2fe2425c04504491cf618a88dd0e790106020822a9093041c0aa4047808e0f4a40bc5c126f1204e46e95f28f9b0de40ca82830e4217ec11547c995424bf45a947c585fa2d323dfc00d08011ede5588b71142a2ef45db96cb17191e5626b83848e9f0e1426d92128e1f1d3c0aa452f8a5e1c3c2e5479189b640ca3c7c0a1260d12160739378860b12141824787ae1642423bccfcf1fae10f47e84305860a30223a8c20f01dd1ce626d84d924151c86388870d0b9506f6340867d037a57ca36ec643032917463c3878f03290f962e883e51f020f747bf43e587ca0fac8da46cd847e1642362c3790d6a10a2360c6c50c25076e0e481db01911afe79880fe8c2f185c7de46a98fee1cf234ed02f2d9a403a31ece6f2bd5188e30987bb14e102060408e2e87ef034c1fb42ed8bf60bb230bc143214d10ee632843b2371184e37885ff8fca1e622fcc7bb0f621cf221dcc6523a210ec8e445d1a3823e0c1f091b88b671fdc0d2459390e60c7a2c8c5d11ced163e0fe80c68b1b00c42f0891c8b1707dc06345838fee39ea2bdc53f05e9158602181a48a8307240ed80c68a5b1d6c296453f8f661f0c35145178f7a1b2439a4481804e20a440e95e481f7120407d44fd8eea1dcc92944ef837a048a275c2b105865b92268c1911579132e145828717b11326ac3832b102d1206636819f050a0a2c594848117d902460138e4d01210846319821089571d6c29943a186ea0e840ca44a3818e576c0778766893705d400f448585fa0c2c6124483825a03ba21ac1eb00a6217a214c1f7015e061a07dc429086a2de447980fa886b123424188f3172910a65bd8bb3090223cc5cb441b8ac25402022c0450082061a20ac6af094510462eb93ca874b136c481890107310e161c283a52142135483e43a58992132c8424385a13e42ba0f7c7db2c7a4adc54540598e960d0c0f7404780b2011a16fc0590935002e02c800a836b01640da424780b212aa11bc0592cbd01d602c8074841f016435f420d80b25f320efc0592d8d077602c95ce83b3016436041d380b2533a073c05901cd00e602c8038839701643a841ab80b24e020d3c0590e71069602c86cc8347016496540dd80b203720cac0590f99061e02c81de82c303dcb2e415383ca0cfc5d193a682471fdc39f40a1962e14fa02cd5ad00b2371c26380a103563c442c6858f1c46380a02ccdc70142065402c85d50bae048c1348e10824709a4ace405980b202846d240598246016418787c903ba252a091c59300b23984050816102a6048c6f941618142375c091c2d50245054e05085eb04d209741328161030e048c7098e111bba37a44628152830f02840d58f111dc20b546fe416184ca0974a7980a102c20afc16a8de11bf237740668de882c3099412e826929e602840ca839d071a048c4bc8e111bba384c9be8de8824706ac78881a30f7e1edc2c6858f04d209946b340a1832a048c268841502c2074c06a894529e602840c58dc6814302841688ea481430654015812309a210540b081d3074a228440f94f30816028472195871ba905860508f25032a3bfc0b08449089610cc77b82691b7905867758195024613440158415074a225c06587fb02c2164c02c8e611dfe3b6cad08e2127be0b643bc8d648247072c050ceff032a061c05084490866074c091893e830f06542eb84150056136c1d4889d124e228441586cb0709028605081950bae105401584db0752225c45187fb0d96164c02c81611cc203c477f858f030e048c4888e4f1d7624fc10695a1046e385c31e85f30b961aa4bb38715034d048e0ca85d7082a00ac26d83a9113a249c450882b112e032c0b0860102460164026858d0b22163c358870b01a610447958903053a5d9c36f836f1b6a078c3e8858b2576151c6a4418791461fec2c9805902c2398420a8eff0b22163c1498ecd12223b5475d893f041a568411b8e1b0c7a4f7c2f982a30b9502860ca85d7082a00ac26d83a9112e228c2c9805902c239842c8858f030e076405082050c66069410694f31da5083677f85910b1e24fcabc843508c2253a0d2c1950bae105401584db075222744938897019605843008123071a1ac438580d31e565d9c36f88470fa2083c4b540a1830e06542eb84150056136c1d4889d124e22844158897019606ac05086b10e16034c481829d0dbe078ca5440a183b206542eb84150056136c1d4889d124e225c45187fb0b2601640b08e611dfe08dc9b9893f0c62028436f85b71db6118420d8009077d02860ec8187032a105426d81ab1e221dc4050896d02fe06946d4894483b306542eb84150056136c1d4889d124e2284415889711a20584300812300b2013406a86af259228acb47862309465d9c0f1876b2575061e0ec8247041a10a43b5818705bd10a60ca85d7082a00ac26d83a9113a249c36f85b925b50b7e0d58f110b1a163c3b1877101420d842be420d840606542eb84150056136c1d4889d124e228441588970196048c77f85830d621c2c0698f2b12060b7c14e86df03c60dbc1068181288e) (ReplayFast.packedGroup 6 0x1ee3f6868707422b3c12c948d0c8a06546d88ec11d5e362474a401b8aa21cc43f681f103a601ec00d407d8aa21474009c5510fda521c008865f00fa188430d87310e6e1a64062854100260ebcb068195085a1fc40d6875b041e15f427988c70256103c67a407d8cbe15443f6807c8aef1fbcac1454b8d66143a1e5c54b068a0cfc62642958e1e57ec1e5423783d62912008c0110cc608dc165972112b108de1b1801080ef2d7c5e4820b180d004611b807701321ad400881f7052908de2bb80118d4a0b0ca3880110ea22354856807703ee165417c805b029e54fc4218e610b1602f404e809920361c9c16582690e46106cb9086a313c22c843dc932d014208dc09596e724164984224827c8b170044352875100ee0b0ca3887a903ee016c4218e6127be4acca9f814f029a42b4300859505f211a4aed858b00320b2c158841b0946287439d932d072d1cee2ca89ed143a4cb4a2b9243081e476c39d80728ea301dc0fb805f2d7225dc234473b8e7646dc23e874f987e2b5c1a18c868e770e5c3f1971d050a4ebc569847d11fa2fac4a096768e1f5c741e546d783ee5094afc80ab015a2122362d2130e9e481c1c243978b2a537c1cb401180ee00440fb86c50d8f026416488b48d8b00442bbc69f00ed14e627a80e71e51004635082690d42197c03b846900320044216805f075e07440a785952bb61b140d689e10a720b2c27d453983a2165459083af0fea14e4006946c8a7354cc75c84e50b2a15dc207853912ea43ca352c31d00ed1a7e0fb899c8ceb1504aed8750879730245e58c7d18d60f2c63c45f583ee0274b7a95f9015602b4387407780ee1546a86831e8a43160429084f88a3b1fb404a43978762153c2a88af88677154c12a8555157a0a1455842a992fa31aa12ac5530aaa2b8a0edc81b2de9006e1b0826d05920964af58645003505260ed81eb0b3223f44188149023e048461a41db94f2297c5438a25072e28ea0d1c98d028a07ac4fa419b8faa4e8cb3940958cea1a7a03ec7f705961cea03bd50d012a031404c807d0026066cb6f807713361a6433c85f7075e1654b348fad245647f4874827304622d820cdc7ed00ee01f400981ad012a266c30d8737018a0ebc0ed85950d46069c13595910f5e1d6c3619471132659a427996e6812b01f4b068095002639840d1867308364f7c959804d00ee066a0d1c09527be4acc03e80131cc2583402680770fda1a8c32f841b03375434067c59505f259a42ca898f10ea1f54b3188ab181901de2ca82f900fa004c06796b9018a522404e8099012a1cdc39881a30f7a19cc33c85f72dbe1a6412a96f3201a49cc28e85f503361b1c03b4255818a026404e94892d725c2434c86790ce61ef42ca87f1003e0aa44f08b212dc201de03b833b0f1e0284b8e81c98dae48d20d1c3af013202740d140cf80fa004c1bd87e30b2a0be4026960d035a0254a9f87371cc24f7c95981a30f7a19cc34c87232dbe106c0e486a500e6095406789a884ab1f8c0f693d711fa0a1441882548d4b11f4ba041c98f7a269406789a683471cc430d80130fda0be435183a11c5e00d40d3875b13261e3c050920b246a5c742199242819f14dcb4680a080271fb447a932f0cee4ad4067863b0d4a072430d87310346004cb06875b085d26a62ca89fb076251aca7449a7934a269cb9a8cee934b1f8c0f689a527ad269e2a9854d1a3d269647e89a517220a145f549a5906252d4a768a2e80231a840fb80b111ea19dc1ef97250c761a94bf7930f0f720042426c2711099268e08c96012d71268615187228a5f14bc0ca499f8686151a428c7f72f65011642881f7008a10a4114499d85925d22466c7f72ad11e063fb88cd0f020652421c0b111ea4cbcb928dcf280e1ecc3dc884293375ba43504999868a57ea067d32f019e0f7a03ec7ed0c4201f24cbc753032922fe0f1942c82e7058c0b94813a39e47148ef911508c2472a009c75b0c86172c217930f0d86004cafc88bf07ad19d6339867510250f8e1f19196918f5a4408b45e9918e17a231ac63514860c2452e453b8a76155455449858aa626124cac3770d7a007c0c380e905ed264ea43857c91b720f446d499196e20c0460b43c5878a4cba4c7cc77192a305c651839717b126363ea93d890eb290c43a8a4e9317283c5b582fd168d26265b282fd168524d65b1847d16d5085e10b8d0719ea15145794217842e24d24c3c9871542153455249878aa25b622a4cbad0a922aaa4c2c55f15550f8e8d383e323151396b3884e523da0f8c906497596e625d45ed4981af5646642258ffe873719e4bd0407380e62d8213eccfb073631ec5768cf904fa33d24bfcb8b140e2cfca6d8b8692fb2f6c1428b7282030ff4080497baf320bd24bcc0dd01ce13e2230c43708c122de35e86b5063d163611c858c89272cf402f895088c3118424988b72af125de08281548c6b0c341838c74848318d40378461048256824bac20b183108363fb87f1041a1cfa4b7c6b5003e03740ab496d806600c4865496b88c2378c45b849292d32a3c52749678b1658324b2c709062a1d0a198c377026a1c4c0c383310329258e15b82c305e525663f387988fdf1fbc7f14955aa5639ea24bc4972be5254e6108cff17c60f2c6744305aaee0c14bb08a44860b0c14aba494f8e420bca3a8c1d90ea1252e39082f68a87)) (q (ReplayFast.packedGroup 6 0x4cbc008865f0e420a8c3d785fd12f505e6008817903730a8423441798022197c33981b90b0605e20dcc65f0e420ddc34c869b03b25adc3d785f305e905e600882a30f5e0a7c15082670ce61e9432f87210cc6192c14996b7018a06b40dc82f513ee1f3c01e82210eba1d9c15e825f057e021420581790b5e29ac0cd859708fa1e3c16e82550b3a23e4460945f17822f641a18ab48b5f1e9433185af22ea2b3c3d48ffb1cea466c835919f0876062c8db89f315c22b8c55a866f2c0a1c5c3b493628f531e943318acf0cea11f421d91b682f30a9c0bc91748f1f08f48e9478586120c1c51145978b2e325456c8c41084a291a2cbc309060e29da0cdc969060e0c3465741798f6e1d14535898502f2165c0cd88f90e9623045aa945f16491d163a28b6a82f324d43a2847d02f22d523a2cbb50616283a22ad30708aa27ea387ccff190259ac5334455912a4fac4488121260a3414681845515dd1a7e7c3823f23c519ce00882e705d2197c0d1c72112f5066e0cd81a28a4716042be852309f1141e3e8850681d303a439344ab8a6a137c2554645a5b2194a14ad19d22fa114c8cc420f841e1d148d4420da7d6140c6b6417386c6184a00dc2650d8100461c180110036036e12e93f4802305cc00d809900221e9414a87cb01b608344a842958ce6036c00887a502e6006c4a880990d461ee4106c1f72da602f432240db81b6083433982948b1745e48b9844922dd0a56b9081730036027414a80110f4a1c3c34f948922ea465c2c591a9054e10dc96a833881b700443d28295003602749b78673041a09748ba90c5221a08c41388f7b2a7e12d406d8bca8ec346b48c0844923311a7ea9f869e8e1f05cc00d809d052a00443d2932f091e1a7e25a858a8ce709a400d430381d2061a106c265003505ce3f68173052a0044351867304190aa633a8ace82e70a5432f80110419006e00d80c481271f245c6403784a64fd200dc037052a05cc00d953f04da00443d2809312a207dcb9292ab20160c0a049c295006e05cc00d801127be4acc136953f012618a42f896930f4a5cbc154409380ba0ff4b9095db0d7645fc8c58ffd2352465c04991908c3726245054037852a006c008861b006d0f76705946525bd083e8bf8ffd235246442ea80290caa5194705420d8c361fb434f40378fda14fc3518673122d006e14a865f0d321a6c00d803683a708bc866401b8a8200443d2820d0035036e0e98285068a2fa201bc2950a8254fc34d86990cbe4f7c008820d02024cbc01b870f0e4a097c1ee40378cbe0a542a086990d36004410681012a7e4f7c30e87af041e076412f917f231644347fe90c5227e46848cb838d0052112c01b80db09911cee387900a82e700443d281730e76006a3a8ca4505f628b23a7d1ff212e136c92646a5860e0bec51843dd8c5217c48cb917f231644347fe83dd10b505ce14a86a504ce54fc39d80112d260d3c1b093df25661e9415482950c5217c499796b700221e94486972d02e51cee13380110a7e0b443f6873e8e1f27b44b3842c8d8f2e1cafd8b608d4b099c14a93df00220f6c1ff96931ffa45fc12d8a168d3f1fdc48b42958d4209a414a86a104be0744aed974e8c8b016c4b7451da2ee08fc7bb42958a3a09a4350403180621784ad44173852a05ca28ec6a104ce1914afc81db0a3a00443d292f311965e341539174855b46dc4c7885306861f540f38bc1055a310a322c51d00221e94322801b92a207dcb5b801a8c8b099c12f93f5035a54cc00886448037006c0ab4675ae3a1d3a21dc4b9087519163d290c522ea469c11982a6874342fc1199176854f0e8415345f5930246022c5c30300e51476008851d12a915464c88a548a431f1450a451d8cbe00442c144b9850a0d1419f8bc688770a1455983411579074e0e98ad68743450c1a2833f16b90a9e558950515390a962ad855f1a8d026e04d962b03ca157ca3b4297854a0cca12cc2a70669074e5508285156d040e5488a4f147e1d2c081417392a632fa081c7d71989026e55c8285155502568e591df087a46ea03dc74b02e500461c1801080271e7c43685788023004c0fb80110d8e1a7a00dc10508d1004600d801303ee521c00893df00b6053c02f92b3058651c403d8095013a026439383af2e42097416582b1066a0c7456790ad1086523421689e1265a0a5a04ac05f00b609b418e90ad0c524bc4b908469003213aa03dc2690026006c234801900be0ebc34d86990cbe0b0ca38814f029a07dca4380112e4a01ec2a095db0cea10b43d781dd04be0b2c158833309462b3c3b08a1d291a29f42588cf480371a84134801303ee2674009801105860534a43964b075e00d4a3895db0852006c03ec00d09c901ee0fb85f50206053c04d401b897231c2009d487002215443f68013013a026403e86210e621cdc1d7807b256a0254a38825d05920ac400d87bd2dbe1c8c3c28335127e2b3c27d843b291a33d200dc61b0fda0e84567948d03a6096400d42978ef633d212cc5810afa13e4290893f0c921fc20e9d48d125a287c0ca84fb1d4e351c583855f19e90256132801280fb15443f6809500f709a4009c0130189006e3bd84fb19e9004e00982c328e20ac403e82c904da154439b87310c421fb4a43801127be54fcb48960d00c24acc3b3803b0036074c1d0958300f5074e3de8673052d) (q (ReplayFast.packedGroup 6 0x66c42f91e28a73343c68a8af5133e3152279c60f163a184455644df93065e4a26ed267046643e2266cc3327ae23f44188871128213343958a37150608cca8144cdac2a53ba25dcaad17762ecc4cf8b5888ab2e9c5dd8bb32cca2842227c78908ed0a0e39a828288975e8c88a90cf04e22caa1d0d17122ee45cc85f910707421a544264447a79a4fa4140962d0e6910e653093e900861992219d6910d7a53dcbbc882688630c2c5dc44298c6a5e12213c40f068a2ff41428bba881f5a941428aba87ef5a941438ab487af2bd46418d0f2c9e34521e2caf50c1a2bda1dcd3ed29f61ecc055875c850354d401e9533015e0a02110c2210b950e9639087f287372bd468a834519050dc668a8c830efe342219dc01105ef0bdc12f804327d21bb218bcc572f5218348fb42f78022199453086ec85d344242fe84dc85cf31ec67a8cf10d2e298a10dc21b23e641fc8a4911b21b6009c1fb421b871a10fc014908b224a439c8ab806704e2034c10d42b590b2436a154c359063d05860f18160811b1f74046408581560212152c02b07490a5626d979684b31d6412c427d8c7627b213cc1e7262509061bc8428837f078c0df421b8406086a106c7d92a15081623e88a682cf08140b342098516296a0efc63703bd076686c90d708723f6a0e8d17f232210cc8cb41c99796109c5b041b9a26648848799243048248d20d5d0f30466497a0cdcbe9156e0d0c5e1412d872e0a9458340f38cfe483c818844b248d036e06d84490e59036e8c98433233902ce32388db0d75024e905921109b241fa036d1bb2236484490788c52291012e14a8760808b024c5c34011a90e004201bd2f70ea100460228011006e1fb44b2404580220114098812d0e4e004402280370c4204c4025831700c257e2022c0370022012c18a84a0806f004401b804b008a197c0794045806e0044025853f2d0100de0228269006e011404c809d009600440d594710d7a27dc05986a129125c8429f86010c3a0cdc08082f705f208241c180db04524424a3f84030bd24edc263806d054e2b3c154833b087646dc23e92430b32491c8ad819b2aba23e433780a924922174462827880db01140598037002202640d586bd009614fc17b86a10c3a036c8848403276e131c2d5822928fe00b4a38810107b602744fb82d90d0e473c8e28f8523be3a7c8a2838f040e097416582c9222a4784839863308c2174caf086b10046034c8e5886b10ce21a4b6f88291006247c2de86a301fa01b403586530bce178c3e7813b0eca4cf206dc0db008902ce008804501321af402580b30d4106ae132804483372f4443f8bd68207321c2ab8ad682031af417940df83361d1201bc04504d200441bb8045017a02fc04c81010d7a061ca38809d00961a84b90853f2a7e581c4ca82f300c2007c41e839b28160be41fe97af02ea037c98f882f006e106c4f0853902062b3c15483970391040e3bd821723b5040602280bf04d61a8402580110a7e581c05e809904c24fd41878994808b0114062407b8a6a14cc26f8580808b01ec022865f0022012c079c7212d01011603d8011008a012ca95968080f70134022804b00220ddc0dc86a12bb65adc3fa97cb03a2192c133825f05e60bdc164950d035a0cdc9fa82f9282244241e281ab0f9e17a403d81030cea115480391c520e6445463e8a4518f22b5c4da83b901e6009c264407babb60cdc2d58101159e401c8e7844f00f5040619d8101054e10ec8db847d22b644a48118a652129040608091ce8373012c008960d00c253dc35e96072a3654ac38687ae82f3007c3b3808482072b3c387407b93ee0404081807b06fe0834445812112523554a988c5e80f732745e98caf188a323c56e8cb10df604841b8807a820311f49838c41192a151c56c4045808a0312059c9190c510116022865f2d6e012c0088179016604020bcc0450cbe5adc0258011282a0406187894a8167011434d869902024cbc32f86632d6e54fc025801127aa533405992b3015e08843e6894f0b961ae4361875b05f215f4279840f042e0ad413e4045ad6e576ca9f804b00220ddcb90853f05ee581c17985f3008a0e6ca0882f9127620bc9f293f5006e5054128806105860b2416585cb07fa1ddc36484b329a612ec2c08431081e09f4154948c8097012c3f681790022268435140e9980a194a025c0110372012a04dc4cd0f2a4822025c04b265e004433b81790d4214fc04d80e922124f8412880490eb903a62f882f528ce0714098892507ad026e17382e912f5012e0ec801105421c9c3b380990d7a05e415880e90b06012c14f82a30f4a027404382932e4214fc1c182f50412087c39185cb0d461f3c04d8265057e111c8ba8acf0cea2b3c8d591a9232e1dc421d847d1929111e4fb8a6b0336165c23e859f11f2217446085af0f0a2f0455a8bd9084a286204dc2a70f6e27dc107898501361d141c588f910ba2304223847d0af616be432945f0486102c324457b93fa2a5c2128b24888f28245aa84251545026e4c2809b260e24d45a797371539026e5558b6b16ae058c04d4295852a111c226918481d3026435e837701d215ea2c1c1790d410b7639082f4841f29ac03941d985621e940bc80110d0e5adc062853f0d420bd4a9f830f27ea4aac8058a6b041d05e6134817881d302fc05e803d01d2061a0bcc1792d6e) (ReplayFast.packedGroup 6 0x21408b800d2a222ca431584e484fb0214a7b81172c1a01eca6e843308464f344a8825f1f5107665a78289164906a64a89730822f0214a7b82b10586045cb0683f700f50616a6e85930505045e00680852d225834008818506360b2c164825f09ba10e41aa81a90cc209f4313841b0b82131408b41a9801a165c2724185810a5a443b3858f0022021426e862b001a13941aa4117a6f204ac20740f3a46e10fc90640c785ce048c33240b3863e0aa499d40a98fca1e6a042c08501665442042c08501e601ea042c01100f6097c21c84dd00ba003413380b30a8206b44798337018e57b40cf89f70412021431d95571d761fdc3f28996810b01ec2aa858500221c9404283e305020764117961f0c1a0bf41718b2714062cec4828271015220fc7f381852225031e008807b04be10e40d6833709ba003447985412d6e099c063863b2aae38bc75d80190352067c1048555022e2544390894f036a0af421dd1d1204a062c84b4117a2e63fec2fa818b0ad2045c83540c780f61c940bc808512a21254063875c83fb0c1c17d8a3a83bf4aac47994d30f7a1aea0d2c2fd2c3d048e37887e5024502ce03d81a50586077c02e94dd03fa0e1c3d889150166402a1fbc91520160c3e37181ee83bf069418d800d002253642488400834b0694187807b0586003418a84012016187c9ef89150846576c2bb41a580220c3c26e8011001a10042a087310c3e077c0d2866480c7018ca69430f863e003400896b7061e100219bc33707ee0a2cb524209833e3aacb0e820908fa5e72187d6a3061e4e4449e41d983b23f7c21f90e4836b010c0da40ab815631ea218c5210aa10886129822087c71c243ae43cf904e151c141419b888e09b415b896305de031e388941080f701ec1f197b9033601eca9f83e30e821bc49ab80c70022576cb5b961108620afc16883cf035a12844f3961f047a4772218d5db05a20f3c0d689e722e90f8e0cd98052a7e01ec063801108625a44a7b843b2c22137c1b883e316f510c603d951107b6066cc02953f00f6031c008961106e2465c7fe918b235225ac8c896b70dda534c955844686e30dc4508843116d90dc633d865c85cf16fc3134233857e04020cdc07b03361ed4afb8011018e01ec0cd82330bda0b9a119c00d0022100411942e7ad462444168978b11b9066e03d95110022066cb0696910bd108ce27285e6833701ec008800d08025adc0cd86ed27d224f412993df2c5a22ca0cdc00d080200449c8857a81570a2c67b407b85960b24055831b062a0be4063807b033654fcaf9976b00220034a9f804d2bda08cc0b981ad2c2214e42e1837128d60b9c19b941f13cd0dc64fc8a9514a10b9eb0a946b27d62b7a0cdc07b098e0044055800d0256066c1ed960d2d220b9c3989501102e189a173c19b07b65a44055831b002257cca7b88450dd9085e90690a509b6499a0cdc07b02560b9c055831527be031c24c84c700220c6c17c95ed035a576c2bd87bd0086160404986ed08461864299821703361a4c3a742e781560c6c008837080f702ac16182b105ce54fcaf9976b119e031c055861300220c6c136800d2a7e0be41aa81ad2bda576cb5b88f300ba1bb4955877700f603bc24c961103350b9e00880ab06360b9c1ed94f70bc65b0c2bd440f94b22cb2173c2b105860044055831b001a0c5417c80c7009a09b41b8873127be103caf6861f035a08cc2bd86c10f7a190445986c90dda24fca5b84fb05cd103eb61835486e30034af9840106ab5834b488827165108ceb5b97ac83370dc457a40ab81565a4421d819a83df38ac5889582833702ac030803b2d221d9ca7b8011063e21cc14186ec81570b0c0638011009a02aca9f826d0592066c1b9831126860174a6e933f2bb65adc0fe81ad267610eca9995bf0f621aecb0889e106aa2c8411981ee8337031c16182c904da0ac4055819b063d0f1684a90230316473a19bc40f15bd066e00893b70dda0174aed96b704a60944390801f12f6120c259822081570b0c06382b104da0b24240934306220dcc008804d29ba4cfcaed96b703fa163c0d6933b087654ccadf84a301561ec49558a1d09d60cdc59085a106aa08cc0f7819b0e3907be6118d1314d207bc687423384660f1460a885f050e4d52240c31f001a004437696b704a61c844bd9391080110ee3b3858e8677062c240430f8b420c3c0d142f7997232fa156c5c10c49031e00880c706765ee417b41d39652074c1539173219a4704889860d04e20ed459741d3855a074c8b942ad833e2ca421d82ac85fb0a2459182fd13f918365048b4105fa2d8a2d7c5af16e117a641386ec8bcf2dcc635828b1981178e37695f3127916be1448b368b2f566431345838c361a9460583010f25131627c84fb098a15a4332457b927a1bb22a3c6e7109d00de01b977e8a7f343c1458c808a7332b458c8a8d2c5235aa173d67905cd0cee063831b067513760219750889719843f28780856b5d7c332427d8cc22332063c33b2a220ceca6c80110922031a0e1c4fb11ae0ad426e97a303561dcc26a8cd083370a1c0cd40c78676099c99d87b10022536412f82b10386057416494dd062254cc0fe83730c960134aed96b7035a031c25195bf0ece09f422544d1af4613743b98daf0d2a0a1c268902e88972874590844b0a72066c29f828712fd14fe75582870d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x57b407d81d30dde1e62036c05d002200e41b9837900f61bb404e833704ca09a4030803f0f9623cc3e087b906ee00ec02682f905960c7c3cc97ad2bda067c07d80cf0aaa593c0a4403980f60174030803b007e02fc00894f7010e00e40af806d01e2067416782c9057a0e04177825d075e4f341478b29066e1bb40f180dd2bda067c05985552cb1037631581a880db01741d7806c8143121cbd3406d80da57b405040b3833633ac24394d3033d028602e807b00da018401f801129ee583405082e704d2099412e96c310764f3447986ed041210b4ba040a180f60174030803f002253dc272826504ba20ecbc7406d80da01741d7406d80da0574036951100ba01b4a6c807b017e018401c805d002218ac03d805d00c200fc272809d29ee09941658523038501b602e83af00ba01ec008862b00c200fca7b80a104ba4f3202ec03500f6017405f80bd0231017603d80b307fa026405f80bd0296039c04e805d00da00441ff80dd0c3e1ccc39b872f0f5a237437986f10dce57b41f181ab0b02113c9ef852d0a325b9c0b6c2090dd9037603d80b307fa02640a5809d017a02fc02e801107fe0f6c2d082ad0c4a4e4422785ef132a0a0c21680dd02ba53641ac933b0dee1ec44f084f481bb124c18f81d10dd901b603d80bf00da02cc03d801107fe02f40a580dd01ca039c4bc812b04ca0974a8782d7081e0c540ef406d80f602fc03d80bd00da046606e814a80db01ec05e80b300220ab42d0809907fa05b403692ad0b4a1ecc3d887b50fd2540423b84852036017404e81f30afd01b60b6807b017a02cc00885a101320ff41ff83db013a052c07280e7025609a4b51826504ba11dc03687a1272210b420794d9070e16043d88b212dce04642c083b1037107ce41e853482db01ec05f80b300f60ffc05e897902970174393411984e60a32059c07b016602fca8780b300f602f405f805d023200343df839d2bda02744fb80110e4e021c0a587412be65daca9d816d127a23cc07383370dda067c1048555276e09a427b817313c2170c20581858b3a5d6c22d416d859a54ec1d0411980f600f405f80bd0e4e02cc08c82470501046603d81190501052e3798dc482330c54059c07b017e052ca7c87bf029605741b9807b017a02fc02e8011300a013417c816d29ba536404e809901661f3c3d987b52a0211dc39380dd01ce03949db82cb04d213dcb0885370afa07cc08c8eab08a9046608c801106360bf417b416d8622052e03d80bd017e017400887bf300a0f6c0268185013a1c9c0a5816d12a209a426f9197231643148d4962316da28445dc8b890d0a4edc2268437109a140c8d29191070a443421385691c5505b61bb80e52981052e00887270132027404382f9063e22dc1508377132a061c43994b32a36037407387b30f761f0c0af852927da24f40cf828f066e1bb42aa814b0412490c207955d0afa05b41de418580ba061415a83852a650ad603d80bf017a54d439380e501320ad4080418580f602fc05e95350022017439380e501ce037404c809d0f7e60141ed8087063e0bac13484832966057c0ba84e30a52584416193b70596097426384f7030a14dc19b86ed058e169c4f38812858f067c104883305a2456c92488c522510a0612e828082db0d8c163816d09ed0e8606e8726870b01ec1aac25d03bd0c6e008831b151a2a4c0f384cc863700440f189a3105a20c443788fd27ae30e45fb95191aa10c0e01593c885fb2c7c5808b1913f211f4b3142f7956e0a1c57a428faf060a3c510828514a10b46918915f248203348964185830a4fa4176851681cb039418142b58f861c44a0882a984ba4fa204dc6c5070a136404d428f85165dda13ec7790f0e111422b907883bf0a049e6416d86ee1af4a59818702da15f20d3c63f0c86069c2d041ab8c7e1b720d1d6c5171212345c3419b8dda534c08b41798f1223ca0bbc4d90c29045e67582f6818f07c4a6b40a189ca1004594408581c25d7203dc085075e01ecb5b95db01420214c02953f00ba4edc0ef891528e654440cd89510502588c52497931ffa443414791a880f702842e3807a81430214c02953f00f600441d78dc504ce097c02e84dd2bb623cc0d68439014251cca8880c727da169c1dc87b112a20a04ba783a1066e0a9c4f386b7097211fc8db40c7810a0284a88807b075e6014a9f8dc50022097c21c81ad09ba23cc02e8267066e08240cf8555018e05e4aab8ebb0ad2490a063c10d03450286008807b010a097c21c81ad300a137447995db0a820ebc02e82672a7e371416582c9056205dc08b831b2ed6031c22583a30412067c19b9557095602842be843a82ef5adc0ff87a31df2128a08bc2c90596004403d808504be10e40d6980509ba23ccb5b83af00ba099ca9f8dc504fa045caab866502f218e44f081770356408c9158443248506ae75584d1035509f6a998311034708241e28336822f536433081a3063d031e18a953305da298415a408580f60044042800d018e045c17396c311e61cea08bc0c7010a045c13e94f7001a01ecb0783a30e820b44373826d1fc6402a10dc68f2c3d031e0428011022e09f4b06969129ee1d9c1548061005a003403d80c704be5ee459482fd2aae1d0415f82d50de6103c1cf84df2fae47b490685df04350bf637887e50cc21aa2154c8272d860f3a13ec27d0022) (ReplayFast.packedGroup 6 0x14c3ef88ab10810d9e1aa80b30f7623b20d0c715148a29ac0d0435586aa2b3456b4355868a0f421a4c4db08210c762f995c127210c661fc83ae86270c049c2411188a60442030c01900c1094612884ff04410bb628f8e2a85a3012412e96b901320ba400f93b705da5c12140c3ed0d1e173416885b505010ae61808224828b1d2c1a1814484cf550c1908857110a0d220eec5d507d21a344f841a18e525812060c09d0181035e3d980d6818304a406083670c79043e3c587830de20772060c129021e099c0d0881b0181099e1b3927b0072578a123c449048d093666583a08483420c20d9081088241e211bd05d087a416206ac0d50046177c3fd88d1076e211c6fa84a50826028c233421d863a1bcc11641f782ca4f9a0f6c6b101a61afa0efc019007203120d1c019007203220c3c1eb0572051a0bbc3d90811029e00c8011014e0c1cb0e4157900217fa0a7c633049904a600c8038824f049c64081e914cd049e0f68236824b174c43388690196247c2de892f0ca2044e30186d882231dd432c405f80be5bb4911410582ee499203ec1ff07bd01b632790fb04e244ea02fc5df0bd643d202dc4d5212d011e3da87bd0f31006601a81f7003211a4092821c8033044400c801100d90066023811100b607dc02f896f003211a202fc1f703aa055c0828766808f044402f8047075a044402f801102260c4c18c835500fa2ca2089c11100fa04440fb93410022017c18c8b2882230444082845e822307dc4a241078fd21e62079c28b15ad03967d38400814347dc75586c6810b02840d1407f83b22d6200fc049003d01de226849c80eb099c289404783ee011c088811300b603ca023c12703ee011c03b8377025201d4089805b017a007c072825d00fe0b2c4bc407f85e60f8c02e4077808e07dc008811300be01dc31580990d6a54e203bc0470226016c0fb80770132041a03bc04704ba049c023811300fa053c05e805f00b601fc0fb81390022077c3938151059625e404283730f721f04760879900ed0536282814d242e174c90a414d8b9a0532089c047013207dc08988b4829b173c90c40eb81d63dd41f48f6e81d70fbc1f5914a80ff0994023405d85de0bcc2fd93d2808f011c0fb8cde808f1b5c0a6805d04820b2c02f814f024e07dc00883192f8e00d4023407781120dd403b8426808f13e400881870ece12b402384e51651017636b814f024e0b2c27c80eb0efa01fc008812700be5f1c02e8914886710342ff44318bae4b42083c6b5020e055a093c113024d10be19b86ed0aaa067a050c0a12d8905de89a9267118a45920aac5d302ed049e0fb842f02aa049c09287272e9a10be02f83ae884f3ad4723870b1bcd108e7e484531f89106e229843d211910067ce8f91088a3cea05ac019095a152a00ac01501690f8e3e187a0876326141f18ab081df0ec407743fd8666218424d43f7a3ba178486743e38aaa2eda1ecc3d908050f4e51a8c10879f1fdc3a1861f09dd00c61188030822f33ac08b43cb862a0f8a063c09d018d00c63478030878f1c2439e42d1804a0b421dbc6670cd2211a05ac3c701690d862e0870d2d750d6e2d483118e6a1e82187d4cd043e1f0c3f942678f660c3a131d391055a1c7a111c01901de12c421740cf84b2033c11185ca81734aa488480b882a30174b74803900db0ee4be3405dadd200e41ad82672dd200e402d8313062205440a783cb076e01b4acc938504d2097c15895570cca4f34952846f1652017437640f3813a0d84237405dafae5c5402e80f2816b02d423b406d80da0edc272406d80860f2ca6c96e900da053459493e90482098caed406d80da5ba21e5c3b708010ee602f8038876f0034b744047ab7e011a05dd41f049e512a05bce89016e02ec1e943b189c2557a1d1cfb3046243ba1d0c4bd025509560ff9794822f14ac08b848b1991040e12a8102850b0cdc19f83a12ee20a145e243a18516076205cc47308e202e47ac439f9d36218421740b5816a22b21c3c53b0a91056e0ad8408819b48248fc914d019a447a0eec1dd0c4901764f3860b00b90e1674d9745066a0ccc3619630825b04b41d8431ba232451c8f880cd23f50c4618e8038861f1eec3e187c70a5d0c06189803885fb32046298af285030a0432a42f78eb614d2178d119224e44ba175c6f525d50b461f686cc859b0b34183830117fd0b3651e82fb144d0b1e83a81431f0d0ad604d8582851b1e447ea428381060c3a140d2d9074d09ce1d383b70b21091e2ea8e39267108e637485ca83fb15bc06c41f3a70e46a20e9caed18f60cfc62741d1845e08ec7ad41c3875e45fa0dcc5d50c8a0ea20d5cf790462430a06dc0db230a2df48be405d95a601720d4c55103fa10c20cec239218d066e7c28235219d0646b7c81911f760fa47cb419187de0fac906415f8be611720a5c72105e10526b5d936e8003000402a41198c261eec0fa40fb8dc216c436d40e7a58e4a1c285850d0bf6196a06ec4c1044a442411381332fa501de1e5807680bb01746248343196d033eb95849b066502fe378976b02e502ce62c8c87067e2be203dcc1316da082c5ea403b807640440c78fce80bb2b4c570403b8322062c840403980f6017403094f7002200fc01d803906e60de41bb87b90f960dd43e088f304d20974594809d04ca0ebc3768ec1073e103c03680dd2f5a)) (q (ReplayFast.packedGroup 6 0x1ac44f4409b85860b2c02d82c921520a5c158809b276e131c12e81dc84831dc435888c500c218c482641dda0c6231482940e98d26413c462905e8137192c3cf90a90ee209045c6809b050e0a2c5f494dd190d026e85487710c9609043cf80111a29016e16582c921520a5c3b8864b058603a49db825d058207743cf82f301360e1402d869300220b6a02dc05b20f50b6e68a8c6706420b6a0eec0e903ba147c04e82fda63e15e405881ff0345077615882c304ba01e424f8335058203a49db82cb059242a414b877103ba18cc46283210c960bf4849907d08921a4c62c895918a90bf685485d306d6568c349955510cd07769db90a90ee2192c825904f20a211242678cfb03ba2564309879920ae098c3f5840e85eb42ac11f8f5485e71dc44628cfb05b74154229904a81d3131c14b82cb059242a412e82c1118a03a4349904e85830b24158906281d3131c3b885d30d62231436f8061125e24cc31688d1123e4c3c32b85151b56414428f9055089a413a030c5d301d21b7a01fc03f07f6018215cc38f05b50a8e42385d90c4d0a5e16482c320e50a1636f93bd12b90a063778432816b15f42bc840d0dde02d42ff4273862a0e52125c71501f508ae03c86e309ce2c9a114c02101f22094411881910160154004808a844b034c3588f32836f034c35881b6843b48dc21b9244803709a400d41f78a8a07da0dac54f036900f601e82b882eb05d414b42158456170418882248417173413941fd86f60a120e9d2a5073d072e23f88ba83931bbc3cb41bf80222ca20dac1eb071506860d087e10fae34520d0cc830fa6321a0cad4b70bfa534a0b0d4d5276d054622283dc82971d2429e898c808307541798040826b18cc10a4123a72216840a540cfa54a033c0e64025804a0a0208ec18f09ae046e01580ff12020eaa083c0af034502de05b94d281bb29ac06f848b06e103662eb86de81870ee406240b587725ba2059d19d1ff645cc8cf906b1bd64652054c0a9060e0c3462440a994820c2451e408985460d8203ac0a71d550146004802d049609bc11440478a3a08f411d8f8880270474028833f002600645224013808e0be409c811d06aa02cc19e91f70026210418f811f0de21f94054833f00ea0bf43f193d1189e02d4625843311ee19843fb856106f202241058bc2816b011c009807505fa210408f83a1018501d60238139002657b418f4013823a06d40238315027200e48fb811d06aa02cc19e8011062e05440098c6b0c56014c03a81fd03a603dc1648f5680eb47347d7401386aa02cc02180470022054418a831718ae036409c803905f204740f1807505fa037463e85252c3a068437686cb299a031400987270e2602d206ec3cd10fe0ecc479961c80eb0d54a4180b2808f011c0a883550166011c331811a808f048c62b80d9023a0d5405980470d961bd40e9816100ea210206cc7d901870044bd44075824604e453591f7023a0d5405986f503a603dc62b86cb03c60ddc061833f0fba0a2caca97a918a21f9c3c68713259e04d4a33819503960a843a995bb098601d2061c123027229ac08e835501661bd40e980f70d96315c0f180112f520c5c3ec959518fa4b3ca3382c1272241ba023c12318ae04740f1813906aa02cc19e80d700225ea43ec91f714d60c5c06c828b008e519c17a849518fa04c495d8727009a57e2023c12300220cf41aa80b3008e0c5c09c8a6b2f5247dc06c828b18ae1f640618e87187e0db408381bf179603743368c7d0df6525cb3b41bf87aa533412840d985160362083cc3f067a0d54059879f0e8e1d340838c7f0ad2004a0dac33f00a1030e1aa80b3067a035c094939105ea1fcc0e281d50132030a028c051187d061e37881570c45048e1aa80b3030e1984091418786aa02cc19e8118823b2b5c028c0110235004e09382fd06aa02cc19e80130fca1e7c29b8c570b3623ec98b87e72f521f3c0e98051060247dc1458c3f15ae29140b192fb2379014619e835501661e7c29b8c570b3623ec98b88f910ee23f44a0805102375ea414591f680a3315c19e835501661e7c29b81d3136a30fc56b8a4502c603dc8de91f7062e29ac4789677030e51ac3d38c7d023a046c02892cf09920cba06cc841023e02a462b86fd02720c1456b8c3f06da26cc4da835501660cf43ec815101b2129c63f81fd03a6058436a86cf117e06fc41885450e9a161c0b1836d107223ac48591bd282e19ac333866900ca201206cc84102a202a462b87d90d0e047c37e8139060a2b5c1aa80b3067a0bf49e881d301b214dc18b88f082a3006401c8019015229ac0a883550166198c13482550dd905461aa80b30cc602a418b91f7003229140218c572f521f6432582fd0a1231e447983b3086a0f34635852518f902a61aa80b3067a1bc4af682fd02a2184c05486610fee07d418a81b506f20724044415186aa02cc3a98c7f0b0e1ef456b8c3f02c60db42ca81e706ca0d9c635815118fa0dcc10e8a4502420dd42cc88f911ce201ca0b809f08160044bd491f7086a0ecc1da847918f10e8617c927d23ed0dd68e687fd2f950dce56b81e70b2a0d5405987e5187e1bc419e81d30026258433191cc82a30d5405983670b2a1f94378833d06e6004c33183ad02a222f21b9c35501660d9c63585950f761f94378821d2f8629143fe952323ee5ea48e682f9062a) (q (ReplayFast.packedGroup 6 0x5648a2805f04ba456c8b48771276e131c01191531cb244141c780330d2618cc01f97e100c2015448d85b70d561abc09f813b0ff6059c1e083bf0a02119440a4001804620a44088000807f1dc42e98809101e20343fd8927123e1b7c01f85b90b6e5f8423f83be80bf4edc263802322d2174c3b88111280606341b4833b00bd06367f78ff11df21e7c0d78ff5089a2be2088c18b1fe503ae07582b1229101ae075806b05620c648a440eb85620b0c8a2800305620b2c8b484db0046082c2e983a9112e234407584151136247c44e89270ff601ac3b8961b00521c542dc85b7031a0f048a882171fda06e46d181110d0e453c8aa85a12ac5085e22b803e831b000c15882cb22d2082c3b8961b0e2a136c01185d307522274493806b0be21894343818d22b503ae2c482b1059645a400184db0046082c035860105f203ac3b8961b00521bec2dc86ad1cb206e4345869111fd084623183be84170ac40029166840716dc73840eb85620b0c8a2406b85624594158806b22c60ac41659169058600140359167228a1dc48ad82c3000a0b2c3cf868d089a1a8468a406b856200148b3806b0562456c15882cb22d2174c00182c3228a45248b28771276e3be434684c722c228ac6f589331fe6247c12e8d85220901ae15882cb0252001400182c300d6459c8ad91690692227449384db0a0a00ac0758771228903ae349818c812701f498f406b873a03ac8ae839d07da03ac7b8402f854a1c2c0f180cb2bce058caf086b101a6081c26d802b071a080c1968633108e00bc04985db0acd00be017806b0ff1080e37e836f023e034c103802b071a21ec43e887910e225040e0890f1c7a58f405185db0d1218bc13b867083df1c741ee41d99802579a0cac0cb2bcd01a6318806925c6519420c406f864201bc0a7418d8712091a0aac155031e062c81a4155a01206348f2409b89b2026c3b781ed02aa3faa092d1e324da1dc49354105820a4772089c6b12669026e013809a81d34924894915b248e23148e740838106401a01ed15b248e492401e91288137008c0158f3a812720fc4a3963c811f174c2eb91be810740cc3b8903080bf248c49b803e80b7024c39c84d724c500fe3b885d30f3900ee8a4921123e606dc88d402988620e62003c5cf000d000e1648003000a429a003c77309aa0a12002c26903bd000e16582c92152174c14b87710006001c002839d007e115c01488c3001a00ec32b89231242227c49383a70db20f6c38a805f0c52235402d405f85960b2485485d3000a00fc22b8029052e1dc401d86571246227c1d38007001a0e7410b83e9212900ee164864b2d2a1a1c16582c92152001414b8771000e00fc00680291186115c1ce80030ba600ec1d3889d124e1b6438a82ad0c4a016e2f785f1098e42a484e90a30a3e093201dc3db0c4e04a42f89086801b174c36f93bd12bd001600682c9000a3f3c16590a9052e0ac47e6803d00763f2a006c2c9001a41fca9f800700060b2c16490a9052e1dc42e982b1276e131c36f8933123e008402d805f118a0da41dd405fa09e1a3482b405b8ca6195c3198451209d00ee00180218c8e4edc1d782c305620b2404192ab1c5607bc14181950d060054a69883d003e1a9c111400d800a0312003c2cb059242a4158800680070b2c16490a90562000c003c6b120c5000e164864b000a008413e82cb21520a5c3b885d300061b7c49b8933113e247c32c86311fa2257c83c400385920b2c16190a90c960a5c3b88005004209f4001853709aa06bc3cf803b15f1000e164908b0592192c002802104fa0b2c85482970ee2174c15883910c62196448d8923103a000c7e7905900d2081c00392e11e9a1764006831320ee0ae481e400385960b2485485d3052e1dc43258005004209f431886591242249c36c87151236228c20b891f07220ac417c803f00524b6c1ed805b20c6000c375405b85620b24314939d0bb2241c1018207207100fe16480051fa9008600282cb059242a414b877105821ac4010803f0c6242a42e9805b276e131c36f8933123e19642228fd280b7174c7ea88b9124620749728f52807f0b24845403daaca2312010d53f007e0b2c16490a90582001414b87712116008422284371fa5008631883910d62081c2e992e10bb20c4c02f40078042023a002c2cb059242a414b87710562016c04d80051df24edc12e84c701d2090482e90610c621abc030400580b60b2c16490a9052e1dc42e982c30562001412e80070226417482c90491b46246c491929f113e250c704826f207200f48848f4920b60f844a44113850e414a003c237000e18cc46284c706421ac43b885d303ba220448d892f068e5f8436c837b0d0e1c5413186250bb20914ad8908905160e140ec4007a09a10f4825400580b60b2c16490a9052e0ac4002821d046e097435887710ba6001c83c904b222e0c840ee8245123624bc08997e0800f10f4826863303ba246c34797e0800b026c29b805b05960b2485482970ee2174c158825d042200141dd82871246416444f958b02523d22002cddb209241348258003871a1ac410387710ba618c46d1812525c2246c49085db0bba228c49386df0db2133c38d86070c0618141058003000a001c20e89ef06de0c8c474851a850f1dc42e986330776246c0eed29f01960772108d065211e415c190821083bb) (ReplayFast.packedGroup 6 0xac000800d0baa008c069802106060ea40c5889720664a7c065825d22720c8431980288043008417c82c905960b0c0018129007e00ac000800d073a008c069805b025603dc0278897114200bc40f913904ba0bb481990692475008617c82c905960b0c0018129007e00ac000800d0baa0e7401180d314a6016c095802124760bb489c802f112e013e99c9248805f18cc190929f019600a6124829904de0b649b7813521f10086001803f01a6175452982c9059600ac00080230792225c450929f105601bc07c913903160974146400d873a0034375805b004248ec21e802480430e7409584c705da44e41c28321073a10249248449189500362ea802301a60c0c1d4818b112e2264933903301961ffc12e91390642080c14e400185860b2c8f0802905860084001803f00560004002808f23761ac401180d309b6115c4af800d0a86046c44b889d0ed6032c49395e12bce54f4017838d07da013cb1e832b29e900a600282c323bd008600282c323be0b0c8e78001005611442e98029075e0f6c001802302520014161840723ba1c740f7858d2396433c0109109222a09bc99b4029875e0004001802b004600fc069800505860fe48ef91cf238a11441c7803309924454010856d2582472a000c2c3000a477c00082c3239d000634982c3000600fc015805100be0fd400080f70052026c1d783f907b6471401a900704ba44541e18461219e472c016c011034e0c749f0901a80530fac01440018586000c01f80d30056017c16585d3004604a41648001005a17c4a4680fd105224dca9e87150c5200440ad402d80020f9438591ba8003008c06983af276e0fe41ed84c701fa0004411886b1016578402a82d9005a5f444b6405f80be4edc263800505860ac4165900704ba04141618129075e101c015911505a200c4867405f85860b2c164948d007e000c01581290586026cb7e802f9d4600a62e986b1004600a41a497670ed61d9444b802f1131014616180650c6601ac02883af23750146032863300d6174c01f80030056008c161805100be07b2028c12900ca18cc02884070ba61dbc204803f0d62000c015802301a6081c16193b7098e4cd407f82d910424a1c1fb88470726476c77c91d880a30b0c03286330ba600fc35880030056008c0698207014a0ebc9db83f9098e07b499a80ff0ed61dbc410882310524a7c40589372a7a1c5407588470bb218941d783f90056000c161805081d70e3c1c991c71df2470a028c3db0c0218cc30e805101cb008c02a960300ad0146028896c814b0194319806b01370b0c8dd406b8ba600fc35880030056081c161838d09b6240c152882110520f6c1f68847126e1764a9e87150c524772032c2c3222a0974803405f898e4edc8dd402b800600fc094800505860b2c17c805f075e01ac04d8f8d1b1e362c0478f7f014a090c015825d1e7100ae26d802b071a1ac40698457001a257c2a1811b0ed61d9444b889d03c6060406589272bc2579ca9e811f288e1bf443d887d10f221c40e0890f05ca01943178212814b04a402f83af0586026c7bf806b05963e34001802b007e1ac446184db071a00140478d8b1b1e034c10382f91ec218cc07292cd0a86046c44b889d1136078c94f80cb108e249c48f95e12bce1b7ca9e811f06520c9c3b580eb032e0cac96e95d9014a0edc2b340eb8dfe20e441a88711212179417240e580d60b0c04d812900be0ebc7bf84491f05026e09482cb0592000c01f805f00d6026c7df83af0d621dc407284db118a036449b889f259a11247b240e58ee21ac40698f63118a0c840db84c709b23d4473281d91f223e6428f8f3b02fe024c2bc409b80d6017c1d78003007e034c094800505860ac416582c901ca03ac2e98771023a0a54088809b1f31047612e8f3681d73e7c7e284230baa0472072c12905963efc035805f075e00fc09480030d62174c3b880e5125e1b7c26d8f9681cb01ac02f83af007e04a4002800311a209740728f3b1bd606bc7ca40e58ee21ac426d80d9001a24cc48f8da31e7a38ac176851503f63d02035c05f075e00fc094800500060b0c1658fc91f163e740758f6d00d60a54481877310424b0c7e188d1113a4b3412e80e51c560bb428a81fb1f6d03ae165800502523f24001805f075e3e7426d85d7007e0b0c7c583212bce21ac065889f125e0d24a9e8715002218ac7e383e91f6101ae0c5825d1e8d017e00281291f7a04a41618f8507b600fc094800500060b0c16582c900be01ac35885d30ee2063407581671e76062c013826709b23d8c7cc81af85da03940348f9082cf1dc42e993b71df2131c3cf8f37035e009c57c8f45089a3cfa075c00307b601ac01f86b10ee2063402f812901d605fc0c7825d02ce4edc77c84c7118a3da20b3c1671f31063601584db0051059e12e8f63118a06dc2638f9102b3147c17e40eb80d61dc41ed803f0252000c15280eb04ba3d8c09fc32103b1044601f812900063e6426c88c504ba3d8a075c06b0ee2174c01f86b100be001400182c305960b249db8ef9098e1e7c36f893903b2221c1a58f4b15620a2c00889de80d704a41658fbe80bf00fc094800305963efc7da84d31bd623147a1825d1ecd009e013818b03d900fe09482b11ee60ac401f83db075e017c1f5914880bf0ac48ad403f8006082c15882cb000a0b0c164806b01d6)))) (q (q (ReplayFast.packedGroup 6 0x155c0088b890fa64fa4a0e824316a60114349816e807706f4016402f805e1b44017803b007a00b201fc25b008d00f69f4825f017d00be0168679005e00ee6898b8b05165364642402f805a19f43408496805b00b401780318002139a017c359005b0044376402b8002137a013c00105ad008600c801102462542007c41f27d10026167803500020b543b380e301c203c405680bd015e07540e381cf013e0064008808707020424086825d07fa4edc02e884b00120fd414786ed066e103c2c581e30ab6066c0cc807f034a2cec41a836d02c651f2006d5ed0b01002601a8011015e02f40e3838103aa01740e7884b0012004c0588019081e07f4104800f00421124267800d234500860088021230a4304349807a80430064006400f806a02bc05881c70702004410481d500ba073c42580bd0042438488f9187019a3e7c11a800e8043006422491b3001b57b44a84009881e07f4178800d0042133c8b483a30011008618d90d922fa0744007c271045500367d5919522b208ec004c32100fd001e2f981488007039c174400185960b0c0018005025200fc0698001001a003c01087630ee6001c0bf818b0686579c43588d900124edc263808324c2097477c913724b206dc0fc92390a2a024c2be4007804e003c002920f0056003c0038005075e0fe4912402b8056000400680210ee61db43b48027001e001c001803f000a0be4016920f0066180401180d3276e131c9239261022603fc77c8821104620a492c87fb11a2202c49b954101ca015ca9e82310b5a08442884021801e001c0068001000600ac011803f01a600140168009075e4edc1fc84c70042044c07f81d905b2209441188290642220c4058937069603ec1bd8715063e04e4018802f224500c60038009000200849db84c7000600ac011803f01a603fc412888306960dec006811305b220a449b80fb0e2a0c7c09c882310160014007802d075e0fe412e802f04524062017c03300a900860078001000600140c5802104ba40c2010c0030002001401f800d000e003c00493b7098e0ebc1fc8915226e0c840db95e72472032c03c8021125e092a004c027001e0022016c3db075e003c09480051111009e0078007001a0004001802b004600fc0948005073a00b40088026805b136c2eb8dbe804f0f6c31385f10365003e003803f001a1ac400082070006174c3b880270d0e00b44978937113e00bc007838d031a4b341ed864d054500be0008027000a0ac4165802f04ba1a4c01e402f800600fc00685d300021dc40158023276e131c0f6802705860b2434983c4801f000c01f8001001e0032016c03f000200342e987710d621b7c26393b7001a000c26d803f0002003e00380270d0e00bc3b885d30d620c8431995e703ba219c49788550db2053c38a800f0c4a17642b24027801a000401f80270c6607740164027800600fc015800d0ba600043b886b10046009c01884db031a036414a822500a624bc49c80cb10c6579c19f8290804f000c01f802b001a174c0008771000e1ac401180d3040e0ebc9db83f907b6131c2d5802703da089436f80610312060c09d892f0b6a16ec31880cb2bc20dbc01d901704ba448201dc7fb00660efc3fc80a300e100c6001803f001a0004017c2cb0592446c12e85d3005e403a014c01100322842003c051000600ac006803f0d620004018877100b6013c011805f000e0ac416582c924160194014817f04ba04fc88d402982560974014803a80cb231412e911a80b70144000800d00621dc4003803f0d6204a4001805b09b60634462825d1ed5017e3b885d309b2063c0f6405b80a200040068031000e00fc001805b2bce219c48f888310aa1dc42e9825d068e447431986530512092202dc051000e000401f832104ba4472028c001001a00c4003803f0d6200ac00282c305620b2c1d793b704ba131c08287710ba64edc26386df12621ffc1ed868f1ce216d40304031800e000401f800504ba00c419091368063001c12e803f001a0004001802b000a0b0c1589265226e06dc11f923903a658440184009800a483a003c00500a2000c01f802b0002003400482cb029a483c003818b01a6136c181811b07da0a6a003c6b10046034c81b901509b60fb400383030752013c0c488970eda50640ca4051800a0b2c004814d007e003435880010252000c1648771005e1a740c6900e805f1dc40c5802704ce00bc14a805b025647cc176911a809f0fb40c6402f888a01a2016c91b2fc10026001803f001a00242e993b7098e00ac00087710d621b7c499891f12621ffc01383af07b640bc3478e710b6a5f82004c3af07b6003400080030056008c002802d1df200bc81892590316392c41288231032202c11f808b00125322017c00524c900b69db84c7001a0004001802b004600fc00282c302aa49843b981ed0b9e4992010c0110b425a8c479842c801b0b2c0069211276e131c1d783db006a0084015800505860ac4027825d227200bc1fc922701d21a4c23083c3247600b487c403180222d62017c2cb001a484412e9139004200ac001812924ce00bc913803105a243e2027c2cb001a48449db84c700420004001803f01a640cc0c5809108a24922017c0232d6900a62638158804300141659268801b0014165926900560b2c00683eb2491003617c82c905960b0c0018129007e) (ReplayFast.packedGroup 6 0x9cc098849501271c9cafc409183d61f6c2cf88fd11c254a441886fb28120f9caf8406b8fca1722032c065002900b600886270be25b0c17383af0002077c479800d04d2406c06d801480374edc000809900220244a8880932bda006c1e5830f00d605b48cb401b813a0064a8883af012657b44fb802d045a187c04c83ff2d72004404883f9010e0e74132825d0036057c13f97090e4e238c01380ed09ee14dc4f08015033e102c10485c30309024ea8883af07fe5ae400c8011012216849c8901b05ba254413481f3002902461d783f911e617b400886250f6a1f0c000873e811f1dbc8e8408b942a544c50840838c9e005203fc48d2c8501ee9258771249901e61e9898a80eb0484b284073843e0f2a038c0ef004d01be2d5883e80db15d4985406b803200e400680c480d300640088ca70032004418382fb146d019610e924e80c30f5400c803904ba095202fc1eb02421bec3ec9643290250dc47e88f90066250446081210df607aca408ef30fb253ac43f82bb286e1abc304802301aa584a02ec3b9205100d601a810e80b700d42e8400b806a002a029c0352b7101461178f5c808f00d413d82de8043004403a400d80025444132826904ba026404e8021008e017402d8051000251cc00640518002014c00a808700be187caf6875b0b021bccaf680150252021c00c8011000224449f4828f00a24dbc38486bd2c5a040445982bd0c92108410496f680a3014435e839480bf004417f82e7129a01841d2805080bb3a6c029875502e5014eaf6857c808f00540108129013a026412e826904ca021c000951100320044b9f805f0352011c12c8e9b00c20cdc2af805d00a60df4032961f00da2c9a032c23b045e3d7a02ec01500220cdc2af8019051e3a6c094928726de17dc11385bf261e11c402e82c706fa019411d823d1f810196b0f8b270c1a072c5b4405d80020af416a85f90669011e00a8129010e0064008800100ba0b540048065042a600c02393e90f6a19f442783cf1299011e0d4833726de011c2af81250d3e086c8f24065a79a014202ec019035200540088065004e1bcc373858300c2156402e828e80cb0afcaac84f7276e0ad202fc01500021c2435e83cb02821fcc080821f057a0afc147805d2a4210ba02ec2c7054e279c11d80550c9e3f0a02dc02104d209940008118804309740008099003254444a886bd2c5a01840088371025209a4132828f00ba016c01082bd057e185c06b868f0fe64e4485281432c75008600c89510d7a04a4080802105de035c4ab955d080a3e3c214405d84ba000404c80192a22254435e962d00c200441b88a6b013a017c02e40618e6a4fa202fc3370abe015202ec00101320064a8889510d7a58b4008837114d6027412e8265010e017c08080cf0f864fa402e405f86e2254414f82a106b60176147833700aa078c32787d3283202a403f405b84d20994000973328d208ca02ac4cb0b5d014e0088019051e078c01c819b2c3e069432787d302d22da2028c011066e00640d4855f051e078c01c80470336587ca61807e808f06a41a182cd054d01160088116807f078cb20403d86165c8a01dc2390f3d00b63798910802b006401c802d240600e401680af2dea077c01f804f04ba005438a8011007a00e401d8001005a4f849e680452722011a027c26503bd011653580a0807f00e4a4481df005a093ca0f87bd04ca0ce201ec039000200b419e803d291202ea01ec33d005a02bc27396f5002500ee016802f83fe041a00ac02d29ba04a40169029007e14dc00881df0132021c01e8045005e04a401680af2dea01440d080190076049c02780550afa1604029801500be4fa4a0e824329525eda00ac1292912026400885c10b8a0bfc3818757095e1b9417b86c92036107c0318015055500fe00881df013200f40228129005a02bcb7a8051034200ec02d805d009e00fc02980610d063aac053828b07ad018601682a903bd017e341867d1166045a029c1e5068a0064a2893f311f2241401b887711261af4029405d997600ea02dc03b197601560088129005a02bcb7a8051003229140f18c8303be021c01e8045034209bc027803f00b630fcba3805480b700b4127834f00af05d412c835a80ab167447d8929262e23e443b8013187e1d2c0b1814525fa4dac0eb92f926a6149caec96272a79014e00c8011068a0dfc17c803709420504149936b2f6d01160228c86807f013c028803f0aae0112028c0511541013e29f8b86808b34541458b8c807f040c640403d808600d4017803b005a4fa449e82530be616ca017c02f00772e2c01680111a260a2ca6e8c84805f00bc0168011003202bc01c803b005600fcaf6803d009e0114078980329ba14fc093839700a2014c63d8c87036a23ec98b8219187e507c12787b50d0219f41e3821480a7014414583071a2a0e6cb538cf680a303cc57a4045802200b40228af50516537456b40458b02011417a812d072e1572027c019002200b4534828b29ba2912022c011005a03dca6e80aa807f006401c82b3005900f600c8039007600b40de93e9015e507401e81b10026000401f403d855200b201dd5ed0032281c01c802d015e5bd455081e3171a00445c38557007a1a0c01d8eab1702514407b88fb262e08645a9944d00e60be4ba18036807b2e3400c8039005a02bcb7a8aa1170e)) (q (ReplayFast.packedGroup 6 0x5e3d1800780862ab40128b9f06f6006401c8007002e01f42b7856306e22e245cb8bbb175e58aca63801c800f14dc0128b9f00522ecc003856917122ebc0358043155a1f8c01493af004a2e7c37a8363106e2d6423a8b3302ca23f44388831120a07a4030837d007e03c40138293053e2d24037827505c100fe00c8039005200fc03a9298800f00641bd8043155a2ecc29b93af120a224c5dd962b000e0dc2021c0c100862d640128b9f00be07c404e810b003200e43b396f480bf2eec3a587d7004a2e7c01481e9003215c42b58bb317122ebc0b58205172e02c401c96f4808700940538b9e804b01fc5a4805f1766005c01280430ae62eec36981ff005201b45ac96a906a205c414f87b10f7a1d7c1998baf011a2e9c40d833080db017c5d98017004a010c2b98bbb0da600a400c837b06e207a43a5834100da141a03fc05f1766005c01280430ae62eec36980290fba00641bd837103d21bf4b2e8d9d01e20d040638b58808700a402f8bb3002e00943ee801906f60dc455680a901ee1fa45c4800b02a62d64021875512260334056405f86f600a400c87e300fe0be4b0f81ad155a4eb49ca8b5911fa23e4b2b88e111ce017c5d3407f80da00a40f493af03be021c04e8aad01ee02aa03ac087169239bc741405f805204843f1837b00324eb403a93d116b22ebc457961e802f57b45d9800700062ecc003801700be2e7a00bc00700fe005c5d3800501022e2400593f3067a0a045dd8345035a2ab202fc7e300520c540d68b492d662ab2003c37b0052006417c961f0e1207d40038bba802f005c3d68b6c802f005caf68bb2802f00a4000800728e62eec17f809e800f1d8c2ca837b027200e404284c700060df4b0f800703b62d6425d8aad02c6109402c85d30aae0fcc00b805e810b04e401c837b173e000cb0f800703b62d649d68aac810316540498eaa80ff01b401495ed1766048417c93af260e23f419e883110e20abc07882f9062a1bcc5a480270e02514a036c00b171101ae2ca86f5010a3aac02188f3000a14940368ba7076600145c4800b155a53645b693af00d623f419e88e1050254a4012406b80165b2c983802505f2028a030c01914220deca2d93f3004a0be453a961e80bf4e9c98c93ae80b70004a88403d80d61d04012403b8ac601f4215400b835a14dc00587a30761002e29b805b00fe156c02f8387173a032c00c8a0f03c61d4c01d8661007a23bc3fb826b007239bcb5e800a807b097c325801117662dac3f08019141e009406f803d02fa30741bf888d111e2504495806116f2021430587aa80c30ee4a44403d96d64abc1ab8091183a57fa01dcb6b0032283c0f18061004a037c040803b014a4abc9f88091255623941ab8893183a00f2052cb9500223aac5d98b6b0fc20064507817d02f630741bf888d1122238446480911c82102c95596df28be4fa4598403b816212fc01d4091893212a4a8a8ba4807700440cf93e103be094c130803a810300445d9862b2c2101fe02d8aab00bf1fa429b85a280b714dc2aa853b0a9a261c3a9801913d607ac02d81c9004a1f6c1758aad0916590c47e88b11282033c02f84f301aa0244b1e8453154e2a641f884a92ea5017e01289eb12e225cc02f8aa709524b1c06580bc80b7198c32589eb03d61d4c556848b01020f6c03f88fd11c2035447780a5154e0484377805b0df21c14280862709321d0416284f680b7016c4ad97b281ab2ab401284f3041a033e17c830b26f62a72040c753153e033c55384a9114a14c472087c30a4a0202067ca9f155a192c4b88973019e2a8c28486010cc253644288a9d004a0c2c02f40cf877202c425f8719261a09a4737407583ee1e9c03a40bf929a028c9c840bd92a202b618f8002815300440148b6d155a5b045dd40838806006c203406b86be000a030c6ef00d500f60f4803c804b00945da815d00222ee45b78289166a00945da80bd00c2020a012c011177202b40548aaf004a2ef40678b5b00222ee43a5834303ce02fa067c001004a02a40088083069a139a012c02500222ee4a6c8b6f051211d459a40cd86a61c443868256804b2d6c01294d916dd00960548aaf00222ee41bd833f00322e2c245855527e60a2417c8951166a0f5401282d281971d4c2b4835c8153004405480bc817f2e2c2a9918c817b2ee45b7828900322cd401c82b2815b122c5c540ab91fa23ec4189317028e06ec0c94083977a2dbc557834503ca1f5c5dc80ad00320a2401c8b3504aa005404380830abe193ca0c80aa815b2ee45578b6f177a2ed400c80ad0d26193c5358998817703d4aa640ad97722abc5b78bbd176a00641a281e5041e122c45488df028a2ec44a888af16b502ae5ad88d31761024e1dc80b127f204bc09980928153000409b40a7822a031a052c7071149001e384834f2e860a7c0e696d1283e001c9ab40a386c6061a04fc1f50fca1bc41b187bb0bde0ef2041c7d3010e020c0b44025843e0942001c00302523dea001c1df013e005432584b5000602848d34003804a18040014025814600941d784b4804b070c05180252351028e1928087009a0312050d19703be09a400d91a92aba469422680148007077c1dc91a7080e1024001809f84d246a2001d1970d1a17341dc8f7b07b65ae400a844d234a13b477c906d004616348629109250e000cb1682208137) (q (ReplayFast.packedGroup 5 0x440078087013200542448487003a52dc34193e12552534c05b8027009229fc3bb824304a6098423686b311b600c40298097205207848e68b1918c60cfc0b183af2dfa01dc0cb8017106a53446b5401d8036002c01780448037004400d800b001e0054244800680370064008800f0072002c00a848708f6122402d819f00fa5e74648400f83be003c00d81be801f006401c96b903be02640059029008a52dc9f092a929a602dc0318253261e007c38984b70a1d002e01f804d018a00fc026800b075e003c0c8800b0059003e01f804d04d2006c12e826500160ebc00a94890132027400881bf279a4fa4007894d0f7a019404a8339047e2d42005c3b900163eb200dc2650061002e00d83b90016102200dc00b0036030c132800109ce097400a83b92912026404e80050022003406d804b22e6127c19c82a7006a055c0ad401b8186099400084e704ba005400d800b01320ee40028011047600a48ce80db017e193c00780548037002c061809d0772001400880070002008c01480150476099412e93910b16012c27380bf2bda02d474d89e68017030c00e801500ba0ee4a449203073a006c0208025008e002c05781a303c20044003809d010e00644f5808b1406283c75982e31402034447d40258772480c1ce801b0186027427882cf004a473c01982a6803b030c0218001003a0034836401d873a006c008800709e20b3c00e802509ce0152021c041077203c4021804780025bda021c39d0036004400c808b29b20a3a020c13d018500f67be91af033a00f2019c24f00ad009e341941e804b47f416780050049007601391fd059e001401984f1003a023c8eb4033a3aa13c400e402789da47f200ec4fd00f5006e00e801b23f90096276879e80370004012953f05aa006c06240258252008a00ed1fd008604a4000801d0047008c11d823d1f5d008e7bc823f233500760008129005217cc00e82bf00224e4439786e7008e0104188401d800a006c0008129005217cc137801d056e096c4ab802304763eb2011d10320da3de48ce918922163fec89e8023071e00cc0698024803b009c13682532d0602cc11d801c808747f40218001025200a4884812908b1010e00080a1047600fe0948fac805306ac11d8050804b019ca4c95d8803b3ec47c18fb31e9e3cfc6f58faa802f0f6c1c1894c800f001c5b68359000e00c45b64007802e001c0128b9f0dea0014b99401780862ab4012802903d20dec00c8bbb002e2ecc2ab82792c9e23ecb0f9317003a2ebc4578b590976016410c84250ba602ea00ec27911f624a498b88f911ce155c1a287d703d23a043a4814b27ee4ffc07a92f902a1) (ReplayFast.packedGroup 3 0x9511000604a4003800b000a003404d8179017211ac88493092b9601ca002c00500320022005c0050042002a004c009006d0036044962d038a041a004c00b0032004403c848b00d2587a003c0050016006400880dc800b003c09480c5000e0014af6804f03fe04a43d1948327da1eccb5c9489019201f448e8767001205dc28780ed00e1001e00295ed009e08040948013091e1e8c9f681610f62077c12e800d01323be4aae93b7291201f401d974f09d200f40158006802704a406281290f46557404140078022001c005868d23ba0874009400f83be006c00580af282a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34138 : (runProg 6 (evenMask 217) (s34138,get4 s34138 0) p34138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6429 := (m.poolC false [24, 43] [30] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h72 h82 h86 h88 h90 h102 h104 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34138 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3324,Z6979,(R u1 Z3 1)⟩,⟨(R u79 Z794 79),(R Z4925 u84 84),(R Z7751 u104 104),(R u79 Z794 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5589 u102 102),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2647,(R (R Z6151 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z238 65),Z3598,Z7133,(R u65 Z238 65)⟩,⟨(R Z1179 u88 88),Z5043,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2035,(R Z5721 u102 102),Z2035,Z2035⟩,⟨(R u127 Z2850 127),(R (R Z6476 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z485 u26 26),Z3762,Z7397,(R Z485 u26 26)⟩,⟨Z1402,Z5169,Z1402,Z1402⟩,⟨(R Z2212 u44 44),(R Z5804 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3037 63),(R Z6638 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z676,(R Z4208 u84 84),Z7648,Z676⟩,⟨(R Z1653 u88 88),(R (R Z5278 u84 84) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2400 u102 102),Z5958,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3208,Z6830,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3412,(R Z7016 u104 104),(R u1 Z36 1)⟩,⟨Z961,Z4963,(R (R Z7787 u44 44) u108 108),Z961⟩,⟨Z1911,(R Z5621 u102 102),Z1911,Z1911⟩,⟨Z2690,(R (R Z6276 u44 44) u108 108),Z2690,Z2690⟩⟩,⟨⟨(R u15 Z314 15),Z3641,Z7162,(R u15 Z314 15)⟩,⟨(R u90 Z1264 90),(R (R Z5064 u84 84) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2104,Z5741,Z2104,Z2104⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z6514 u44 44) u108 108),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z519 15),Z3814,(R (R Z7456 u44 44) u108 108),(R u15 Z519 15)⟩,⟨Z1452,Z5192,Z1452,Z1452⟩,⟨Z2327,Z5823,Z2327,Z2327⟩,⟨Z3089,(R (R Z6686 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z710,Z4340,(R (R Z7673 u44 44) u108 108),Z710⟩,⟨Z1726,(R Z5297 u84 84),Z1726,Z1726⟩,⟨Z2496,Z6026,Z2496,Z2496⟩,⟨Z3229,(R Z6849 u104 104),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,Z7064,(R u65 Z126 65)⟩,⟨Z990,Z5000,(R Z7821 u104 104),Z990⟩,⟨Z1932,Z5655,Z1932,Z1932⟩,⟨(R u113 Z2739 113),Z6346,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z3680,Z7333,(R (R u72 Z400 72) u88 88)⟩,⟨(R u90 Z1324 90),Z5116,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2133,(R Z5758 u102 102),Z2133,Z2133⟩,⟨(R u113 Z2953 113),(R (R Z6550 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z577,Z3860,Z7575,Z577⟩,⟨Z1504,(R Z5239 u84 84),Z1504,Z1504⟩,⟨Z2353,Z5842,Z2353,Z2353⟩,⟨(R Z3121 u108 108),Z6725,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z741 15),Z4540,(R Z7698 u104 104),(R u15 Z741 15)⟩,⟨Z1789,Z5443,Z1789,Z1789⟩,⟨(R u113 Z2531 113),Z6080,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),Z6878,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z3547,Z7101,(R (R Z191 u66 66) u84 84)⟩,⟨(R u86 Z1110 86),(R Z5021 u102 102),(R (R Z7844 u44 44) u108 108),(R u86 Z1110 86)⟩,⟨Z1978,Z5698,Z1978,Z1978⟩,⟨(R u86 Z2788 86),Z6438,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z440 65),Z3719,Z7361,(R u65 Z440 65)⟩,⟨Z1362,Z5146,Z1362,Z1362⟩,⟨Z2168,Z5786,Z2168,Z2168⟩,⟨(R Z2991 u26 26),Z6598,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z620 15),Z3885,(R (R Z7618 u44 44) u108 108),(R u15 Z620 15)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R Z5259 u84 84) u102 102),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2369,Z5865,Z2369,Z2369⟩,⟨Z3175,Z6782,Z3175,Z3175⟩⟩,⟨⟨Z758,Z4644,(R (R Z7726 u44 44) u108 108),Z758⟩,⟨Z1822,(R Z5475 u102 102),Z1822,Z1822⟩,⟨(R u49 Z2598 49),Z6120,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3273 63),(R (R Z6927 u44 44) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3351,Z6990,(R u1 Z8 1)⟩,⟨Z917,(R Z4929 u84 84),Z7758,Z917⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5599 u102 102),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2658,Z6156,Z2658,Z2658⟩⟩,⟨⟨Z256,Z3613,Z7146,Z256⟩,⟨(R u24 Z1191 24),Z5047,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2042,Z5725,Z2042,Z2042⟩,⟨Z2860,Z6486,Z2860,Z2860⟩⟩,⟨⟨(R u90 Z491 90),Z3769,Z7424,(R u90 Z491 90)⟩,⟨Z1412,Z5177,Z1412,Z1412⟩,⟨Z2235,(R Z5808 u102 102),Z2235,Z2235⟩,⟨(R u127 Z3051 127),Z6663,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z683,(R Z4221 u84 84),(R Z7653 u104 104),Z683⟩,⟨(R Z1657 u88 88),(R (R Z5282 u84 84) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5982,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3213,Z6836,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3418,(R Z7020 u104 104),(R u1 Z42 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z4980,Z7792,(R (R Z966 u81 81) u84 84)⟩,⟨(R Z1918 u102 102),Z5627,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2697 u84 84) u114 114),Z6304,(R (R Z2697 u84 84) u114 114),(R (R Z2697 u84 84) u114 114)⟩⟩,⟨⟨(R u15 Z320 15),Z3647,(R (R Z7166 u44 44) u108 108),(R u15 Z320 15)⟩,⟨(R u90 Z1271 90),(R Z5068 u84 84),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2110,Z5745,Z2110,Z2110⟩,⟨Z2912,Z6519,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z544 79),Z3823,(R (R (R Z7469 u44 44) u104 104) u108 108),(R u79 Z544 79)⟩,⟨Z1465,(R Z5212 u84 84),Z1465,Z1465⟩,⟨Z2338,Z5828,Z2338,Z2338⟩,⟨(R Z3095 u44 44),Z6696,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z719,Z4428,(R (R Z7680 u44 44) u108 108),Z719⟩,⟨Z1736,(R Z5301 u84 84),Z1736,Z1736⟩,⟨(R Z2504 u104 104),Z6052,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3239 63),Z6861,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3498,Z7069,(R u65 Z130 65)⟩,⟨(R Z1045 u22 22),Z5005,(R (R (R Z7826 u44 44) u104 104) u108 108),(R Z1045 u22 22)⟩,⟨Z1936,Z5661,Z1936,Z1936⟩,⟨Z2750,Z6408,Z2750,Z2750⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z3686,Z7342,(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5127,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2141,Z5765,Z2141,Z2141⟩,⟨Z2961,Z6558,Z2961,Z2961⟩⟩,⟨⟨(R Z590 u44 44),Z3866,(R (R Z7592 u44 44) u108 108),(R Z590 u44 44)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5244 u84 84),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2357,Z5853,Z2357,Z2357⟩,⟨(R u63 Z3127 63),Z6735,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4556 u102 102),(R Z7705 u104 104),(R u79 Z745 79)⟩,⟨Z1799,Z5454,Z1799,Z1799⟩,⟨(R u113 Z2537 113),Z6088,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3260 127),Z6883,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3559,Z7108,(R u1 Z201 1)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5026 u102 102),(R (R Z7848 u44 44) u108 108),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2002,Z5707,Z2002,Z2002⟩,⟨(R u63 Z2811 63),Z6454,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3735,(R (R (R Z7378 u44 44) u104 104) u108 108),(R u65 Z449 65)⟩,⟨Z1370,Z5156,Z1370,Z1370⟩,⟨Z2172,(R Z5792 u102 102),Z2172,Z2172⟩,⟨Z2997,(R (R Z6611 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z631 15),Z3946,(R (R Z7626 u44 44) u108 108),(R u15 Z631 15)⟩,⟨Z1553,(R Z5263 u84 84),Z1553,Z1553⟩,⟨Z2380,Z5869,Z2380,Z2380⟩,⟨Z3184,Z6789,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z764 15),Z4696,Z7731,(R u15 Z764 15)⟩,⟨Z1830,(R Z5480 u102 102),Z1830,Z1830⟩,⟨(R u49 Z2609 49),Z6128,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3293 127),(R (R Z6941 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,Z6997,(R u1 Z18 1)⟩,⟨Z934,(R Z4934 u84 84),(R (R Z7762 u44 44) u108 108),Z934⟩,⟨Z1879,Z5604,Z1879,Z1879⟩,⟨Z2667,Z6164,Z2667,Z2667⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),Z3618,Z7150,(R (R Z271 u8 8) u22 22)⟩,⟨(R u24 (R (R Z1208 u8 8) u22 22) 24),Z5053,(R u24 (R (R Z1208 u8 8) u22 22) 24),(R u24 (R (R Z1208 u8 8) u22 22) 24)⟩,⟨(R Z2052 u8 8),Z5729,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u24 Z2874 24),Z6494,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z498,Z3793,Z7432,Z498⟩,⟨(R u90 Z1421 90),Z5181,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2240 u108 108),(R Z5813 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3062 127),(R (R Z6676 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z691,(R Z4244 u84 84),(R (R Z7662 u44 44) u108 108),Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5286 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5990,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3220,Z6840,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,(R (R Z7029 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R u24 Z976 24),Z4984,(R Z7801 u104 104),(R u24 Z976 24)⟩,⟨Z1923,Z5639,Z1923,Z1923⟩,⟨(R u49 Z2706 49),Z6328,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3654,Z7170,(R u79 (R u72 Z335 72) 79)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5072 u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2116,Z5749,Z2116,Z2116⟩,⟨(R u49 Z2921 49),Z6527,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3843,(R (R Z7474 u44 44) u108 108),(R u79 Z555 79)⟩,⟨Z1493,(R Z5218 u84 84),Z1493,Z1493⟩,⟨Z2344,Z5832,Z2344,Z2344⟩,⟨Z3106,Z6706,Z3106,Z3106⟩⟩,⟨⟨Z723,Z4516,Z7686,Z723⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),(R Z5305 u84 84),(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R u49 Z2511 49),Z6058,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3248 127),(R Z6867 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z155,Z3517,Z7076,Z155⟩,⟨(R u86 Z1052 86),Z5009,(R Z7831 u104 104),(R u86 Z1052 86)⟩,⟨Z1940,(R Z5674 u102 102),Z1940,Z1940⟩,⟨Z2774,Z6420,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z411 1),Z3697,Z7349,(R u1 Z411 1)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5135,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2145,Z5773,Z2145,Z2145⟩,⟨Z2971,Z6564,Z2971,Z2971⟩⟩,⟨⟨Z608,Z3875,Z7599,Z608⟩,⟨(R u90 Z1532 90),(R Z5248 u84 84),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2361,Z5857,Z2361,Z2361⟩,⟨(R u127 Z3152 127),Z6742,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4580,(R Z7714 u104 104),(R u79 Z749 79)⟩,⟨Z1812,Z5458,Z1812,Z1812⟩,⟨(R u49 Z2544 49),Z6096,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3265 63),Z6893,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z218,Z3575,Z7116,Z218⟩,⟨(R u24 Z1130 24),Z5031,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2024 u104 104),Z5713,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2829,Z6462,Z2829,Z2829⟩⟩,⟨⟨Z459,Z3741,(R (R Z7383 u44 44) u108 108),Z459⟩,⟨Z1389,(R Z5160 u102 102),Z1389,Z1389⟩,⟨Z2182,(R Z5796 u102 102),Z2182,Z2182⟩,⟨(R u90 Z3004 90),Z6619,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4121 u84 84),Z7634,(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5267 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2387,Z5907,Z2387,Z2387⟩,⟨Z3195,(R Z6811 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z4909,(R Z7741 u104 104),(R u79 (R u72 Z786 72) 79)⟩,⟨(R Z1839 u44 44),Z5495,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2623 113),Z6135,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3297 127),Z6965,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,Z7007,(R u65 Z28 65)⟩,⟨Z939,Z4955,Z7768,Z939⟩,⟨Z1893,(R Z5608 u102 102),Z1893,Z1893⟩,⟨Z2673,Z6264,Z2673,Z2673⟩⟩,⟨⟨(R u86 (R u72 Z276 72) 86),Z3633,(R Z7155 u104 104),(R u86 (R u72 Z276 72) 86)⟩,⟨(R Z1256 u26 26),(R Z5060 u84 84),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2083,Z5735,Z2083,Z2083⟩,⟨Z2886,(R Z6507 u104 104),Z2886,Z2886⟩⟩,⟨⟨Z512,Z3800,(R Z7446 u104 104),Z512⟩,⟨(R u90 Z1432 90),Z5187,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2312,Z5818,Z2312,Z2312⟩,⟨Z3075,(R (R Z6680 u44 44) u108 108),Z3075,Z3075⟩⟩,⟨⟨Z696,Z4324,(R Z7669 u104 104),Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5290 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2476 u44 44),(R (R Z6011 u44 44) u108 108),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3225,Z6844,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3454,Z7055,(R u65 Z115 65)⟩,⟨Z980,Z4989,(R (R Z7810 u44 44) u108 108),Z980⟩,⟨Z1928,Z5647,Z1928,Z1928⟩,⟨(R u113 Z2731 113),Z6336,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3665,Z7306,(R u79 Z344 79)⟩,⟨(R u90 Z1320 90),Z5098,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2125,(R Z5753 u102 102),Z2125,Z2125⟩,⟨(R u113 Z2943 113),Z6534,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z565,Z3849,(R (R Z7482 u44 44) u108 108),Z565⟩,⟨Z1497,(R Z5235 u84 84),Z1497,Z1497⟩,⟨Z2349,Z5836,Z2349,Z2349⟩,⟨Z3115,Z6720,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z730 15),Z4524,(R Z7690 u104 104),(R u15 Z730 15)⟩,⟨Z1783,(R Z5310 u84 84),Z1783,Z1783⟩,⟨(R u49 Z2518 49),Z6064,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),Z6873,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z165,Z3524,Z7097,Z165⟩,⟨(R Z1075 u81 81),Z5016,(R (R Z7835 u44 44) u108 108),(R Z1075 u81 81)⟩,⟨Z1944,(R Z5679 u102 102),Z1944,Z1944⟩,⟨(R Z2778 u22 22),(R (R Z6429 u44 44) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z424 1),Z3704,(R Z7355 u104 104),(R u1 Z424 1)⟩,⟨Z1341,Z5140,Z1341,Z1341⟩,⟨Z2155,Z5780,Z2155,Z2155⟩,⟨(R Z2987 u26 26),(R (R Z6583 u44 44) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z615 u108 108),Z3880,(R Z7612 u104 104),(R Z615 u108 108)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5255 u84 84),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2365,Z5861,Z2365,Z2365⟩,⟨(R u127 Z3163 127),Z6747,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4608 u102 102),(R (R Z7718 u44 44) u108 108),(R u79 Z753 79)⟩,⟨Z1817,Z5463,Z1817,Z1817⟩,⟨Z2594,Z6110,Z2594,Z2594⟩,⟨(R u63 Z3269 63),Z6920,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3591,Z7129,(R u65 Z227 65)⟩,⟨Z1155,Z5035,Z1155,Z1155⟩,⟨Z2029,(R Z5717 u102 102),Z2029,Z2029⟩,⟨(R u127 Z2841 127),(R Z6467 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z480 u26 26),Z3758,(R (R Z7391 u44 44) u108 108),(R Z480 u26 26)⟩,⟨Z1394,(R Z5164 u102 102),Z1394,Z1394⟩,⟨(R Z2186 u108 108),(R Z5800 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3018,Z6628,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z658 79),Z4152,Z7641,(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5273 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2396 u102 102),Z5939,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3199,(R Z6822 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z790 79),Z4918,Z7747,(R u79 Z790 79)⟩,⟨Z1847,Z5505,Z1847,Z1847⟩,⟨(R u113 Z2634 113),Z6140,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3317,Z6974,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,Z6980,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4926 u84 84),(R Z7752 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5595,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2652,(R (R Z6152 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z239 65),Z3601,Z7135,(R u65 Z239 65)⟩,⟨(R Z1180 u88 88),Z5044,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2036,(R Z5722 u102 102),Z2036,Z2036⟩,⟨(R u127 Z2852 127),Z6478,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z486,Z3763,(R Z7416 u104 104),Z486⟩,⟨Z1403,Z5172,Z1403,Z1403⟩,⟨(R Z2214 u44 44),(R Z5805 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3045 127),(R (R Z6654 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z677,(R Z4212 u84 84),Z7649,Z677⟩,⟨(R Z1654 u88 88),(R (R Z5279 u84 84) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2401,Z5960,Z2401,Z2401⟩,⟨Z3209,(R Z6832 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3413,(R (R (R Z7017 u44 44) u104 104) u108 108),(R u1 Z37 1)⟩,⟨Z963,Z4964,(R (R Z7788 u44 44) u108 108),Z963⟩,⟨Z1912,(R Z5622 u102 102),Z1912,Z1912⟩,⟨(R Z2694 u114 114),Z6288,(R Z2694 u114 114),(R Z2694 u114 114)⟩⟩,⟨⟨(R u15 Z315 15),Z3642,(R (R Z7163 u44 44) u108 108),(R u15 Z315 15)⟩,⟨(R u90 Z1265 90),(R Z5065 u84 84),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2107,Z5742,Z2107,Z2107⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6515 u44 44) u108 108),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z531 15),Z3816,Z7459,(R u15 Z531 15)⟩,⟨Z1454,(R Z5209 u84 84),Z1454,Z1454⟩,⟨Z2328,Z5824,Z2328,Z2328⟩,⟨(R Z3092 u44 44),(R (R Z6687 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z715,Z4344,Z7676,Z715⟩,⟨Z1733,(R Z5298 u84 84),Z1733,Z1733⟩,⟨(R (R Z2501 u104 104) u108 108),Z6030,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3233 63),(R (R Z6851 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3464,Z7065,(R u65 Z127 65)⟩,⟨Z1023,Z5002,(R (R (R Z7823 u44 44) u104 104) u108 108),Z1023⟩,⟨Z1933,Z5657,Z1933,Z1933⟩,⟨(R u113 Z2743 113),Z6348,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3682,(R Z7336 u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z5118 u102 102),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2134,(R Z5760 u102 102),Z2134,Z2134⟩,⟨(R u113 Z2955 113),(R (R Z6551 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z579,Z3861,Z7576,Z579⟩,⟨Z1510,(R Z5240 u84 84),Z1510,Z1510⟩,⟨Z2354,Z5843,Z2354,Z2354⟩,⟨(R Z3122 u108 108),(R (R Z6726 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z742 79),Z4544,Z7699,(R u79 Z742 79)⟩,⟨Z1796,(R Z5445 u102 102),Z1796,Z1796⟩,⟨(R u113 Z2532 113),(R (R Z6082 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),Z6879,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z194,Z3551,(R (R Z7102 u44 44) u108 108),Z194⟩,⟨(R u86 Z1112 86),(R Z5022 u102 102),(R (R Z7845 u44 44) u108 108),(R u86 Z1112 86)⟩,⟨Z1983,Z5702,Z1983,Z1983⟩,⟨(R u86 Z2794 86),Z6444,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u65 Z441 65),Z3722,(R (R Z7365 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1364,Z5147,Z1364,Z1364⟩,⟨Z2169,(R Z5789 u102 102),Z2169,Z2169⟩,⟨Z2992,Z6607,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z621 15),Z3886,(R (R Z7623 u44 44) u108 108),(R u15 Z621 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5260 u84 84),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2375,Z5866,Z2375,Z2375⟩,⟨Z3177,Z6783,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z759 15),Z4664,Z7727,(R u15 Z759 15)⟩,⟨Z1824,(R Z5477 u102 102),Z1824,Z1824⟩,⟨(R u49 Z2606 49),Z6122,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3274 63),Z6928,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3352,Z6993,(R u1 Z9 1)⟩,⟨Z922,(R Z4930 u84 84),(R (R Z7759 u44 44) u108 108),Z922⟩,⟨Z1871,Z5601,Z1871,Z1871⟩,⟨Z2664,Z6158,Z2664,Z2664⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z3615,(R (R Z7147 u44 44) u108 108),(R (R Z268 u8 8) u22 22)⟩,⟨(R u24 Z1200 24),Z5049,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2044,Z5726,Z2044,Z2044⟩,⟨(R u24 Z2863 24),Z6487,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z492,Z3771,(R Z7427 u104 104),Z492⟩,⟨Z1413,Z5178,Z1413,Z1413⟩,⟨(R Z2236 u108 108),(R Z5809 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3056 127),Z6668,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z688,(R Z4224 u84 84),(R (R Z7655 u44 44) u108 108),Z688⟩,⟨Z1659,(R (R Z5283 u84 84) u102 102),Z1659,Z1659⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5985,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3215,Z6837,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3420,(R (R Z7022 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z4981,(R (R (R Z7798 u44 44) u104 104) u108 108),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z1919 u102 102),Z5628,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2699 u84 84) u114 114),Z6306,(R (R Z2699 u84 84) u114 114),(R (R Z2699 u84 84) u114 114)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3649,Z7167,(R u79 (R u72 Z328 72) 79)⟩,⟨Z1277,(R Z5069 u84 84),Z1277,Z1277⟩,⟨Z2112,Z5746,Z2112,Z2112⟩,⟨(R u49 Z2914 49),Z6520,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3829,(R Z7471 u104 104),(R u79 Z545 79)⟩,⟨Z1470,(R (R Z5213 u84 84) u102 102),Z1470,Z1470⟩,⟨Z2339,Z5829,Z2339,Z2339⟩,⟨(R Z3096 u44 44),Z6700,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z720,Z4472,(R (R Z7681 u44 44) u108 108),Z720⟩,⟨Z1737,(R Z5302 u84 84),Z1737,Z1737⟩,⟨(R (R Z2505 u104 104) u108 108),Z6054,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3241 63),(R Z6863 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z139,Z3500,Z7072,Z139⟩,⟨(R Z1046 u22 22),Z5006,(R Z7828 u104 104),(R Z1046 u22 22)⟩,⟨Z1937,(R Z5663 u102 102),Z1937,Z1937⟩,⟨Z2753,Z6410,Z2753,Z2753⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),Z3689,Z7344,(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z5128,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2142,Z5767,Z2142,Z2142⟩,⟨Z2965,Z6559,Z2965,Z2965⟩⟩,⟨⟨(R Z591 u44 44),Z3868,Z7594,(R Z591 u44 44)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5245 u84 84),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2358,Z5854,Z2358,Z2358⟩,⟨(R u63 Z3128 63),Z6737,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4560,(R (R Z7707 u44 44) u108 108),(R u79 Z746 79)⟩,⟨Z1800,(R Z5455 u102 102),Z1800,Z1800⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6091,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨(R u127 Z3261 127),Z6886,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3560,(R Z7111 u104 104),(R u1 Z206 1)⟩,⟨(R u86 Z1122 86),(R Z5027 u102 102),Z7849,(R u86 Z1122 86)⟩,⟨Z2015,(R Z5708 u102 102),Z2015,Z2015⟩,⟨(R u63 Z2814 63),Z6455,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3737,(R Z7380 u104 104),(R u65 Z450 65)⟩,⟨Z1375,(R Z5157 u102 102),Z1375,Z1375⟩,⟨Z2179,(R Z5793 u102 102),Z2179,Z2179⟩,⟨(R u90 Z2998 90),(R (R Z6612 u44 44) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4056 u84 84),Z7630,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5264 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2381,Z5870,Z2381,Z2381⟩,⟨Z3188,Z6790,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z765 15),(R Z4904 u84 84),(R Z7734 u104 104),(R u15 Z765 15)⟩,⟨Z1831,Z5482,Z1831,Z1831⟩,⟨(R u49 Z2610 49),Z6130,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3294 127),Z6961,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,Z6998,(R u65 Z24 65)⟩,⟨Z935,(R Z4935 u84 84),Z7765,Z935⟩,⟨Z1885,Z5605,Z1885,Z1885⟩,⟨Z2668,Z6168,Z2668,Z2668⟩⟩,⟨⟨(R Z272 u22 22),Z3619,(R Z7152 u104 104),(R Z272 u22 22)⟩,⟨Z1235,Z5054,Z1235,Z1235⟩,⟨(R Z2053 u8 8),Z5730,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u24 Z2875 24),Z6495,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u90 Z501 90),Z3794,(R Z7437 u104 104),(R u90 Z501 90)⟩,⟨(R u90 Z1423 90),Z5183,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2241,(R Z5814 u102 102),Z2241,Z2241⟩,⟨(R u127 Z3063 127),(R (R Z6677 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z693,(R Z4248 u84 84),Z7665,Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5287 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5992,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3221,(R Z6841 u104 104),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3437,(R (R Z7030 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u24 Z977 24),Z4986,(R (R Z7803 u44 44) u108 108),(R u24 Z977 24)⟩,⟨Z1925,Z5640,Z1925,Z1925⟩,⟨(R u49 Z2707 49),(R (R Z6330 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3656,Z7171,(R u79 Z340 79)⟩,⟨(R u90 Z1317 90),Z5090,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2119,Z5750,Z2119,Z2119⟩,⟨(R u49 Z2930 49),Z6528,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3845,(R (R Z7479 u44 44) u108 108),(R u79 Z556 79)⟩,⟨Z1494,(R Z5219 u84 84),Z1494,Z1494⟩,⟨Z2345,Z5833,Z2345,Z2345⟩,⟨Z3108,Z6710,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z726 15),(R Z4517 u102 102),Z7687,(R u15 Z726 15)⟩,⟨Z1765,(R Z5307 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2513 49),Z6060,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3249 127),(R Z6868 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z161,Z3519,(R (R Z7077 u44 44) u108 108),Z161⟩,⟨(R u86 Z1053 86),Z5010,(R Z7832 u104 104),(R u86 Z1053 86)⟩,⟨Z1941,(R Z5676 u102 102),Z1941,Z1941⟩,⟨(R Z2775 u22 22),(R Z6423 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),Z3699,Z7350,(R u1 Z414 1)⟩,⟨(R u90 Z1333 90),Z5136,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2146,Z5774,Z2146,Z2146⟩,⟨Z2977,Z6566,Z2977,Z2977⟩⟩,⟨⟨Z612,Z3876,(R (R Z7600 u44 44) u108 108),Z612⟩,⟨(R u90 Z1533 90),(R (R Z5249 u84 84) u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2362,Z5858,Z2362,Z2362⟩,⟨(R u127 Z3153 127),(R (R Z6743 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4592 u102 102),(R Z7715 u104 104),(R u79 Z750 79)⟩,⟨Z1813,Z5460,Z1813,Z1813⟩,⟨(R u49 Z2546 49),Z6098,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3266 63),(R Z6894 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3579,(R (R Z7123 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R u24 Z1132 24),Z5032,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R Z2025 u104 104),Z5714,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2834 127),Z6464,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z460,Z3743,(R (R Z7388 u44 44) u108 108),Z460⟩,⟨Z1390,(R Z5161 u102 102),Z1390,Z1390⟩,⟨(R Z2183 u108 108),(R Z5797 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u90 Z3007 90),Z6622,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4123 u84 84),(R Z7636 u104 104),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5268 u84 84) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2390,Z5911,Z2390,Z2390⟩,⟨Z3196,(R (R Z6813 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z787 79),Z4910,(R (R Z7743 u44 44) u108 108),(R u79 Z787 79)⟩,⟨(R Z1840 u44 44),Z5499,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2624 113),Z6136,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3298 127),(R (R Z6966 u44 44) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3376,(R Z7009 u104 104),(R u65 Z30 65)⟩,⟨Z940,(R Z4957 u102 102),(R (R Z7771 u44 44) u108 108),Z940⟩,⟨Z1894,Z5612,Z1894,Z1894⟩,⟨Z2678,Z6272,Z2678,Z2678⟩⟩,⟨⟨(R u86 Z281 86),Z3635,(R Z7157 u104 104),(R u86 Z281 86)⟩,⟨(R Z1259 u26 26),(R Z5061 u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2084,Z5738,Z2084,Z2084⟩,⟨Z2896,Z6510,Z2896,Z2896⟩⟩,⟨⟨(R u15 Z513 15),Z3810,(R (R Z7448 u44 44) u108 108),(R u15 Z513 15)⟩,⟨(R u90 Z1433 90),Z5189,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2318,Z5819,Z2318,Z2318⟩,⟨Z3082,(R (R Z6682 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨Z697,Z4328,(R Z7670 u104 104),Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5291 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2477 u44 44),(R (R Z6012 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3226,Z6845,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3456,Z7056,(R u65 Z116 65)⟩,⟨(R u24 Z987 24),Z4990,(R (R Z7811 u44 44) u108 108),(R u24 Z987 24)⟩,⟨Z1929,Z5651,Z1929,Z1929⟩,⟨(R u113 Z2732 113),Z6338,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3668,(R (R Z7327 u44 44) u108 108),(R u79 Z346 79)⟩,⟨(R u90 Z1321 90),Z5099,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2128,(R Z5755 u102 102),Z2128,Z2128⟩,⟨(R u113 Z2946 113),Z6538,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z567,Z3854,Z7484,Z567⟩,⟨Z1499,(R Z5236 u84 84),Z1499,Z1499⟩,⟨Z2350,Z5839,Z2350,Z2350⟩,⟨(R Z3118 u108 108),Z6721,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z731 15),Z4528,(R (R Z7692 u44 44) u108 108),(R u15 Z731 15)⟩,⟨Z1786,(R Z5311 u84 84),Z1786,Z1786⟩,⟨(R u49 Z2519 49),Z6071,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3253 127),(R (R Z6875 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3525,Z7098,(R u72 Z172 72)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5018,(R (R Z7836 u44 44) u108 108),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1946,Z5683,Z1946,Z1946⟩,⟨(R Z2779 u22 22),(R (R Z6430 u44 44) u108 108),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u1 Z426 1),Z3706,(R (R Z7357 u44 44) u108 108),(R u1 Z426 1)⟩,⟨Z1343,Z5142,Z1343,Z1343⟩,⟨Z2156,Z5781,Z2156,Z2156⟩,⟨(R Z2988 u26 26),(R (R Z6584 u44 44) u108 108),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z616 u108 108),Z3881,(R (R (R Z7613 u44 44) u104 104) u108 108),(R Z616 u108 108)⟩,⟨(R u90 Z1538 90),(R Z5256 u84 84),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2366,Z5862,Z2366,Z2366⟩,⟨(R u127 Z3164 127),Z6769,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4620 u102 102),(R (R Z7723 u44 44) u108 108),(R u79 Z754 79)⟩,⟨Z1818,(R Z5464 u102 102),Z1818,Z1818⟩,⟨(R u49 Z2595 49),Z6111,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3270 63),Z6922,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3593,(R Z7130 u104 104),(R u65 Z232 65)⟩,⟨Z1168,Z5036,Z1168,Z1168⟩,⟨Z2031,(R Z5718 u102 102),Z2031,Z2031⟩,⟨(R u127 Z2846 127),Z6470,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z482 u26 26),Z3759,Z7393,(R Z482 u26 26)⟩,⟨Z1399,Z5166,Z1399,Z1399⟩,⟨(R Z2188 u108 108),(R Z5801 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3024 63),(R (R (R Z6634 u44 44) u104 104) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4156 u102 102),Z7644,(R u79 Z659 79)⟩,⟨Z1606,(R Z5274 u84 84),Z1606,Z1606⟩,⟨Z2397,Z5943,Z2397,Z2397⟩,⟨Z3200,(R (R Z6824 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z791 79),Z4920,(R Z7748 u104 104),(R u79 Z791 79)⟩,⟨Z1848,Z5506,Z1848,Z1848⟩,⟨(R u113 Z2635 113),Z6146,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3318,(R Z6975 u104 104),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,(R Z6985 u104 104),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4927 u84 84),(R (R Z7754 u44 44) u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1868 u108 108),Z5597,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2655,Z6154,Z2655,Z2655⟩⟩,⟨⟨Z244,Z3602,Z7136,Z244⟩,⟨(R u24 Z1187 24),Z5045,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2038,(R Z5723 u102 102),Z2038,Z2038⟩,⟨Z2855,Z6482,Z2855,Z2855⟩⟩,⟨⟨(R u90 Z488 90),Z3764,(R (R Z7418 u44 44) u108 108),(R u90 Z488 90)⟩,⟨Z1404,Z5173,Z1404,Z1404⟩,⟨Z2229,(R Z5806 u102 102),Z2229,Z2229⟩,⟨(R u127 Z3049 127),(R (R Z6655 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z679,(R Z4216 u84 84),Z7650,Z679⟩,⟨Z1655,(R (R Z5280 u84 84) u102 102),Z1655,Z1655⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5970,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3211,(R (R Z6834 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3415,(R Z7018 u104 104),(R u1 Z39 1)⟩,⟨(R (R Z964 u81 81) u84 84),Z4965,(R (R Z7789 u44 44) u108 108),(R (R Z964 u81 81) u84 84)⟩,⟨Z1913,(R Z5623 u102 102),Z1913,Z1913⟩,⟨(R (R Z2695 u84 84) u114 114),Z6300,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩⟩,⟨⟨(R u15 Z317 15),Z3644,(R (R Z7164 u44 44) u108 108),(R u15 Z317 15)⟩,⟨(R u90 Z1267 90),(R Z5066 u84 84),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2108,Z5743,Z2108,Z2108⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6516 u44 44) u108 108),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z539 79),Z3817,(R (R Z7463 u44 44) u108 108),(R u79 Z539 79)⟩,⟨Z1456,(R Z5210 u84 84),Z1456,Z1456⟩,⟨Z2329,Z5826,Z2329,Z2329⟩,⟨Z3093,(R (R Z6688 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z717,Z4360,(R (R Z7678 u44 44) u108 108),Z717⟩,⟨Z1734,(R Z5299 u84 84),Z1734,Z1734⟩,⟨(R (R Z2502 u104 104) u108 108),Z6032,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3235 63),Z6853,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3465,Z7066,(R u65 Z128 65)⟩,⟨Z1037,(R Z5003 u102 102),(R (R (R Z7824 u44 44) u104 104) u108 108),Z1037⟩,⟨Z1934,Z5659,Z1934,Z1934⟩,⟨(R u113 Z2744 113),Z6404,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3683,(R (R Z7338 u44 44) u108 108),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u90 Z1326 90),Z5124,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2135,Z5763,Z2135,Z2135⟩,⟨(R u113 Z2956 113),(R (R Z6552 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z587 u44 44),Z3863,(R (R Z7583 u44 44) u108 108),(R Z587 u44 44)⟩,⟨Z1516,(R Z5241 u84 84),Z1516,Z1516⟩,⟨Z2355,Z5844,Z2355,Z2355⟩,⟨(R Z3123 u108 108),Z6727,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z743 79),Z4548,(R (R Z7700 u44 44) u108 108),(R u79 Z743 79)⟩,⟨Z1797,Z5451,Z1797,Z1797⟩,⟨(R u113 Z2534 113),(R (R Z6083 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3258 127),Z6880,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3553,Z7104,(R u1 Z195 1)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5023 u102 102),(R (R Z7846 u44 44) u108 108),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1984,Z5704,Z1984,Z1984⟩,⟨(R (R Z2800 u102 102) u114 114),Z6446,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩⟩,⟨⟨(R u65 Z446 65),Z3724,(R Z7370 u104 104),(R u65 Z446 65)⟩,⟨Z1366,(R Z5148 u102 102),Z1366,Z1366⟩,⟨Z2170,(R Z5790 u102 102),Z2170,Z2170⟩,⟨Z2994,Z6608,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z622 15),Z3930,(R (R Z7624 u44 44) u108 108),(R u15 Z622 15)⟩,⟨(R u90 Z1545 90),(R Z5261 u84 84),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2377,Z5867,Z2377,Z2377⟩,⟨Z3182,(R Z6786 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z761 15),Z4668,Z7728,(R u15 Z761 15)⟩,⟨Z1825,(R Z5478 u102 102),Z1825,Z1825⟩,⟨(R u49 Z2607 49),Z6123,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3291 127),Z6931,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3353,(R Z6994 u104 104),(R u1 Z12 1)⟩,⟨Z925,(R Z4931 u84 84),(R (R Z7760 u44 44) u108 108),Z925⟩,⟨Z1873,Z5602,Z1873,Z1873⟩,⟨Z2665,Z6159,Z2665,Z2665⟩⟩,⟨⟨(R Z269 u8 8),Z3616,Z7148,(R Z269 u8 8)⟩,⟨(R u24 (R Z1204 u22 22) 24),Z5051,(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2047,Z5727,Z2047,Z2047⟩,⟨Z2871,Z6488,Z2871,Z2871⟩⟩,⟨⟨(R u90 Z495 90),Z3773,(R (R Z7429 u44 44) u108 108),(R u90 Z495 90)⟩,⟨Z1414,Z5179,Z1414,Z1414⟩,⟨(R Z2237 u108 108),(R Z5810 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3057 127),(R (R Z6674 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z689,(R Z4228 u84 84),Z7658,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5284 u84 84) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5986,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3217,Z6838,Z3217,Z3217⟩⟩⟩,⟨⟨⟨Z88,Z3432,(R (R Z7027 u44 44) u108 108),Z88⟩,⟨(R Z969 u81 81),(R Z4982 u102 102),(R Z7799 u104 104),(R Z969 u81 81)⟩,⟨(R Z1920 u102 102),Z5635,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2700,Z6310,Z2700,Z2700⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3651,Z7168,(R u79 (R u72 Z331 72) 79)⟩,⟨(R Z1287 u81 81),(R Z5070 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2113,Z5747,Z2113,Z2113⟩,⟨(R u49 Z2917 49),Z6522,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3830,(R Z7472 u104 104),(R u79 Z550 79)⟩,⟨Z1471,(R Z5215 u84 84),Z1471,Z1471⟩,⟨Z2342,Z5830,Z2342,Z2342⟩,⟨(R Z3097 u44 44),Z6702,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z721,Z4476,Z7683,Z721⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5303 u84 84),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u49 Z2509 49),Z6055,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3242 63),(R (R (R Z6864 u44 44) u104 104) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z141,Z3501,Z7074,Z141⟩,⟨(R Z1048 u22 22),Z5007,(R Z7829 u104 104),(R Z1048 u22 22)⟩,⟨Z1938,Z5671,Z1938,Z1938⟩,⟨Z2756,Z6414,Z2756,Z2756⟩⟩,⟨⟨Z406,Z3690,(R Z7346 u104 104),Z406⟩,⟨(R u90 Z1330 90),(R Z5129 u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2143,Z5769,Z2143,Z2143⟩,⟨Z2966,Z6562,Z2966,Z2966⟩⟩,⟨⟨Z599,Z3873,Z7596,Z599⟩,⟨(R u86 Z1528 86),(R Z5246 u84 84),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2359,Z5855,Z2359,Z2359⟩,⟨(R u63 Z3140 63),Z6738,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4564,Z7708,(R u79 Z747 79)⟩,⟨Z1808,Z5456,Z1808,Z1808⟩,⟨(R u49 Z2542 49),Z6094,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3263 127),Z6888,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3561,(R (R Z7113 u44 44) u108 108),(R u1 Z211 1)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5028 u102 102),Z7850,(R (R u86 Z1126 86) u88 88)⟩,⟨Z2016,Z5709,Z2016,Z2016⟩,⟨(R u63 Z2815 63),Z6456,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3738,(R Z7381 u104 104),(R u65 Z452 65)⟩,⟨Z1376,(R Z5158 u102 102),Z1376,Z1376⟩,⟨Z2180,(R Z5794 u102 102),Z2180,Z2180⟩,⟨(R u90 Z3001 90),Z6615,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z645 79),Z4080,Z7631,(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5265 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2384,Z5871,Z2384,Z2384⟩,⟨Z3190,Z6791,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z768 15),Z4906,(R (R Z7736 u44 44) u108 108),(R u15 Z768 15)⟩,⟨Z1834,Z5485,Z1834,Z1834⟩,⟨(R u113 Z2621 113),Z6131,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3295 127),Z6962,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3366,Z6999,(R u65 Z25 65)⟩,⟨Z936,(R Z4936 u84 84),Z7766,Z936⟩,⟨Z1886,Z5606,Z1886,Z1886⟩,⟨Z2670,Z6236,Z2670,Z2670⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),Z3620,(R (R (R Z7153 u44 44) u104 104) u108 108),(R (R Z273 u8 8) u22 22)⟩,⟨Z1247,Z5055,Z1247,Z1247⟩,⟨(R Z2055 u8 8),Z5731,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u24 Z2878 24),Z6502,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u90 Z504 90),Z3795,(R (R Z7439 u44 44) u108 108),(R u90 Z504 90)⟩,⟨(R u90 Z1424 90),Z5184,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2295,(R Z5815 u102 102),Z2295,Z2295⟩,⟨Z3071,(R (R Z6678 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z694,(R Z4252 u84 84),(R Z7667 u104 104),Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5288 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2454,Z5994,Z2454,Z2454⟩,⟨Z3222,Z6842,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3451,Z7032,(R u1 Z100 1)⟩,⟨Z978,Z4987,(R (R Z7808 u44 44) u108 108),Z978⟩,⟨Z1926,Z5642,Z1926,Z1926⟩,⟨(R u49 Z2719 49),(R (R Z6331 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3661,Z7295,(R u79 Z341 79)⟩,⟨(R u90 Z1318 90),Z5091,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2121,Z5751,Z2121,Z2121⟩,⟨(R u49 Z2932 49),Z6530,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3847,(R (R Z7480 u44 44) u108 108),(R u79 Z557 79)⟩,⟨Z1495,(R Z5220 u84 84),Z1495,Z1495⟩,⟨Z2347,Z5834,Z2347,Z2347⟩,⟨Z3110,Z6712,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z727 15),(R Z4519 u102 102),Z7688,(R u15 Z727 15)⟩,⟨Z1770,(R Z5308 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2514 49),Z6062,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),(R (R Z6869 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3521,Z7078,(R Z163 u8 8)⟩,⟨(R u86 Z1057 86),Z5011,(R (R Z7833 u44 44) u108 108),(R u86 Z1057 86)⟩,⟨Z1942,(R Z5677 u102 102),Z1942,Z1942⟩,⟨(R Z2776 u22 22),(R Z6424 u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z415 1),Z3701,Z7352,(R u1 Z415 1)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5138,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2153,Z5775,Z2153,Z2153⟩,⟨Z2979,Z6580,Z2979,Z2979⟩⟩,⟨⟨(R Z613 u108 108),Z3878,Z7601,(R Z613 u108 108)⟩,⟨(R u86 Z1534 86),(R Z5250 u84 84),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2363,Z5859,Z2363,Z2363⟩,⟨(R u127 Z3154 127),Z6744,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4596 u102 102),(R Z7716 u104 104),(R u79 Z751 79)⟩,⟨Z1814,Z5461,Z1814,Z1814⟩,⟨(R u49 Z2547 49),Z6100,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3267 63),(R (R Z6896 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3585,Z7124,(R u65 Z225 65)⟩,⟨(R u24 Z1135 24),Z5033,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R Z2027 u104 104),Z5715,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2837 127),(R Z6465 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z470,Z3745,(R (R Z7389 u44 44) u108 108),Z470⟩,⟨Z1392,(R Z5162 u102 102),Z1392,Z1392⟩,⟨(R Z2184 u108 108),(R Z5798 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u90 Z3010 90),Z6623,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4124 u84 84),(R (R Z7638 u44 44) u108 108),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5269 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2393,Z5915,Z2393,Z2393⟩,⟨Z3197,Z6815,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z788 79),(R Z4912 u102 102),Z7745,(R u79 Z788 79)⟩,⟨(R Z1843 u44 44),Z5502,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2632 113),Z6138,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3299 127),Z6967,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3378,(R (R Z7011 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z941,Z4959,(R (R (R Z7777 u44 44) u104 104) u108 108),Z941⟩,⟨Z1896,Z5614,Z1896,Z1896⟩,⟨Z2679,(R (R Z6274 u44 44) u108 108),Z2679,Z2679⟩⟩,⟨⟨(R u86 (R u72 Z287 72) 86),Z3637,(R (R Z7158 u44 44) u108 108),(R u86 (R u72 Z287 72) 86)⟩,⟨(R Z1260 u26 26),(R Z5062 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2087,Z5739,Z2087,Z2087⟩,⟨(R Z2906 u104 104),Z6512,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z517 15),Z3811,Z7450,(R u15 Z517 15)⟩,⟨(R u90 Z1436 90),Z5190,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2319,Z5820,Z2319,Z2319⟩,⟨Z3084,(R (R Z6683 u44 44) u108 108),Z3084,Z3084⟩⟩,⟨⟨Z702,Z4332,(R Z7671 u104 104),Z702⟩,⟨Z1712,(R Z5294 u84 84),Z1712,Z1712⟩,⟨Z2478,Z6018,Z2478,Z2478⟩,⟨Z3227,Z6846,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3458,Z7058,(R u65 Z117 65)⟩,⟨(R u24 Z988 24),Z4991,Z7813,(R u24 Z988 24)⟩,⟨Z1930,Z5652,Z1930,Z1930⟩,⟨(R u113 Z2733 113),Z6342,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3670,Z7329,(R u72 Z380 72)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5101,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2130,(R Z5756 u102 102),Z2130,Z2130⟩,⟨(R u113 Z2947 113),Z6539,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z568,Z3858,(R Z7571 u104 104),Z568⟩,⟨Z1500,(R Z5237 u84 84),Z1500,Z1500⟩,⟨Z2351,Z5840,Z2351,Z2351⟩,⟨Z3119,Z6723,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z734 15),Z4532,Z7693,(R u15 Z734 15)⟩,⟨Z1787,(R Z5312 u84 84),Z1787,Z1787⟩,⟨(R u49 Z2524 49),Z6072,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),(R (R Z6876 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3536,Z7099,(R u72 Z174 72)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5019,Z7839,(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1950,Z5693,Z1950,Z1950⟩,⟨Z2781,(R (R Z6431 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),Z3710,Z7359,(R u65 Z434 65)⟩,⟨Z1349,Z5144,Z1349,Z1349⟩,⟨(R Z2158 u44 44),Z5782,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2989 u26 26),Z6590,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z617 u108 108),Z3882,(R Z7615 u104 104),(R Z617 u108 108)⟩,⟨(R u90 Z1539 90),(R Z5257 u84 84),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2367,Z5863,Z2367,Z2367⟩,⟨(R u127 Z3165 127),(R Z6772 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4624,(R (R Z7724 u44 44) u108 108),(R u79 Z755 79)⟩,⟨Z1819,Z5469,Z1819,Z1819⟩,⟨(R u49 Z2596 49),Z6112,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3271 63),Z6924,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3595,Z7131,(R u65 Z233 65)⟩,⟨(R Z1176 u88 88),Z5039,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2032,(R Z5719 u102 102),Z2032,Z2032⟩,⟨(R u127 Z2847 127),(R (R Z6474 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z483 u26 26),Z3760,Z7395,(R Z483 u26 26)⟩,⟨Z1400,Z5167,Z1400,Z1400⟩,⟨Z2203,(R Z5802 u102 102),Z2203,Z2203⟩,⟨(R u63 Z3025 63),(R (R (R Z6635 u44 44) u104 104) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4196 u84 84),(R Z7645 u104 104),(R u79 Z660 79)⟩,⟨(R u24 Z1617 24),(R Z5275 u84 84),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2398 u102 102),Z5947,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3201,Z6827,Z3201,Z3201⟩⟩,⟨⟨(R u79 (R u72 Z792 72) 79),(R Z4922 u84 84),(R (R (R Z7749 u44 44) u104 104) u108 108),(R u79 (R u72 Z792 72) 79)⟩,⟨Z1854,Z5507,Z1854,Z1854⟩,⟨(R u113 Z2636 113),Z6148,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3319,(R (R Z6977 u44 44) u108 108),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3327,(R (R Z6987 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4928 u84 84) u102 102),Z7755,(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5598,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2656,Z6155,Z2656,Z2656⟩⟩,⟨⟨Z247,Z3604,(R (R Z7140 u44 44) u108 108),Z247⟩,⟨(R u24 Z1189 24),Z5046,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2041,(R Z5724 u102 102),Z2041,Z2041⟩,⟨Z2859,Z6483,Z2859,Z2859⟩⟩,⟨⟨Z489,Z3765,Z7423,Z489⟩,⟨Z1411,Z5174,Z1411,Z1411⟩,⟨Z2230,(R Z5807 u102 102),Z2230,Z2230⟩,⟨(R u127 Z3050 127),(R (R Z6656 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z682,(R (R Z4220 u84 84) u102 102),Z7651,Z682⟩,⟨(R Z1656 u88 88),(R (R Z5281 u84 84) u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5978,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3212,Z6835,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,(R Z7019 u104 104),(R u1 Z40 1)⟩,⟨(R (R Z965 u81 81) u84 84),Z4979,(R (R Z7790 u44 44) u108 108),(R (R Z965 u81 81) u84 84)⟩,⟨Z1917,Z5626,Z1917,Z1917⟩,⟨(R (R Z2696 u84 84) u114 114),Z6302,(R (R Z2696 u84 84) u114 114),(R (R Z2696 u84 84) u114 114)⟩⟩,⟨⟨(R u15 Z318 15),Z3645,(R (R Z7165 u44 44) u108 108),(R u15 Z318 15)⟩,⟨(R u90 Z1268 90),(R Z5067 u84 84),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2109,Z5744,Z2109,Z2109⟩,⟨(R (R Z2911 u88 88) u104 104),Z6518,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z543 79),Z3820,(R Z7468 u104 104),(R u79 Z543 79)⟩,⟨Z1464,(R Z5211 u84 84),Z1464,Z1464⟩,⟨Z2330,Z5827,Z2330,Z2330⟩,⟨(R Z3094 u44 44),Z6695,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z718,Z4368,(R (R Z7679 u44 44) u108 108),Z718⟩,⟨Z1735,(R Z5300 u84 84),Z1735,Z1735⟩,⟨(R Z2503 u108 108),Z6042,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3237 63),(R (R Z6858 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3467,Z7067,(R u65 Z129 65)⟩,⟨(R Z1044 u22 22),Z5004,(R (R (R Z7825 u44 44) u104 104) u108 108),(R Z1044 u22 22)⟩,⟨Z1935,Z5660,Z1935,Z1935⟩,⟨(R u113 Z2745 113),Z6406,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),Z3684,Z7341,(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨(R u90 Z1327 90),Z5126,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2136,Z5764,Z2136,Z2136⟩,⟨(R u113 Z2958 113),Z6555,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z588 u44 44),Z3864,(R Z7590 u104 104),(R Z588 u44 44)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5243 u84 84),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2356,Z5849,Z2356,Z2356⟩,⟨Z3124,Z6729,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z744 79),Z4552,Z7701,(R u79 Z744 79)⟩,⟨Z1798,Z5453,Z1798,Z1798⟩,⟨(R u113 Z2535 113),(R (R Z6084 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3259 127),Z6881,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3557,Z7105,(R u1 Z200 1)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z5025 u102 102),(R (R Z7847 u44 44) u108 108),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2001,Z5706,Z2001,Z2001⟩,⟨(R u63 Z2808 63),Z6450,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3733,(R (R Z7372 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1369,Z5154,Z1369,Z1369⟩,⟨Z2171,(R Z5791 u102 102),Z2171,Z2171⟩,⟨(R u90 Z2995 90),(R (R Z6610 u44 44) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z630 15),(R Z3938 u102 102),(R (R Z7625 u44 44) u108 108),(R u15 Z630 15)⟩,⟨(R u86 Z1546 86),(R Z5262 u84 84),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2378,Z5868,Z2378,Z2378⟩,⟨Z3183,(R (R Z6788 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z762 15),Z4680,Z7730,(R u15 Z762 15)⟩,⟨Z1828,(R Z5479 u102 102),Z1828,Z1828⟩,⟨(R u49 Z2608 49),Z6126,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3292 127),(R Z6939 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3355,(R (R Z6996 u44 44) u108 108),(R u1 Z14 1)⟩,⟨Z926,(R Z4933 u84 84),(R (R Z7761 u44 44) u108 108),Z926⟩,⟨Z1874,Z5603,Z1874,Z1874⟩,⟨Z2666,Z6163,Z2666,Z2666⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3617,Z7149,(R (R Z270 u8 8) u22 22)⟩,⟨(R u24 (R (R Z1205 u8 8) u22 22) 24),Z5052,(R u24 (R (R Z1205 u8 8) u22 22) 24),(R u24 (R (R Z1205 u8 8) u22 22) 24)⟩,⟨Z2051,Z5728,Z2051,Z2051⟩,⟨(R u24 Z2872 24),Z6490,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u90 Z497 90),Z3774,Z7431,(R u90 Z497 90)⟩,⟨(R Z1415 u26 26),Z5180,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R Z2238 u108 108),(R Z5811 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z6675 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z690,(R Z4237 u84 84),(R Z7660 u104 104),Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5285 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5987,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3218,Z6839,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3433,(R (R Z7028 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u24 Z975 24),Z4983,(R Z7800 u104 104),(R u24 Z975 24)⟩,⟨(R Z1922 u102 102),Z5638,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2701 49),Z6326,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3652,Z7169,(R u79 (R u72 Z334 72) 79)⟩,⟨(R u90 Z1315 90),(R Z5071 u84 84),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2115,Z5748,Z2115,Z2115⟩,⟨(R u49 Z2920 49),Z6526,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3842,(R Z7473 u104 104),(R u79 Z551 79)⟩,⟨Z1473,(R Z5216 u84 84),Z1473,Z1473⟩,⟨Z2343,Z5831,Z2343,Z2343⟩,⟨Z3099,Z6703,Z3099,Z3099⟩⟩,⟨⟨Z722,(R Z4480 u102 102),Z7685,Z722⟩,⟨(R (R (R Z1761 u66 66) u102 102) u114 114),(R Z5304 u84 84),(R (R (R Z1761 u66 66) u102 102) u114 114),(R (R (R Z1761 u66 66) u102 102) u114 114)⟩,⟨(R u49 Z2510 49),Z6056,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3247 63),(R Z6866 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z150,Z3505,(R Z7075 u104 104),Z150⟩,⟨(R u86 Z1051 86),Z5008,(R Z7830 u104 104),(R u86 Z1051 86)⟩,⟨Z1939,(R Z5673 u102 102),Z1939,Z1939⟩,⟨Z2767,Z6416,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z408 1),Z3691,(R (R Z7348 u44 44) u108 108),(R u1 Z408 1)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5134,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2144,Z5771,Z2144,Z2144⟩,⟨Z2968,Z6563,Z2968,Z2968⟩⟩,⟨⟨Z605,Z3874,Z7597,Z605⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5247 u84 84),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2360,Z5856,Z2360,Z2360⟩,⟨(R u127 Z3151 127),(R Z6741 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4576,(R (R (R Z7713 u44 44) u104 104) u108 108),(R u79 Z748 79)⟩,⟨Z1809,Z5457,Z1809,Z1809⟩,⟨(R u49 Z2543 49),Z6095,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3264,Z6891,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3572,Z7115,(R u1 Z213 1)⟩,⟨Z1129,Z5030,Z7852,Z1129⟩,⟨Z2019,Z5712,Z2019,Z2019⟩,⟨(R u63 Z2826 63),Z6458,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z455,Z3739,(R Z7382 u104 104),Z455⟩,⟨Z1388,(R Z5159 u102 102),Z1388,Z1388⟩,⟨Z2181,(R Z5795 u102 102),Z2181,Z2181⟩,⟨Z3003,Z6616,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z646 79),Z4116,Z7633,(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5266 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2386,Z5883,Z2386,Z2386⟩,⟨Z3194,Z6808,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z785 79),Z4908,Z7738,(R u79 Z785 79)⟩,⟨Z1837,Z5491,Z1837,Z1837⟩,⟨(R u113 Z2622 113),Z6132,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3296 127),(R Z6964 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,(R (R Z7004 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z937,Z4954,Z7767,Z937⟩,⟨Z1892,Z5607,Z1892,Z1892⟩,⟨Z2671,Z6244,Z2671,Z2671⟩⟩,⟨⟨(R u72 Z275 72),Z3632,(R Z7154 u104 104),(R u72 Z275 72)⟩,⟨Z1248,(R Z5058 u84 84),Z1248,Z1248⟩,⟨(R Z2056 u8 8),Z5732,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2880,Z6504,Z2880,Z2880⟩⟩,⟨⟨(R Z507 u66 66),Z3799,Z7445,(R Z507 u66 66)⟩,⟨Z1430,Z5186,Z1430,Z1430⟩,⟨Z2300,Z5817,Z2300,Z2300⟩,⟨Z3073,(R (R Z6679 u44 44) u108 108),Z3073,Z3073⟩⟩,⟨⟨Z695,Z4320,(R (R (R Z7668 u44 44) u104 104) u108 108),Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5289 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2475 u44 44),(R (R Z6010 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3224,(R (R Z6843 u44 44) u108 108),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3452,Z7034,(R u1 Z104 1)⟩,⟨Z979,Z4988,(R (R Z7809 u44 44) u108 108),Z979⟩,⟨Z1927,Z5643,Z1927,Z1927⟩,⟨(R u113 Z2727 113),(R (R Z6332 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3663,(R (R Z7302 u44 44) u108 108),(R u79 Z343 79)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5093 u102 102),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2122,Z5752,Z2122,Z2122⟩,⟨(R u113 Z2940 113),Z6532,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z562,Z3848,(R (R Z7481 u44 44) u108 108),Z562⟩,⟨Z1496,(R Z5221 u84 84),Z1496,Z1496⟩,⟨Z2348,Z5835,Z2348,Z2348⟩,⟨Z3112,Z6713,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z728 15),(R Z4520 u102 102),Z7689,(R u15 Z728 15)⟩,⟨Z1774,(R Z5309 u84 84),Z1774,Z1774⟩,⟨(R u49 Z2515 49),Z6063,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3251 127),Z6872,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3522,Z7079,(R Z164 u8 8)⟩,⟨(R u86 Z1058 86),Z5014,(R (R Z7834 u44 44) u108 108),(R u86 Z1058 86)⟩,⟨Z1943,(R Z5678 u102 102),Z1943,Z1943⟩,⟨(R Z2777 u22 22),Z6428,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z421 1),Z3703,Z7354,(R u1 Z421 1)⟩,⟨(R u90 Z1337 90),(R Z5139 u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2154,Z5779,Z2154,Z2154⟩,⟨Z2982,(R (R Z6582 u44 44) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R Z614 u108 108),Z3879,(R (R Z7607 u44 44) u108 108),(R Z614 u108 108)⟩,⟨(R u86 Z1535 86),(R Z5254 u84 84),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2364,Z5860,Z2364,Z2364⟩,⟨(R u127 Z3162 127),Z6745,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4600 u102 102),(R Z7717 u104 104),(R u79 Z752 79)⟩,⟨Z1815,Z5462,Z1815,Z1815⟩,⟨(R u49 Z2549 49),Z6108,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3268 63),Z6899,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3589,Z7128,(R u65 Z226 65)⟩,⟨Z1148,Z5034,Z1148,Z1148⟩,⟨(R Z2028 u104 104),Z5716,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2840 127),(R Z6466 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z472,Z3756,(R (R Z7390 u44 44) u108 108),Z472⟩,⟨Z1393,(R Z5163 u102 102),Z1393,Z1393⟩,⟨(R Z2185 u108 108),(R Z5799 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3012 u114 114),Z6624,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u79 Z657 79),Z4148,Z7640,(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5270 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2395 u102 102),(R (R Z5935 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3198,Z6818,Z3198,Z3198⟩⟩,⟨⟨(R u79 (R u72 Z789 72) 79),Z4917,Z7746,(R u79 (R u72 Z789 72) 79)⟩,⟨(R Z1844 u44 44),Z5503,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2633 113),Z6139,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3300 127),Z6972,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3380,Z7014,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z960,Z4962,(R (R Z7782 u44 44) u108 108),Z960⟩,⟨Z1897,Z5615,Z1897,Z1897⟩,⟨Z2681,(R (R Z6275 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨Z300,Z3639,Z7159,Z300⟩,⟨(R u90 Z1262 90),(R Z5063 u84 84),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2096,Z5740,Z2096,Z2096⟩,⟨(R Z2907 u88 88),(R (R Z6513 u44 44) u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z518 15),Z3813,Z7452,(R u15 Z518 15)⟩,⟨(R Z1445 u84 84),Z5191,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2326,Z5822,Z2326,Z2326⟩,⟨Z3086,(R (R Z6684 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨Z704,(R Z4336 u102 102),(R Z7672 u104 104),Z704⟩,⟨Z1723,(R Z5295 u84 84),Z1723,Z1723⟩,⟨(R Z2479 u44 44),Z6022,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3228,Z6847,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,(R (R Z7063 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u24 Z989 24),Z4998,(R (R (R Z7818 u44 44) u104 104) u108 108),(R u24 Z989 24)⟩,⟨Z1931,(R Z5654 u102 102),Z1931,Z1931⟩,⟨(R u113 Z2738 113),Z6344,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u72 Z390 72),Z3672,Z7332,(R u72 Z390 72)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5115,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2131,(R Z5757 u102 102),Z2131,Z2131⟩,⟨(R u113 Z2952 113),Z6548,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z576,Z3859,(R (R Z7573 u44 44) u108 108),Z576⟩,⟨Z1503,(R (R Z5238 u84 84) u102 102),Z1503,Z1503⟩,⟨Z2352,Z5841,Z2352,Z2352⟩,⟨(R Z3120 u108 108),(R Z6724 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z737 15),Z4536,Z7695,(R u15 Z737 15)⟩,⟨Z1788,(R Z5434 u102 102),Z1788,Z1788⟩,⟨(R u113 Z2530 113),Z6078,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),(R (R Z6877 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3546,(R Z7100 u104 104),(R u72 Z185 72)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5020,(R (R Z7843 u44 44) u108 108),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1977,Z5694,Z1977,Z1977⟩,⟨(R u86 Z2783 86),(R (R Z6432 u44 44) u108 108),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z437 65),Z3716,Z7360,(R u65 Z437 65)⟩,⟨Z1355,Z5145,Z1355,Z1355⟩,⟨Z2167,Z5783,Z2167,Z2167⟩,⟨(R Z2990 u26 26),Z6596,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z618,Z3883,(R Z7616 u104 104),Z618⟩,⟨(R u86 Z1540 86),(R Z5258 u84 84),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2368,Z5864,Z2368,Z2368⟩,⟨(R u127 Z3166 127),Z6775,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4636,(R (R Z7725 u44 44) u108 108),(R u79 Z757 79)⟩,⟨Z1821,Z5470,Z1821,Z1821⟩,⟨(R u49 Z2597 49),Z6118,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3272 63),(R Z6925 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3596,(R (R Z7132 u44 44) u108 108),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),Z5042,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2033,(R Z5720 u102 102),Z2033,Z2033⟩,⟨(R u127 Z2849 127),(R (R Z6475 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z484 u26 26),Z3761,Z7396,(R Z484 u26 26)⟩,⟨Z1401,Z5168,Z1401,Z1401⟩,⟨Z2204,(R Z5803 u102 102),Z2204,Z2204⟩,⟨(R u63 Z3036 63),(R (R (R Z6636 u44 44) u104 104) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z671,(R Z4204 u84 84),(R (R Z7647 u44 44) u108 108),Z671⟩,⟨Z1629,(R (R Z5277 u84 84) u102 102),Z1629,Z1629⟩,⟨(R Z2399 u102 102),Z5954,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3203,Z6829,Z3203,Z3203⟩⟩,⟨⟨(R u79 (R u72 Z793 72) 79),(R Z4924 u84 84),(R Z7750 u104 104),(R u79 (R u72 Z793 72) 79)⟩,⟨Z1860,Z5587,Z1860,Z1860⟩,⟨Z2645,(R (R Z6150 u44 44) u108 108),Z2645,Z2645⟩,⟨Z3320,Z6978,Z3320,Z3320⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34138 ok34138)
