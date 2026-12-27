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
private def s20138 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136352529055784) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 8855392018564662329398) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029609626) (lf 111061815083046) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 114852675792889672658419804)) (node (node (lf 13624270987) (lf 9297861653864642740240) (lf 13624270987) (lf 13624270987)) (node (lf 68723570860061) (lf 11945893938) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 16375513148) (lf 1925315) (lf 1925315)) (lf 3178773)) (node (node (lf 954848893111279762) (lf 7822203197156533583896) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 15638012041) (lf 8117369107938839773192) (lf 15638012041) (lf 15638012041)) (lf 13429734148749317144652) (lf 3359055)) (node (node (lf 778267) (lf 819750793317302312) (lf 778267) (lf 778267)) (node (lf 133605092925651) (lf 8707773006888699510796) (lf 133605092925651) (lf 133605092925651)) (lf 16443662549) (lf 3506557))) (node (node (node (lf 4630585349) (lf 954873085252239432) (lf 4630585349) (lf 4630585349)) (node (lf 11289920813158002606098) (lf 1080980466318344268) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555702301) (lf 8707755008982864412714) (lf 53332555702301) (lf 53332555702301)) (lf 1056863)) (node (node (lf 1171471) (lf 783705505100316688) (lf 1171471) (lf 1171471)) (node (lf 614467) (lf 13556768842) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 8707908145663846449220) (lf 16040927463) (lf 16040927463)) (lf 3522847)) (node (node (lf 10330428900450345598996) (lf 9298113859841822457880) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1053962173196812426) (lf 8117450172732132589576) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 7449731119) (lf 3318163)) (node (node (lf 2214797329) (lf 1008908577555300392) (lf 2214797329) (lf 2214797329)) (node (lf 46734814781461) (lf 7305676346494193844244) (lf 46734814781461) (lf 46734814781461)) (lf 16577781975) (lf 878304191582781456))) (node (node (node (lf 13355901063) (lf 1117009268907638868) (lf 13355901063) (lf 13355901063)) (node (lf 1499191) (lf 8265123242996786741326) (lf 1499191) (lf 1499191)) (node (lf 1008927827197329564) (lf 127555295051826) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 2105473)) (node (node (lf 1140973581) (lf 1080943082922934288) (lf 1140973581) (lf 1140973581)) (node (lf 47834058006599) (lf 630578718649188360) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 127557442535506) (lf 66528037642281) (lf 66528037642281)) (lf 3359031)) (node (node (lf 14698127515) (lf 7822203199355556839452) (lf 14698127515) (lf 14698127515)) (node (lf 43435743043599) (lf 9003074032256896827400) (lf 43435743043599) (lf 43435743043599)) (lf 7584194665) (lf 3228009)) (node (node (lf 88859811084653856798556166) (lf 1080977167783411752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990909030104334484) (lf 7453367392674450538516) (lf 990909030104334484) (lf 990909030104334484)) (lf 136905641238713) (lf 954846689523687448))) (node (node (node (lf 83572548509830) (lf 7600743184681767469072) (lf 83572548509830) (lf 83572548509830)) (node (lf 16711622839) (lf 891787499385962504) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450695200) (lf 129754720993336) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3187075)) (node (node (lf 14161207443) (lf 6420169582758764707864) (lf 14161207443) (lf 14161207443)) (node (lf 8486466157489772093634) (lf 6272640657369000624136) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 7315742763) (lf 3195205)) (node (node (lf 85837127663781805736280084) (lf 1008892084881031196) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16174882961) (lf 7748434228663000907788) (lf 16174882961) (lf 16174882961)) (lf 16443662547) (lf 3277173)) (node (node (lf 7046766601) (lf 1135043453861691432) (lf 7046766601) (lf 7046766601)) (node (lf 67626206978123) (lf 120956211920916) (lf 67626206978123) (lf 67626206978123)) (lf 16980598971) (lf 1135014318951071772)))) (node (node (node (node (lf 90119) (lf 1080971124630487086) (lf 90119) (lf 90119)) (node (lf 130853629149350) (lf 8265069188806141919290) (lf 130853629149350) (lf 130853629149350)) (node (lf 53332555817037) (lf 129753513033766) (lf 53332555817037) (lf 53332555817037)) (lf 139105067245789)) (node (node (lf 7453250302387237781643) (lf 900799095143464976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 516155) (lf 990893079265796152) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 108864805060676) (lf 7852597349) (lf 7852597349)) (lf 3293461)) (node (node (lf 5838921751) (lf 8855256894083166552088) (lf 5838921751) (lf 5838921751)) (node (lf 58829979623499) (lf 882780298319200264) (lf 58829979623499) (lf 58829979623499)) (lf 139104396091627) (lf 3162451)) (node (node (lf 1319067) (lf 1080959575597105192) (lf 1319067) (lf 1319067)) (node (lf 133605092909203) (lf 129751768203276) (lf 133605092909203) (lf 133605092909203)) (lf 1135043461982863572) (lf 3408255))) (node (node (node (lf 1105927) (lf 1135017070347386952) (lf 1105927) (lf 1105927)) (node (lf 12550824083) (lf 1008926169741606988) (lf 12550824083) (lf 12550824083)) (node (lf 68725718556701) (lf 129753781469226) (lf 68725718556701) (lf 68725718556701)) (lf 974943)) (node (node (lf 5301723143) (lf 8855220860888101011472) (lf 5301723143) (lf 5301723143)) (node (lf 1663171) (lf 990907373118521426) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 115462009143366) (lf 16040911047) (lf 16040911047)) (lf 3162411)) (node (node (lf 88520954912905) (lf 85767007567900) (lf 88520954912905) (lf 88520954912905)) (node (lf 59929625469003) (lf 111059801817096) (lf 59929625469003) (lf 59929625469003)) (lf 16175194319) (lf 3473761)) (node (node (lf 10805813393) (lf 954873077803057192) (lf 10805813393) (lf 10805813393)) (node (lf 64327672045589) (lf 8117333085738890510356) (lf 64327672045589) (lf 64327672045589)) (lf 2039929) (lf 954870333050617872))) (node (node (node (lf 13745036271623) (lf 1080987068958376032) (lf 13745036271623) (lf 13745036271623)) (node (lf 1107986675685277862) (lf 8265123246295321624660) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 794719) (lf 990893079265771576) (lf 794719) (lf 794719)) (lf 8658034801)) (node (node (lf 9731940489) (lf 8855391997673941401616) (lf 9731940489) (lf 9731940489)) (node (lf 98530627489893313900199942) (lf 7748263089678137262088) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 9003002015344788996178) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359035)) (node (node (lf 14698111115) (lf 8264961085922410414108) (lf 14698111115) (lf 14698111115)) (node (lf 16040714443) (lf 7305577262904345001996) (lf 16040714443) (lf 16040714443)) (lf 16175194349) (lf 3244397)) (node (node (lf 100067236438150) (lf 1117009263874179112) (lf 100067236438150) (lf 100067236438150)) (node (lf 1761367) (lf 8560172037099036901396) (lf 1761367) (lf 1761367)) (lf 1153058410315284664) (lf 1008913529116033048))) (node (node (node (lf 109961364504713) (lf 8264825971336519286800) (lf 109961364504713) (lf 109961364504713)) (node (lf 16711622809) (lf 1044909887320743944) (lf 16711622809) (lf 16711622809)) (node (lf 1153045214564941984) (lf 9003074058645175894072) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3285391)) (node (node (lf 1220629) (lf 9150287705672744402968) (lf 1220629) (lf 1220629)) (node (lf 8486466157489704943750) (lf 9002758780282980319240) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906726091) (lf 3342661)) (node (node (lf 121506572230797) (lf 8265069172313467502620) (lf 121506572230797) (lf 121506572230797)) (node (lf 131956429406352) (lf 891789696731414540) (lf 131956429406352) (lf 131956429406352)) (lf 9224480056519836713138) (lf 3375481)) (node (node (lf 10994736874783047434250) (lf 8855274920576303972398) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 104576584825608357357961242) (lf 8560280123490093989908) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16846250171) (lf 109964249595944)))) (node (node (node (node (lf 1138823) (lf 1135014320695902262) (lf 1138823) (lf 1138823)) (node (lf 7583686697) (lf 1080973869248512072) (lf 7583686697) (lf 7583686697)) (node (lf 51133398294557) (lf 8560090984400371990570) (lf 51133398294557) (lf 51133398294557)) (lf 141304224653533)) (node (node (lf 9887580933094851559428) (lf 963849490866176016) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1507488) (lf 120952655151164) (lf 1507488) (lf 1507488)) (node (lf 7852564549) (lf 9002956971651933814852) (lf 7852564549) (lf 7852564549)) (lf 3522841)) (node (node (lf 12282159251) (lf 1080947480969445400) (lf 12282159251) (lf 12282159251)) (node (lf 99740291179273090748661770) (lf 9127297032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 138554573168874) (lf 3424599)) (node (node (lf 1269911) (lf 100060658843688) (lf 1269911) (lf 1269911)) (node (lf 8929188018558074372242) (lf 9003001976861882023948) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7986798647) (lf 13086851107))) (node (node (node (lf 4765048839) (lf 123158389325900) (lf 4765048839) (lf 4765048839)) (node (lf 1466517) (lf 1117015860944044108) (lf 1466517) (lf 1466517)) (node (lf 123709890978005) (lf 107764085456946) (lf 123709890978005) (lf 123709890978005)) (lf 2105591)) (node (node (lf 11745239183) (lf 819734302119346192) (lf 11745239183) (lf 11745239183)) (node (lf 97926681115943860034904130) (lf 15570108511) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15503777959) (lf 134153707094086) (lf 15503777959) (lf 15503777959)) (lf 3326251)) (node (node (lf 828750302635278472) (lf 981870486713860124) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 51132458639373) (lf 9002956938666584981512) (lf 51132458639373) (lf 51132458639373)) (lf 16040911055) (lf 3162467)) (node (node (lf 1319057) (lf 116553870311464) (lf 1319057) (lf 1319057)) (node (lf 121510330785941) (lf 7453286327881157722132) (lf 121510330785941) (lf 121510330785941)) (lf 13872528070710259515496) (lf 1080971122617221136))) (node (node (node (lf 40134926016521) (lf 1135039060579942512) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339772715033) (lf 8855446081551400173658) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843423) (lf 107764488110136) (lf 1843423) (lf 1843423)) (lf 17249050865)) (node (node (lf 1204243) (lf 9150548910053085855760) (lf 1204243) (lf 1204243)) (node (lf 118211393167559) (lf 8707493781512778776584) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664621465800) (lf 129757942218856) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3522875)) (node (node (lf 15944730714125) (lf 7896107269240841109532) (lf 15944730714125) (lf 15944730714125)) (node (lf 8781650092016033906830) (lf 8559955859918876213260) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17248952553) (lf 3211631)) (node (node (lf 1035927981531652230) (lf 1080983764853276712) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 118211661586583) (lf 108861583835156) (lf 118211661586583) (lf 118211661586583)) (lf 2056315) (lf 878297595318222876))) (node (node (node (lf 5033271307) (lf 702640709391581200) (lf 5033271307) (lf 5033271307)) (node (lf 32439015923739) (lf 909808494965243924) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 945864778902454332) (lf 942183) (lf 942183)) (lf 3260681)) (node (node (lf 10182981044251920580612) (lf 900803493189976088) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 57729259986953) (lf 7748398197666958622728) (lf 57729259986953) (lf 57729259986953)) (lf 16846250187) (lf 3260743)) (node (node (lf 121506572181645) (lf 9298113862040845713436) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834460741651) (lf 7453367388276404027404) (lf 47834460741651) (lf 47834460741651)) (lf 13724918087124272316500) (lf 3539321)) (node (node (lf 15772016811) (lf 1080959575597350958) (lf 15772016811) (lf 15772016811)) (node (lf 121510733439131) (lf 8707628905994274553894) (lf 121510733439131) (lf 121510733439131)) (lf 68727732084845) (lf 116553870237736)))) (node (node (node (node (lf 1597579) (lf 1008913531397734458) (lf 1597579) (lf 1597579)) (node (lf 167133283991568) (lf 981897974504865868) (lf 167133283991568) (lf 167133283991568)) (node (lf 53332555767885) (lf 990885382684377130) (lf 53332555767885) (lf 53332555767885)) (lf 1153060609606910172)) (node (node (lf 9731940491) (lf 1116971880478474256) (lf 9731940491) (lf 9731940491)) (node (lf 17181376672) (lf 1044942872669577284) (lf 17181376672) (lf 17181376672)) (node (lf 7047274567) (lf 134153572876356) (lf 7047274567) (lf 7047274567)) (lf 3490077)) (node (node (lf 14429905047) (lf 7896161310237346398232) (lf 14429905047) (lf 14429905047)) (node (lf 129207314768011) (lf 1098953083654209544) (lf 129207314768011) (lf 129207314768011)) (lf 7584211023) (lf 3440987)) (node (node (lf 1318945) (lf 1135007169977434152) (lf 1318945) (lf 1318945)) (node (lf 51132995625029) (lf 7231871355800711905300) (lf 51132995625029) (lf 51132995625029)) (lf 16712130775) (lf 79169333821456))) (node (node (node (lf 13355786375) (lf 963883583041880142) (lf 13355786375) (lf 13355786375)) (node (lf 2007225) (lf 1135043453861691468) (lf 2007225) (lf 2007225)) (node (lf 121510733455517) (lf 8117459203021131530290) (lf 121510733455517) (lf 121510733455517)) (lf 2056431)) (node (node (lf 11745222791) (lf 8264979093723850162192) (lf 11745222791) (lf 11745222791)) (node (lf 97926681115943859833552900) (lf 1062970465587028060) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500755017) (lf 129755928952906) (lf 66527500755017) (lf 66527500755017)) (lf 3227955)) (node (node (lf 6107389979) (lf 1134992876326158364) (lf 6107389979) (lf 6107389979)) (node (lf 12249052438445024641036) (lf 134149546344456) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1974385) (lf 3309923)) (node (node (lf 417827) (lf 131948912148520) (lf 417827) (lf 417827)) (node (lf 121510330671253) (lf 101165002326036) (lf 121510330671253) (lf 121510330671253)) (lf 13872528070710125199416) (lf 107212584583192))) (node (node (node (lf 79791760605869319544422404) (lf 6420151563962208682000) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1515703) (lf 9298276029010826690656) (lf 1515703) (lf 1515703)) (node (lf 1843297) (lf 8117477220718175928376) (lf 1843297) (lf 1843297)) (lf 17248952545)) (node (node (lf 10134659219) (lf 9298167898639304491024) (lf 10134659219) (lf 10134659219)) (node (lf 118210990497927) (lf 7748299118475156291592) (lf 118210990497927) (lf 118210990497927)) (node (lf 136355549880520) (lf 9003074085033454960744) (lf 136355549880520) (lf 136355549880520)) (lf 3326269)) (node (node (lf 51129237020685) (lf 9298059818845317169180) (lf 51129237020685) (lf 51129237020685)) (node (lf 15101190289) (lf 93467883945996) (lf 15101190289) (lf 15101190289)) (lf 7852679219) (lf 3482023)) (node (node (lf 31338833174537) (lf 1117015860944044072) (lf 31338833174537) (lf 31338833174537)) (node (lf 1108007568553853078) (lf 115458653700116) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8255135803) (lf 1008892084880695324))) (node (node (node (lf 10403029131) (lf 7895909104260166680592) (lf 10403029131) (lf 10403029131)) (node (lf 102816283967642) (lf 882796792805621798) (lf 102816283967642) (lf 102816283967642)) (node (lf 1925351) (lf 14093533244) (lf 1925351) (lf 1925351)) (lf 3244301)) (node (node (lf 10537312403) (lf 1080947480969150488) (lf 10537312403) (lf 10537312403)) (node (lf 15638012103) (lf 801715504489578504) (lf 15638012103) (lf 15638012103)) (lf 62129722712141) (lf 3244363)) (node (node (lf 990878240020267148) (lf 8855446047466539712540) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 102158438002440724053245970) (lf 108861046964236) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 136905641320661) (lf 3391869)) (node (node (lf 1941675) (lf 9150666020136072118318) (lf 1941675) (lf 1941675)) (node (lf 120410684874907) (lf 990883183661121574) (lf 120410684874907) (lf 120410684874907)) (lf 68727329366109) (lf 123158389325864))))) (node (node (node (node (node (lf 90117) (lf 138551552344104) (lf 90117) (lf 90117)) (node (lf 3154468903) (lf 1080966172667117626) (lf 3154468903) (lf 3154468903)) (node (lf 9224371956382669815962) (lf 115459861659686) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 114852675792889672658288700)) (node (node (lf 11476885643) (lf 783705503087001616) (lf 11476885643) (lf 11476885643)) (node (lf 173731159187514) (lf 11946156082) (lf 173731159187514) (lf 173731159187514)) (node (lf 1990851) (lf 1044956066809086012) (lf 1990851) (lf 1990851)) (lf 3195157)) (node (node (lf 1237015) (lf 8264925054926368129048) (lf 1237015) (lf 1237015)) (node (lf 1044945627757707400) (lf 8707664918298619166728) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 13429788193594314408012) (lf 3440975)) (node (node (lf 188431) (lf 837765192095219752) (lf 188431) (lf 188431)) (node (lf 133605361361107) (lf 115458116829196) (lf 133605361361107) (lf 133605361361107)) (lf 16980582645) (lf 3539325))) (node (node (node (lf 1409392645) (lf 963880284506996808) (lf 1409392645) (lf 1409392645)) (node (lf 11289920815357025861650) (lf 1135023662652096588) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057693) (lf 111062083518506) (lf 68725987057693) (lf 68725987057693)) (lf 1007735)) (node (node (lf 5301739535) (lf 7822203192758487072784) (lf 5301739535) (lf 5301739535)) (node (lf 680003) (lf 990902975072010314) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 9003056050843736145988) (lf 16577798375) (lf 16577798375)) (lf 3162407)) (node (node (lf 10330428900450345598984) (lf 783712100156768284) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 51132458688581) (lf 8707745983091911983112) (lf 51132458688581) (lf 51132458688581)) (lf 110620845065368920025317422) (lf 3375457)) (node (node (lf 6509830169) (lf 1080966172666970152) (lf 6509830169) (lf 6509830169)) (node (lf 64327135158293) (lf 7453250299084138692628) (lf 64327135158293) (lf 64327135158293)) (lf 16577781943) (lf 900827137522073616))) (node (node (node (lf 13356032135) (lf 1008923977362178134) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407855638) (lf 9150593980134220103758) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135030266232520860) (lf 129754318340146) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658067577)) (node (node (lf 1140957193) (lf 1116971880478769168) (lf 1140957193) (lf 1140957193)) (node (lf 56630687899719) (lf 7231754255613330292744) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129453998121) (lf 129756465823826) (lf 62129453998121) (lf 62129453998121)) (lf 3424567)) (node (node (lf 12550627475) (lf 8264925057125391384604) (lf 12550627475) (lf 12550627475)) (node (lf 12322920488879339945998) (lf 6272559594774731063308) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8657969261) (lf 3309929)) (node (node (lf 100617059360903) (lf 1117005965339246632) (lf 100617059360903) (lf 100617059360903)) (node (lf 1098999269653364884) (lf 7748515297854340235284) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141303956185273) (lf 954846689523949592))) (node (node (node (lf 900803498022609030) (lf 7822104113566684741648) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1515673) (lf 945830694914506760) (lf 1515673) (lf 1515673)) (node (lf 1585337444088922144) (lf 134152767569976) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3195139)) (node (node (lf 14161240211) (lf 702645109854011416) (lf 14161240211) (lf 14161240211)) (node (lf 7896134315035445444742) (lf 6567788562548890320904) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7181262891) (lf 3227973)) (node (node (lf 85837127663781805736280076) (lf 1080949679992700956) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 131956429406408) (lf 97865930522636) (lf 131956429406408) (lf 131956429406408)) (lf 16577880275) (lf 3309941)) (node (node (lf 57728185999369) (lf 819750794793762862) (lf 57728185999369) (lf 57728185999369)) (node (lf 51133398212635) (lf 127553281785876) (lf 51133398212635) (lf 51133398212635)) (lf 16846315739) (lf 107214061027368)))) (node (node (node (node (lf 155659) (lf 878304194132918326) (lf 155659) (lf 155659)) (node (lf 130853629149326) (lf 9298140900131284402234) (lf 130853629149326) (lf 130853629149326)) (node (lf 68725987057755) (lf 134151559610406) (lf 68725987057755) (lf 68725987057755)) (lf 139105067180253)) (node (node (lf 1155085) (lf 79169937801232) (lf 1155085) (lf 1155085)) (node (lf 516151) (lf 107758515421244) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 111063828348996) (lf 7047258181) (lf 7047258181)) (lf 3326229)) (node (node (lf 10268893331) (lf 7822257240352062128152) (lf 10268893331) (lf 10268893331)) (node (lf 50032947060747) (lf 891787497708158984) (lf 50032947060747) (lf 50032947060747)) (lf 16175177963) (lf 3195219)) (node (node (lf 1319063) (lf 1116988373152940072) (lf 1319063) (lf 1319063)) (node (lf 133605361344659) (lf 134149814779916) (lf 133605361344659) (lf 133605361344659)) (lf 2023543) (lf 3441023))) (node (node (node (lf 1006706695) (lf 113262784528460) (lf 1006706695) (lf 1006706695)) (node (lf 16308986035) (lf 1080983764853276748) (lf 16308986035) (lf 16308986035)) (node (lf 68725718491165) (lf 134151828045866) (lf 68725718491165) (lf 68725718491165)) (lf 909407)) (node (node (lf 5301985295) (lf 9150368766067990708240) (lf 5301985295) (lf 5301985295)) (node (lf 1728707) (lf 1062964968028889170) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 120959567364166) (lf 16040911015) (lf 16040911015)) (lf 3244331)) (node (node (lf 101715094446217) (lf 927827290380107804) (lf 101715094446217) (lf 101715094446217)) (node (lf 51132458688525) (lf 8707773004689676255240) (lf 51132458688525) (lf 51132458688525)) (lf 16175194287) (lf 3490145)) (node (node (lf 1319069) (lf 1008916274136809512) (lf 1319069) (lf 1319069)) (node (lf 64327135043605) (lf 8560054943508725055508) (lf 64327135043605) (lf 64327135043605)) (lf 66528440393833) (lf 963877532305375248))) (node (node (node (lf 40133852209159) (lf 1117015865977405536) (lf 40133852209159) (lf 40133852209159)) (node (lf 1107986675685277846) (lf 8855446078252865290324) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 778331) (lf 1044936275599523896) (lf 778331) (lf 778331)) (lf 8658034785)) (node (node (lf 10805715085) (lf 9298113855443775946768) (lf 10805715085) (lf 10805715085)) (node (lf 98531217785703672605851654) (lf 76974940848136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803303) (lf 127558113624156) (lf 136905372803303) (lf 136905372803303)) (lf 3391803)) (node (node (lf 14698373275) (lf 9150404801462079504412) (lf 14698373275) (lf 14698373275)) (node (lf 13893197967) (lf 7453151215494289850380) (lf 13893197967) (lf 13893197967)) (lf 16175194345) (lf 3260781)) (node (node (lf 126456052433063) (lf 1135023662652096552) (lf 126456052433063) (lf 126456052433063)) (node (lf 12618104422856248672278) (lf 8707745989688981749780) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1121531563521933496) (lf 1080971123154092056))) (node (node (node (lf 1138699) (lf 8855121781696298680336) (lf 1138699) (lf 1138699)) (node (lf 1531963) (lf 1062924286098661384) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 13153894460) (lf 876645) (lf 876645)) (lf 3293443)) (node (node (lf 46731190542357) (lf 9297861658262689251352) (lf 46731190542357) (lf 46731190542357)) (node (lf 1646665) (lf 765686707470549000) (lf 1646665) (lf 1646665)) (lf 15906726059) (lf 3162439)) (node (node (lf 88521223348365) (lf 8043735265026314502172) (lf 88521223348365) (lf 88521223348365)) (node (lf 1080987069697294480) (lf 9395732492) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 2007157) (lf 3424633)) (node (node (lf 10994736881380117200906) (lf 900815588086579246) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 104576584825608357357895706) (lf 8707854076080038838292) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16846119099) (lf 13086851112)))) (node (node (node (node (lf 1204359) (lf 107214866579514) (lf 1204359) (lf 1204359)) (node (lf 7583686673) (lf 8265105225299742343240) (lf 7583686673) (lf 7583686673)) (node (lf 68725718605901) (lf 101166478721066) (lf 68725718605901) (lf 68725718605901)) (lf 139104664527069)) (node (node (lf 9887797105876965343236) (lf 981863889644093456) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 2097336) (lf 909834883244310596) (lf 2097336) (lf 2097336)) (node (lf 1892455) (lf 120959433146436) (lf 1892455) (lf 1892455)) (lf 3375389)) (node (node (lf 14429642899) (lf 1134990677303197720) (lf 14429642899) (lf 14429642899)) (node (lf 99740291233316286277107722) (lf 990866690986704904) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 1957999) (lf 3490135)) (node (node (lf 1269903) (lf 963870381587218472) (lf 1269903) (lf 1269903)) (node (lf 8929206032956583854226) (lf 8707908114877520871436) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 7986667575) (lf 116561319460899))) (node (node (node (lf 9597689991) (lf 136347495530531) (lf 9597689991) (lf 9597689991)) (node (lf 2007219) (lf 1135030259721961548) (lf 2007219) (lf 2007219)) (node (lf 139103322218715) (lf 7453376416366379712562) (lf 139103322218715) (lf 139103322218715)) (lf 2105583)) (node (node (lf 13892722831) (lf 8855256889685120040976) (lf 13892722831) (lf 13892722831)) (node (lf 97926090784102505085681668) (lf 15838576735) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266164902) (lf 115462277578826) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244337)) (node (node (lf 1269787) (lf 1008892084880736284) (lf 1269787) (lf 1269787)) (node (lf 59928551661581) (lf 120955406614536) (lf 59928551661581) (lf 59928551661581)) (lf 16040911023) (lf 3195235)) (node (node (lf 1843361) (lf 117653516156968) (lf 1843361) (lf 1843361)) (node (lf 134704470319301) (lf 7748434233061047418900) (lf 134704470319301) (lf 134704470319301)) (lf 13872528070710259515448) (lf 1116999919636250640))) (node (node (node (lf 40134926082057) (lf 1135043458626453624) (lf 40134926082057) (lf 40134926082057)) (node (lf 66524279136297) (lf 9150593986731289870426) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827035) (lf 108863999754296) (lf 1827035) (lf 1827035)) (lf 2105597)) (node (node (lf 3422724115) (lf 8265123208911926280208) (lf 3422724115) (lf 3422724115)) (node (lf 127007486189767) (lf 6567707497755597504520) (lf 127007486189767) (lf 127007486189767)) (node (lf 136355549880550) (lf 134155988795496) (lf 136355549880550) (lf 136355549880550)) (lf 3178813)) (node (node (lf 33537051025429) (lf 8265042150715703230492) (lf 33537051025429) (lf 33537051025429)) (node (lf 15101190345) (lf 8707529812508821061644) (lf 15101190345) (lf 15101190345)) (lf 1153054011731837160) (lf 3285391)) (node (node (lf 3825541159) (lf 1117012562409111592) (lf 3825541159) (lf 3825541159)) (node (lf 1108007568553951430) (lf 111060607123476) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8389615723) (lf 878301993364799516))) (node (node (node (lf 2885804043) (lf 6420169578360718196752) (lf 2885804043) (lf 2885804043)) (node (lf 67623924949035) (lf 9932890132) (lf 67623924949035) (lf 67623924949035)) (node (lf 942187) (lf 13288128572) (lf 942187) (lf 942187)) (lf 3293449)) (node (node (lf 10182981046450943836164) (lf 83567984312344) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 57729259970569) (lf 93467615510536) (lf 57729259970569) (lf 57729259970569)) (lf 15772246187) (lf 3342663)) (node (node (lf 720662262378037388) (lf 8265105201110486532124) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 50033618214931) (lf 107761535320076) (lf 50033618214931) (lf 50033618214931)) (lf 13724936101522781798484) (lf 3187075)) (node (node (lf 15772115115) (lf 1116988373153185838) (lf 15772115115) (lf 15772115115)) (node (lf 138003542139083) (lf 101166210285606) (lf 138003542139083) (lf 138003542139083)) (lf 68727732084797) (lf 116561319460904)))) (node (node (node (node (lf 106662426919046) (lf 1080971125435793466) (lf 106662426919046) (lf 106662426919046)) (node (lf 167133283942416) (lf 1008919572671742028) (lf 167133283942416) (lf 167133283942416)) (node (lf 68725987057749) (lf 1044928579018129450) (lf 68725987057749) (lf 68725987057749)) (lf 1139548161054703836)) (node (node (lf 10537246859) (lf 1134986279256391696) (lf 10537246859) (lf 10537246859)) (node (lf 1597507) (lf 1062957271447494724) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 8560280149878373056580) (lf 7047274535) (lf 7047274535)) (lf 3522845)) (node (node (lf 7896026202252887867526) (lf 8265096191712208519192) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1053962173398212802) (lf 7453367386077380771848) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 7584210991) (lf 3490139)) (node (node (lf 2214830105) (lf 102259682132008) (lf 2214830105) (lf 2214830105)) (node (lf 64327672045651) (lf 91269397528596) (lf 64327672045651) (lf 64327672045651)) (lf 16712130743) (lf 107212047712272))) (node (node (node (lf 11208351879) (lf 1008919579315667022) (lf 11208351879) (lf 11208351879)) (node (lf 16443187349) (lf 8265096221399022469198) (lf 16443187349) (lf 16443187349)) (node (lf 139103053766813) (lf 111062620389426) (lf 139103053766813) (lf 139103053766813)) (lf 2023663)) (node (node (lf 13892706439) (lf 8855274904083629555728) (lf 13892706439) (lf 13892706439)) (node (lf 13423386818) (lf 1062977062656868447) (lf 13423386818) (lf 13423386818)) (node (lf 66527500754985) (lf 134153975529546) (lf 66527500754985) (lf 66527500754985)) (lf 3277107)) (node (node (lf 10537361555) (lf 6715398554930970476572) (lf 10537361555) (lf 10537361555)) (node (lf 12249124504285601153036) (lf 8560280116893024223240) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 62129856946281) (lf 3342691)) (node (node (lf 1368103) (lf 136347495530536) (lf 1368103) (lf 1368103)) (node (lf 134705007206549) (lf 9932603412) (lf 134705007206549) (lf 134705007206549)) (lf 136905775554793) (lf 878301993096364056))) (node (node (node (lf 110510650499207) (lf 6715299469142098378768) (lf 110510650499207) (lf 110510650499207)) (node (lf 12416639129) (lf 666607518017028104) (lf 12416639129) (lf 12416639129)) (node (lf 1585337444088922204) (lf 115461069619256) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 2105585)) (node (node (lf 10403094675) (lf 9150666003643397701648) (lf 10403094675) (lf 10403094675)) (node (lf 127007083520135) (lf 81372987424776) (lf 127007083520135) (lf 127007083520135)) (lf 1925227) (lf 3350935)) (node (node (lf 51131384569877) (lf 954848888547278876) (lf 51131384569877) (lf 51131384569877)) (node (lf 16174932113) (lf 8560054939110678544396) (lf 16174932113) (lf 16174932113)) (lf 7718199347) (lf 3178869)) (node (node (lf 57727112241161) (lf 1135030259721961512) (lf 57727112241161) (lf 57727112241161)) (node (lf 9076798001593970114710) (lf 8117513229723985657876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980599027) (lf 1008913529384468508))) (node (node (node (lf 11476770955) (lf 8264843985735028801552) (lf 11476770955) (lf 11476770955)) (node (lf 137451504287914) (lf 11140849702) (lf 137451504287914) (lf 137451504287914)) (node (lf 1990887) (lf 14764703804) (lf 1990887) (lf 1990887)) (lf 3260685)) (node (node (lf 10537345173) (lf 1116976278524985368) (lf 10537345173) (lf 10537345173)) (node (lf 13490512009) (lf 7231925392399170682888) (lf 13490512009) (lf 13490512009)) (lf 68727060930637) (lf 3391821)) (node (node (lf 990879889489035404) (lf 9150593952646429409308) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 102158438020455122562727954) (lf 8707754992490189996044) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16712114419) (lf 3416479)) (node (node (lf 15906201741) (lf 9298239972726016966702) (lf 15906201741) (lf 15906201741)) (node (lf 9224371956933029675210) (lf 107763280150566) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 68727329366077) (lf 131948911853603))))) (node (node (node (node (node (lf 155653) (lf 900827139535339566) (lf 155653) (lf 155653)) (node (lf 61026049777679) (lf 1116994970222952506) (lf 61026049777679) (lf 61026049777679)) (node (lf 1810525) (lf 120957419880486) (lf 1810525) (lf 1810525)) (lf 114852675792889672121417788)) (node (node (lf 13624369291) (lf 819734300642836496) (lf 13624369291) (lf 13624369291)) (node (lf 1423205656064114716) (lf 882806688410271800) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 133056612319426) (lf 1062970465587003452) (lf 133056612319426) (lf 133056612319426)) (lf 3227925)) (node (node (lf 3691192343) (lf 8855220865286147522584) (lf 3691192343) (lf 3691192343)) (node (lf 1663051) (lf 828737102253850632) (lf 1663051) (lf 1663051)) (lf 13429788191944845590604) (lf 3457359)) (node (node (lf 778263) (lf 95662612267048) (lf 778263) (lf 778263)) (node (lf 120410819158163) (lf 120955675049996) (lf 120410819158163) (lf 120410819158163)) (lf 16712114389) (lf 3359103))) (node (node (node (lf 4630618117) (lf 981894683016511560) (lf 4630618117) (lf 4630618117)) (node (lf 12550856883) (lf 981902372551442508) (lf 12550856883) (lf 12550856883)) (node (lf 68725718556749) (lf 120957688315946) (lf 68725718556749) (lf 68725718556749)) (lf 1007711)) (node (node (lf 5301723147) (lf 7895990169053459496976) (lf 5301723147) (lf 5301723147)) (node (lf 1614019) (lf 1062960569982378058) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 9003074065242245660740) (lf 15638257863) (lf 15638257863)) (lf 3211559)) (node (node (lf 10330428900450345582600) (lf 819740897712603164) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 59928551710789) (lf 9002893888271801679880) (lf 59928551710789) (lf 59928551710789)) (lf 16175194347) (lf 3408225)) (node (node (lf 6509830161) (lf 1116994970222805032) (lf 6509830161) (lf 6509830161)) (node (lf 64327672045637) (lf 7748398204264028389396) (lf 64327672045637) (lf 64327672045637)) (lf 16577650871) (lf 107212048007184))) (node (node (node (lf 7305658333200028598407) (lf 1080981571400237142) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123407757334) (lf 9298167932724164952142) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1135028616763703452) (lf 134152364916786) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658067569)) (node (node (lf 9731956877) (lf 1134986279256686608) (lf 9731956877) (lf 9731956877)) (node (lf 47834057990151) (lf 7305541231908302716936) (lf 47834057990151) (lf 47834057990151)) (node (lf 66527500509225) (lf 134154512400466) (lf 66527500509225) (lf 66527500509225)) (lf 3506487)) (node (node (lf 14698111123) (lf 8855220867485170778140) (lf 14698111123) (lf 14698111123)) (node (lf 12322920488879339913230) (lf 6567707499954620760076) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 13577380161132323242088) (lf 3178861)) (node (node (lf 127005875364007) (lf 1008922871206674472) (lf 127005875364007) (lf 127005875364007)) (node (lf 1098995421161226388) (lf 107762072190996) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153058410315284712) (lf 954870333587488792))) (node (node (node (lf 109960827576454) (lf 7895891089861657165840) (lf 109960827576454) (lf 109960827576454)) (node (lf 2039993) (lf 9127583752) (lf 2039993) (lf 2039993)) (node (lf 17248821469) (lf 8707854095871248138296) (lf 17248821469) (lf 17248821469)) (lf 3219847)) (node (node (lf 14161436819) (lf 7822122132363240767512) (lf 14161436819) (lf 14161436819)) (node (lf 8486430125394151096454) (lf 91268592222216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040960235) (lf 3260741)) (node (node (lf 86322065875085) (lf 1116978477548535836) (lf 86322065875085) (lf 86322065875085)) (node (lf 123159128375440) (lf 101164465455116) (lf 123159128375440) (lf 123159128375440)) (lf 16846315731) (lf 3342709)) (node (node (lf 1400875) (lf 8855256906177794457646) (lf 1400875) (lf 1400875)) (node (lf 50033349713947) (lf 129752305074196) (lf 50033349713947) (lf 50033349713947)) (lf 16846315707) (lf 107214597963816)))) (node (node (node (node (lf 548875) (lf 1008913531129298998) (lf 548875) (lf 548875)) (node (lf 130853629116558) (lf 9150593969139103825978) (lf 130853629116558) (lf 130853629116558)) (node (lf 53332555816989) (lf 8560280133385698639910) (lf 53332555816989) (lf 53332555816989)) (lf 141304224719085)) (node (node (lf 42332338626571) (lf 927820693310341136) (lf 42332338626571) (lf 42332338626571)) (node (lf 516143) (lf 111057050353724) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 115461874925636) (lf 7852630117) (lf 7852630117)) (lf 3424537)) (node (node (lf 10268893319) (lf 7822320290746845429784) (lf 10268893319) (lf 10268893319)) (node (lf 99740291233317385855918146) (lf 909801896486076424) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 16980484331) (lf 3277139)) (node (node (lf 1319055) (lf 1135002771930857512) (lf 1319055) (lf 1319055)) (node (lf 8929206034056162730178) (lf 8560280119092047478796) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 8121147479) (lf 3506559))) (node (node (node (lf 2617319431) (lf 116561319460940) (lf 2617319431) (lf 2617319431)) (node (lf 133602945163411) (lf 1135026961187029068) (lf 133602945163411) (lf 133602945163411)) (node (lf 105181121531399715726983244) (lf 8707908131370195288106) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 115457138689183988937637950)) (node (node (lf 9731956875) (lf 9297942718657935556624) (lf 9731956875) (lf 9731956875)) (node (lf 1613893) (lf 14764728412) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 127556637229126) (lf 16577781959) (lf 16577781959)) (lf 3260715)) (node (node (lf 720660063086346376) (lf 954848888546983964) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 59928551710733) (lf 115457848393736) (lf 59928551710733) (lf 59928551710733)) (lf 16040943823) (lf 3514795)) (node (node (lf 15100813469) (lf 1117002666804314152) (lf 15100813469) (lf 15100813469)) (node (lf 121510330785989) (lf 7231925398996240449556) (lf 121510330785989) (lf 121510330785989)) (lf 70926621122665) (lf 981891930814890000))) (node (node (node (lf 22541666230281) (lf 1135030264486920288) (lf 22541666230281) (lf 22541666230281)) (node (lf 1107986675685179542) (lf 9298167936022699835476) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 778327) (lf 1062950674377441336) (lf 778327) (lf 778327)) (lf 8657969249)) (node (node (lf 10805715081) (lf 8265105194513416765456) (lf 10805715081) (lf 10805715081)) (node (lf 98531217821732469624815622) (lf 8117197971152999383048) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 129757136912476) (lf 132506789404873) (lf 132506789404873)) (lf 3440955)) (node (node (lf 8043618171440365453450) (lf 9297996768450533867548) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16040714439) (lf 81373255860236) (lf 16040714439) (lf 16040714439)) (lf 16175177961) (lf 3309933)) (node (node (lf 126455515504774) (lf 1080981565829988392) (lf 126455515504774) (lf 126455515504774)) (node (lf 12618104422856248573974) (lf 9002893894868871446548) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1153058410315186360) (lf 1135014318682636312))) (node (node (node (lf 1006739467) (lf 9150269686876188377104) (lf 1006739467) (lf 1006739467)) (node (lf 33539064487979) (lf 76972189777932) (lf 33539064487979) (lf 33539064487979)) (node (lf 827427) (lf 990899676335603772) (lf 827427) (lf 827427)) (lf 3178761)) (node (node (lf 10182728842672787832836) (lf 783709901133512728) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 57729259987013) (lf 7231889363602151653384) (lf 57729259987013) (lf 57729259987013)) (lf 16040943819) (lf 3211591)) (node (node (lf 121506840682645) (lf 8265096193911231774748) (lf 121506840682645) (lf 121506840682645)) (node (lf 131956429357200) (lf 1044912086343712780) (lf 131956429357200) (lf 131956429357200)) (lf 68727597867093) (lf 3449251)) (node (node (lf 12550791339) (lf 954858784151928878) (lf 12550791339) (lf 12550791339)) (node (lf 121510733439179) (lf 9003001981259928535060) (lf 121510733439179) (lf 121510733439179)) (lf 9298289549712696230074) (lf 113262784528424)))) (node (node (node (node (lf 1597575) (lf 927848738104918074) (lf 1597575) (lf 1597575)) (node (lf 7583637521) (lf 8265123239698251857992) (lf 7583637521) (lf 7583637521)) (node (lf 51133398229021) (lf 909820588183748650) (lf 51133398229021) (lf 51133398229021)) (lf 1153060609606975724)) (node (node (lf 9887797112474035109892) (lf 1008885487810969616) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 17181376672) (lf 13154115652) (lf 17181376672) (lf 17181376672)) (node (lf 7449944167) (lf 127556503011396) (lf 7449944167) (lf 7449944167)) (lf 3391773)) (node (node (lf 12282159239) (lf 7822347312344609701912) (lf 12282159239) (lf 12282159239)) (node (lf 99740291233317385788735498) (lf 1044909887320457224) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7584211051) (lf 3359067)) (node (node (lf 1237135) (lf 1080963973643681832) (lf 1237135) (lf 1237135)) (node (lf 8929206034056095482002) (lf 9003056020057410568204) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16712130803) (lf 878285499884830736))) (node (node (node (lf 10134560903) (lf 136347495530563) (lf 10134560903) (lf 10134560903)) (node (lf 16443138197) (lf 1117024657037197388) (lf 16443138197) (lf 16443138197)) (node (lf 123709890977949) (lf 7748524321546269409330) (lf 123709890977949) (lf 123709890977949)) (lf 2105567)) (node (node (lf 11745222795) (lf 9150404794865009737744) (lf 11745222795) (lf 11745222795)) (node (lf 97926681079912863791333380) (lf 16375513183) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 120959835799626) (lf 1908841) (lf 1908841)) (lf 3326257)) (node (node (lf 3959660571) (lf 1080949679992406044) (lf 3959660571) (lf 3959660571)) (node (lf 59929625468941) (lf 127552476479496) (lf 59929625468941) (lf 59929625468941)) (lf 16040714415) (lf 3228003)) (node (node (lf 319523) (lf 119852807847976) (lf 319523) (lf 319523)) (node (lf 134704470319253) (lf 97866467393556) (lf 134704470319253) (lf 134704470319253)) (lf 13872496543863466164280) (lf 1135014318145765392))) (node (node (node (lf 79791760533807327459983364) (lf 5756068777307456864272) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 66524279136281) (lf 9298167939321234718810) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 8117459206319666413624) (lf 1827031) (lf 1827031)) (lf 17249018097)) (node (node (lf 5570207763) (lf 8855446040869469945872) (lf 5570207763) (lf 5570207763)) (node (lf 113812943986823) (lf 666607515668217864) (lf 113812943986823) (lf 113812943986823)) (node (lf 131957033582792) (lf 134156257230956) (lf 131957033582792) (lf 131957033582792)) (lf 3244349)) (node (node (lf 33537319477269) (lf 8855337961075482624028) (lf 33537319477269) (lf 33537319477269)) (node (lf 16174932169) (lf 9002677717688710758412) (lf 16174932169) (lf 16174932169)) (lf 8255348851) (lf 3441009)) (node (node (lf 2751782921) (lf 1135026961187029032) (lf 2751782921) (lf 2751782921)) (node (lf 999917328870719638) (lf 8117477200926966628372) (lf 999917328870719638) (lf 999917328870719638)) (lf 8389615707) (lf 900827138327379996))) (node (node (node (lf 5033517067) (lf 6715317483540607893520) (lf 5033517067) (lf 5033517067)) (node (lf 94905178124558541550665754) (lf 990873288258060308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876611) (lf 990900775847247932) (lf 876611) (lf 876611)) (lf 3326217)) (node (node (lf 10182981046451145187332) (lf 954846689523728408) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1477237857281687560) (lf 8117333079141820743688) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 9224444023324234301610) (lf 3424585)) (node (node (lf 8117288054694580748428) (lf 8265123215508996046876) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 102158438020456222141603906) (lf 8117450174931155845132) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 13724936103172250566740) (lf 3219847)) (node (node (lf 1053944579064422538) (lf 1135002771931103278) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 121510733373595) (lf 891803990382575654) (lf 121510733373595) (lf 121510733373595)) (lf 70926889558125) (lf 117660831105064)))) (node (node (node (node (lf 872488965) (lf 1135014320964337722) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 981901273039798348) (lf 1466419) (lf 1466419)) (node (lf 53332555767837) (lf 107763548586026) (lf 53332555767837) (lf 53332555767837)) (lf 1153060609204256988)) (node (node (lf 10537279629) (lf 6715398548333900709904) (lf 10537279629) (lf 10537279629)) (node (lf 565315) (lf 13288333382) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 8707854102468317904964) (lf 7449927719) (lf 7449927719)) (lf 3359007)) (node (node (lf 1253401) (lf 8855392002071987912728) (lf 1253401) (lf 1253401)) (node (lf 981897982089117834) (lf 7748515291257270468616) (lf 981897982089117834) (lf 981897982089117834)) (lf 7449960495) (lf 3539291)) (node (node (lf 2214830097) (lf 954865381221548072) (lf 2214830097) (lf 2214830097)) (node (lf 51132995624981) (lf 6567806583544469602324) (lf 51132995624981) (lf 51132995624981)) (lf 16577880279) (lf 878297594512916496))) (node (node (node (lf 13355835527) (lf 1135020368882270286) (lf 13355835527) (lf 13355835527)) (node (lf 2007189) (lf 9150539936938691559502) (lf 2007189) (lf 2007189)) (node (lf 139103322218709) (lf 115460666966066) (lf 139103322218709) (lf 139103322218709)) (lf 1958111)) (node (node (lf 13892968591) (lf 963849490866470928) (lf 13892968591) (lf 13892968591)) (node (lf 14228693186) (lf 5460866824533992112136) (lf 14228693186) (lf 14228693186)) (node (lf 66528037642341) (lf 8707908148962381332554) (lf 66528037642341) (lf 66528037642341)) (lf 3309875)) (node (node (lf 10537361547) (lf 7379481341585722294300) (lf 10537361547) (lf 10537361547)) (node (lf 12249124504285601103884) (lf 8707854069482969071624) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 7584211053) (lf 3178857)) (node (node (lf 30239724216359) (lf 138546787221544) (lf 30239724216359) (lf 30239724216359)) (node (lf 134704470204565) (lf 1044916484390223892) (lf 134704470204565) (lf 134704470204565)) (lf 136905775456441) (lf 878304192119652376))) (node (node (node (lf 110511187370119) (lf 6862873421732043227152) (lf 110511187370119) (lf 110511187370119)) (node (lf 16711622839) (lf 74771019038728) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401457348640) (lf 120958627840056) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 2105569)) (node (node (lf 12013707411) (lf 9298239956233342550032) (lf 12013707411) (lf 12013707411)) (node (lf 127008023109831) (lf 8117233999950018412552) (lf 127008023109831) (lf 127008023109831)) (lf 7449976939) (lf 3547567)) (node (node (lf 51131384569869) (lf 963856087936237596) (lf 51131384569869) (lf 51131384569869)) (node (lf 16175079625) (lf 7231925394598193938444) (lf 16175079625) (lf 16175079625)) (lf 16577896691) (lf 3195253)) (node (node (lf 3825541129) (lf 1117024657037197352) (lf 3825541129) (lf 3825541129)) (node (lf 1794139) (lf 8560235087493820203028) (lf 1794139) (lf 1794139)) (lf 16980599019) (lf 1080971123422527516))) (node (node (node (lf 13624254603) (lf 8855139796094808195088) (lf 13624254603) (lf 13624254603)) (node (lf 137451504287898) (lf 882798991828877354) (lf 137451504287898) (lf 137451504287898)) (node (lf 1892547) (lf 15570108476) (lf 1892547) (lf 1892547)) (lf 3293453)) (node (node (lf 14295441557) (lf 1134990677302902808) (lf 14295441557) (lf 14295441557)) (node (lf 15638012101) (lf 7748434226463977652232) (lf 15638012101) (lf 15638012101)) (lf 110016824881924623630630988) (lf 3457357)) (node (node (lf 778273) (lf 9298167905236374257692) (lf 778273) (lf 778273)) (node (lf 102158438020456222074355730) (lf 111060070252556) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 139104664576213) (lf 3441021)) (node (node (lf 1941645) (lf 1080963973643862070) (lf 1941645) (lf 1941645)) (node (lf 8191345281055680184474) (lf 108862791794726) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 68727329235005) (lf 131948912074792))))) (node (node (node (node (node (lf 286725) (lf 107214061273134) (lf 286725) (lf 286725)) (node (lf 96218677297294) (lf 1135009369000869946) (lf 96218677297294) (lf 96218677297294)) (node (lf 53332555817045) (lf 127554489745446) (lf 53332555817045) (lf 53332555817045)) (lf 139105067245805)) (node (node (lf 13624500363) (lf 837748699420753936) (lf 13624500363) (lf 13624500363)) (node (lf 173731159187484) (lf 12348809272) (lf 173731159187484) (lf 173731159187484)) (node (lf 7315726437) (lf 7453376426261984362564) (lf 7315726437) (lf 7315726437)) (lf 3277077)) (node (node (lf 5838675991) (lf 7822239225953552613400) (lf 5838675991) (lf 5838675991)) (node (lf 50033081294923) (lf 101164197019656) (lf 50033081294923) (lf 50033081294923)) (lf 13429788193594314358860) (lf 3490127)) (node (node (lf 86441664369572614215221262) (lf 1008901980485435432) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 133605361377491) (lf 127552744914956) (lf 133605361377491) (lf 133605361377491)) (lf 16980549845) (lf 3383707))) (node (node (node (lf 4630683653) (lf 1080973874818842696) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 1008923970718318668) (lf 12282388627) (lf 12282388627)) (node (lf 51132995575837) (lf 127554758180906) (lf 51132995575837) (lf 51132995575837)) (lf 974959)) (node (node (lf 3154239495) (lf 8264925050528321617936) (lf 3154239495) (lf 3154239495)) (node (lf 1630403) (lf 14093639762) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 111063962566726) (lf 15638257831) (lf 15638257831)) (lf 3227943)) (node (node (lf 84122774184073) (lf 900805692213231644) (lf 84122774184073) (lf 84122774184073)) (node (lf 42336231399437) (lf 108860778528776) (lf 42336231399437) (lf 42336231399437)) (lf 16175194343) (lf 3440993)) (node (node (lf 10805813401) (lf 109956263641128) (lf 10805813401) (lf 10805813401)) (node (lf 51132995510293) (lf 93468420816916) (lf 51132995510293) (lf 51132995510293)) (lf 9150697582724241866934) (lf 927848735286345744))) (node (node (node (lf 1122313) (lf 1135024766928781398) (lf 1122313) (lf 1122313)) (node (lf 135802102669479) (lf 8265105231896812109908) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232471708) (lf 12348522552) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8658067553)) (node (node (lf 9731956873) (lf 8265069165716397735952) (lf 9731956873) (lf 9731956873)) (node (lf 98531217821735768226848834) (lf 7453115184498247565320) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807456308923179341512744) (lf 8560280157574954451026) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522871)) (node (node (lf 12550627467) (lf 7379517370382741323804) (lf 12550627467) (lf 12550627467)) (node (lf 13893198023) (lf 7231790286609372577804) (lf 13893198023) (lf 13893198023)) (lf 132507192107241) (lf 3195245)) (node (node (lf 127005338427527) (lf 1080980466318344232) (lf 127005338427527) (lf 127005338427527)) (node (lf 1098999269653250196) (lf 8117450179329202356244) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9445854497302812360888) (lf 963877532842246168))) (node (node (node (lf 109961364447366) (lf 8043465042451602014224) (lf 109961364447366) (lf 109961364447366)) (node (lf 16711622809) (lf 990866691188293640) (lf 16711622809) (lf 16711622809)) (node (lf 15101304993) (lf 9003002001051137835064) (lf 15101304993) (lf 15101304993)) (lf 3260675)) (node (node (lf 7748434236364146507923) (lf 8264843990133075312664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8486466154191170060422) (lf 8117315064743311228936) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16846266603) (lf 3293509)) (node (node (lf 121506572230805) (lf 1134992876326453276) (lf 121506572230805) (lf 121506572230805)) (node (lf 131955221397648) (lf 882782497342455820) (lf 131955221397648) (lf 131955221397648)) (lf 16309182643) (lf 3252619)) (node (node (lf 10994736881380318601250) (lf 837765193303277614) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 104576584825608357357961290) (lf 134150351650836) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 16846250203) (lf 107214866432040)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080971125167358006) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154452497) (lf 9298167921729048674362) (lf 3154452497) (lf 3154452497)) (node (lf 51133398294605) (lf 97867943788586) (lf 51133398294605) (lf 51133398294605)) (lf 141304224719069)) (node (node (lf 42333143965709) (lf 954842291477217296) (lf 42333143965709) (lf 42333143965709)) (node (lf 17248493729) (lf 778300) (lf 17248493729) (lf 17248493729)) (node (lf 7315693637) (lf 8117513256112264724548) (lf 7315693637) (lf 7315693637)) (lf 3490073)) (node (node (lf 14429659287) (lf 954846689524023320) (lf 14429659287) (lf 14429659287)) (node (lf 99739700883462732043010058) (lf 945830694041911304) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16980517101) (lf 3359063)) (node (node (lf 1826977) (lf 837769590141796392) (lf 1826977) (lf 1826977)) (node (lf 8043744303020015894674) (lf 8707854071681992327180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147447) (lf 109964249595939))) (node (node (node (lf 4764803079) (lf 117660831105100) (lf 4764803079) (lf 4764803079)) (node (lf 1515699) (lf 1080987063388209228) (lf 1515699) (lf 1515699)) (node (lf 105181121531399715726983196) (lf 11945869362) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 2105595)) (node (node (lf 9731956871) (lf 6863008529720864587792) (lf 9731956871) (lf 9731956871)) (node (lf 46734412161093) (lf 15570108479) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 129755660517446) (lf 16577781927) (lf 16577781927)) (lf 3309867)) (node (node (lf 828750302635278484) (lf 963856087935942684) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 59929625468997) (lf 8707809033486695284744) (lf 59929625468997) (lf 59929625468997)) (lf 16040943791) (lf 3539297)) (node (node (lf 1319065) (lf 113254932774952) (lf 1319065) (lf 1319065)) (node (lf 134705007206611) (lf 7305712375291212873748) (lf 134705007206611) (lf 134705007206611)) (lf 66528306077753) (lf 1008913528579162128))) (node (node (node (lf 40133852274697) (lf 1117024662070427760) (lf 40133852274697) (lf 40133852274697)) (node (lf 1515577) (lf 8265123247394833252438) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 1098979471933276216) (lf 778319) (lf 778319)) (lf 17249050873)) (node (node (lf 720655664502898824) (lf 8855401004873196158992) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 98531217821735768159698950) (lf 8559919828922833928200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803273) (lf 134155183489116) (lf 136905372803273) (lf 136905372803273)) (lf 3506491)) (node (node (lf 1286173) (lf 7822320292945868685340) (lf 1286173) (lf 1286173)) (node (lf 13893165199) (lf 8117234002149041668108) (lf 13893165199) (lf 13893165199)) (lf 17248952557) (lf 3342701)) (node (node (lf 126456052375686) (lf 1008926169741606952) (lf 126456052375686) (lf 126456052375686)) (node (lf 135804116164807) (lf 7748524305053594992660) (lf 135804116164807) (lf 135804116164807)) (lf 1153058410180968632) (lf 107212853018652))) (node (node (node (lf 2885787659) (lf 9297843639466133225488) (lf 2885787659) (lf 2885787659)) (node (lf 67624059232307) (lf 9396019212) (lf 67624059232307) (lf 67624059232307)) (node (lf 876647) (lf 1062957271447273532) (lf 876647) (lf 876647)) (lf 3211529)) (node (node (lf 10182981046451145187346) (lf 837753097467265048) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 40136939708425) (lf 7453250292487068925960) (lf 40136939708425) (lf 40136939708425)) (lf 16040943787) (lf 3227975)) (node (node (lf 121506840682637) (lf 8855392004271011168284) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728595) (lf 1062926485121630220) (lf 1728595) (lf 1728595)) (lf 13724936103172250681444) (lf 3506553)) (node (node (lf 11745452171) (lf 1008901980485681198) (lf 11745452171) (lf 11745452171)) (node (lf 138003542139091) (lf 9003056024455457079316) (lf 138003542139091) (lf 138003542139091)) (lf 2072701) (lf 116553870016547)))) (node (node (node (node (lf 1204363) (lf 981891933633462330) (lf 1204363) (lf 1204363)) (node (lf 1369155862459121680) (lf 8855446071655795523656) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 68725718605853) (lf 11408998442) (lf 68725718605853) (lf 68725718605853)) (lf 1153060609606975708)) (node (node (lf 9887797112474236461060) (lf 1080943082922639376) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 2097312) (lf 990899676537126980) (lf 2097312) (lf 2097312)) (node (lf 7986815079) (lf 129755526299716) (lf 7986815079) (lf 7986815079)) (lf 3440925)) (node (node (lf 14429642887) (lf 8265069170114444247064) (lf 14429642887) (lf 14429642887)) (node (lf 129207314800843) (lf 1062924286098374664) (lf 129207314800843) (lf 129207314800843)) (lf 7584211047) (lf 3391835)) (node (node (lf 999887088542466190) (lf 1116992771199516712) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1744981) (lf 6567788569145960087572) (lf 1744981) (lf 1744981)) (lf 16712130791) (lf 878287698908119056))) (node (node (node (lf 11208302727) (lf 138551552344140) (lf 11208302727) (lf 11208302727)) (node (lf 1515669) (lf 1135039055815114828) (lf 1515669) (lf 1515669)) (node (lf 139103053766869) (lf 108863597101106) (lf 139103053766869) (lf 139103053766869)) (lf 2056439)) (node (node (lf 13892706443) (lf 9297978747454954586128) (lf 13892706443) (lf 13892706443)) (node (lf 97926681115941660810297348) (lf 1062970465587003455) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642343) (lf 127556905664586) (lf 66528037642343) (lf 66528037642343)) (lf 3162419)) (node (node (lf 6107144219) (lf 1116978477548240924) (lf 6107144219) (lf 6107144219)) (node (lf 12249124504285601153092) (lf 129751499767816) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 8855513644349823500462) (lf 3260771)) (node (node (lf 352291) (lf 123151745384488) (lf 352291) (lf 352291)) (node (lf 134705007206597) (lf 8560090972305744085012) (lf 134705007206597) (lf 134705007206597)) (lf 13872528070710259417144) (lf 878287699444989976))) (node (node (node (lf 79791760605864921497911300) (lf 684626310882066448) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 66524279021593) (lf 9150666047623862812768) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827023) (lf 111063023042616) (lf 1827023) (lf 1827023)) (lf 2105593)) (node (node (lf 5570453523) (lf 9150593946049359642640) (lf 5570453523) (lf 5570453523)) (node (lf 127008023060679) (lf 7231790284410349322248) (lf 127008023060679) (lf 127008023060679)) (node (lf 136355080093896) (lf 9003056064037875679324) (lf 136355080093896) (lf 136355080093896)) (lf 3277117)) (node (node (lf 33537050976269) (lf 9150485866255372320796) (lf 33537050976269) (lf 33537050976269)) (node (lf 13893181585) (lf 91268860657676) (lf 13893181585) (lf 13893181585)) (lf 7852679251) (lf 3457393)) (node (node (lf 7046766631) (lf 1080987063388209192) (lf 7046766631) (lf 7046766631)) (node (lf 1108007568553951382) (lf 8707773011286746021908) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8389615675) (lf 107212853313564))) (node (node (node (lf 9597722763) (lf 702640711807500304) (lf 9597722763) (lf 9597722763)) (node (lf 94905178124558541550600218) (lf 1062930883168428052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 13556596796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178765)) (node (node (lf 86321931657363) (lf 1008889885857480728) (lf 86321931657363) (lf 86321931657363)) (node (lf 13490512069) (lf 8707628889501600137224) (lf 13490512069) (lf 13490512069)) (lf 1941613) (lf 3162443)) (node (node (lf 990879889489084564) (lf 9298140883638609985564) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 102157552558725185994768402) (lf 8707745985290935238668) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 139104933028083) (lf 3375485)) (node (node (lf 1400973) (lf 8855446057362144362542) (lf 1400973) (lf 1400973)) (node (lf 138003542139035) (lf 11140562982) (lf 138003542139035) (lf 138003542139035)) (lf 70926889558077) (lf 119859854393384)))) (node (node (node (node (lf 1409359877) (lf 927851487487967304) (lf 1409359877) (lf 1409359877)) (node (lf 11289668611578869858322) (lf 1008922871206674508) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 68725987057741) (lf 8560172049193664806954) (lf 68725987057741) (lf 68725987057741)) (lf 1056887)) (node (node (lf 85771571798154) (lf 6862972500923845558288) (lf 85771571798154) (lf 85771571798154)) (node (lf 581699) (lf 1062958370959122502) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 9003002007648207601732) (lf 6912794663) (lf 6912794663)) (lf 3490079)) (node (node (lf 31337759285257) (lf 9150539907251877609496) (lf 31337759285257) (lf 31337759285257)) (node (lf 1053955576127045770) (lf 107761266884616) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 7449927727) (lf 3277149)) (node (node (lf 6509830173) (lf 981886979388424232) (lf 6509830173) (lf 6509830173)) (node (lf 64327135158341) (lf 7231889370199221420052) (lf 64327135158341) (lf 64327135158341)) (lf 16577880247) (lf 878301992559493136))) (node (node (node (lf 11208417415) (lf 1080980471888609364) (lf 11208417415) (lf 11208417415)) (node (lf 134152768077972) (lf 8265105228598277226574) (lf 134152768077972) (lf 134152768077972)) (node (lf 1135030266232520916) (lf 120958225186866) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1153058960071049438)) (node (node (lf 1187857) (lf 1008885487811264528) (lf 1187857) (lf 1187857)) (node (lf 1630279) (lf 6272523563778688778248) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 120960372670546) (lf 66528037642313) (lf 66528037642313)) (lf 3326259)) (node (node (lf 12550643867) (lf 783712102170083356) (lf 12550643867) (lf 12550643867)) (node (lf 1695823) (lf 9003001974662858768392) (lf 1695823) (lf 1695823)) (lf 7584211049) (lf 3211625)) (node (node (lf 56628540137479) (lf 1008919572671741992) (lf 56628540137479) (lf 56628540137479)) (node (lf 1098999269653364932) (lf 7305793440084505690132) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 141303956283625) (lf 927848735823216664))) (node (node (node (lf 110511187435657) (lf 684626313297985552) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416639129) (lf 74773166522376) (lf 12416639129) (lf 12416639129)) (node (lf 12987084341976450695200) (lf 127555697705016) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3162371)) (node (node (lf 14161191059) (lf 702645107438092312) (lf 14161191059) (lf 14161191059)) (node (lf 118211393151111) (lf 9002677715489687502856) (lf 118211393151111) (lf 118211393151111)) (lf 7315742795) (lf 3178821)) (node (node (lf 85837127537679366701088780) (lf 981870486714155036) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15101141137) (lf 7305712370893166362636) (lf 15101141137) (lf 15101141137)) (lf 16846332147) (lf 3228021)) (node (node (lf 7046897705) (lf 1135039055815114792) (lf 7046897705) (lf 7046897705)) (node (lf 51133398278219) (lf 9002956945263654748180) (lf 51133398278219) (lf 51133398278219)) (lf 16980599003) (lf 1116999920441557020))) (node (node (node (lf 11476787339) (lf 9150287701274697891856) (lf 11476787339) (lf 11476787339)) (node (lf 137451504222362) (lf 11409285162) (lf 137451504222362) (lf 137451504222362)) (node (lf 1990891) (lf 15838576700) (lf 1990891) (lf 1990891)) (lf 3326221)) (node (node (lf 14295474325) (lf 783709903146827800) (lf 14295474325) (lf 14295474325)) (node (lf 13490495625) (lf 97865662087176) (lf 13490495625) (lf 13490495625)) (lf 13429788193594314408036) (lf 3539277)) (node (node (lf 221207) (lf 9298275991627431346204) (lf 221207) (lf 221207)) (node (lf 120410953392339) (lf 8117477196528920117260) (lf 120410953392339) (lf 120410953392339)) (lf 16980549875) (lf 3473789)) (node (node (lf 15839084684) (lf 8265069186607118663734) (lf 15839084684) (lf 15839084684)) (node (lf 9224371956933029675162) (lf 8707755006783841157158) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68726792364093) (lf 131954482479144))))))
set_option maxRecDepth 524288 in
private def p20138 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1de238bc77b0e2d1bee3bd86fa8d971dec36547378f0e1cda335c7870cd51c563c387148e1f1e1c38747018f0e1c02364c7870d911d463a987608e3f1d4c38f46d78ea61b5a37cc7670df11b563b386d48d671d9c35946798ece19e2291c7750a451cc63b987308cbf1dcc32f47098ee61c22316c7890c591cee3c6862c8e731e2c31647378f0a18b2291c7510a4511de39b84768e6b1cd423b47338e6611da398c73108ed1a8639d84768d3f1ce423b41878d3e061a34ec6a1030d19ae34e8186801f19ac00746678cce003a331c663001d197e32f800e87730ee415e4275851209d213bc28904ed0fa622583e8879711341e543cd889a0f321a2c44f06890c3e150830e86270a84189430d85420c321bdc2a306f53636224845e88b7112422d445d889211726b3c2ab1b19350e0d284609a83138c6b34d3b8552350a68ac2a91a7511a614e8d1488a70aa46a0435188ae0d4215dc2a505750fee22983fa857b0a9415e431d85520c7218dc2a906350e36155838c872b0aac1ca438f85560e3a173c2a705cd0f6e22a83da87b311541ec43d788aa0f5a172c2a705c90b8615382e085c70a9c171431f85520c7a190c2a906410e4e155839287a711541e943d588aa0f52228c45108d1100e229840287ff114c1ff43fd88a60ff2200c453080133861548ce085d30a9c1744dcd8356354a688c4551a21372e0908dc98e4e1a363b6868c9b8f07240e784ab041502e610380b9016201826e2c027056d370e0798dc19abe0ada344c7210d1203c2389c72d0e251b0e3b686c29b7f14ac2a94dbd8ae236ee15b8db98dce1d8a6dbc0d31b3936d60d782969b6735843b142e9808612c417440b5817202d400d42b7853a0ada6d8c47d002a07326d7cdaf07460e7c5e24daf97b20eac6464dad97f60eac5cd4dab826a0582647c3a3191d1a6e36e869a88c711242314da9894e135a6d3cb9b17ee055c5ab4da5992a2f8c1d38cca9b47149c29284849b431c9c3b5c76d0ed5367e224819f083a117a56acad51b3e056c0ae8abc9b3f2b740ab8acc9993129c2694ad595aa2b040ac8b12993f2fb464f83a11991367614e802701e2357c15b4d9b85560a941e24d99827a026c0b94d978ca2143c30a4d9588aa168416b83d89b270aa427984849b2311f400a81ce9b1f00dc03046b18db61ac26c6c0df0725362e00a80609b13004c0304d87806e073a6c2c4af095618fa110c1b90441360e1d08b1e87230aac06f83908bc3178413e4d8189c206dc6964d7f85560e426bec50d090935ee3a186738e4219ca6bcc4a7039535de0d782949aeb06ac1484d73891613226b8c2090a5f14cc297848485670a741594d6f836e01bc0f54b7f96fe32541788c8896ff0bcc1778cac96e32dc45bf8b75064a2e3a5bfcb7116fe0c8c5bb4b8185e6122c15b4b7f86522dc65c08b7f065e2dc2515ca2b146e102c5174d6d8c8a180a64ec32b064e32726b5c0251ac935a60c481910259359e0db807503d5359624782b88dcf1c843734d63831206440984d618e421a226afc6e90d171b6c3454d5d88f211ec2f64ce78962339a6adc4a70bb535666668325057a324a6abc65d03660a5230cc6530c31355632e81b3052d354e329829688c3112432684609aa306c414b461d813a026c30e803b003534be2468d2e9a9f1adc34045bd8b7a170c31f4d4d80ea07a235bc7730d6d352e24285770a21090e14582429a9319bc3704d4780420ad26a2c2a7007a02f4174422d80360444116824a9a8701f418e46958e4a17763bd86948bb717742ed84849a8301f418f4d3f8b82134a69ec13707d534ee03e83208e571cb43954d39816205ee0d880ce82f305e40c4817a9a5b11dc69685049a6f0eac06980f28cdf1dd43374d3581920c0403245cf8192027a2e5c5cf0c62172a699c5f9066a1412698c6610dbd34be2fd85049a5b1d143b987309a5717e41d485729a53137c2804d2789c21402692c1a7025d348e15a85051a431b8c3a4c7670e91347e1018c129a3b17ec2b946698cd21d842b94d1b8b4a04641254d198186024a37bc6f70ee61b7a68bc0c3160d3456248802707560ae2689c3a301aa03ca688c5a502320f5a687c19f030e117c34e87870e451a1e3a986869a1b16ec2df863e812f056419a80969a17041c2c681230b6e1dbe347872d0edd3426295820c9a0f0a2c082858f048a1b062db86c10f0e1da2681c2a91a05141e01f81ce8a07141c23585029a0713cc043831e8bd317a413d4007800e00146814cff81b603640cb46a399fe1a8a66ec4570a6a0d4230ec16502d6026c0cb80d919b9186e30d862f0c39337604f801b02ca05ac66e4d058082006a681c55904411bae3b986f68cc319843754d018dd633fe3b9873c8dfb1d6437e43bd854a0ef2354c7730d5133f608781968e1b19a4386473f89320b2a332c6650e7d33ee2a684d48d7719a435d46ed8cca1bb267cc6f70ee61d12352c7750d4933de15282fd05750ef61de82bc99eb0a9417b82ba99e719242d94cf18ee61a8a677c6b90d571d9c3554ced8226045c00d4111822a044400d4ceb88a602cc057801b070a0ffc1fe84f1063d33a6086810b0035339e02181ce99cb06ac14b4ce38d921e1c3bb4ce1827a05041904b2785da0bcc593413f8c5e04fc13e4cdf8076337601f819699b7336c5c483311999336e199832f1709) (ReplayFast.packedGroup 6 0xadc6a480569d0b19a43784e8388f21442740c5891cff11fc2884e7d8ede048273dc4e908a539e630985889b6f0eac6db4e7788f2124c229833f059539d619f871a9a530c946944e7389e6021c0fa4e718a82131a737c4e3062139b623c831e9cd71c343784e6985fe0aea733c44f0156061a732c68701e1398e26785c49cc313a468a4e5f872e0af272ec0631cb7004404f4e59868e340a163c499058d395e1f68d149cab0edc15e4e5389d21442728c003000a07ac727ccef044539361368e4b89c235ba724c2f109320b3601782cc9ae70bb424c8d729c8f156c06b83789c8b15642b84e438ac2359a720c037039138fe14485d70e6d38f61c483da8c0b175c302434381560d0a71dc64b0b6538e6318863b0aa538de0d782909a0b065c7178d049c6b02b4057801a8db704d42eb8274824b164c0848244816306c405881250db6082a6efc42302c53696083858d0795336e2158a2a96e306c41484a5984ca195c14c4a2b8502377a313c7270e521dac3ab86270b6d1e2e3c58d8c8c4f189c2a24a0d88c6244e09d86c78d8e1cba113c1110036089c12546db8c660a5a114c22904f904960fb81248cbb33b41ec453384aa28aa09dc255020a163c122412583620a440928d391aa2195c32d8e25016218cc10680370cba18d431781b10a66354c1318259122636446c384791c6a0d5c2888d031bc207bc00d8237047238bc1e2813b088e0fec5b88a0d14b225ec14086da96e336943b6cb710eda336c6454e3584c6388601b80668ed31da409a82810bae3882719c15b02ba2d3208cc11907b538c61408d469c5b068c0914d598b1a16ca515c1051bd5049669c8d510cae196c71280b10c66083401b865d0c6a18bc32081b10a66011c6a981f103de0a44127826304b2244c6c88511046e08e4033801b05d60d5c6818e2f024a04ee09d8172824b38b4223812507f628aa092c447024a333465a8ccb170a324c6678be11ab2137c24480230bf61dea092c8e312e2068c092815b12b6106c4b34a2b888e31ec4b88a2b18fe150463e4e2f81c603840cb4e2d878a0f1c715c385088538a665c8b89064e325a4bbc41f084210244bb491385fe019a475c37f07a5238e475841f0846238a475c913084223aa713c35106c5389618084d892e3107c210841912e1369651789b7143e13046d24deb8c96295e0d18dea8db7290c52b8a5914a625ec36d8a308a67082c10386330a660a64711c2591b0d38060278e009bdb04246f64e218d9209da6edc5d91bb5387e1bf83d69a7b11240838d3d08c5385e29a8e16993b197422846c5833e3272347c68f0d891a6634c81608e0b1c143944e1d82320f626a3c6471a8d386e05a820c9c330aac15483fc9c2f02f41064ded8b26090a381cded0e051a6634c86ce9bbf04d42eb8ddf02c537766ee86029c2b0a24364866b04ea040c709c21d04951cce33287329c230dfc6884d65817a3592707c0930cfe1ba2706c6650dc1382e6408bbb075631aa704cd3300c1057e075815e9be31c5c3924de19bc207b414b8189031a37c2387c70f0e46118a703c65b1aa137be09a8dee9c0b04ec09e801a9c07043c1ec4def850237ba700c1050245354e0d88d52824b118c6e481249bff19fc3a74dfd8b3a18fa6fdc307068714841a14df9835637de32d82969beb18cc106451f833a3274140851e9be7191c6c64de183da18bc319827f032637826f8cde10c7209fa6f7c5d704ed33f622a8cfc81ef03dc00d4ded8e220f326f5c4631b92048a3a3c6650e8d37a62ec830707d5379e088824c9bcb02ac1a24de381d604823c4c0990035147e2eb81350512108c323819f08921c8c39286c90bba1d4c13b827502c2058c30286030f1201bc270855901a6023c28087450d521adc39881e90442164428f87369bc307b410546db89f6191421581370baa0c1c30286db07d5377e3028ddd8d361e0a6edc13907d5376608381228f0314641a146db8db61e026ebc14b0bd6100238ec0eb02c11a46348871c9bab067c6c64dd382c6374634a8d8c9b9f00c432f86de9b7b06b42284d6b8a56082a6b2c5350415353638686e49a8f363430287530e491ac635886a09a7b19ac3914d3783560a62699c033006a065a695c00f0d3d348e0c3873a9a1f00440304d07892236f2675c2d107b132763238b81884636323c6c52b04111e2e368872e8f13180c24686048f0f02b467547858892343a3bdc29d1a45117e325845e812f008c04b4779891a34aa3bac48d1a651dce12a8d068edb0cb464e4767866635aa3b0c02117011d6614e8d648e7f0a746a3472d89c63532390c44b1a791c6e14f873e8dbb009c69b421f8372087a0f3c1b703cd07ae0db81ea83d306dc0f4431585420c52163c29f058d0b3614f82cc848b0a2c12241c1836a0702188c2a10621088e0dc8222856b0a7415a42b1853a0ac215cc29d05710de6151837885930a7c16442cb853e0b2a167c29f059d0dd6151837486fb0a8c1be437785460dda1f5c44b07d50d0e227834287cf112c1f3469d8dba1a72368c6dd0da11b1e36e86c68d231b7434841878e5a061a34cc72d0d311c1e39687068db71cb438d468f8e5a1a3a36cc6db0db11ad636d86b48cff1b6c33f46758db619d235fc6db0d7d003e390800e8cfb1c8433e47578eb21d5a382c7590e091c463b687108deb1db437a47538ef6)) (q (ReplayFast.packedGroup 6 0x31842a08c5e9f2712647384f91805e00b45fe4f8f9812080c6144f8d888e110c1d684029f1731f463582f3162107d627781f488af115c1b140cf835202740674f8989520b82795c18b1e5515fe2bf8d968cbb367c32e4f8789362ff27c2c1ff04fa07d220bc42b082e28a27c1c4ed063d3e0603c8077032d0f3601e82e483071634160818307993dfe21089b09efb06441254f7b85e62b2a7bcc0170201092612a82489eef190c20f8d8c99c7338c3024f57883a3d5a7bac40d026e1e126e8c4231ba2377a3aac2550ea90926321819b01d615b41244f738afe15a26d0cf590b1a3682731c6330c76398a74dc2c108c61c146f24e7d870e15a2124c1050b1e39f20e6ce9b050904561258249022a07327b8c189052d3dbe6e48d8c9edb03ac73e47178e2e18b2250c4a109a53dae25084d08a5b14c42964f69845609f27b3cbc517a20bbc56d4f6597ca15045f14f6398c231441998b649b970f5c1e9811705c9367e15582a707a5187e0d18f5902461c9a2dcc1a301d6372c6cf41398bb204e41f445b58b72187c2da438187020f4a7afc6471ebd180e2b686029ec318cc6da4f5f883e116a7a9c3d91ea60f4a77bc1051ded3d760d181051ead0d1605581090582164c1a24f5b820a191c52b4e7d9cfa16ca7acc64b08c53d5e6e5845c879704241e54123820a1a343b5812303c23c8a7aac04d0a65264e08389929db3068c0d088949c9300bc7248ed900ad1d5625f87548e0706241ff43458e060d1278ec1a31e393d4e08983929ea32f145e882ed17c5090e08282428cc7015c3378662941b192c0d18a0c9e9f04140904b7f82063cea0c1c18306892c9e5bf8b269e9b33fc08d4f4b8b1e09542db4f1d8c9a3c742314c678bfe17ec6334f499e922cac1938ad09e930c9459442cf893e0b3a7a3c3250eb13d160a5814307253d0e32581230ede16ca360c6c102493d0671783929e7f2cdc64b82ef195d3cf620281b29e770afc1ec4d4585d235141034f3980020ad2792cb7f15e53b0621881b28d47192c79244c7808607321f1c49b07c61a8c2634bef8b1e3b02593cb35164e2c7a5e4cbc91dd62fba79bc01100cd348e2c781051a453cd63258f338346118a798c3250e7d3cbe0828a569e5b372c2314f2b832a033a794c1b105313c9e319863b0b893c966d084629e47163c2db4d4980423522790c30100d1352602b8d490e7d1d5632487549e3f163c39cc7390b6d1d562c785450b6e1dac3aa4f1d8e521d5c2a247338e6639c278dc01100c53c6633e80909e2f06240c980ce9e2b0084179802d07c619b402b4f13835205ca788c34908a53c3e01c82e49e1b156406982229c1b383415a4f0b845e09f2784c0d31b491e1e0c987869a7b068c69e422d890608b23bdc48f0ef50b662ce82d89d1f12247474edf804e3b7a760c6431d8134762468d1c9d270c947494e71890e39c26efc19f1bbd38060d08e009de312847784ee9833e3ba2755c0251d553b962458ee49a27008c6894e9f891e3a7a6fdc0ab1bf537a609c8de888bf112422f47738c961dca783c65b053138f62ce8e3c9e0b0a0436d4767853a1d9a3b0c29d0ec11cb60db872c9c870ed47214f038ca636d276ac48b1da907a603784e103d13ade1f683209c3b0a840388eb70cbd0b662418ced00360b641ec45a58b4a3872780c4a1094618fa121c58f04853bfe0f68ec29dfb363438283449df7005c065816f013d3be665b8ccb07be330277bc05304a238b277ac47d09a13bce0c8818b02e93bc627284849ddf12a41724eed807a065a775c3a507562fa222bc4570166065a774c40d1b191f1e3e38484993b10745f0452d8a5a12120d9c1b3193909a632b826882c3067c0b04d598c963562773c3ad057936962ac82208e1f192c0d1870f1b493b961768dc49dc715841ca4ee181aa156c6ce82510441173e03d85ce9dbf0e847554edd804e0adc36f86b701a6088409d8d9c99e31b8c3a484fc8cdb33c43364edb836e080c3964ed98cea1bca34fc7350d3e1d2437384fd0ada0ac210bc203042d3b5e06b82228c6b18d40c782969dab0bcc39f43e3893600b40ed81c086e70dcc162865e87c30f8c1f08d229da716c439cc76b0e713b4630984429d9f1c343334ecd8c9636346d0cda10b6d19a633486e49d570c9c15c40a99d561ba2052c0a50152197a765c0f11d9336cc2b94ec784060702753c55901a60adc36f86e90dca1adc3458ea69d8b13a418d4ec38bd6052c13f4e9389be123c7494269835e09a414c4ec18892106c2b6845f1b4216ca2e6c6550b99353e6a782229c1b38342634e7183c239c275fc22319de392a689c1571a253af62ef83fa9d7713a418f4eb989e60c8275bc04901213ad621f8141088d3ace21f84471d6305042014eaf89320bc401782ca9a3b34740ab87631ac2344a756c35905c91a9635286629d571a2c0784ea986660ad208cc5a502311a9e008831e842f070410b86b30d4d3a9e3a88ea584461b74751c2810ae53a8606b855b06f5399e733873a9d3f0c9426f85048017002c1114e9d8406079a35fc7510e951a8611186bf0d413a6e35b86d29d3311fc2c44e9785f2134274ac017013d3a4e15c8d210a013a4620184429a3b0e8c2ab8d1c9d1f16bc2b846918d22048a6bdc0571af6131a728c26d1ca13a362a08499098d3a2e2b08d7e9d13053c04f4e878042) (q (ReplayFast.packedGroup 6 0xfaa37ac2651f6102d605a891f0d47195c132829285eb07640ed85b6816b02d447287c11242194c80f891d1aaa246c487864b1f62093c6fb818f031a062c28788f5120e218c0ce87c51b1a1c9c37a87c3120236fc25a8da112321a8c17a47c3920e083c43146a38a1e14ac6df820b03e203d480142f59236243402886a305ea162c79d47c18f82355448d47c191ea241c431901f0f82083c48047c1920e218c05a88e50f861f046f0851f1215407e47a8907042a218a7d8c65b05253da62f28f68920f241c703891c94b306c452c4fad8c8a3ec2743c2590521245624582f31d0d02d605a8fe3123d02d66aa81ab1bee247405a8863120f02c4480821111e902d648d81ab1bee24746e6892119ca0a443188633203e02d412c8906816b093c0d288f50982368448c82410f8a40840508193032a02d405e83d902ee245415f84050a323eb2810c20b041a07bc673865ca03f06ac6fb891d04262402487c421121d088606b8220a03b13a41904f4d9e9a065a80dc63707b53366247848b0922336280cd0130a21405e245849119a540566288c5b07422ee2809c47909a518a63148c88a02311f4269500f89021442806ce0502e51a966d1855283831a940e04f6d8046055c04a4e0f97ca325c1d08cc2868b14841a24a4589c21412504c95b1446108c50f49ff836e01bc32f49bf818635ea38ece0f0e7d18a6658839f1951189606a83a30c43155c1bd45798cb6154a0d6c141035a10d40bb41f38b320f4a0c2c5790909060625282e082fb113c2248a3b12d220ec2258a410ad618940c0817d0c4206142e086290ac212140f98583148918a62268449089e28fc68889ff137e2a1a0f9c71d050228240f98ec2830b113c2248a3b1486113451f856b0c5205f40c2862101d63db412789bf14e627fc11a8d1a937f09444df500b834e04b225fc4bf156140262f38485062e10022f5c14b0bd609f254dcaab07422a6a6eec7451a4d1c762148ddd0e393fee1548ffaa00f05240a2801a86330dfc1c088eb07aa18dc2d0819119da121418c84028bcf178c2f3848486eb12441ba5005810a0c82801c63f0b3b128c2ce8484a00315b45224fff80fa027a7fec2eb05750c3e227844b061d3fee27484849feb07f453744e3804a3fd437b82b4862b113c225807509c60c527efc6551fbd3fe60098100861f1bbc33086f90dbe0c3c00182b49feb113c2258ff49acf0e945564d4d8762359a216c44b089210b21bac39f056e3534225844d0aae0dd2216c5f908593fde7358376861b113c22584df06190b1e227844d058d3fd6038830e9fe7009c1d082b31fe335341bbc44b089a03541bb4fef81be006a7f6c02f0591132612a84c88443156c1104feb8ca60a4a02bc01d00ad3fa62fd848d09fd1ac60db86b09fcb142c2424eb9810e3ae2021c0431fc9337e265848483a3337c0e84fe796e62de41768b869fcb12c41724d0b8b420f62123c1cf048e18fa34cc1350d3237ba5f5c1a1009a342a5e5cbeb17960c8c5eb4597839e34222b1c5650ac618fa2afc59d0c7e15941ed455d894e073a07cc55f0aba18fa05ac0f9016916562cb859509093f8e32b82651a6d3f8613384d89fbf16642e24f298cae3ca27eec3d100820b9a7edc59907b10e2e1c584029fb3124436e85591d9112b6256863e9faf3c042684fa999323ea459c4fd5803602d401b820c9dc70f1c77183c0879b11ec1e64fd389e20c6a7e8c6390c5e154a07ac4cd0bb503be07a800501dd3f3e23c84e70b7a134a6bdc02f0a82121c0f0849905e235ea75aceb51e26111a114c0871ce608a400d4d1d804634727e1c1711f853dae2a38f6a8487095412143818b3a0e026f2c5211bc9131e25884c69e2313b47884e3d822638f234fc29d0d3d387600e8e1c87c3112c1f04d05854e3412770c3a11dc10dce14f83728d4306e43504eef869a3bba7e6cc93170a0c9c65a4fcb83a6077c6034fc98026019a7e3cc7d03ae2fda1ffc19107fd36ee20a84211491053604283f9029915d62488027075636ec2ba499f826e04d44cf4fc598be3d5e0eb8bf2895712ac0e546b189c61ac439644579e2e3cac22b4f15833e03ac7ab453789520d3429b4e6f80ea39ba598c20315bf076c78a4ad996622b5c56c839f15bd2cc67e283ab07422cc27e2cb2507462c727e1c3b11f3d3f063a88fbf8aae15ca262c39f1d25130e26284c314692ffe017802d17fd159e01383ab1a0d03962b380e48e0b1c141a14a1d881a28727dec5d907d53e26717838e9e8318ec2548dcb1f1118f631e8f4097b72f6c1cf8bc682c304dc20681609ee718e431d8f72993b03ac64e415f8336057a7ddc2a7054a0c0a7dcc6fb0e493ede70f84429f2f05147cb4fb589da0d2418d4dd3834a374a3c5c19f1bde108c323878a9ba7023c2108dd29f1b10047c683029c2b38543914fb381fe05e238ec4290e392e063218b809f6313ec3024ce399c637ba7d7c4e50a213d660d28f588c031d4c300457f8c7215fc6d14da18c963682072c0e507253df639b85f10b610b3e1128f7d04f900c601882ce9f5b191c77e46a3834a1a8a7d5c2df00893ea61778cb09f4f13846954fa59f46030c579820315c93e8e5ab820316b13b5e2ac8ed69f43314c62f82ed18a13e7e06f81009f3b161c30b4f9b864e2f2a7cbcf9708053e6627d8d469f2f10041c284469f2b) (ReplayFast.packedGroup 6 0x407c3e687bb0f7a175c14081351aaa413c12c82930f921f2c3188e151a85042605e82091bc2042409a901f0f79082615382ab089a113c3df905510710426084872f203e1f346aa86c50f91042614582411bc206742418015090211f415382ab0da21a740818109039e16e480f87bd0f8e37bc1ed81e50c7608222dcc7cd20ae211a2dac6531fd60a5c0c685b51a1209646c845b59aaa20c21a0c3411aaa1eba1a0c405002a11f415382ab06821e5c0cf85b90f62196c6f087a10b6a1e546df84b50f3e1ed47f5824f1bee063468481cf023209843d58da10f651e7e6f087a10f1607946b5818d1bed1e560cf84f70a1e38c43da45b986821e5c0cf80bd0f4e101428c864d1b1a1cac2dc87b30cae02f43d3844f054e0aac6f087a1051216d439d858b20a20a5c3cf818b0b260f6c3d545b98c9a10141a08797033e02f43d38d8d0e56146422782a7055637843d082890b6a1cec2c7858d0f3e04643d545b585520aac2e885d70bb21ed43d686531ee2100a1fdc18905290d0605e87a7089e101412f879f05163f8c3d9864b0b1e37e43d8851906d61c8c39b83411bc21e821b5c64b08b50d0615482ab0ba2176475887ac84bf06ac743418f831e0dac32d8ce50b6a1e5c12c83fb0f660dac2da825f0f2a1e6c12b82a7055604643d581071aaa1ebc32580bd0f4e0aa478381891c321eb4206813718aa316454483410f0916d63cf85b507f61ecc1b58dcd048e1e5c3d68d550f5e192c32d8df71b6a06343ca8d090376244c77445b58f3e0fec3d9836b1aaa1ebc32d87b51bf237dc6da8797033206343ca8b811a121c9c0dd86c302750fee132836b07f6005423e8f070b2f06342cb43fb8cb641421b5c3fb0f3e0dac32b905087f71ec41b583fb04d21e521fdc79b03661ebc082825104d2195c3268ce50f2a1e5c2dc88130f510dae80887b30f620dac260879a86d71ecc3d8836b07f606cc3d743fb8f521ecc3248483054a0aac41b845b198e326c393839f0ed6335c2da8589049e3faa1dfc2a50556332c660839919290dae3d8864906d602f43d38519089e0a9415382ab03661ebc1df8fbb0ad6011c1fd87ab0232415c3cf85330f290fee15482ab0b1a3be45578ed307f61eb241bc41d080e1e5c82987ac86d702f40d9836a831f20dc0c7484b97d6212c326884e97d71924325884890871fe442588490f92210c2608bea906f35546fc8831817a0da20c7c019013e063a409c2a5055616141df43fb8ba20fea3c8c62f052d063e3c880bd031e143c6aa8368848f0aa41558ebc831f403c32d852b1bc2120c00a848108fa37dc7d88189031a063c70c8d090bda091a3ebc5d70502351a3c8c0bd054a0aa43b687d70f22204c0d98830902711641b44791854a0aa43b68791053614e46aa88311bc2204c82e851f106d41767f582390c3517863298f710bc12e465c880c3167d416e04789068a6b10d482940bd8a6a0a9c15480bd06a141662cc8d9e997f32fc649839f199d415e15382ab20ab043c1ea50538282386266ec0bd19b904fe09f8ce4a0a3098414946a588f6132c3524fdf899e3f7a0bbc1ab02ed1b1e0d18b810d8e090a827c2591f61097e0d7865b04be0a62826c6110c1618fa7dbcfb7088d338e1408ce2a097158c1c95049a07a275a823c2fb0072411680f8066a087196c6da496b8812108420c896a9a8f108c0cf8d46a0830fbc2f6503f883e10644e5503d912a084c4c3503b89ca139c31f5039820a095471648ed91da084c42b50379d3a0a5a81ac18b032a37d414b50338a5e1214275820aa06318bc2b4502f8c0e182c1e3502b8c1a18441e34f839c2e3e0c815502d831a18cc105502b9a060822814c561072515de2bb8484a04f262c1098898a04b2e0c1cf8b8aa047075c64a5021a042408c669823918bd408e1d58be2a04308dc62f4b5783ae2d5a80fc2631c6d400e22384431fa70fb41e24e2b9c56111a7d3cf9708853cee2488db6923f11fc48f4e9d831a0832735c0270569347e76280888713347c5f94113854e0b5c08983889bfb1564111438987ae0e242424df181363de26e0cc81047a2eea005c26d001607aa6d2c6131ca52bf63098510937f334466985fb18f924862cc83d687d304dc1f440ef9b8203ba48fc1f11ae1242e1d7890a923700744df491989e20fcc190490f868e010a486ceb91aca0c72040c08106960c72310c3f31fa50cd60e78d790076082a165c33318620b2c5da8335077230fa165c2cb12350ede10181c085970b2c15e8023065a243c1d683b70576243431082ff137e2bf2310c499091a0a7c03580d50aae30ec17f808715fe303c01781b71f4d0ede15e890f076e3112165c2bd066a246461e86210596136c15e8023065a0cd415180d5123600bc15d890d187e30ec2438499076e13cc6228c0f0aae06dc0378d2a923b0d1c17242cb85960af448783ad18790b2e19a8c3f059618867348afe85970aec17582bd076e03541cb832d123600bc6228c3b121a0c8418f849907ba0cfc1658e6b0c41246e15d82f7186d24661d68c3e921f0cd461f490d85fa3102485c56107da0e4a483c1350502058a1f4c19f081a11846f883e8920301c40ae832b012923d62a6851091cb09b474e41bf8d6e06d42ac80d30e62197c0df8da48f8b11ec26b445588aa37f23e1c3c71d6e0f123e0c28b020a1a721f5cd8d1be2)))) (q (q (ReplayFast.packedGroup 6 0x2e0c1be82a916fa15c42b38d070eb61d8c5a680050e121b9c118837b05622dac5b18309014639440fc8b5881430a9415382ab096a0d6c0508fe716f22e0c0608b6507be172c5c585af03be20021efc499091608f41198b4d16c60e8406a8ee51b3a1b7c37086b70cca3b84264822086fb155c2ad8b8b04662d8a060c01908fa08e411b80c1023a366c6c38b570fe502861ad81fd03ee0df40508239046e04746cd87f3023a366c3c9848b054e0aa415581d7180230245fe8c0318162e6c26f83250a82126417685570d3e159a050cfb107be1ffc2a08f8f01421f8a1efc1df1ead0d8639683250d523772060c019002a08e411b825b04ba04746cd80671b160d84060435b854a2dcc0fe81f7192e15041ad837d814236c21adc2a5183a2fec0eb82030ffe1e343f1432b9b3620b2160c2eb0032005423e806509ae135469a905906b60cac41782c110550dce15282a7055618a41768cc1073e334a195c481054a0aa447a80a286231134225837c858b0a942d485af192a083477a40a39c52028c645832d16e50ace7e685b519160cac5b942898c8e3dd20c7c0d705661b7c37587090cbe0c441628e46817b3a2407940b38aae15cc38486eb0d6e06e406b8ea10446391c1b98ea31cde1a62051c325086500661528289163e063c23e801903c207740ea8c9518a22fec6c8825d09ad00663f582a505520a2464582a71912063c23e80a3164e02cc2a68f3f065a2dcc26b90590032063c23e82a7054a028c59384d705122c7c0ee81d518a22fec12e8d90803300643fa82c10fda0d6c6fc809e81670a9c15283e50147063c29a87a31c0e0a24152818f0a6a1e8c05e80b3104a209c1b180a31052403c27d8c96817b02f41ad8805104e08443f440b38166063c29a87a305560a941448c8d0552322c1ee830707be207c6498359019f354c22140b3831e14d43d1878f054a0a2458f82a7191200bc1558c8d0552322c14d814f013a033c5b98f2b01660074195807107aa207c649809110460c1c33b88250cbe10e41b888208a6b0a941448b1f0552322c0c78019017e030c5b9809f0a6a02f440282131bf2209a29ac81f06ca0c1c29a88248b6b0c8c1988b7c8683191c6e842898682063c2da87a305122dc22dac7e9041e0284402443386662df21a0c2a5054e0aa41558b2706820bbc0108ca7195210cc29c854d1e7e3a4c31483a1047a2f422cbc65705250d0615382a5164e0d040138adb031e11f426a84cf846e3ec21a0c2a916520aac59682a7054a2c9c0c7847d09aa14e42a68f3f06823a4c11e8d8315b513162478d2888670a9c15283e5964e063c23e84d486830aa41558b2d1652131459c4289846e08e408e8d9b1041091e2478f30831f0a240c782a7054a0c0c1239011014229643d882110f39091e25a835d06c20d54267854d0f661ebc3d3864b0892091c3d28019054a0aa4050879d051a14846fc809f0f2e38a40cf84630e4e1c8c3b587371efa16c42e887b50ad6365a144c18f0512083c05088068513063c15382a5060602fc00c82a50552085410780a1101237e42a6809f0fa238a40478b73064a2df2134c2a505520aac645839f1965091e2c5858d1b3e1eaa0c7c2a7054a0c0c25a818f06ba0d8426787f90f3620043258f590e4e1dac123858b041a16da123c3610f360d743fc81a5054e0a9418184cf100212d46cf87f5041a36820c7c2a7054a0c0c25a9011031e1ffa106c24f1f61063e13480a10f721f8c28d820d06be354c3fc818f1e390836109879a831f1fac27d8802823b0a9415581099b5e32645f383a1198903063f9883f09822102051c433048d0286058818f014604241208341080a005423e8289014235546fc87e10fb606943238d8d0e4e1a340e787cf1a1203040c687b704c63c1a060c11d054a0a9c7aa8ef71b161f7c3ea84cf060502861a080c10b6a0d042028fe3020a068408e828b048202f400a847d054e0aa41558d551aea3394425824f0c6218bc31981cf1d6240d410683db0142210c2248d8d0e461c0433583e50ffe3d5442743e5842a1fb43fa87f710021e041f2870e81830d0406082090f9608543dc42898512194c00a847d0b2e0a5a144c3410ca616e414b41098146063c1a08109054e0aac144811904b2413c30287dd0ffe21147f18d37009a041c4278d570c82095c52b88488c0b08546ba87ce8b7306ac2dac7cf042a1f72144c7d303561f9410a8df7101d042605181090fa61eec104c2631ae90426051825f0183407c3db40a3831e0d0420285b5021203046f080bd054e0aac6aa8209107a2074408884d01460a2409a8119209e211c428864d1a7908261048d550b72203482787f9042a21222dcc2810bae06746a386c50f1613dc39281e50bba07fc045890684133784405904f0fce085440d40c1821237841a0819d080a02f400a847d05520aac120828b020a355410480c1102a206422780a30d8a1c8c3358133026e205c201862f0c720a5c0e78e9c81830414145819d080a02f409a82810b7220ec3238785018237422dcc281026a04141458241033a005423e844f01461f0433581870f061a4c36789071bde022c0f281ff09ee073c302878d0c8a191c4244209833a20f440e884d089e028c09a87c10e5e350c79a88510dea214a084c341017a0424051901f0f7d042605e82091bc20d040ce84050212) (ReplayFast.packedGroup 6 0x1efe1e783ef07e218fc0208eee8c0710a43014379821e04ba01fc03f0076065a0f1c55706f1016601781e305e2047c00f80588f7b12446e247bb87561b746af82b08f731ee43dd8bdf074a2f0a3ddc39907362f323dccbdb17d91dbe3258f4b0ede40e2041c083032d138e27185108c6b0bec1ec40418c6a01023dbc6351c1108a631a8228861318d418447b58c6a40ea3d9c63520951ec631a904c8f5f18d47a647ad8c6a3e222afc6350abd1eae31a8fd68f5318d47c045638c6a158a07cc63501f1074631a81d08f4f18d47e747a58c6a3c023d1c6351a091e8631a8e2e8f3f18d4699479d8c6a3612290c6350a4116f631a85bc8f3718d468647978c6a33fa31fc6350c7d065e31a81968c07190c3014795834e3bcc09745c98b2a17223c9c63500820b922c9c9770b251e460648f208d23041c348478f893e1cc21dbc2a1036a01d41db478989220bbc6db4787894e1352077c02701dd1e162b984731a5d02a6234802701511e0e07f8176881726f420589b48f0300440324593880e259c205895e880f10342118a2c87970f2c20e8a1c8797257c203895a852b164c1e5427d84b209f4167824b0c5e0a522bdc57b08f91dd62ac848d0bf613842b9875b0d521adc005437981aa0e841bc475989220e9419785f90cd21d623a7c19d0856416a397c37f07a904b6242812c80830104776471b8c9a375237ac6531f391b4605d801a895b026c2404137826e067c1f544a9886211440c58e1e845312a42564015802a08a2352c015206515de00a85768d430054352469f802a386a34ec015123d061600a81848d33005480445e7802a179a18cc0150631167600a859c8cf700548034677802a4032335c0151fa918a600a8e048b2b00542ca461f802a379a07ac01501e9187600a8cde8c0b00547f2457f802a15fa296c0150a59180600a8ef08bb7005471a4227802a089a07bc01501ed14be00a852e8b7300543c445b5802a368a2b8c0151ae114d600a8d7c8a43005430e44e3802a356a264c0151a95130e00a85da822300540884485802a33a2241c0150f0d120600a8cec8037005400d447d802a121204bc0970bf219ec33f87510e9e15cc239877488db034c2ac86a088d716642e64463832a03ec0974341833e0d0222fc64b08bd0e2e19384e2828b05141c542518516348a091c2510245117e12a861e88670bc4724422d8b3e08b21fec4271b750fee0cd8b8087cb35946a2429583160a521efc1070c8e095c2c68f431c5a17f47b743bf8c8e118a1bec27903121e4413d427d8c6e18c41fd827c86f7192c791437382e23ffa195c46f19e10c262a4854f01f10b1620183fd0bbe111a160c015032a02dc05d8fef025d0ac624882b6855718e430b42a98c6e185a153cd7516e2027a050c44f01410a960d18f2c8537372422f426989123a1438d418f83463dda08ec5211d3503060de813a81670a046d540a18a42399a049c6010e4900662ad837a802b006400a82390141005615582a5002a32341548c8b003232642ab8c6b012607e460e837b186208bc050ce3716e2362a049c015054a31ac1558c8d0aae0aa464580a1011600640518c9705820c2426f8d2f1a3a1d2c5e28751046e15bc62882c50b5e0c0464a40158552024c63b80930032005415480b3197608e471b837c81670a9c1548093194e0284012847d04d212440598767056e32e417582ed19f632da059c491012609a415582a91966155c05086e90dca1a2c3a88d1317a608dc62b8e8f1f7e15c465b85fb0b5232e42a690108127028419380c1012608dc08e40938126063c0508327004a11f41b982b505d63ec426a40938182063c050832705560ac437287510166024c08e80e918fa370463c8c470aae0e7c747411d823a0caa049c0b301420c9c0388025031e030415886e90cfe024c05f8019046e362c14d825b1b2102ce050832700e200940c780c105621ba433f8093012a067437287510dbe0a9c1558f6d12020dcc11b822f023a2f9c5ec8bd101662ed21b9c0a1004a1ba433f8071064e0f7a158c327004a3aac1b982b4853701c4012829b054e0aac63c8c7317762fdc76f80d5036a373a060c2390182063c0508071064e00942418fb107ca19fc3748eab056a0e5c15890111cf20efc26187ea87cb02841efc019012602fc71b8d8a86fb2dc4030437b81ae0d6e136822319de35020c7c0a1004a0c9c038837b031e030400c830106b5063e245846d08d60a6c15382ab202e3304656823d04662f8c62083a1031d0dee00c80c1002a0bac033835b202e08e471b435b88fa33ea060c0a100e20c9c012829b054a0a9c155835b08d611b4248848f19aa32bc661823d0466383c62180c1031d0d6e0508071064e009406082b50dd219fc04980bf0032407c6c540c18032005417590448143006400a80c11a6a0282184cc970bf631aa160c491091a325a050c2c1018207f405082a505520aac64a8cb7198233444df901719a63a7c1cf8fc10e950b0606081f701420aa4155823d04660b0465b8cc118fa309c5f18c4101aa09b46a0855b1c9d0b0600c80151a690ac611c8596818302845c380c10472165c00c847d056103060508b87003211f4160830901810b061538b790032005423e82eb00ce135c26a82670caa0b042e486371b2d0c262d482b18602135a060c2a516e62e2c24882ab204a)) (q (ReplayFast.packedGroup 6 0x23fa1f2c1d71b4e0f922cac0471b1e16522b4c9fd146a24443b78a2e8a5b15a429649f188f6134a3f0c3991989019e03387e10b2d0f7e0fc83de9327295c79789928fc30994033461f9aa63eba18cc9bf06321f8205ccd011ae5019e05c8b710172354c0e090190172354431981c11aa607e4117837d1aaa08dc05882590362031c30f806700721a7e7298e268c3f390427b81c1008e016c33b88470c3e3f1c10885c48c3f28bc51b89630fae280a2afcfcb1f8902e605c82930c6618c46ab8d891a1e07040238d8f0d3e187c2af46b18f1a1ac24c0c83d11bb084c4c048db91562712429cfc710a6236c2fe87eb8fd6084410a88ac91b7334c0eb8c0a9147084410a88a2915714cc4c98dea8fd7237410789fa8b9b26842e689328f8724d44ef89d70fae268a3c6c78d04220854455478d93f2083c46d46b1a04e27722e6c28113b502e60fc80b88b2b0da470b855e817309640e080471b1e355405c855f908e13bc458885f1186117c45f44ef841e08544f842d99b2a0b6429a43f799460ea464d43e592c613044b243df9b1e02e20e2c1c508f9080e26384b107c907067d88e071e42080c7e881c11a1e08bc32d85791b7e13bc6fb81891f09080e0fc81c19c0e3c840e0865507ee070432a8e071e42142c2ca85cc83833ec47038061006a00a43e1878d00d20d5417f8f2106ba0bec6878047047209646fb8df903fe196c11b822f033206242878ebb0a1615242af827907be0acc22388310c0a124c5bc81c117162d645be8fa3170e2d8c24486b0838307046458bc5186230745fd80230fd5070614e8327004a2f4c6118c01187601bc10180d303812de641f89e7202e0c9c5c58b591f462d8c358c5590d61279e8118bfa907f30040eb8cb687bf211c1ef8fc68f87381c6c747bb831605ca09bc40d026d0b060c682c08a4f108441f41858a4e06122f2c0270f75138e27384e2880f108420345e387563f62115c5e5045505162f18144838306d40e0471d80421c72050c28d0141189e32486268f4f13a43e14361891e0d82358c2a10d61139627287a687c7076c1f148bd82de05a43db4853980a075c66543df8b8a083c1ef88be8b8b27d449f828113cd0f7e42f88c511860f7c45e44f38b8a20fc4b6401589e6214c00a4b57834e36643e74b538136006a582cba7075630aa572cc9319320ea45e24aaf98d6307464c8c970eea30c2544c65b1aed29661e283c708720e5240fc81f136d29362018401075a111a516c3371f72363250fc65f0dbe0ada35fc6bf09fd206e1ce881b1921167e2cf824c943b2ccc0f08cca942f2c4c0f08c82937f111c22183f1078926be6158b3919a632645988c0a8f93100c1d687c89357348427f49a98ac60f5a4bbcbf303aa2c1a4b8c985136e26f44d787051251207e40f89bc92d7312c0f08b04842f00b424d8216907f109c2158a4c845708ac13d46a1907e39ca2bbc6510d42154c29285769033327c40c8c8f0f71171622c89710b89249e1e087a11dc5247e22383ef0789244e3d087b28b8b282420d841d12cd0fde1fb85528b2b165411c85c48127191c0498d8c8d1f04ec347903888ab115431f49018caa1a82042c085063923c61f7843e9097177c31f482d8336378a412c63710590fde29285271049051e3ce81ca828711ec0a383f70036050c6ae47af8c521eba2f6c409084224c20a4c41f1095051e0a481470bd9214e33d90048fc31e7c3f04411879628a450f841112c10f2e4b583ca90a3214449484191259214620e8f7e909f273c20a8932909b03e42c4484b885624ca2afc55f1a1611f2424c5a10965211e4dd88f3132214cc4db47978f2e1e841e2484580fa0fd418e4843805e00b45fa48418ca2185241fcf691b2515de2bb8f26907b095c12a88849077167c1254319878e0c6422140a9875602a241cc3cf0c7d044e16c81131c7920de3d28d3e88af06c422b40b5878a042405a483181f2158c1e2482f894a342a416c4f50b3920ae47889ab124e32744d448298b2a17120c2c525030a398a413c5631afd0b9e02082e683a707740e98ae483531e8c181403f807e07220bac1a902e907463ce81d08b8f032c062819684bb09742bd85c68fcf00443f348258af63c9a411cce7060520867d3801a903f24a43c5899a903b067c0ce889490370e9c3dc48198f720eac64f481781ce006a40ac4e70bca11f222ac4550b4211f2409c3ab17150ba6181835505d120462f38e7c901f1e846bf480d9f362f5a405cb4716a60c945a545a387560ea464942e584520b922cfc5a30b3e11f2404c5e7100f19ec20048058c92192c50b44eb89d611f2401c8b310d6283446a47c78f8e31aa400c1e10fa9160e26185828fff007c21947f99d9203ca3fbcaf3184e0bcc60e47f5970e3dec5b947f385220a4c0c68df48fdb3c5c7894341826a0d023f5c0d3076d03d632880f50c291fa61208f088b07160c32786148fcf004c33541c7838e006a3f2c16f02d2065a3f1c01f1af51f8608d81968fbf069c67e47dd8c1a03e23edc35106d11f562458e0c8b9b16542e647d38c52065a06ec0dd00351f460c9819501cd1f3e2428d248f9b022400d47cb8b32372a360c58f0d811f262f384008f8f2c441778c728253049c09487a90f8e027c0b2879e8e0b1c1436246c1837a094c360427d8b3a1972112c22504f91f1e3d480f7013d) (q (ReplayFast.packedGroup 6 0xf1c1e284431c560fc448f811b032e0a3c3da45379cfe3a0c22381fd05662024417838d871a04221f3c79714b10b164a2820f126905161b485710ca60a5c0c48dcd028a0b141814137826e412422e87270e461dac38a83e71c761ac21f3c5550aae15641f38b61136a023c498436b842a083c4fb42f58d62412422e864b0e4e1c8c392876b0e2a1bec2db85b3091215cc3b186e705ea20544da899b133e3ef217aca2d0676009415842d38d620b4c453821111a90b4e1b5864b0e4e22ac346876b119e200c43582f51bb104de4498895113221c444385d90c9604da162c6530a1a14dc1698535046e20c20a2c65306060da4286853705a20d1c16986170a6a0b140a284408ae309641b488231c2d10a649b808f1131073e2b184288077073c01d86a48a5b2b740618b4e87fb39fc7418ffb1f5e0d42096ce6106a1026e04d81a701ee04b21e5c3cb117a0ff21e6c60b0a5a1ec2103c903009a261a021cd65008615c41e682069253064c0c68172924f0d3c18148ff97f22c4c6368c191662320a3dac7b5060523b651b89630502280a255c4c7039212ac01d83508da31b441a848db8a361cea368c0b70da11ed63da85370c7d0aae31982aa909f17b442748778c6612ca154c6310551212643b8870908f0b74424479d8f3a14d20b6c84707ad059e0b68167032d159630585652081232625187b0885335341f788390851228e04484808f9b0da416a834f068e1f32297cf730a5d185e45184c38986185a3f0cbe902ae2e32214c563072110462088429084e26f2208c939084a24a21cdccbf08220e941cd44118fc232621fec3cb07fa104213cc631108d039676180e504f609e42b28f44917b1044207842712e922ae260862689e713cc50448a386060b4c1b4414d81c6053219ec6fb067921de44d8281110d212e4e582811339205649f88770426258a272c4e50a21050e13d827902862052423c6370c76115241fc4e92009096e12d801487370e6c646482f93da288410889b08fe325bc4a0821112591eee1938333197914063dd85008fdf381c29c892d0fe2223c3f789c51396147c4ce48278bce100a353c4e109be3052171c4c30c29020e02081970f2602dc00d407f80fe020a170c2e105c611e435348219a2e2d9240dc0c31641200617988009033319c63485fd18c91f5608b87d4902720340618adb07562ce2406c8131699202e44a887111361f5c44343df810e0f7a3f3c171013d1f5605d8faa8f77348415a47b9936e26f449487d713351ede49b825512491eb63eb898c86570ad419587d48f4f06940cf885487a3064c02243cf878a0f441e7459d905e11f42ce89a88f23158c1c646a185f2135a0e9c1d312ed1a7e15d8c508cef123c4d582b6858b110441382c48cd7381c1b2465783be2cd2327c7a508f9076658881d917ed0f3e1e283c7079e3eda19ac4a70669141e31f82290b4d0f566888ce707a60f5425785068c6b056c5a843fd87fa25b230fc61f16ea056c5a3461f82ba055c5e3458983221eea0b5c3a515c9005600a8039019201a201cc0150f2200e2030c67b080500e601c80c9002900e600a80610072195c6728e5a80730bfc00a80c9007102d60138dc280730054030816b002a018472d80151aaa01840198037006a00e40238df919ca35d40d58dcd117a19043188633049e09640cb83690c6a1f9c0a08351124e33843d6847f0b12214c05a8109108d05ae72d816502d61eda2f0c8190f720ea440d45c99422269c10889ea8b2f202c406832d06662f02276c70f136d0fde27684f10b7a404a1f2c8ed11f10c665e4831907ed0e3e329884a83833f4c1e340978752025a033c3ed071d0056734801500d22dc400a8e21045e070479b806703fe0f7c05141c1a08e00547e480690382176c30f8d531aaa1a7a18ccbc91dd60e9c66b42d9868e39b478740cd8c9e185a00ac015019a2dc40e088ff208e355c6878d8906d20b641a48293052207fc6c78631031219ac25986a085b30a4c1488633031a0d42066c0151fd607047299047002a0704148818d052618cc5b88d570fb5031e17d87da80b7193c2e4401580ce09648238239046e355416c80cd00b602c40d88d53052e19dc31781ff002a1db40638eb51f4e0c62066cd55045e411c03381c11a1e363c03081ff00660f7c3b68369027e337406643df9f0615a216cc26504b2355411782370472093c03381c103f20b6402d81b11aa6354433b8e530c5e031c2cb844305650b660fc8d55208e07040238d0f1b12363c03083df006a00cc3588e2506d20f94274901d1ca61e9c2ef865305b2185c75b80b50212236c45188c914963d5450043e58d620d4431d865d0bc20f9447688ab2079178641f89e716f20c9c25d8b86827f17ac2f0813f0885165e33d840101122082126cb8502ae2f820f8d00306a107160f881c480cf019c2cb81c100ce2dc447f8d57008e01a46c780610abe00d414987f30c8218c43588635049a0f94476903d132614cc4c048ff9c4a3ca4790459588f213520facc9517c60eac669406784ca019a066c1f506a1019e6aa80cd00ce01a47e485db03fe08bc82381c1016235443198594908f264c4e2459586c60d442b4ceb90bd639ca066c23704b203321f2c99513ae14cc47c40cd9aaa070402388470b2a016c05880cd1c8219dc1f28569042227cc4f189ef0a66) (ReplayFast.packedGroup 6 0x76c668414991e626cc27689ba825b04b40f081d715cd050e5a0832f167d04f6581832f160104ee197832517a9044e5918b1b065a2b0a073cb39074a2cca063c3cf078e141c1e240bb853a0a7c64340a1889211342278a3e8073028401c82391fd50286050811300721a8c74040a19aaa00e4089851109ce160474184eb0b0a40647298faf014213dc1b480bb03fa0da4119823d0bd2039c7d9880702760ecc09e80150582031a09ec04507e104ee1e085c10fa219ea073c3af01cd02ee05d82d507f9039e27284430b1204f407341378c6221da089c0a11f61039e3148816818305242868938814308e401c404585f6164c4b0897d082625d201cc6a3008a143c01c4045808a130c8218014808b130c1ae84c31f62130c821822f098607f40fc80451bee142c13c8189031606346ca8ceb0c0a204468f8112808b011435184c3057a08dc12781fd03f213dc6fb8df904b209fc0c68447026e35ac2a682e91f8e28741038616808b07e4022822b08f608dc26181fd0d4613dc2a785490a9a0d542b1883107860ab417b8381209e10141278df71bf206640c4818d088635ac41381cb032d0116261850b03fa07e4302804504f20b5c6ca88eb02da0d5476240458986142c30284cd045e08dc0fe81f90d4613dc2a7835502860bdc827804481132c440f08c7c808b08bc11b824f1bee37e413f81990312062c0c68d6b008a0f0c1b7808910161ee428a8516811302240de820f0181022605082a9027501161568405075a039c0228dc7003602240cbc30505b6202c3dc8197066e117437f89a113b624cc34d874e85b70284103cfc71f4a17140608da7011e075c5c340458022011418f81bb05b6202c3dc852d011e081a16dc0a1041e030410380c3011e17145884207882e2daa060c0c10e1d050e1e383c5060608a416d8143079903060608942837b169c56a804d041e238c103413b8b6e1c3a060c8e11eaa24ea050c0c1119a235c453887b117221a446c88c70b1a041c09a85d70c860282060c45d0e4e1b0c0608531027606f444f87d7115904ee297813b024a2192298c8af0fae22da297c8d1024a22d2060c70f10ea21540608872832f1c9437d87230e020cec0cb808f068624aa296c571126d04de223880b0fde10445c8852d075604da28bcb3301862e12259c63f0966179a283c44307de141a28ac5370bb20524286c42113b5130e3518038882f2d8c5ac8b8300322df2203cc5d16ca0cc4628413d925204f21cdc57d0c0e18343ce421783aa085a17dc40707350b6617d82d887c314c442343cd89ce15921d8c63b10490e562f387c8842f150410b425d8b3609721c7c02110010c8628a85170e610bd64478871112a327442b42d38b1e0f82159c9d3081a2762155c293205a0a4213fc37d045e0a4c148862f031209fa154cad503c21e5c31a8b6c851f378435841cf8f6e237a0b6c191032a228a09bc81b16e900ee0d187a6807307f401c803b035608dc066817302f2050441f8d5519ca373431786330da100ee6ba8039826e07e46aa8039019a0964117803b1d0614442738faf1ca6406427b837d03961a74429880b0f86084c1474039826e394c148818d1f5e35542e081f9026e394c0fe8291031206347418e7f0d4a1444273827f203e40646aa84f700720c0c0b684c71f4e157c1594137826e3faa0b6c7cd0605051e1d881ce827f19242a241379aaa08dc0668137045e0af41558653052e06340c58189098611ec154838f0a1a0f0c6ca83950642170209bc0cd1dce194c12c82630a1a08dc066824f03f208bc14b813f033206240c5818d01ce05b420b82bd086e0e5c0fe81370c760f341b44137880a182c2f787b10b16051c00a84f7026e0b4c16284ef1b4e023c0ea8aca826f19ec17a8305026d0bd617584f70cf60c1417a44178a5e082a1cdc417073504f609e80888da3170449482bb0d3b3e9c33d403b8a223a0c73f803b0d3917062e0836c8643005c0738385064112ae6738cdd095519ee17b86d106d1170617b87da819b03342ced01f0029139633d882689c70bec1b6405f80be0052250cc3105de30da20ac7eb131a277c109889a879735541b6412d9676075460640cd9aaa0334096439b9466105452a414590d6084442c412d89ca0512066c653052e03346a9818d028a099426984a1094a128c1c7812d06d103363298145019a181c41b40cd828a1f84329829703161434155859d019a40dc154838f1b9a08dc3d7879107960e6c5c28c7b17c2055c3f840cd9992138c2e080cc8fc3194c0a2860b0f4a099426947b5818a389a3d7c3c7205640bc41b47ab8c0e18343d541459aaa05123d6c191104d1e5e0ac815d17791c3e4a5887f11d225fc4bd804d1eb50b1610a82c48c2f0f1c4d785fd10de232c4408c9d11b1176646f89330e1e24ba2dbc87910aa1c3c43d45a7942e2b540f087e08ae3249446f8a0d126514de4f089d9084624da0a2c239028a354c6a8862f09ee07f40fc822f046e05ec3f68e5306fa176c7d38f97078e0f2c1f8ca1d05670acc3dc40438086131a0a2c36d04c608e412c8144851f260c82487ad1245065e491808f130905de46e8994828b0c0c1b482d5068e0b4449381451cfe065c67281ab0c5e1ebc1f381ab101e3ac421f862902ed065e0a28e8306d20c0c1688e7f0d46169c6738e1705aa0d1c49382370a6e))))) (q (q (q (ReplayFast.packedGroup 6 0xaa601380f31abe0ae20b6c16d0f550a6e6d98e44852f0a5c4ed8413136d0a5e204840a852b12442b94289884a3eb2142c96b03be077458a427b9c0e00e2130c27907a509761d587bc84b7209c221424d89ce1e6a071c32f01c508b601782ef00ad08ae01b9044812b0ad404a86e2838b07bc11681c4842f0d5c75d420d87da3ae20f8c2f30a82121c1c7846f0a01072612d81c8812b01bc35586790e92392c04a8281148907ae64c82f319a50746726826d0d5a1b5c14241cb804e00945aa41ab87ae12b42c441a99ea60e320ccc4cb0b0504ee5e5813b178e0ca45e0419397620c945d64191889a112c512418586be00e20c1c7d506cd036606c85c682db194430385090a8e1f74327416b88a219641b3414b8cd60d8a099c55901a61fe2090c1a30536048208ec4e103d5041e19b80148207123435c86bb0d6e1d2423b875b09fa12dc2b740ab9c0e02ac08e8898815715e47038d55112a410c42b8f350e461c0476c814b111e041c71c85130a5214ac44688831bca0a340558343057e192c44883d90b4a23ac081888502660b4c449414ba08608347038d55112a192c42b8f330e461c04393868d020e224471c85791bf214a42958871111a220c4168b7f1bc904ce325845b0e4e1dac442883d0a660dec3ff8f5c823b381c6aa81071122195448085530a5214941b2857b1fbd041e7038107113619442bf8552820f04742f781070af104767e88e070caa24042a98dbf0a521494441888d0aee226c08e816b112a191c0a58889030a222c81f845b0e4e1c8c3888701068637ec18288931d620dbc14a81328297381c294814b111904ce12e8884823b15dc70388710caa154c294888d1b7e220c7e8889b02d6225440e86470d8a0474382872511120c142ee81851116111c18388930802375c099880b10920cb46ef416b9c0e19542a98529111a36fc4418fd106ba22240a5c14b068a22120a5c26102d9041e703852b11060a343198513113611347e888990c8616340c1873b19ca175c2ea8871110e224c0a58f61002a215c083819b1aaa05aa0c1ce07113214a444685130e561c4c383818311120d7444a8f5f111505b632d8e071512355c14c801510ae3b640c481ab020e3fac0b5ce0710e222542958883051a14a444680ab0a26226c323842305121c1408e8efd11260c1444482bf1f19052625282f91239051e2a8854b028d04de2e1855109b104b63d0890a81cf10c41bf84a908a218dc38140e38bfe1412021c039008615341e8406580260192021c263008600e403440c787023e1c6564043847207f402140af99ba0d440c9818d032a406c0e8406187c2179a021c26300c2153c28588290a92143c01c8237015a07e406380431aaa0d946b2904f095607240e58df90696400c008801308f612bc057824d0cba35fc5938109129d031e11788291aaa0d948278df91bee0df40c680af088e031c3f782f50822145a063c44713ce039c28b881309e502be1e380c703e102b601c82ba80c300e41e5403f807e02743f6403f81c600fc1af806104b235443178653036205ec119822f03fe3c5c05680af07be0794785801b1f2e3e9c022876d025a207a030c03f01c60d7c17b82591aa218bc32981b1046608bc0ff8f17057a0f7c5268137008a0bea01fc0e306be02fc06280cb013209646a9803f045e07dc1be830319ce0184073c44702920c6457280e7135e2c145988dac8293111c27988ff025a0c7a030c3c7137e06a201fc0cb01c60d5c1af82f7045e026414b86310cba18bc3208d530162096404581f7057a0df401f8191057a0e5c05f816b03ae05247738443108a01840dd81990a8205b40f08b3915e61dd457f41999852310c65c8019198505b619b8e0711f206644ee4149872e0cdc1e1836f029a05240b6851503c22cdc1948b2883af08ac668416d987e30946678775199905ae6398c7f177631f43f18b10807f00fc1cb82ad017e0b5c0b5816d080a04dc182897106721bf4394845b0b9905b619b80bf0786085c1b78515029105ae0b6822b03c2075c16d4149866e381c0a485c5042223b2071ce0701c6355422b40e3857602c470380cb0132355412c8d53052e0d8c318862f0c6608bc0fb827b02d612042e382a9068e0b7416f84f508fa16e407183f48553381c15483da82d7381c1b180cb018a02fc1608ce7068e26bc1e287a3137e0f1c10b816b09e50f161e281091d6613cc10b42c1866e381c59387b520060f1c41582c1143a149c2e443f58c6240c21f8c43d0c3509361f88e3304990fc65dd8b6b02b231ea1f3ce0707a30aec06643cf86be3ab20d4c1a907890eb61e387e509020f9a17dcb85199a332c599891b195504de22183ad072a293409b863705f50f3614f802f0cc50e0624c849f180d085e6028b331996333410b8c2486ab03dc097433d8c6618e430a433784c62dc2089cf4902250ace1598936863f212c49642fb880618e425942e99e321aba16dcae115c61dd457442d599b20b54651848d19410b5624382d485af305c63f8b1117ee085c63e42d589123292160c951127a255c4aa8947100a130436042a9829a1ed2042c3f5010909fe248866884673c5c69c803e8457309c66987751881025e2468096840f0cf439241bd9346260c10988868333265450689d680c3100c1e88060832f00ec76640c79062031a0b6cb371812) (ReplayFast.packedGroup 6 0x19f46b081b7003e055c0378d6f012203b423a8049001d001e2448036800708dc001800717c900de2fe83a505a5001e01b80391c0e033401b81fd000e3c5c1af82370fda0af4043835f0fda05ec6a98483008a2f82043ce071aa63b9c72982c104b500de1f38042800f39a4001823717ca00160668e070085000e11c823717ce123417a85fb0006001c00282ad02060ccc0128759005200dc281874d0e961b9c3a882b50ade0bac2d4812509ae1f140434125847208dc5f3848d000a040c199802505ea17ec01b85030e9a1b9c15a82eb000e00a4156800303ea3d4476a8adb020e1e0416c4037846e13dc7b28539047208dc5f3800505ea17ec0038103005200943ac8333055a000c2468037056a1b943a8856f0b5227c42698087894612941cb8be71b5e2f841f681a8806f0bac7f084d500d212947b34029891a15cc6dc8766800b001c0018005047208dc5f382f50bf608bc01b8b47168a00a45a18cf51cd2340c15d82bd16922af419f82eb05fa0e5c017826916a100de11b80371cd22f1201bc23715b608dc01b8bc5047208dc5f382f5005233d415d82fd174e08e411b8be7091a001c17a85fb057a0e5c2b9875b0e12000c11780871d7215a41ef83dd1d4204941c18385038e364a092cbcf12362f7201bc007000608e411b8be705ea08bc1658bad0bf6123467a82bb057a2ebc17582fd072e0a7c0178bb704d2126419f8d811a062e72003c239046e2f9c1178006800708e411b8be7045e000c003c5591769000e11b84f7000a00dc2cb823917ce0bd42fd848d000615cc3b1875f0dce1d2428284df16961d9c5e04003846e08e45f384f705ea17ec00280370b2e000c20283a502f2186c30f8966800708dc5e9823709ee001401b859704722f9c17a85fb091a08bc15084df0a0a1d143a6867d00062d1c5d680710372001c6968ad70926411c7118bbf060e2e62001c239046e2f9c24682f50bf613dc00280370b2e137c282874b0ea215bc2d487450dd60c343a482a1045e093c08180250ef60bac0928bb500064082092c22f046e135c6d484930e6a06d40dc8b96820708dc0028b4c806f001411c823717ce0bd42fd832b0ab200dc26f8be7091a0af41cb857306321d7c3a48505065a1504072ccf7170d00de11b8bd28053397c3ba4007803a3462002c239046e2f9c17a85fb045e00a407280051dce0af40fb8397024a07045d88bb309be155c18c4005805208e411b8be705ea17ec246822f03ee00140038bb1175a2e7474f87450e9a1aa4373872d1db608045cb8037098e2b4c5d782ef0e7d001e09d8ba6800b064c00284e104da17ec00586d3050500165d18325173d000e14e8559037217ec24684df1d3e040c69687450e96125424b86eb0ea215cc2b7839f0b5a12ec25b84b905b6000c0028007062637f4145826f0e2e04e209dc5fb091a1384522874500171aa435b85590015039611c8029046e2f9c17a822f01ca0af41cb81f7027507062fd85590eea0c6426f8ba282772ed43ba8ba6824b1504092877519ee2eda092ccf71755039627b861b17ce17ec09d81f7137a0394108821513ea02c446240e597ce17ec27b813b0c3626f451b8e07118a03945d68b9d1762083c1b040e597ce17ec281874b0ea212342ac8573072e0392014c239046e2f9c1958559037207dc01482bd060a0bd42fd848d049e039420281c10eea15cc5cf875b053a1adc3848231174a3b5c1108ea11c8e0f746ed8d3b1a2a1c641a384db0d862e84398849f0249070611b823905ea00a40fb832b01ca0af412940e5857a2f9c2fd84f70c3607042f080e5063e2f1c5cf826d140e1064213840f141e25340d68a0a863f0e945f041c18bf61dd45118ba9065e2e7a014c39705ea08e411b8be703ee0c7c195877500522eac29c83f703810cae11b822f1769070668a8cf703810c7e11781f7047208dc5f382f50a822ed4014c39700fa17ec24685590eea15cc18c875b0ebe136c33087090e923454229850307ba3a845d283ed07f20e0c1c28ba900360cbc0148b9f05760bdc34c82eb1cee2e8218cc48d0d7e15ca183c29f0f1d0bee398849309a90bd611b8bba85a715cc6dc876082ff05fc39285dd02bd04064c4845f13c9036606c8100850b034c2ac8eca831b034c2ac835a821f036c19b8e9520523a2c1f7810f031a119c1b6814b0a5220e41a8410f821e1ea416940db88ca183c22340d981b6036474a41c988360a1201bc037039101a6083806881770a8405d42db890e0caa169c337013d0a160d18df284a70e5c08482319cae0fb423f808107263bec3d041cf85e6122c0e741d9866607c20e7cd4900121c720e5c07d1ffe00d424287e4812b072c199809483130d1c73d401789d20fb475b8fb5002e1ecc308854f1ca5051616e81f280c3018422a40639ed613444648e82806b018c72e8033006a1f9208ac4e111c9022e0fb82370462022c08a829108f2062c41d408b846208dc16d823d099e07dc0fe8d751aaa1a8c7f5837d05560a4414981890c5e18cc0458415028a0b4c1b98fc31d21051635881d9039e095c0a28253042a24220e7c1cf050206f20ecc01505ea0a1419a81d885eb073c0de834120910b7e0bb8884822b0a4c15582310c6204520f8c02103e10b6e11b8e3685af01f416c42d39032313c62485f918990b0623c80391c0e144215cc15b074e)) (q (ReplayFast.packedGroup 6 0x16a42de8f8b0acd029603e859d012e000415d8b09018e08e458c8003004e01442ac8759162608dc1f681b1014a033c04f40978b3a08e412782370006014400080c7012e2ce415d8559091a17ec089802707561d640e085e30eea01cc1428295029e055457a8abf0eb61d8c35b87090dce3c347a3826b04de2bbc03e809f1c0e0314065812515e23a8472386910e41049603e814d1cae1e8c2ca8f24822717ec2ac80d315da1dd4136818d072e0ea456c8ebf030a2c6c59083ed1586053c0528440812f031c00082bb00060144069859d001e08bc11c82370226186c092848d0bf604f42f18137164205e404b413d83ee2b52092cb25167e050c24782b88227167411c8b39018e000415d80510b3a000c2ac848d0bf6044c3ad857307562c7a089c0c700020aec028859d001e000c38481f702262b0c68e813d1639044e2fd855907560a54014875f0e923a7c5638eb9041a0f743128ac8818f000415d80510b3a003c001823916822c5c591812515ee031c2f186dd0bfa1a043438b3d0e121b9423481f702263ae410683dd0c4a2cba092c239001e16745a0800300020aec59183ab0922014458b823704da02b47868ad10d7a1adc6b0875b0dba39140a785a9031a2cac03e80e3813e381c26c803e818f055c0fb8ad08003003c2ce8b370b3a2c4417580510b3a003c0018239046e031c0718559091a17ec0e0812500022b0c0ab807303a20ea45768b21027b08340898071163500062fd848d0ab20bac15e8ee7072e186c56a81790eea15cc039813312ce1d6c55f8acd00020ca43308ac705fa0bdc6818acf1cea2b12092c00305d6038c02885590bf60704063859d024a056c0fb813d057a3b9c1cb877515e904f609e8b208383009c1d58036827b07dc5768775031a0e5c1188b1a824b038c2fd82eb00a2167400185e5024a07dc576826d030904de028859d00062c841d4877503ee2bb2092c0e30bf612340288559057a0e5c2b987650db20a1a071c59d04722ce2063c0510b3a000c11c8b39165a0e8c68e8775159607dc57940738046055c09940518b3a08bc57f822f0472311409e80c7001e01cc17582bb024a17ec09b80510942129426b84d505c6099c703889b00a621ba028c22f0472311409e85fb018e013c028800f00e60bac15d813701c6129425040e389ae0b8c13388fc818f01cc07182fd018e08bc61841a9805e127c0ea8ec681c7031c11782bb1861031e1178c2f000608bc11c8c450756007c09e848d056e1b7c38481a903c61b8c3a486e50ea2198403985fb0aea00dc2d4847308e207041668c35018e2d7c33b8e9f01c614e46198c392026395a063c333018d0706001822f0472311409e85fb0aea16a403981b5894a1a820d4c44d045e08e462280030756007c09e8073096a093c09285fb0aea00dc2c684730aaa2a0433b853d0a861ce209ec22f001e310a039c22f001e310c117859d15fe06a415d82f700e63b9c1178125188230f41178239188a17ec24680030546155c68e8c37027a2d8c24c8d8103ee303a0d4c22f188208bc2ce81a915fd06c60b7807d07da395c118808108fe0eb20d4c22f18620bcc1178239188a000c1d5801f091a0adc3708665024a17ec169819388e239c2039c22f00e630ba092c22f185d01ce1178003001e167411c8c451882049403982bb05ee2bfc09ec2bb05d608bc11c8c45001e310c61b82cb09322d8c0fb8c0f0a8239c427087471fd101ce09e8c3109120bcc6218073187d04f609e8afa824b08bc61f822f04723114244800f0c3616740018237075217f40ad8a2312ce05e41e382bb05ee07dc1758c4315fe30dc60784990a82349c3a38e7080e70cbc03940a59a7601f41ac809e80e70eac73586e50ea21b8c3a480c68057179479d819b0d6e3c3409a8f090ab2034c0dc83ab004e0a74052827709c21cc40158125092a0942015c02b00e6197a052c58f0516041406981b9004e0a7436686cf0d961b0c3b581870c5a3b747a580a5092a14ec26e82050a4506160e68f0c82f71adc786407189be01c46978dff1ed901d613680750239021e1d58086827304e40ad8157171d04e65b781591909025e1d481390bf204cc4ac8b5d15f6025c02889388277075c63e41398046007c0138ac2812b123c04a4101820204e410888a708be227209cc8b308be2352080c36b041e085408041258f821dc47a54103891a124463740e5955e159c64040cd95ca168c1d38cce818f17ec2468784815b055c01180d30ab209b46a780f2810f124406985591d4901266188c991916063460e404596322c242f28af8801f003c11b81fd0086381c08387ed1e2e033415d82bd030a021c6a9817b09060114599400f801e001201bc27f0561003e024800f096a000c00f8047046e07f405687ed1e2e0af415d818505ee021c12c81b11aa605ec11980370bb6120c068804503c230147c880c7076e32d2024c047046e07f40fc80ad0fda3c5c15e82bb030a021c6a9817b09060114612400f801e000c00f822f03fa07e467b8b5b1822306c0ab80c301a6397c07986850cf20aec048803900d601c410b8c22801f000c0fe804919ee003c1178239188211cc00f855904da2e546b7815700de030c174400f801e012667b8c7c801f08bc0078cf71881003e00180d304da088c35e86b90d56003c0fe80e4806f394c70380ac801f) (q (ReplayFast.packedGroup 6 0x14401580290006000400f80d30b3a003c11b8f0d0d7a1adc6b0875b01e6053c66884891c8a16a4614818d197200fc7ff406b800e00ac028859d001e000c11c823705aa00241d5807100d601d478686bd0d6e35843ad86dd1c8a053c2d4803f013d01d60038051005615640148001001e000c13681f7185a0bcc03682810bc901c60158003075600a4000801f00a2034c0dc800f00e201cc01680750d6e3c24786824104da07dc6108ce717e101d61d5801f0d021b7c078804b04b901ce14e80d30372197c33386810eb61aec0434071853a00bc1778a1e8013003c64b4007801e01c4001859d00a20004014802b001208e416a8c97000e055c06983ab016a0aa40568b2705e61eec72c8c2c800f156400f80d317262ddc1d582f3000e02d415b806d02aa1b7c2fb8a2b02f501c6007823900120b54028802b0ab200a42ce8003046e17ec02a87f503822dca02ac5fb02ae01cc0e880550bc603340848c8b041a3072036c2f3038101561968070808b1d147f44009800601440158009091a0af41cb8001005217ec2ac85730ebe1d243ae866500e60aec1758b870a8239c42378fe880130aec175802b0052000c000801f001e011477380551712330c0ab8d130d0a1a0c33c866f01860784048800900ad01560078cd0808b0af41cb802b0052000c000801f00a2003c09c8ccd0bfa04cc2448cd0806f02ac44b402b847200ac64c8cf7047200ac64c82bd072e0aec17580370002000c02880d30372334c02282f71961011624c802f053e007c48d8d7b1ce22e2c05f873d0e86197c6b0806b017900de007823919a900ae007823919aa0ab4000859d047200ac17581eb1f52129413284d68057093c11b82390006014400080290056123c00f80d3006e02d415b81570dbe2e2c35486b703ee30ac13684e1008900de01b824f046e08e40018051000200a401582ad01a606e4066810901d601b436f86e900aa19fc61581f7041a2e2c70e8cba80db123c156873f048e0ccc0368cba806f093c11b82390006014400080290056123c156801f01a636740668109006e32ec1068c2b00aa1a04076815700db094c406405589c209b435486b7008b079c10f8201048235e408a8c0a806f000c02880d3091e367411b8239000200a400f82470dbe1ba4354868b00ea03b4615815703ee2032015c2ad00564084066803719760c940f84037855a04241068c2b04a602545c5402b891e007c06980b5056e055c36f86e119a62e2c35b866503ee30ac1368193044500a611c8c8100aa01140018051000200ac007810318d6156400f80d307560ccc3b3802901520aa436f86e50bea1adc3a88f091e1a391401b829d05e6012c7a589ff0ed101560078c7e808b003c63f8cf7057600ac00082f718fa246c639402b801e31fc0008051000601140368cf700aa03ac04b8a8f005631aa04bc239045e000c007859d00a215640368cf70002015402280eb012e053c05d81f7018e123400f80d303720bac02580a509b2124c70380a6818f16a43e380e4817729b45b38b6905de00aa053c1f7013e01ac03e86a7017634aa052c06d0006000402a804501d6025c67b814f091a014426b84d50b52381c7228b6b018e1d6a04bccf70006000400f8237094a0be45b58c6b09aa14e47038e93014a31da02ac06d19ee01140a7848d00a2000c000801f01a608e411b80cf01c606d435b8f09048233dc00f80d30372029c02a809681c7034c2d48e0b053603c202ac01f00aa19c47058e64819f1a0470580f0818f007c06981b90d6e1fa404b40a796ce1e245b44055817e381c66484d910860bac02a4097813e396c035807d0aba02ec421865e80db025c5b581f7182e0aec17b82eb091a01442ac800300021674007822f047201b43bc875d0cca31f463980891d1901b627081e505760bdc15e839705d601b409d848d0ab206e40638732812f08e411b8e0b00a2000c000859d18d63e2c01bca8f005712342ac801f006e09742b385f50be21b7c01586e080db0a7c1518c751dce31c2022c04503ca1384036800f045e08e411b80a719ee025a053c0450006000400f805101a6029c15d82bd05ee0e5c0798681019e0a7c63940cf89c212342ac81b90e62031e639849918f9029e02284e100da31aa052c07d068e027c0a581ad0639025e7058aae80db12340288559000600040dc829d07561b742f286811ac20bac17987310ec6124c72285a909ae31f2022cc1703ee2daa000c00300a216740078239049e000415d80c7012e2c6452f8a5d02062c2402281e500da07dc560406d8756009c14e855901a60ccc014876701520aa42fa85f10dbe1b940cd81510d6e1d447848f0d1c8a04146f7858f0d9a1b3c36586c3030e18b4122806d09ba06fa022c59d00020aec04b8b09018e08e458c8003004e01442ac875907560a74007810314ba297c06981b9049e2bac270804508d202a415486df0dca1b8c0cd86a90d6e1cc43a887491e123c342b98e45020a09cc13885f5014a058c4ff8d2703d2029c1908250814b164434b86930d861cdc24e8244808b031c04b859d15d6138400082bb161208e458c8003004e01442ac87591626003c081822f046e0ccc1928ac1161a3c4403e8919014a2c3c06780e316322c241d5829d0ab206e40a7816f02d2011436e86810e121cc4723849307920b0c1738b0a819f) (ReplayFast.packedGroup 6 0x2a8401383ab0171004606480351ffe072c008834b029502f602d80c9156a02f41cf83ab154e29cc0948fc2817b0014559805b01922ad40618a73004e0dd405c8aa7017a2a82061c0c9011502f60d88ffe817301d437b8f4680b729bc031805b016f0ccc022405b952a016c15d409b889e1124050837f147500c6227844d0061016e002805b1565018e0028ab280b7016c17b82fd05fe2a7405b8ab080b72a5402d82f9153a0bac012809b0dbe198402d8301012e299202dcab105d62a54012805b00c502de48d8a6480c72a74057809a80b7016c1758ab509220e2c0318005156a113c2258d6715662a841f68333068e2862031cab509220e2c0128005089e112c15886e515662a8438f8333085a0d1c55683ed1431016e1758ab5004a0dd4553401794fa0c54549400583fa001400b84e919ea0aec734803906ae0d7c79580a104f20f6200bc005156a07f400b82bb0009005e734844f0896112401c835705ee0d7c7958f17148202846ca8827072a3f6c1c385351476400452140059fea018c022832715420014543805b156213a455a801700c6016c00281df0b5e02dc54e83470636172c2278449147a3b045214063956a005c0028a8500b62a642d781df089611242e589d913a63b044e4405b83fa005c05c854d1fea016c022806301622a5202dc0bd0a9a001402d8510817b07f400b80b90a9a165205dc327154102e6227844b089200e402f835705f20d7c79580a114761cbc52040b785da02e416340b186622ab2028c45500c20fcc2f383ef0962014200bc1fd156a2a546b38a6f073e0e5c02283271542005c55340af9a620b1a056c2ed058d02ae1bb80d51d9d02a61928044814b0c94052830c814f1c341bb40a599f2131204dc48f1d51025e227844d005e0bbc1644075864a0c3202ec3570071014608c80ae80670c041b6402980ba03dc3e74011812e00cc008805d066e00e40958028806700045ab40118002069c23180330022025c0d38051025e042c6cc801a8023004408681670f9d00ce0008033002201d2019c097034e0cdc0b5800100660144097879502162d4a028c12700a100ce0d38195006602dc1aa409781f6402c0868d69034e026c0b9409584ca3faa049c24f1ae902467b18044810f191466d407f9c3e0dfc1ff407581f61f3a00fc21d0ad603a400f40738b56024a038c423033e1b1434a890680db09ec729406b83363d3a02ac21d0ad6007a028c1a70fa5011680f8044809700046ba4045800201540228b71007101160358d550002012402281ff03ca07bc0f68b7105263fac3f98d750c62207c0dd804b00a2070c113406b800201140fb82aa80ab3554029c00100922dc41b6404b8092012c02982150982217c3b988be80a723044888a2f009a1a3a028c9fd042a22c2025c6a30096013e0008fea809726ec02280b1008a230c10a8a351aaa37846fc8a3112ca281451c88351066147a022c045009300047d84045807e011446084ef1371011601f8045114208544c24045807e084c108888a80171b14393876b0a361cac39184230892192412a86c70b1e04145068f4b1c7e33cc0058121093612f42e9846c807f00045b8402b868e0b82014c337034e2d5c045812701ee01fc0ff400f8a9a184c007401f800208fa007cafd20323ebc126400d811e1084103845c80170a3446d40098b1e38ea003c0c303aa06a4336822c80070f541014001800e33dc000800b001100060058007005600a40018001003e01442ce800f04720ab424883ab008a00fc703800d0bc60a140ad815502a6013c029804b111e222c44d80730c3610dc1f881991082224c44a88990ba20c2c32583ea801b003c2ce800700160ab400180510002007c014802b008a00fc29c83ab01a6003435e86b91ac21acc078804f00a6086a006c029005617dc2f9800f0b3a001c00582ad00060144000801f008a00fc29c82ef05d60eac248829d096a156406981b9049e3c24786826d050203cc15486850d0e358435987631c8a16a46d484d70926129423b8c21153e2ffc0fb800d00e62dec28e808d043101161d584911d4d00fe17584d5094a3cfa005c00700a200ac2ac80290372000c24685fb008a14e401f875b0ec61b9c02a800b053a070423482eb09f20bea005c00300a200a4005802a807f0144014802b091a17ec2ac8573072e0af4015800307560144014800b800e011429c800b007d00361458f1e801717ec246855904da1384786800b0d721d6c355856f023a16a400684d3092611b2022c02b0052014402484e100160112024c00300a20004015848d005217ec2ac801f00aa01241d581c1052a0a1402780530eca1ad410d405599ee001a024c00300a200ac014803f847208dc60e81f7091a01545b9400780d6000c000802b00a21564014803f0bf601c4036801f00ea001c1178239046e324c04381f704a60122043c77503ee3072038c06b005200ac01f85fb000e01442ac859d000601c41d581c10eea07dc3fb40758bf612341d4815b026501c6014802b007e014400180711e1a1ae436a85fb050501c603580070052014413681f7183d01ae014802b007e001c02885590002003c117823905760af40fb8397027617ec24682bd072e15cc3ae866505d61504738846f063100fe003802900a2003c0fb803f04da30a201fc06b057a0e5c11c800703ee)))) (q (q (ReplayFast.packedGroup 6 0x5e00b8ab28087005c5598031057e0094002844f0896112401c809d0132017419b835f0142290448b837f0cba16840be4031802e006455581fd0049005e00c8aa7000a1584021810709ee0afc0128301002e00c474a8fff0b9e39746bf83b11c0500c60838005060200c40328e8a80630c040838025006201dc03c87df1e3500c600282bf0cba09f46e685991d31005e02183010456041c00283af011600141d78397004a00d4225844914f22a5c01886f10dde1c7c37c8017013e053c21785ff1515010e01a806d152a123c02d8397008600640028075019a0adc36f8661012e298c1d78a6680eb00141dd83b5155101b601a8a9514ca010c020848f012e198436f873f065e00645538063804a2ab41188aa080c300d454a405181be148404f4043806a2a541778a648083113c226848f064a01d418786eb05921b7c79c4035800a006415e83b3154d0066002836f0032395455683bd057629cc73482eb073a018c5324019952a00940028035072e0e841cc8a73155a05c411a80d915060cdc54787e706e601ec550801914fd00d601a8377018e00145398235150500d638586ed012e00c40568a6514f62ac4180822a804b29bc05380c900822a740128a7307420ddc057870b0e1a2ac437686e5012e00c43b38a6514f62acc18080e2804b00140738035004a119c0218aa6808300140738035004a119c0218aa7004a039c1a380350c421194233808500820b9411483cf00720bac06480a714de29cc55983331fe5010e1f68081025900d60648a7314de029c05b8ab3155a009400280e709d204246de8035014e29bc225844d066205644ad895f00fe257201ac0a7006a0e9c5564035819229ca012c0a7089611240128043142a04542258449004a29242258449004a010c50a80a714de28a4198806100a200d2021c44b0892010c0128975089e2904537835701d228a2030c44b0892113c0128a41068e1134527804314de00141758aad075e07cc07680bd017501460128043000a112c2248a291da2043201ac0bb004b011401280610086029c537844d08920ccc04780351c0e01b402888cc806b29bc01280a70666018401a814b011a2acc0678004811b29bc0538327019229c40ab8a8c806b29bc053833300c20014089831701ed00960308043014e29bc002862b089e1134224896112e625a4199802510f6381c19b835712f2239c4a982af12da0ebc70889490eaa25ec0f98921028a0d1c3d6402594de029c224804312c20ccc22789690fb211344b9806101920094156829d017e023404d836d02160bac01c82d107da29dc5558a9f153602ac01a802f15760c04535409b94de029c19980430892113c4b4844d12e60184028cab30a52153c2a6850b00a1018602180a714de112403080e5013602c44b040e594de381c0538449016222fa04dca6f011e0112036c44f089225a450d808f118d018602180a7000a1134224806d066e026c1ab80f312c225cc4a9810d01e20abc18b834901ca25b4084851107360182079c0f3008a029c53783311521026e02180c9014e29bc227844912d2286c48b809b066203ac53a406d8206010c224836d007203c40368960820729bc05b80a681e70324537815702ba29d204dc0c9014e0ab4227844901360f0451d406d819229bc53b81591571010e064817900da03cc02e800501e6184c03680a714de112c2248043145210fc19383af0206394c55041038892112c2268a4f000a0c24285860505ba0982021c00501e601b406480a70872040c02186131d6a0db2021c6131c0e153c294854d109a010c23540f3808a029c0798a6e8177029c537844b089203cc514406d8192029c1568a6f089e112c2248a410176286c0a5833302320fb421c843b147601b454d8a768233052c22784491436112c5208141019203c40ba827b06d102ee224844f014e29bc05d8a1a822b0abc5144113814e02ec537410d814e29bc19383311545042e0538a6f064e0ccc01c8aa481cf029c53780bb008901fe073863100fd0426306854f0a21040e2268449142611342248a27055e291a07bcafd156503ce1998ab281e3029c537833306622ae2076c44b089228a45298975011e234c70384bf14a103a604788d2814f2a547fe80a681cb13a405e8e530b7e132430387a481c7129c67d407f8c5e01fa06bc5510f361e9426b40a7952a032405340d586a610d418e40a7800a39a415d82f705fa0af41cb83b3014e296c5308a631fee032a053ca73153a018e03186f1014e2a9a067c27b1b49032e163806314d1032611e8004818f156c06b8310817b13a40b688f4815f0bb401ac0af1dc9001601a80bd018e00d467a8a9d09320014559844f1d5e0bc4330873d1ce1031e7348a64817b00d467b8ab080c7113c2268fec806b00d454a806301172ab402dc32f008900d601a8a94802f01f403d8016806b016c55a803514ca00840458a73018e02f41ba825d154e1b7c1f686611a76025c1a38a9c817b0bac17782f3153a02f4558408b94ca00840028ab3156a022c17582ef05e62a7455884a5019e2a9c1cf80b915420dcc1a380cb0191033e2528fc3028e3f7419b8fe106da119c098408b956a0dd45538fc3066e022a066c021004e296a064c0850f2502f61a38149010a052c2338040806b016c06480bd05d600d40948011018f001455a8ab314e6) (ReplayFast.packedGroup 6 0x1ff43fd8bbb1ff23de46aa89d70392147c39289a30bba05844e880dd0bd500864ef8653012a0074149824f13be373449a8019138e35544eb841d203e23e40758121020a09644ca40198042093c00c8e3711f1008600c88f9035e35544eb804f13be008436287270ed61b0c351801d007e225c3fe87fb0a3e03f413189a306f208944e689951ab201546f640199aaa275c02789df00421b14393876b0d1a1a8c00e8647007e225c3fe87fb0a3e268c11289950b1e1b1c12a8019003e16ca010c9350d4600746aa89d7009e277c10488f901fe26e40c787270d861dac010825f132900862c7824304aa015471d401984aa01aa009c19d011e004a007c0211b9a003c79e8026801f10140d98021080a003c00c4021804235540604021805a008479e884f084e00a44e2402d80423cf449940218bda00a442840078002001a00ec01d1aaa276200ec04b126e00744f0802f134a00b44ee85d70502067c010402d809624dc01789a5026a00744f082810c8e381c0168898805f00046f0802f16e22262017c98b04263ec44ee401d803a00bc6a9828e805f26ec0258937005e272420e89a5026a00744ee819f08c21c942ee8d530852057c78188fa805f26944dd801d13ba354c44c804b126e084c210898b0e361c8c7f5871504b200a44e98ddb1bd20c144e184ab1c2d0076821801c805b374c4dd401d8a1e012c22c801d05663ec412788fb1c0e226449b819f08ba00b4393868d005e15e412c8587132e03d470089ac805f0cf42be85b4805b23ec0258937139203ac7ae904f132d00767d8824f11f6143c703804b126e067c2ef8619086e26ec4e48429003900a62ef84370de900864dd841f1f31007620e8f1502fe1172009c4fb010d00467af84fb0c4d001e0e181c480073ec40018b07020e01140018b07000e39a46284007800e0ab40088c6103fa101c2338465053100461568003160e13dc192832f1ec6315c62e807d1ffe0354008400780062c1c0198e6909c60db41b48c5f18a23e84018848b18c201147b18325065e315c62e834b00fa3ffc1b9816902de1f940a7802917721e7c24081110236038406890150169000e003802f0026318400180a918a1004e0fe80068007000c67b8c5e800f000c62f8cf70006317c00e8c610a9a2d9462881f9004a304c3c38bf3000e314c02284a518a22d9420383270026315a00ec00318be33dc27b8090800712d40108f95096a00e400e802118c2011c0f08037104200d401c802118c200b45f984b5008e314418181f1064a0cbc2638c5718ba01f472c890d07da000a01cc0390d3e00840f88c608073008463082bb18a23d8c192802f98ae01f41534021805a2fcc25a80470072314401082f3006207e40fe8c1316ca20840f081b700de073c193840718ae243c629802f08660f3448a83c901a20dc41cb806718b500e625a8031057500b624d802d03b606ec25a8047007200f46308f95090e39c41f18743071219cc0fb8b651042015a01ec1bb096a011c01882bb03f207f4628838910422b7a01cc2f105e6314c67a8c50806b317c15d8cf505d6314c0fb8c1309c2121c62385411f261d043a48fe909fe318c2ff8e5518b900c601c801d803a017c04e8c5f160e0cdc70380bf004a0d7c1ab80c518c215040f08045126a23e44eb89c10336108422e8c5d0e461c040188cf50772314c3f18bb880632c1c62f81e10a820c0c62882bf064a379462b89891e223964105401d80be317c5838b65003a314401281d918c100765b28c5f00be2c1c00e80bf004a0bdc6308d7b18a500ae218807e80330a5c4da801913a9009e81f89db084a2712012c03f0071006e12c8fea8033107c4e74013805605241a38013022e052c0428467010500160028e3e802f001439b400f82821e0a002c0a70036005c25282f9001e2acc002803509ad00160078ab300622ab400b801b000a0064012839707760ebc539803d004e0d1c05c8aa0804b005c00d80190082009401ec01700360be425287cb030100960208031155a001400d85bf007a1e6c30485bb001e2acc0128017094a0d1c55083250bce06442228171035501060188aad000a006c2df803d0f3618240078ab3002e113c22588f100c60fbc233832512260d3c50c403d80622ab400b801b05f20014777834d007a052c0c08f4108ce15841d787bf0c79003e0188aad0036003c0024031802e00c40224035803600142df801705f214e42a580d701f2187427880a5154100c60128323065e2a840c48ab2802f005c54e401b814e00c4000800515622a3c54380c914e6006c01a8aa7155a0a4c6ba83af01b500d6179848b023e0e9c0ad80ee80632ac40128017153a299416b8aa1006207f455940318a82029200dc3a11fe21d8200cc4a51d2d005e00c8aa70036005c0188035057e2c9c06586f30cea29945588a7300b20004543401b802e00d415f8031000a15841818025076a0e440208f9f0476059402184810b8e006a021cdf10049006e06f805100363ec40c14041857e00142b083b50722380c31b83371c86005c01a80310606009407d823b1ffe043c6b18400806300c401280c314e500c60308017003200945538ab105da02b405786ef072e0e9c37c806300820c5455981fb14fd005e00280310ac2010c00b854d0c02016c23c84a31d060424303863e80b71804268824d08f9)) (q (ReplayFast.packedGroup 5 0x177439186c9084600ec1008de100da01c43eb878b01663c140f486af0036008c0698688803700c401e801b006f1a8c02340338a360162018c0311b9a018a018c0931fc6011c022802f1aaa015c02e84c10021009601281fe8033012400c402f809201fa012cd55009207dc0128032805b0c0401740259aca002a00dc281005900360ce800c802b0094029400b8002006c005820f04263ec400c400b80361a8c00a8039003a01ec6aa8fb11aea38dc1488037012a006480980770132062c0058031013d00e600d82110d463ec471b808700fe095c00140158d46005400e8fb10115005601f85ef0036005403d8049003235541498d751c6e0a4404a86310c5e01dc04c818b07f6002c391809f0d920b3c125809b0122087436d4015807e190c00d82111aaa3ec46ba8e3700c2010401d801500fe0fec04487270502048c03a8225007100fe01b8fb11fd6023201bcfeb0085006e02480791aaa006c1b5806680373554351808700f2407c01b8215120a00fc03c801b203e005401b8079042a24140268b1104b208946ba89e905020b1201bd01f0d46021c03c803700b201ac034825f00f21a8c0438037203e0164035806900b6006e00d808c80d713043b781d51419016e035901f00b2068c351808700f2095c01b84c10c960fec21187270e46027409186c90c461634034805b04b2089468d807d043a04d4140827480f335544c380790d460074024901f01323cd439186c9001205dc12c801b044a0a4c6ba8291012e026c31889230316175c09a82811c2609d2004cf350e4e1dac361864b04aa04141218009003e0a9201fc03f0201027e01f82de813b00fc0cb409b807e06f204cc03f07c9025e01f8414812b00fc8244091807e212201dc03f0075023601f87ea811700fc3c64087807e1ac2042c03f1db1020e01f809e810300fc431407f807e21aa03ec03f113d01ee01f879880f300fc4414077807e21c203ac03f117501be01f888680db00fc42e406b807e21ca034c03f1139019e01f88a680cb00fc4304063807e21ba030c03f11a9017e01f889480bb00fc42b405b807e229202cc03f10b1015e01f886880ab00fc4324051807e216a023c03f10d9010e01f889a808300fc43e403d807e215201cc03f116500de01f88a8806b00fc4334033807e0da2018ccc90b3d00be80f8068805b175c30140298002355c0a5402783ba195a010c0011f62332200cc027126a008401f8897203e23e40d08019138e3f8c00e8029132a09545f78d5513ad00a6013825f1269009e010901f11f200644e380270502268c112899504921a8c00e4027804200644e3901f11f203ac0a7803f112e) (q (ReplayFast.packedGroup 4 0x1a8c0118017003a006c009800d1aaa021400c801f012600241df898f13221c8c00784fb002214fc00240239aaa003402589328027013c009400d809e0034009cd5513b6005400b800b0d460094000801d0fe600240038998801b011400c84fb1aaa008c0058013011e003c0a780151bc226843628725001a1bec156833b004a0c140f780830145008e00c84fb00be1f5c00d806e803f24cc0048924802f00646aa88f7002e002c02588df1bc223bc00f804f11f9006e6f0800a800b191c2eb80730009005e0d281a3004600bc0228d5500ae00c401e80150052006c2f784fb08861f5c55b806d1bc200cc00b4029803600d4018803d081a355402b4017803600d42ea8031005e193401e8ee907d21c8c1b78017006e163c2c680511a22015200fc6c50e4a1d4c2ee87230d92108c2eb82811e0a02cc00f8d6c8037006c02c802f0422017200dc01b0047013c031401b8076006c018803d008a10ac01784fb0c8a338c0f28d650051006e017804509f6006c02b8031007a008c01583530102019428c8eff00da0a0414486a30efe011c3ab813f09820172011c0450036015c0118431007200ee77f806c8073020402a8031007a00bc322828105121df43bb876b0d46011c2c6856d000a14fc2d84023803606cc02b401b806200f436287250ea6) (ReplayFast.packedGroup 1 0x3005a407c002800300021a8c01081d28007000480f80050b3a009c00140059aaa001400a800b004a096400387f2800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20138 : (runProg 6 (evenMask 217) (s20138,get4 s20138 0) p20138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6429 := (m.poolC false [24, 43] [30] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h82 h86 h88 h90 h96 h102 h104 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u94 := (R u96 (R u90 (R u86 Z1537 86) 90) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s20138 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4248 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1129,Z5635,Z1129,Z1129⟩,⟨Z2345,(R (R Z7372 u44 44) u108 108),Z2345,Z2345⟩,Z3198⟩,⟨⟨(R u65 Z233 65),Z4767,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1510,(R (R Z6429 u44 44) u108 108),Z1510,Z1510⟩,⟨(R u113 Z2535 113),(R (R (R Z7726 u44 44) u94 94) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3412⟩,⟨⟨(R Z507 u66 66),Z4959,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u104 Z1863 104),Z6814,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R Z2776 u22 22),Z3680⟩,⟨⟨(R u15 Z734 15),(R Z5209 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2112,Z7014,Z2112,Z2112⟩,(R u90 Z3001 90),Z3878⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4564,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1259 u26 26),(R Z5799 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2363,Z7459,Z2363,Z2363⟩,(R u63 Z3235 63)⟩,⟨⟨Z300,(R Z4804 u102 102),Z300,Z300⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6611 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),Z7766,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3467⟩,⟨⟨(R Z588 u44 44),Z5041,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1922 u102 102),Z6844,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u63 Z2826 63),Z3756⟩,⟨⟨(R u15 Z763 15),(R Z5254 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2145,Z7073,Z2145,Z2145⟩,(R u127 Z3061 127),Z4004⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4668,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1341,Z5828,Z1341,Z1341⟩,⟨(R Z2396 u102 102),(R (R Z7624 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3264⟩,⟨⟨(R u24 Z356 24),(R Z4873 u102 102),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1770,(R Z6720 u94 94),Z1770,Z1770⟩,⟨Z2665,(R (R Z7834 u44 44) u108 108),Z2665,Z2665⟩,Z3572⟩,⟨⟨(R u79 Z648 79),Z5095,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1990,Z6883,Z1990,Z1990⟩,(R u24 Z2872 24),Z3795⟩,⟨⟨Z940,(R Z5289 u84 84),Z940,Z940⟩,⟨(R Z2184 u108 108),Z7129,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3112,Z4093⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4743,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R u96 Z1427 96),Z5995,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2478 u40 40),(R (R Z7680 u44 44) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3318⟩,⟨⟨(R u65 Z447 65),Z4906,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1812,Z6764,Z1812,Z1812⟩,(R u49 Z2707 49),Z3633⟩,⟨⟨Z694,(R Z5161 u102 102),Z694,Z694⟩,⟨(R u104 Z2075 104),Z6965,(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u113 Z2946 113),Z3847⟩,⟨⟨(R u24 Z989 24),(R Z5312 u84 84),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2303,(R (R Z7163 u44 44) u108 108),Z2303,Z2303⟩,(R u127 Z3154 127),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4360,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5683,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2350,(R (R Z7390 u44 44) u108 108),Z2350,Z2350⟩,Z3209⟩,⟨⟨Z244,(R Z4774 u84 84),Z244,Z244⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6477,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R (R Z7736 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3418⟩,⟨⟨(R u15 Z531 15),Z4988,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1879,(R Z6829 u94 94),Z1879,Z1879⟩,Z2781,Z3697⟩,⟨⟨(R u79 Z742 79),(R Z5219 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2125,(R (R Z7029 u44 44) u108 108),Z2125,Z2125⟩,(R Z3012 u114 114),Z3882⟩⟩,⟨⟨⟨Z88,Z4588,Z88,Z88⟩,⟨(R u90 Z1267 90),(R Z5807 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2367,(R (R Z7481 u44 44) u108 108),Z2367,Z2367⟩,(R u63 Z3242 63)⟩,⟨⟨(R u15 Z318 15),Z4810,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6659,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),(R (R Z7782 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3517⟩,⟨⟨Z602,(R (R Z5064 u84 84) u102 102),Z602,Z602⟩,⟨Z1932,(R (R Z6858 u44 44) u108 108),Z1932,Z1932⟩,(R u127 Z2840 127),Z3761⟩,⟨⟨(R u79 Z786 79),(R Z5270 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2155,Z7078,Z2155,Z2155⟩,Z3071,Z4024⟩⟩,⟨⟨⟨Z146,Z4712,Z146,Z146⟩,⟨(R Z1389 u95 95),Z5843,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7639 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u104 Z392 104),Z4886,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1787,Z6725,Z1787,Z1787⟩,⟨Z2671,Z7839,Z2671,Z2671⟩,Z3589⟩,⟨⟨(R u79 Z659 79),Z5123,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z2006 104),Z6892,(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u104 Z2888 104),Z3813⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5296 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2189,Z7134,Z2189,Z2189⟩,(R Z3120 u108 108),Z4108⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),Z4747,(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,⟨(R u96 Z1439 96),Z6019,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2503 u108 108),Z7687,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3324⟩,⟨⟨Z459,Z4919,Z459,Z459⟩,⟨Z1817,Z6778,Z1817,Z1817⟩,(R u113 Z2732 113),Z3641⟩,⟨⟨Z706,Z5168,Z706,Z706⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6983 u94 94),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,Z2961,Z3858⟩,⟨⟨(R Z1046 u22 22),Z5451,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2318,Z7167,Z2318,Z2318⟩,(R u127 Z3165 127),(R Z4216 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4468,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1189 24),(R Z5758 u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2355,Z7420,Z2355,Z2355⟩,Z3217⟩,⟨⟨(R Z268 u22 22),(R Z4778 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R Z6519 u94 94),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2549 49),Z7758,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3439⟩,⟨⟨(R u79 Z550 79),(R Z5026 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1894,(R (R (R Z6834 u44 44) u94 94) u108 108),Z1894,Z1894⟩,(R (R Z2800 u102 102) u114 114),Z3719⟩,⟨⟨(R u79 Z747 79),(R (R Z5238 u84 84) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2133,Z7033,Z2133,Z2133⟩,(R u63 Z3036 63),(R Z3938 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4608 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5812 u102 102),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2375,(R (R Z7592 u44 44) u108 108),Z2375,Z2375⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z334 79),(R Z4829 u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1733,(R (R Z6679 u44 44) u108 108),Z1733,Z1733⟩,⟨(R u113 Z2636 113),(R (R Z7790 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3525⟩,⟨⟨(R Z616 u108 108),(R Z5068 u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1942,Z6873,Z1942,Z1942⟩,(R u127 Z2849 127),Z3765⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5278 u84 84) u102 102),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2169,Z7099,Z2169,Z2169⟩,(R Z3092 u44 44),Z4040⟩⟩,⟨⟨⟨Z160,Z4728,Z160,Z160⟩,⟨Z1402,Z5863,Z1402,Z1402⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7647 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3292 127)⟩,⟨⟨Z406,Z4892,Z406,Z406⟩,⟨Z1796,Z6729,Z1796,Z1796⟩,⟨(R Z2694 u114 114),(R (R Z7846 u44 44) u108 108),(R Z2694 u114 114),(R Z2694 u114 114)⟩,Z3596⟩,⟨⟨Z676,Z5151,Z676,Z676⟩,⟨Z2029,Z6898,Z2029,Z2029⟩,(R u104 Z2902 104),Z3820⟩,⟨⟨(R Z969 u81 81),(R Z5304 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2230,(R (R Z7140 u44 44) u108 108),Z2230,Z2230⟩,Z3124,Z4132⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4751 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1464,Z6139,Z1464,Z1464⟩,⟨(R u49 Z2515 49),(R Z7699 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3355⟩,⟨⟨(R Z483 u26 26),(R Z4927 u84 84),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1828,Z6787,Z1828,Z1828⟩,(R u113 Z2743 113),Z3647⟩,⟨⟨Z715,Z5177,Z715,Z715⟩,⟨Z2087,Z6993,Z2087,Z2087⟩,(R Z2989 u26 26),Z3864⟩,⟨⟨(R u86 Z1053 86),(R Z5478 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2328,Z7305,Z2328,Z2328⟩,Z3182,(R Z4227 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4500,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u24 (R Z1206 u22 22) 24) u32 32),(R Z5791 u102 102),(R (R u24 (R Z1206 u22 22) 24) u32 32),(R (R u24 (R Z1206 u22 22) 24) u32 32)⟩,⟨Z2359,(R Z7440 u94 94),Z2359,Z2359⟩,(R Z3227 u94 94)⟩,⟨⟨(R u86 Z276 86),(R Z4782 u84 84),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z6559,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2597 49),(R (R Z7762 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3456⟩,⟨⟨(R u79 Z557 79),Z5036,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1917,(R Z6838 u94 94),Z1917,Z1917⟩,(R u63 Z2814 63),Z3737⟩,⟨⟨Z758,(R Z5246 u84 84),Z758,Z758⟩,⟨Z2141,Z7058,Z2141,Z2141⟩,(R u127 Z3050 127),(R Z3983 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4628,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z5816 u102 102),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2381,Z7601,Z2381,Z2381⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z343 79),Z4845,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1737,Z6695,Z1737,Z1737⟩,⟨Z2655,(R (R Z7810 u44 44) u108 108),Z2655,Z2655⟩,Z3557⟩,⟨⟨(R u15 Z634 15),(R Z5072 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1946 u40 40),(R (R Z6877 u44 44) u108 108),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2859,Z3773⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5282 u84 84) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2180,(R (R Z7113 u44 44) u108 108),Z2180,Z2180⟩,(R Z3097 u44 44),(R Z4056 u84 84)⟩⟩,⟨⟨⟨Z165,Z4736,Z165,Z165⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5871,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2454,Z7663,Z2454,Z2454⟩,(R u127 Z3298 127)⟩,⟨⟨(R u65 Z434 65),Z4900,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1800,Z6742,Z1800,Z1800⟩,⟨(R (R Z2699 u84 84) u114 114),Z7852,(R (R Z2699 u84 84) u114 114),(R (R Z2699 u84 84) u114 114)⟩,Z3604⟩,⟨⟨Z689,Z5156,Z689,Z689⟩,⟨(R u104 Z2065 104),(R (R Z6941 u44 44) u108 108),(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u49 Z2921 49),Z3830⟩,⟨⟨Z978,(R Z5308 u84 84),Z978,Z978⟩,⟨(R Z2240 u108 108),(R (R Z7158 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3140 63),Z4173⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4762,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1494 u94 94) u95 95),Z6255,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2530 113),(R (R (R Z7718 u44 44) u94 94) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3375⟩,⟨⟨(R u90 Z491 90),(R Z4934 u84 84),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u104 Z1850 104),(R Z6807 u94 94),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2756,Z3665⟩,⟨⟨(R Z722 u94 94),Z5187,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z2107,(R (R Z7004 u44 44) u108 108),Z2107,Z2107⟩,Z2994,Z3874⟩,⟨⟨(R u86 (R u82 Z1109 82) 86),Z5506,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2339,(R Z7349 u94 94),Z2339,Z2339⟩,Z3194,(R Z4240 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4252 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1130 24),(R Z5677 u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2347,(R (R Z7383 u44 44) u108 108),Z2347,Z2347⟩,Z3200⟩,⟨⟨(R u65 Z237 65),(R Z4769 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R Z6431 u44 44) u108 108),(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R u113 Z2537 113),(R Z7727 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3413⟩,⟨⟨Z512,Z4962,Z512,Z512⟩,⟨(R Z1868 u108 108),Z6816,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z2777 u22 22),Z3683⟩,⟨⟨(R u15 Z735 15),(R Z5210 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2115,(R (R Z7022 u44 44) u108 108),Z2115,Z2115⟩,(R u90 Z3004 90),Z3879⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4568,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1260 u26 26),(R Z5801 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2364,(R (R Z7463 u44 44) u108 108),Z2364,Z2364⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z309 15),Z4806,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6615,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),Z7767,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3498⟩,⟨⟨(R Z590 u44 44),(R Z5058 u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1929,Z6846,Z1929,Z1929⟩,Z2829,Z3758⟩,⟨⟨(R u15 Z765 15),(R Z5255 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2146,Z7074,Z2146,Z2146⟩,(R u127 Z3062 127),Z4012⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4680,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1364,Z5833,Z1364,Z1364⟩,⟨(R Z2398 u102 102),(R (R Z7625 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u24 Z365 24),(R Z4874 u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1773,Z6721,Z1773,Z1773⟩,⟨Z2666,(R (R Z7835 u44 44) u108 108),Z2666,Z2666⟩,Z3575⟩,⟨⟨(R u79 Z656 79),Z5098,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z2001 u40 40),Z6886,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u24 Z2874 24),Z3799⟩,⟨⟨Z960,(R Z5290 u84 84),Z960,Z960⟩,⟨(R Z2185 u108 108),Z7131,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3115,Z4095⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4744,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u96 (R u90 Z1432 90) 96),Z6007,(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z7681 u44 44) u108 108),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3319⟩,⟨⟨(R u65 Z450 65),(R Z4912 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1813,Z6766,Z1813,Z1813⟩,(R u49 Z2719 49),Z3635⟩,⟨⟨Z695,(R Z5162 u102 102),Z695,Z695⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z6966 u44 44) u108 108),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,(R u113 Z2952 113),Z3848⟩,⟨⟨Z990,(R Z5434 u102 102),Z990,Z990⟩,⟨Z2304,(R (R Z7164 u44 44) u108 108),Z2304,Z2304⟩,(R u127 Z3162 127),(R Z4196 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4424,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5701,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2351,(R (R Z7391 u44 44) u108 108),Z2351,Z2351⟩,Z3211⟩,⟨⟨Z247,(R (R Z4775 u84 84) u102 102),Z247,Z247⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6495 u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z7743 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3420⟩,⟨⟨(R u79 Z539 79),Z4995,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1880,(R Z6830 u94 94),Z1880,Z1880⟩,(R u86 Z2783 86),Z3699⟩,⟨⟨(R u79 Z743 79),(R Z5220 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2128,(R (R Z7030 u44 44) u108 108),Z2128,Z2128⟩,Z3018,Z3883⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4592 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1268 90),(R Z5808 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2368,(R (R Z7482 u44 44) u108 108),Z2368,Z2368⟩,(R u63 Z3244 63)⟩,⟨⟨(R u15 Z320 15),Z4811,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6667,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z7787 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3521⟩,⟨⟨Z605,(R Z5065 u84 84),Z605,Z605⟩,⟨Z1933,Z6861,Z1933,Z1933⟩,(R u127 Z2841 127),Z3762⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z5273 u84 84),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2156,Z7079,Z2156,Z2156⟩,Z3073,Z4028⟩⟩,⟨⟨⟨Z150,Z4716,Z150,Z150⟩,⟨(R Z1390 u95 95),Z5847,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7640 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u104 Z394 104),Z4888,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1788,(R (R Z6726 u44 44) u108 108),Z1788,Z1788⟩,⟨Z2678,(R (R Z7843 u44 44) u108 108),Z2678,Z2678⟩,Z3591⟩,⟨⟨(R u79 Z660 79),Z5125,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 Z2007 104),Z6893,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u104 Z2891 104),Z3814⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5297 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z2212 u44 44),Z7135,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3121 u108 108),Z4112⟩⟩,⟨⟨⟨Z194,Z4748,Z194,Z194⟩,⟨Z1447,Z6023,Z1447,Z1447⟩,⟨(R u49 Z2510 49),(R (R (R Z7692 u44 44) u94 94) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3325⟩,⟨⟨Z472,Z4920,Z472,Z472⟩,⟨Z1818,(R Z6782 u94 94),Z1818,Z1818⟩,(R u113 Z2733 113),Z3642⟩,⟨⟨Z708,Z5173,Z708,Z708⟩,⟨(R u104 Z2081 104),(R (R (R Z6987 u44 44) u94 94) u108 108),(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z2965,Z3860⟩,⟨⟨(R Z1048 u22 22),(R Z5464 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2319,Z7168,Z2319,Z2319⟩,(R u127 Z3166 127),(R (R Z4220 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4480 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1192 24),Z5775,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2356,(R (R Z7429 u44 44) u108 108),Z2356,Z2356⟩,Z3220⟩,⟨⟨(R Z270 u22 22),(R Z4779 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),Z6539,(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨Z2594,(R (R Z7759 u44 44) u108 108),Z2594,Z2594⟩,Z3451⟩,⟨⟨(R u79 Z551 79),(R Z5028 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1896,(R Z6835 u94 94),Z1896,Z1896⟩,Z2806,Z3722⟩,⟨⟨(R u79 Z748 79),(R Z5241 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2134,Z7034,Z2134,Z2134⟩,(R u63 Z3037 63),Z3946⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4613 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5813 u102 102),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2377,Z7597,Z2377,Z2377⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z335 79),Z4835,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1734,(R (R Z6683 u44 44) u108 108),Z1734,Z1734⟩,⟨Z2645,(R (R Z7803 u44 44) u108 108),Z2645,Z2645⟩,Z3547⟩,⟨⟨Z618,(R Z5069 u84 84),Z618,Z618⟩,⟨Z1943,(R (R Z6874 u44 44) u108 108),Z1943,Z1943⟩,(R u127 Z2850 127),Z3767⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z5279 u84 84) u102 102),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2170,Z7101,Z2170,Z2170⟩,(R Z3094 u44 44),Z4044⟩⟩,⟨⟨⟨Z161,Z4732,Z161,Z161⟩,⟨Z1403,Z5864,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7655 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u1 Z414 1),Z4894,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1797,Z6735,Z1797,Z1797⟩,⟨(R (R Z2695 u84 84) u114 114),(R (R Z7847 u44 44) u108 108),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3598⟩,⟨⟨Z677,Z5153,Z677,Z677⟩,⟨(R u104 Z2061 104),Z6899,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R Z2907 u88 88),Z3823⟩,⟨⟨(R u24 Z975 24),(R Z5305 u84 84),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z2236 u108 108),(R (R Z7147 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3126 63),Z4140⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4753,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1465,(R (R Z6151 u44 44) u108 108),Z1465,Z1465⟩,⟨(R u49 Z2518 49),(R (R (R Z7700 u44 44) u94 94) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3357⟩,⟨⟨(R Z484 u26 26),(R (R Z4928 u84 84) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1834,(R (R Z6788 u44 44) u108 108),Z1834,Z1834⟩,(R u113 Z2745 113),Z3651⟩,⟨⟨(R Z718 u94 94),Z5179,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z2096,(R (R Z6996 u44 44) u108 108),Z2096,Z2096⟩,(R Z2990 u26 26),Z3866⟩,⟨⟨(R u86 Z1058 86),(R Z5479 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2329,(R (R Z7338 u44 44) u108 108),Z2329,Z2329⟩,Z3184,(R Z4228 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4504,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R u24 (R Z1208 u22 22) 24) u32 32),(R Z5792 u102 102),(R (R u24 (R Z1208 u22 22) 24) u32 32),(R (R u24 (R Z1208 u22 22) 24) u32 32)⟩,⟨Z2360,(R Z7441 u94 94),Z2360,Z2360⟩,(R Z3228 u94 94)⟩,⟨⟨(R u86 Z281 86),(R Z4783 u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1659,Z6563,Z1659,Z1659⟩,⟨(R u49 Z2598 49),Z7763,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3458⟩,⟨⟨Z562,Z5038,Z562,Z562⟩,⟨(R Z1918 u102 102),Z6840,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u63 Z2815 63),Z3739⟩,⟨⟨(R u15 Z759 15),(R (R Z5249 u84 84) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2142,(R (R Z7063 u44 44) u108 108),Z2142,Z2142⟩,(R u127 Z3051 127),(R Z3984 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4636,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1330 90),Z5819,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2384,(R (R Z7607 u44 44) u108 108),Z2384,Z2384⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z344 79),Z4846,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R (R Z1761 u66 66) u102 102) u114 114),Z6703,(R (R (R Z1761 u66 66) u102 102) u114 114),(R (R (R Z1761 u66 66) u102 102) u114 114)⟩,⟨Z2656,(R (R Z7811 u44 44) u108 108),Z2656,Z2656⟩,Z3559⟩,⟨⟨(R u79 Z645 79),Z5089,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1948 u40 40),Z6878,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2860,Z3774⟩,⟨⟨Z917,(R (R Z5283 u84 84) u102 102),Z917,Z917⟩,⟨Z2181,(R (R (R Z7123 u44 44) u94 94) u108 108),Z2181,Z2181⟩,Z3099,Z4072⟩⟩,⟨⟨⟨Z174,Z4738,Z174,Z174⟩,⟨(R u90 Z1423 90),Z5959,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z7673 u44 44) u108 108),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u65 Z437 65),Z4901,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1801,(R (R Z6743 u44 44) u108 108),Z1801,Z1801⟩,Z2700,Z3613⟩,⟨⟨Z690,(R Z5158 u102 102),Z690,Z690⟩,⟨(R u104 Z2066 104),Z6943,(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u49 Z2932 49),Z3842⟩,⟨⟨Z980,(R Z5309 u84 84),Z980,Z980⟩,⟨Z2241,Z7159,Z2241,Z2241⟩,(R u127 Z3151 127),Z4176⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4764,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z6275 u44 44) u108 108),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2531 113),(R (R (R Z7723 u44 44) u94 94) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3376⟩,⟨⟨(R u90 Z497 90),(R Z4935 u84 84),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u104 Z1851 104),Z6808,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2767,Z3672⟩,⟨⟨(R Z723 u94 94),Z5188,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z2108,Z7007,Z2108,Z2108⟩,(R u90 Z2995 90),Z3875⟩,⟨⟨(R u86 Z1112 86),Z5507,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2342,(R (R Z7357 u44 44) u108 108),Z2342,Z2342⟩,Z3195,(R Z4241 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4332,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1148,(R Z5678 u102 102),Z1148,Z1148⟩,⟨Z2348,(R (R Z7388 u44 44) u108 108),Z2348,Z2348⟩,Z3201⟩,⟨⟨(R u65 Z238 65),(R Z4771 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6455,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z7728 u94 94),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3415⟩,⟨⟨(R u15 Z518 15),Z4963,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1871,(R Z6818 u94 94),Z1871,Z1871⟩,(R Z2778 u22 22),Z3684⟩,⟨⟨(R u15 Z737 15),(R (R Z5213 u84 84) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2116,(R (R Z7027 u44 44) u108 108),Z2116,Z2116⟩,(R u90 Z3007 90),Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4572,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1262 90),(R Z5802 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2365,(R (R Z7479 u44 44) u108 108),Z2365,Z2365⟩,(R u63 Z3239 63)⟩,⟨⟨(R u15 Z315 15),Z4807,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6623,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),Z7768,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3500⟩,⟨⟨(R Z591 u44 44),(R Z5060 u84 84),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1930,Z6847,Z1930,Z1930⟩,(R u127 Z2834 127),Z3759⟩,⟨⟨(R u15 Z767 15),(R Z5256 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2153,Z7076,Z2153,Z2153⟩,(R u127 Z3063 127),(R Z4016 u102 102)⟩⟩,⟨⟨⟨Z139,Z4684,Z139,Z139⟩,⟨Z1366,Z5834,Z1366,Z1366⟩,⟨(R Z2399 u102 102),(R (R Z7626 u44 44) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u104 Z383 104),(R Z4875 u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1783,Z6722,Z1783,Z1783⟩,⟨Z2667,(R (R Z7836 u44 44) u108 108),Z2667,Z2667⟩,Z3578⟩,⟨⟨(R u79 Z657 79),Z5099,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z2002 u40 40),Z6888,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R Z2880 u40 40),Z3810⟩,⟨⟨Z961,(R Z5294 u84 84),Z961,Z961⟩,⟨(R Z2186 u108 108),(R (R Z7132 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3118 u108 108),Z4096⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4745,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R (R Z6011 u44 44) u108 108),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u104 Z2494 104),Z7683,(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3320⟩,⟨⟨(R u65 Z452 65),Z4914,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1814,(R (R Z6774 u44 44) u108 108),Z1814,Z1814⟩,(R u113 Z2727 113),Z3637⟩,⟨⟨Z702,(R Z5163 u102 102),Z702,Z702⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z6977 u44 44) u108 108),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,(R u113 Z2955 113),Z3849⟩,⟨⟨Z1023,Z5440,Z1023,Z1023⟩,⟨Z2313,(R (R Z7165 u44 44) u108 108),Z2313,Z2313⟩,(R u127 Z3163 127),(R Z4204 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4456,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5703,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2352,Z7392,Z2352,Z2352⟩,Z3214⟩,⟨⟨Z251,(R Z4776 u84 84),Z251,Z251⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6503 u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),(R (R Z7754 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3434⟩,⟨⟨(R u79 Z543 79),Z5014,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1892,(R Z6831 u94 94),Z1892,Z1892⟩,(R u86 Z2788 86),Z3703⟩,⟨⟨(R u79 Z744 79),(R Z5221 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2130,Z7031,Z2130,Z2130⟩,(R u63 Z3024 63),Z3885⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4596 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1277,(R Z5810 u102 102),Z1277,Z1277⟩,⟨Z2369,Z7486,Z2369,Z2369⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z328 79),Z4812,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1712,(R (R Z6675 u44 44) u108 108),Z1712,Z1712⟩,⟨(R u113 Z2634 113),(R (R Z7788 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3522⟩,⟨⟨(R Z613 u108 108),(R Z5066 u84 84),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1934,(R (R Z6869 u44 44) u108 108),Z1934,Z1934⟩,(R u127 Z2846 127),Z3763⟩,⟨⟨(R u79 Z788 79),(R Z5275 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2167,Z7097,Z2167,Z2167⟩,Z3082,Z4032⟩⟩,⟨⟨⟨Z158,Z4720,Z158,Z158⟩,⟨(R Z1392 u95 95),Z5849,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7641 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u104 Z397 104),Z4890,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1789,Z6727,Z1789,Z1789⟩,⟨Z2679,(R (R Z7844 u44 44) u108 108),Z2679,Z2679⟩,Z3593⟩,⟨⟨Z669,Z5137,Z669,Z669⟩,⟨(R u104 Z2009 104),(R (R Z6896 u44 44) u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u104 Z2897 104),Z3816⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z5300 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z2214 u44 44),Z7136,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R Z3122 u108 108),Z4120⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4749,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1452,(R Z6059 u94 94),Z1452,Z1452⟩,⟨(R u49 Z2513 49),(R Z7693 u94 94),(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3351⟩,⟨⟨(R Z480 u26 26),(R Z4922 u84 84),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1821,Z6783,Z1821,Z1821⟩,(R u113 Z2738 113),Z3644⟩,⟨⟨Z710,Z5174,Z710,Z710⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z6989 u94 94),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,Z2977,Z3861⟩,⟨⟨(R u86 Z1051 86),(R Z5474 u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2326,Z7169,Z2326,Z2326⟩,Z3175,(R Z4224 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4484,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1201 24),Z5779,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2357,(R Z7436 u94 94),Z2357,Z2357⟩,(R Z3225 u94 94)⟩,⟨⟨(R Z272 u22 22),(R Z4780 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z6551 u44 44) u108 108),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u49 Z2595 49),(R (R Z7760 u44 44) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3452⟩,⟨⟨(R u79 Z555 79),Z5029,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1897,(R Z6836 u94 94),Z1897,Z1897⟩,(R u63 Z2808 63),Z3733⟩,⟨⟨(R u79 Z751 79),(R Z5244 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2135,Z7035,Z2135,Z2135⟩,(R u127 Z3045 127),Z3976⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4615 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1324 90),(R Z5814 u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2378,Z7599,Z2378,Z2378⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z340 79),Z4836,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1735,(R (R Z6687 u44 44) u108 108),Z1735,Z1735⟩,⟨Z2647,(R (R Z7808 u44 44) u108 108),Z2647,Z2647⟩,Z3551⟩,⟨⟨(R u15 Z621 15),(R Z5070 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1944,(R (R Z6875 u44 44) u108 108),Z1944,Z1944⟩,(R u127 Z2852 127),Z3769⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5280 u84 84) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2172,(R (R Z7102 u44 44) u108 108),Z2172,Z2172⟩,(R Z3095 u44 44),Z4048⟩⟩,⟨⟨⟨Z163,Z4733,Z163,Z163⟩,⟨Z1404,Z5865,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7656,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u1 Z415 1),Z4898,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1798,(R Z6737 u94 94),Z1798,Z1798⟩,⟨(R (R Z2696 u84 84) u114 114),(R (R Z7848 u44 44) u108 108),(R (R Z2696 u84 84) u114 114),(R (R Z2696 u84 84) u114 114)⟩,Z3601⟩,⟨⟨Z683,Z5154,Z683,Z683⟩,⟨(R u104 Z2062 104),Z6900,(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u49 Z2917 49),Z3828⟩,⟨⟨(R u24 Z976 24),(R Z5306 u84 84),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z2237 u108 108),Z7148,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3127 63),Z4152⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4755,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1470,Z6155,Z1470,Z1470⟩,⟨(R u49 Z2519 49),(R Z7701 u94 94),(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3359⟩,⟨⟨(R Z485 u26 26),(R Z4930 u84 84),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6789,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,Z2750,Z3654⟩,⟨⟨Z719,Z5183,Z719,Z719⟩,⟨Z2104,Z6997,Z2104,Z2104⟩,(R Z2991 u26 26),Z3868⟩,⟨⟨(R Z1075 u81 81),(R Z5480 u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2330,(R Z7344 u94 94),Z2330,Z2330⟩,Z3188,(R Z4232 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4512,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1235,(R Z5797 u102 102),Z1235,Z1235⟩,⟨Z2361,(R (R Z7448 u44 44) u108 108),Z2361,Z2361⟩,(R Z3229 u94 94)⟩,⟨⟨(R u86 Z287 86),Z4800,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6583 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2607 49),Z7764,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3460⟩,⟨⟨Z565,Z5039,Z565,Z565⟩,⟨(R Z1919 u102 102),Z6842,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u63 Z2821 63),Z3741⟩,⟨⟨(R u15 Z760 15),(R Z5251 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2143,Z7069,Z2143,Z2143⟩,(R u127 Z3056 127),Z3992⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4648,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5821,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2386,(R (R Z7618 u44 44) u108 108),Z2386,Z2386⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z346 79),(R Z4870 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),Z6713,(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨Z2658,Z7815,Z2658,Z2658⟩,Z3560⟩,⟨⟨(R u79 Z646 79),Z5092,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1950 u40 40),Z6879,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u24 Z2863 24),Z3793⟩,⟨⟨Z922,(R (R Z5284 u84 84) u102 102),Z922,Z922⟩,⟨Z2182,(R Z7125 u94 94),Z2182,Z2182⟩,Z3106,Z4076⟩⟩,⟨⟨⟨Z176,Z4739,Z176,Z176⟩,⟨(R u90 Z1424 90),(R Z5985 u94 94),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z7678 u44 44) u108 108),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u65 Z440 65),Z4902,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1808,Z6744,Z1808,Z1808⟩,(R u49 Z2701 49),Z3620⟩,⟨⟨Z691,(R Z5159 u102 102),Z691,Z691⟩,⟨(R u104 Z2073 104),Z6961,(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u113 Z2940 113),Z3843⟩,⟨⟨(R u24 Z987 24),(R Z5310 u84 84),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2295,Z7160,Z2295,Z2295⟩,(R u127 Z3152 127),Z4180⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4765,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1496 u94 94) u95 95),Z6311,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2532 113),(R (R (R Z7724 u44 44) u94 94) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3378⟩,⟨⟨(R u90 Z501 90),(R Z4936 u84 84),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u104 Z1856 104),Z6812,(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2774,Z3675⟩,⟨⟨(R u15 Z730 15),Z5189,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2109,(R (R Z7011 u44 44) u108 108),Z2109,Z2109⟩,Z2997,Z3876⟩,⟨⟨(R u86 (R u82 Z1121 82) 86),(R Z5622 u102 102),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2343,(R (R Z7365 u44 44) u108 108),Z2343,Z2343⟩,Z3196,(R Z4243 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4336 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5679 u102 102),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2349,(R (R Z7389 u44 44) u108 108),Z2349,Z2349⟩,Z3208⟩,⟨⟨(R u65 Z239 65),(R Z4772 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R Z6475 u44 44) u108 108),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨(R u49 Z2542 49),Z7733,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3417⟩,⟨⟨(R u15 Z519 15),Z4984,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1873,(R (R Z6824 u44 44) u108 108),Z1873,Z1873⟩,(R Z2779 u22 22),Z3686⟩,⟨⟨(R u15 Z741 15),(R Z5218 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2121,(R (R Z7028 u44 44) u108 108),Z2121,Z2121⟩,(R u90 Z3010 90),Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4580,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1264 90),(R Z5803 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2366,(R (R Z7480 u44 44) u108 108),Z2366,Z2366⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z317 15),Z4809,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6655 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),(R (R Z7771 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3501⟩,⟨⟨Z593,(R Z5063 u84 84),Z593,Z593⟩,⟨Z1931,(R (R Z6851 u44 44) u108 108),Z1931,Z1931⟩,(R u127 Z2837 127),Z3760⟩,⟨⟨(R u79 Z785 79),(R (R Z5268 u84 84) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2154,(R (R Z7077 u44 44) u108 108),Z2154,Z2154⟩,Z3068,Z4020⟩⟩,⟨⟨⟨Z141,Z4692,Z141,Z141⟩,⟨Z1376,Z5839,Z1376,Z1376⟩,⟨(R Z2400 u102 102),(R (R (R Z7638 u44 44) u94 94) u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u104 Z386 104),Z4879,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1786,Z6723,Z1786,Z1786⟩,⟨Z2670,Z7837,Z2670,Z2670⟩,Z3579⟩,⟨⟨(R u79 Z658 79),Z5117,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 Z2004 104),Z6891,(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z2886,Z3811⟩,⟨⟨Z962,(R Z5295 u84 84),Z962,Z962⟩,⟨(R Z2188 u108 108),Z7133,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3119,Z4100⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4746,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R u90 Z1436 90),Z6015,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u104 Z2495 104),Z7684,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3323⟩,⟨⟨Z455,Z4917,Z455,Z455⟩,⟨Z1815,Z6775,Z1815,Z1815⟩,(R u113 Z2731 113),Z3639⟩,⟨⟨Z704,(R Z5164 u102 102),Z704,Z704⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z6982 u94 94),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,(R u113 Z2958 113),Z3854⟩,⟨⟨(R Z1045 u22 22),(R Z5445 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2316,(R (R Z7166 u44 44) u108 108),Z2316,Z2316⟩,(R u127 Z3164 127),(R Z4208 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4460,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1188 24),Z5704,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2353,(R (R Z7418 u44 44) u108 108),Z2353,Z2353⟩,Z3215⟩,⟨⟨Z262,(R Z4777 u84 84),Z262,Z262⟩,⟨(R u96 Z1651 96),(R (R (R Z6515 u44 44) u94 94) u108 108),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u49 Z2547 49),Z7755,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3437⟩,⟨⟨(R u79 Z545 79),(R Z5022 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1893,(R Z6833 u94 94),Z1893,Z1893⟩,(R u86 Z2794 86),Z3716⟩,⟨⟨(R u79 Z746 79),(R Z5235 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2131,Z7032,Z2131,Z2131⟩,(R u63 Z3025 63),Z3934⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4600 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5811 u102 102),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2371,(R (R (R Z7583 u44 44) u94 94) u108 108),Z2371,Z2371⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z331 79),Z4826,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1723,(R (R Z6677 u44 44) u108 108),Z1723,Z1723⟩,⟨(R u113 Z2635 113),(R (R Z7789 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3524⟩,⟨⟨(R Z614 u108 108),(R Z5067 u84 84),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1941,Z6872,Z1941,Z1941⟩,(R u127 Z2847 127),Z3764⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z5277 u84 84) u102 102),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z2168,Z7098,Z2168,Z2168⟩,Z3086,Z4036⟩⟩,⟨⟨⟨Z159,Z4724,Z159,Z159⟩,⟨Z1394,Z5853,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7642 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z400 u88 88),Z4891,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1791,Z6728,Z1791,Z1791⟩,⟨Z2690,(R (R Z7845 u44 44) u108 108),Z2690,Z2690⟩,Z3595⟩,⟨⟨Z671,Z5150,Z671,Z671⟩,⟨(R u104 Z2010 104),Z6897,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u104 Z2899 104),Z3817⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5303 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2229,Z7139,Z2229,Z2229⟩,(R Z3123 u108 108),(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4750,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1454,(R (R Z6083 u44 44) u108 108),Z1454,Z1454⟩,⟨(R u49 Z2514 49),(R Z7695 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3352⟩,⟨⟨(R Z482 u26 26),(R Z4925 u84 84),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1822,Z6785,Z1822,Z1822⟩,(R u113 Z2739 113),Z3645⟩,⟨⟨Z712,Z5175,Z712,Z712⟩,⟨Z2083,(R Z6990 u94 94),Z2083,Z2083⟩,(R Z2987 u26 26),Z3863⟩,⟨⟨(R u86 Z1052 86),(R Z5477 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2327,Z7171,Z2327,Z2327⟩,Z3177,(R Z4225 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z5783,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2358,(R (R (R Z7439 u44 44) u94 94) u108 108),Z2358,Z2358⟩,(R Z3226 u94 94)⟩,⟨⟨(R Z273 u22 22),(R Z4781 u84 84),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),Z6555,(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u49 Z2596 49),(R (R Z7761 u44 44) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3454⟩,⟨⟨(R u79 Z556 79),Z5032,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1911,(R Z6837 u94 94),Z1911,Z1911⟩,(R u63 Z2811 63),Z3735⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5245 u84 84),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2136,Z7055,Z2136,Z2136⟩,(R u127 Z3049 127),Z3980⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4620 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5815 u102 102),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2380,(R (R Z7600 u44 44) u108 108),Z2380,Z2380⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z341 79),Z4837,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1736,Z6693,Z1736,Z1736⟩,⟨Z2652,(R (R Z7809 u44 44) u108 108),Z2652,Z2652⟩,Z3553⟩,⟨⟨(R u15 Z622 15),(R Z5071 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1945 u40 40),(R (R Z6876 u44 44) u108 108),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2855,Z3771⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5281 u84 84) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2179,Z7104,Z2179,Z2179⟩,(R Z3096 u44 44),Z4052⟩⟩,⟨⟨⟨Z164,(R Z4734 u84 84),Z164,Z164⟩,⟨Z1414,Z5869,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7662 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u1 Z426 1),Z4899,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1799,Z6738,Z1799,Z1799⟩,⟨(R (R Z2697 u84 84) u114 114),Z7850,(R (R Z2697 u84 84) u114 114),(R (R Z2697 u84 84) u114 114)⟩,Z3602⟩,⟨⟨Z688,Z5155,Z688,Z688⟩,⟨(R u104 Z2063 104),(R (R Z6927 u44 44) u108 108),(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R u49 Z2920 49),Z3829⟩,⟨⟨(R u24 Z977 24),(R Z5307 u84 84),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z2238 u108 108),Z7150,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3128 63),(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4759 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1471,Z6163,Z1471,Z1471⟩,⟨(R u49 Z2524 49),(R (R (R Z7707 u44 44) u94 94) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3372⟩,⟨⟨Z486,(R Z4933 u84 84),Z486,Z486⟩,⟨(R u104 Z1845 104),Z6791,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2753,Z3661⟩,⟨⟨(R Z720 u94 94),Z5186,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z2105,Z6999,Z2105,Z2105⟩,Z2992,Z3873⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),Z5503,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2331,(R (R (R Z7348 u44 44) u94 94) u108 108),Z2331,Z2331⟩,Z3190,(R Z4236 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4560,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1256 u26 26),(R Z5798 u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2362,Z7450,Z2362,Z2362⟩,(R u63 Z3233 63)⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z4801,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6595,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z7765,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3465⟩,⟨⟨Z579,Z5040,Z579,Z579⟩,⟨(R Z1920 u102 102),(R (R Z6843 u44 44) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u63 Z2824 63),Z3746⟩,⟨⟨(R u15 Z762 15),(R Z5253 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2144,Z7072,Z2144,Z2144⟩,(R u127 Z3057 127),Z4000⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4664,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5824,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R Z2395 u102 102),(R (R Z7623 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z353,(R Z4872 u102 102),Z353,Z353⟩,⟨Z1765,Z6716,Z1765,Z1765⟩,⟨Z2664,(R (R Z7833 u44 44) u108 108),Z2664,Z2664⟩,Z3561⟩,⟨⟨(R u79 Z647 79),(R Z5093 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1977,Z6880,Z1977,Z1977⟩,(R u24 Z2866 24),Z3794⟩,⟨⟨Z937,(R Z5288 u84 84),Z937,Z937⟩,⟨(R Z2183 u108 108),Z7128,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3108,Z4092⟩⟩,⟨⟨⟨Z185,(R Z4742 u102 102),Z185,Z185⟩,⟨(R u96 Z1426 96),(R Z5987 u94 94),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2477 u44 44),(R (R Z7679 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3317⟩,⟨⟨(R u65 Z441 65),(R Z4904 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1809,Z6747,Z1809,Z1809⟩,(R u49 Z2706 49),Z3632⟩,⟨⟨Z693,(R Z5160 u102 102),Z693,Z693⟩,⟨(R u104 Z2074 104),Z6962,(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u113 Z2943 113),Z3845⟩,⟨⟨(R u24 Z988 24),(R Z5311 u84 84),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2300,Z7162,Z2300,Z2300⟩,(R u127 Z3153 127),Z4184⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4766,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z6331 u44 44) u108 108),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2534 113),(R (R (R Z7725 u44 44) u94 94) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3380⟩,⟨⟨(R u90 Z504 90),(R Z4957 u102 102),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u104 Z1857 104),(R (R Z6813 u44 44) u108 108),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R Z2775 u22 22),Z3679⟩,⟨⟨(R u15 Z731 15),Z5192,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2110,Z7012,Z2110,Z2110⟩,(R u90 Z2998 90),Z3877⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z5628,(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2344,Z7368,Z2344,Z2344⟩,Z3197,(R Z4244 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20138 ok20138)
