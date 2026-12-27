import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s15409 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 801715504489578504) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 8560280153176907939914) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16443416773) (lf 963862688898400272)) (node (node (lf 13624254603) (lf 8560027921910960783380) (lf 13624254603) (lf 13624254603)) (lf 92487031319405306755432466) (lf 7047258149) (lf 7822257240352062128152)) (node (node (lf 7748434236364146507923) (lf 1044925280483246116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416622745) (lf 1720442135784570942) (lf 95668786528302)) (node (node (lf 33537051025421) (lf 936859778536783920) (lf 33537051025421) (lf 33537051025421)) (lf 44535388921925) (lf 3424599) (lf 7896044232040197341236))) (node (node (node (lf 4630814725) (lf 9003001974662858768392) (lf 4630814725) (lf 4630814725)) (lf 8486322024707295297670) (lf 12765696388745191309338) (lf 7822239221555506102288)) (node (node (lf 774704907479523466) (lf 7674647256766074994708) (lf 774704907479523466) (lf 774704907479523466)) (lf 64325524299827) (lf 66528037642343) (lf 83571206193176)) (node (node (lf 117110136283269) (lf 9002956954059747770404) (lf 117110136283269) (lf 117110136283269)) (lf 516155) (lf 3326229) (lf 927841590071377974)) (node (node (lf 720662262378037388) (lf 7674728338052042227762) (lf 720662262378037388) (lf 720662262378037388)) (lf 114912858267791) (lf 3457393) (lf 963869284357554228))) (node (node (node (lf 10134560903) (lf 7674611223571009454092) (lf 10134560903) (lf 10134560903)) (lf 129204361732267) (lf 8389369933) (lf 6420169582758764707864)) (node (node (lf 13892706439) (lf 7674755343157132083220) (lf 13892706439) (lf 13892706439)) (lf 101716973740181) (lf 62129454063665) (lf 810733699934355484)) (node (node (lf 14429642899) (lf 8117459196424061763622) (lf 14429642899) (lf 14429642899)) (lf 11953940565910645915652) (lf 3326247) (lf 11275305036)) (node (node (lf 1237135) (lf 936856480001851452) (lf 1237135) (lf 1237135)) (lf 7583965201) (lf 3539325) (lf 113257214492748))) (node (node (node (lf 84122371432581) (lf 8117450174931155845132) (lf 84122371432581) (lf 84122371432581)) (lf 11611185293) (lf 1892581) (lf 6641611576436974796824)) (node (node (lf 720655664502898824) (lf 882795691481890852) (lf 720655664502898824) (lf 720655664502898824)) (lf 101717107957911) (lf 8121147479) (lf 981870486714155036)) (node (node (lf 12416393353) (lf 936849882931986480) (lf 12416393353) (lf 12416393353)) (lf 1630345) (lf 3178821) (lf 7822230230848925761582)) (node (node (lf 352291) (lf 8560199085085080240196) (lf 352291) (lf 352291)) (lf 64327135158341) (lf 6862873421732043227152) (lf 8322482288)))) (node (node (node (node (lf 1138823) (lf 936823494652952584) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 9003002015344788996178) (lf 1368103) (lf 1368103)) (lf 1761367) (lf 7895990169053459496976)) (node (node (lf 1155085) (lf 8117315071340380995604) (lf 1155085) (lf 1155085)) (lf 102816619585683) (lf 1908965) (lf 927825091357147160)) (node (node (lf 46732801155093) (lf 7748515306650433257508) (lf 46732801155093) (lf 46732801155093)) (lf 33539064487963) (lf 3318163) (lf 95668786921518)) (node (node (lf 51131384569869) (lf 1044949469739221040) (lf 51131384569869) (lf 51131384569869)) (lf 42336231399437) (lf 3318163) (lf 927840484519936052))) (node (node (node (lf 10000375941) (lf 7674512144379207122956) (lf 10000375941) (lf 10000375941)) (lf 128105521160359) (lf 120960977617050) (lf 7822257235954015617040)) (node (node (lf 1140973579) (lf 882786895388966932) (lf 1140973579) (lf 1140973579)) (lf 33538930286629) (lf 128108541542568) (lf 837761900137103388)) (node (node (lf 7822230218758660702340) (lf 936839987327270950) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1507488) (lf 3391773) (lf 100066833432630)) (node (node (lf 990879889489035404) (lf 8117504239017405317170) (lf 990879889489035404) (lf 990879889489035404)) (lf 114363102478478) (lf 3252619) (lf 98964368916532))) (node (node (node (lf 13355835527) (lf 909804095509233676) (lf 13355835527) (lf 13355835527)) (lf 8633859947400709554314) (lf 68725718491165) (lf 8043483061248158040088)) (node (node (lf 26939175854093) (lf 8117513229723985657876) (lf 26939175854093) (lf 26939175854093)) (lf 101716973625493) (lf 16443662515) (lf 8043591149838238384156)) (node (node (lf 1253401) (lf 9003001991155533185062) (lf 1253401) (lf 1253401)) (lf 12027736546106338197510) (lf 3359023) (lf 116559507816532)) (node (node (lf 2214830097) (lf 936859778536783932) (lf 2214830097) (lf 2214830097)) (lf 102158438020455122562727954) (lf 954852741401444376) (lf 116556286296140))) (node (node (node (lf 92919001391241) (lf 8117477196528920117260) (lf 92919001391241) (lf 92919001391241)) (lf 91277957943850287122169870) (lf 1876131) (lf 783709906099617816)) (node (node (lf 3422724115) (lf 6789203550022498926628) (lf 3422724115) (lf 3422724115)) (lf 101167352037526) (lf 66528306077753) (lf 927827293198991388)) (node (node (lf 6107389979) (lf 108856349261872) (lf 6107389979) (lf 6107389979)) (lf 1908945) (lf 3162439) (lf 819750797746552878)) (node (node (lf 1400995) (lf 9002947964452679057476) (lf 1400995) (lf 1400995)) (lf 51132995510293) (lf 684626316519211024) (lf 8117197971152999383048)))) (node (node (node (node (lf 7158066364012550996100) (lf 7674728314962298044424) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 100617059377319) (lf 14430036119) (lf 7600869285471334072336)) (node (node (lf 86321394720907) (lf 7674611227969055965204) (lf 86321394720907) (lf 86321394720907)) (lf 8929061900174174208146) (lf 16443547845) (lf 927825093638864920)) (node (node (lf 99516339626131) (lf 8117459195324550135844) (lf 99516339626131) (lf 99516339626131)) (lf 12550815914) (lf 3211529) (lf 927840490559750196)) (node (node (lf 85837127663780156267462668) (lf 828760191998033970) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 51132727140365) (lf 3473761) (lf 98963563315252))) (node (node (node (lf 13221666949) (lf 7231862344203410636812) (lf 13221666949) (lf 13221666949)) (lf 1044936279962468516) (lf 6241869909) (lf 79172354015248)) (node (node (lf 5301985295) (lf 1098959680723976212) (lf 5301985295) (lf 5301985295)) (lf 64325255864341) (lf 15772246187) (lf 963862689703706652)) (node (node (lf 1677910035) (lf 882796790993616934) (lf 1677910035) (lf 1677910035)) (lf 680003) (lf 3522847) (lf 102265856655418)) (node (node (lf 221199) (lf 936849882932019256) (lf 221199) (lf 221199)) (lf 5436465229) (lf 3506553) (lf 963870383332311094))) (node (node (node (lf 7305658333200028598407) (lf 7231952416195958210572) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941055131685) (lf 14832844956) (lf 819747501359153176)) (node (node (lf 44533509398537) (lf 9003001981259928535060) (lf 44533509398537) (lf 44533509398537)) (lf 1098977826827436180) (lf 68727597867061) (lf 7822239228152575868956)) (node (node (lf 10330428900450345598996) (lf 990885382684377130) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 14430036103) (lf 3424567) (lf 11275272304)) (node (node (lf 10805813401) (lf 990907372917112892) (lf 10805813401) (lf 10805813401)) (lf 8929206034056162730178) (lf 98966986227764) (lf 119855089664076))) (node (node (node (lf 6198790635083801870468) (lf 8560280119092047478796) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11745443982) (lf 1925315) (lf 7822230218754297856024)) (node (node (lf 10403094675) (lf 8560090981101837107236) (lf 10403094675) (lf 10403094675)) (lf 66524279136309) (lf 8389615675) (lf 963856090486456348)) (node (node (lf 14698127515) (lf 134148203708464) (lf 14698127515) (lf 14698127515)) (lf 1663051) (lf 3391821) (lf 819754093328646196)) (node (node (lf 10773348923200854310916) (lf 8560280149878373056580) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14832804051) (lf 7822122127965194256400) (lf 8117233999950018412552)))) (node (node (node (node (lf 2483134469) (lf 8117477194329896861704) (lf 2483134469) (lf 2483134469)) (lf 6715398561535624495238) (lf 1745049) (lf 810727105280507920)) (node (node (lf 95117487743109) (lf 936830091722620948) (lf 95117487743109) (lf 95117487743109)) (lf 31339638579237) (lf 7047274535) (lf 954846692208443416)) (node (node (lf 99516339658901) (lf 7748569349845961801764) (lf 99516339658901) (lf 99516339658901)) (lf 68723570860085) (lf 3522833) (lf 98967321772084)) (node (node (lf 121506572230797) (lf 936846584397135922) (lf 121506572230797) (lf 121506572230797)) (lf 1695823) (lf 3178857) (lf 927840487338524724))) (node (node (node (lf 2617319431) (lf 9002749775282748817420) (lf 2617319431) (lf 2617319431)) (lf 90068884478223274941366282) (lf 68725718605901) (lf 954842294161932304)) (node (node (lf 13892722831) (lf 8560172037099036901396) (lf 13892722831) (lf 13892722831)) (lf 64324987297813) (lf 7584211023) (lf 92369446731804)) (node (node (lf 5838921751) (lf 7674728331454972461094) (lf 5838921751) (lf 5838921751)) (lf 1728707) (lf 3309861) (lf 117659019165772)) (node (node (lf 1319063) (lf 7674755362948341383224) (lf 1319063) (lf 1319063)) (lf 62127843434513) (lf 3391869) (lf 102262635069498))) (node (node (node (lf 84122371432583) (lf 936825693676208140) (lf 84122371432583) (lf 84122371432583)) (lf 33538124849165) (lf 23623073824) (lf 92369178198040)) (node (node (lf 114908697059469) (lf 7674593222366639472676) (lf 114908697059469) (lf 114908697059469)) (lf 93696104730989123407855654) (lf 134706416615636) (lf 7896044218846057807900)) (node (node (lf 12416393367) (lf 9003001993354556440618) (lf 12416393367) (lf 12416393367)) (lf 1630405) (lf 3506491) (lf 6715425586424339398702)) (node (node (lf 1319065) (lf 7674737355146901635140) (lf 1319065) (lf 1319065)) (lf 1744981) (lf 756688309945827344) (lf 113258020077646))) (node (node (node (lf 5033517067) (lf 738671706776043540) (lf 5033517067) (lf 5033517067)) (lf 62125695672337) (lf 8929278100447367282850) (lf 819738700165857304)) (node (node (lf 14161207443) (lf 9002839860469435924516) (lf 14161207443) (lf 14161207443)) (lf 101717107974313) (lf 1711436586065559612) (lf 85770229448732)) (node (node (lf 14698111115) (lf 990899676335603760) (lf 14698111115) (lf 14698111115)) (lf 129206509461643) (lf 3490127) (lf 819754096549871668)) (node (node (lf 95119098552453) (lf 9002947965552190685254) (lf 95119098552453) (lf 95119098552453)) (lf 121510330785989) (lf 819747500822282256) (lf 8117306057544056471560))))) (node (node (node (node (node (lf 1106053) (lf 7674647250169005228040) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 8117513262709334491216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14295802005) (lf 92368641327120)) (node (node (lf 11476787339) (lf 9002749779680795328532) (lf 11476787339) (lf 11476787339)) (lf 102816619602099) (lf 7852564549) (lf 7896044216647034552344)) (node (node (lf 1220629) (lf 1098968476816998436) (lf 1220629) (lf 1220629)) (lf 12416524441) (lf 3162371) (lf 954858789789138990)) (node (node (lf 33537050976269) (lf 990902974870536240) (lf 33537050976269) (lf 33537050976269)) (lf 51132727140427) (lf 3359067) (lf 8043618184630142189620))) (node (node (node (lf 9463472261) (lf 6051198665889813790732) (lf 9463472261) (lf 9463472261)) (lf 101716168335525) (lf 121510733439179) (lf 7896026197850478526480)) (node (node (lf 774704907278172292) (lf 8117369114535909539860) (lf 774704907278172292) (lf 774704907278172292)) (lf 29140480991253) (lf 66528037642341) (lf 783718704608559132)) (node (node (lf 6641530511650192507012) (lf 8560280132286187012132) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 516151) (lf 3375385) (lf 981884785599922230)) (node (node (lf 990879889489084564) (lf 8117450195821876772914) (lf 990879889489084564) (lf 990879889489084564)) (lf 113813078204559) (lf 3482023) (lf 963869284625989684))) (node (node (node (lf 11208302727) (lf 8117333081340843999244) (lf 11208302727) (lf 11208302727)) (lf 102815948431499) (lf 6241755165) (lf 6641530511643681980440)) (node (node (lf 13892968591) (lf 7748569341049868779540) (lf 13892968591) (lf 13892968591)) (lf 134702591025331) (lf 1657386792662138960) (lf 7600869292068403839004)) (node (node (lf 12282159239) (lf 7674755353052736733222) (lf 12282159239) (lf 12282159239)) (lf 97926681115943859833552900) (lf 3162411) (lf 954876381975183438)) (node (node (lf 87971266216078) (lf 990899676335603772) (lf 87971266216078) (lf 87971266216078)) (lf 14027448465) (lf 3359103) (lf 113258019799116))) (node (node (node (lf 92918464454789) (lf 8560172032700990390284) (lf 92918464454789) (lf 92918464454789)) (lf 95119165653132) (lf 1925349) (lf 6715398552731947221016)) (node (node (lf 936836693155233932) (lf 936838887815643172) (lf 936836693155233932) (lf 936836693155233932)) (lf 101717107859607) (lf 8121147447) (lf 85769423781916)) (node (node (lf 1269787) (lf 990893079265738800) (lf 1269787) (lf 1269787)) (lf 1712325) (lf 3195205) (lf 810743598491795502)) (node (node (lf 417827) (lf 7748569367438147846212) (lf 417827) (lf 417827)) (lf 46734814781461) (lf 7822104113566684741648) (lf 5460866824533992112136)))) (node (node (node (node (lf 1204359) (lf 990866690986704904) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109418018) (lf 9003056058540317540434) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1540295949585891350) (lf 6715425569931664982032)) (node (node (lf 24740957921293) (lf 9002758786880050085908) (lf 24740957921293) (lf 24740957921293)) (lf 133603213598867) (lf 2007269) (lf 954846689524023320)) (node (node (lf 46732801187861) (lf 8117450188125295378468) (lf 46732801187861) (lf 46732801187861)) (lf 33539064422427) (lf 3350935) (lf 819754099502661684)) (node (node (lf 85837127537679366701088780) (lf 1098992666072973360) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 51132458688525) (lf 3375457) (lf 954862082686812212))) (node (node (node (lf 11074117765) (lf 8117234002149041668108) (lf 11074117765) (lf 11074117765)) (lf 101716168319113) (lf 120960977551514) (lf 7896044212248988041232)) (node (node (lf 1140973575) (lf 936830091722719252) (lf 1140973575) (lf 1140973575)) (lf 64325524332597) (lf 7181262891) (lf 92369446338588)) (node (node (lf 7822230220957683957892) (lf 990883183661023270) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 565315) (lf 3490077) (lf 102265856294970)) (node (node (lf 270363) (lf 9002947954557074407474) (lf 270363) (lf 270363)) (lf 114363102445710) (lf 3375481) (lf 98964368982068))) (node (node (node (lf 11208417415) (lf 936825693676109836) (lf 11208417415) (lf 11208417415)) (lf 8633913990596238000266) (lf 121510733455517) (lf 702645113075236888)) (node (node (lf 26939175837705) (lf 8560235087493820203028) (lf 26939175837705) (lf 26939175837705)) (lf 134702591025317) (lf 16309182643) (lf 810733702350274588)) (node (node (lf 31337759285257) (lf 93462515286058) (lf 31337759285257) (lf 31337759285257)) (lf 12027736550504384708614) (lf 3227955) (lf 116559507849300)) (node (node (lf 270365) (lf 990902974870536252) (lf 270365) (lf 270365)) (lf 120410953392339) (lf 954870333587488792) (lf 116556554731596))) (node (node (node (lf 10268844169) (lf 8117504218126684389388) (lf 10268844169) (lf 10268844169)) (lf 91277957943850287122137102) (lf 1925351) (lf 6715425574329711493144)) (node (node (lf 5570207763) (lf 801730897652367396) (lf 5570207763) (lf 5570207763)) (lf 100617260679318) (lf 1693419988264583224) (lf 8043735265026314502172)) (node (node (lf 10537361555) (lf 114354578489392) (lf 10537361555) (lf 10537361555)) (lf 1712265) (lf 3293511) (lf 837765193303277614)) (node (node (lf 1466531) (lf 8117513256112264724548) (lf 1466531) (lf 1466531)) (lf 64327672045589) (lf 756690508969115664) (lf 666607515668217864)))) (node (node (node (node (lf 1089541) (lf 7748515291257270468616) (lf 1089541) (lf 1089541)) (lf 96218610196615) (lf 118211594469526) (lf 7822230214356251344912)) (node (node (lf 95117487743115) (lf 8117333085738890510356) (lf 95117487743115) (lf 95117487743115)) (lf 8929061901273685835922) (lf 16443547813) (lf 8043735262827291246616)) (node (node (lf 117108525670547) (lf 7674755351953225105444) (lf 117108525670547) (lf 117108525670547)) (lf 12550815898) (lf 3326217) (lf 954862088324022324)) (node (node (lf 85837127663781805736230924) (lf 7674674294856513683506) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 51132458639373) (lf 3490145) (lf 98964100186164))) (node (node (node (lf 13221798021) (lf 7453223273088327909388) (lf 13221798021) (lf 13221798021)) (lf 1044928033423917192) (lf 6241869901) (lf 79172890886160)) (node (node (lf 9731956875) (lf 7674728321559367811092) (lf 9731956875) (lf 9731956875)) (lf 33538661720085) (lf 1917156) (lf 981877088213221404)) (node (node (lf 1677910023) (lf 936839987327369254) (lf 1677910023) (lf 1677910023)) (lf 1614019) (lf 3178789) (lf 102265856688186)) (node (node (lf 188431) (lf 1098979471933276216) (lf 188431) (lf 188431)) (lf 62127843434573) (lf 3187075) (lf 963870384137617462))) (node (node (node (lf 1122313) (lf 7453313345080875483148) (lf 1122313) (lf 1122313)) (lf 26941055131661) (lf 14832795804) (lf 837761899868667928)) (node (node (lf 82209907356971112272592904) (lf 9003056024455457079316) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1098979476296204436) (lf 66528305913909) (lf 7896026204447548293148)) (node (node (lf 10330428896601853558792) (lf 7674728333653995716650) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 118211393151111) (lf 3506487) (lf 11275305072)) (node (node (lf 10805813393) (lf 1044956066809086012) (lf 10805813393) (lf 10805813393)) (lf 8929188018558074372242) (lf 98964100112436) (lf 8053981260))) (node (node (node (lf 2885787659) (lf 9003001976861882023948) (lf 2885787659) (lf 2885787659)) (lf 11745411214) (lf 1925283) (lf 810731503327019032)) (node (node (lf 12013707411) (lf 9002812838871671652388) (lf 12013707411) (lf 12013707411)) (lf 66524279136281) (lf 8255135803) (lf 981870488727535644)) (node (node (lf 12550627475) (lf 909834881834975280) (lf 12550627475) (lf 12550627475)) (lf 50033081294923) (lf 3359055) (lf 7822239241346715402292)) (node (node (lf 10773348927598900822020) (lf 9003002007648207601732) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 14295916741) (lf 7895909104260166680592) (lf 9002677715489687502856)))) (node (node (node (node (lf 4630618117) (lf 8117504215927661133832) (lf 4630618117) (lf 4630618117)) (lf 8486322024707362447522) (lf 14363033752) (lf 810727105817378832)) (node (node (lf 95118293082253) (lf 990873288056373268) (lf 95118293082253) (lf 95118293082253)) (lf 64325255864371) (lf 6912794663) (lf 981868289972715544)) (node (node (lf 99516339626117) (lf 8117504231320823922724) (lf 99516339626117) (lf 99516339626117)) (lf 68723570860061) (lf 3178773) (lf 98967321804852)) (node (node (lf 88521223348365) (lf 990889780730888242) (lf 88521223348365) (lf 88521223348365)) (lf 12322920481182758551566) (lf 3211625) (lf 927840487606960180))) (node (node (node (lf 4764803079) (lf 7231871351402665394188) (lf 4764803079) (lf 4764803079)) (lf 90068884532266470469812234) (lf 6241820749) (lf 963849493416689680)) (node (node (lf 11745222795) (lf 9002893894868871446548) (lf 11745222795) (lf 11745222795)) (lf 93091568025198314593337364) (lf 7584210991) (lf 6641611578635998052380)) (node (node (lf 10268893331) (lf 7748515307749944885286) (lf 10268893331) (lf 10268893331)) (lf 1613893) (lf 3326245) (lf 119858042454092)) (node (node (lf 1319055) (lf 8117504242315940200504) (lf 1319055) (lf 1319055)) (lf 7583965261) (lf 3416479) (lf 102262903504954))) (node (node (node (lf 92918464454791) (lf 990868890009960460) (lf 92918464454791) (lf 92918464454791)) (lf 95119232770189) (lf 193520221159456) (lf 92369178263576)) (node (node (lf 88520417976457) (lf 7674611236765148987428) (lf 88520417976457) (lf 88520417976457)) (lf 93696104730989123407855638) (lf 134706416615604) (lf 837755300651417628)) (node (node (lf 101715094446217) (lf 97860561813552) (lf 101715094446217) (lf 101715094446217)) (lf 1712327) (lf 3522875) (lf 6862999539014284247086)) (node (node (lf 1319057) (lf 8117459212916736180292) (lf 1319057) (lf 1319057)) (lf 51132995625029) (lf 6420151563962208682000) (lf 113258020143182))) (node (node (node (lf 9597722763) (lf 7231862348601457147924) (lf 9597722763) (lf 9597722763)) (lf 1466419) (lf 1876069) (lf 7822239225953552613400)) (node (node (lf 12013756563) (lf 882795691481989156) (lf 12013756563) (lf 12013756563)) (lf 12416639145) (lf 1711436585662906428) (lf 810743601713020974)) (node (node (lf 14698373275) (lf 1098986069003108400) (lf 14698373275) (lf 14698373275)) (lf 981897982089117834) (lf 3162451) (lf 837768491838160948)) (node (node (lf 125905692598437) (lf 8117504252211544850506) (lf 125905692598437) (lf 125905692598437)) (lf 14832804037) (lf 837761899331797008) (lf 8117333079141820743688))))) (node (node (node (node (node (lf 1138821) (lf 8117369107938839773192) (lf 1138821) (lf 1138821)) (node (lf 8412526037914533249156) (lf 8560280156475442823248) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16443416725) (lf 92368641392656)) (node (node (lf 13624369291) (lf 7231871355800711905300) (lf 13624369291) (lf 13624369291)) (lf 100617462112403) (lf 7852564517) (lf 837753101628162072)) (node (node (lf 29139004497941) (lf 7453367401470543560740) (lf 29139004497941) (lf 29139004497941)) (lf 833265998702641304) (lf 3187075) (lf 963865989043896366)) (node (node (lf 51129237020685) (lf 945870276460675120) (lf 51129237020685) (lf 51129237020685)) (lf 44535388921869) (lf 3391835) (lf 837768494254080052))) (node (node (node (lf 10000343173) (lf 666609713886167052) (lf 10000343173) (lf 10000343173)) (lf 92919941079177) (lf 120410684874907) (lf 819734305072136208)) (node (node (lf 774704907479523460) (lf 9002812830075578630164) (lf 774704907479523460) (lf 774704907479523460)) (lf 64324987412517) (lf 1621357445551800420) (lf 810740302372831260)) (node (node (lf 7822122132367603810436) (lf 9003001990056021557284) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 516143) (lf 3424537) (lf 100066833334326)) (node (node (lf 990879889489084556) (lf 9002893911361545863218) (lf 990879889489084556) (lf 990879889489084556)) (lf 114363102478534) (lf 3506545) (lf 981883682867068980))) (node (node (node (lf 13355786375) (lf 76969840869388) (lf 13355786375) (lf 13355786375)) (lf 129205167038635) (lf 8389369885) (lf 702645109854011416)) (node (node (lf 7600842263877932630150) (lf 8117504222524730900500) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 99517816152213) (lf 1657386792661942320) (lf 7822230220953321111580)) (node (node (lf 14429642887) (lf 8117504232420335550502) (lf 14429642887) (lf 14429642887)) (lf 1026937276495052932) (lf 3244331) (lf 113260972867662)) (node (node (lf 1318945) (lf 1044942872669356092) (lf 1318945) (lf 1318945)) (lf 14027440272) (lf 3383707) (lf 981901273039798348))) (node (node (node (lf 9731907717) (lf 9002893890470824935436) (lf 9731907717) (lf 9731907717)) (lf 26941189349415) (lf 1990885) (lf 783709903146827800)) (node (node (lf 936836693155233928) (lf 990882084149395492) (lf 936836693155233928) (lf 936836693155233928)) (lf 101167352135846) (lf 7986798647) (lf 85769960652828)) (node (node (lf 3959660571) (lf 1098979471933243440) (lf 3959660571) (lf 3959660571)) (lf 1908933) (lf 3293509) (lf 810743598760230958)) (node (node (lf 1351843) (lf 8117504248913009967172) (lf 1351843) (lf 1351843)) (lf 64327135158293) (lf 7895891089861657165840) (lf 630578718649188360)))) (node (node (node (node (lf 1597575) (lf 1098953083654209544) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 9003056064037875679324) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1540295949585793046) (lf 6862999522521609830416)) (node (node (lf 42333143965709) (lf 7231889370199221420052) (lf 42333143965709) (lf 42333143965709)) (lf 8929061901273753084066) (lf 1876165) (lf 83570400526360)) (node (node (lf 83418980840616371454885892) (lf 9002893903664964468772) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 94905178124558541550665754) (lf 3482023) (lf 837768498012176436)) (node (node (lf 85837127663781805736280084) (lf 1044956066809086000) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 51132727140421) (lf 3408225) (lf 963869282075770932))) (node (node (node (lf 13221601413) (lf 738667307924226060) (lf 13221601413) (lf 13221601413)) (lf 128105521160357) (lf 120410617757850) (lf 927820693310636048)) (node (node (lf 3154255887) (lf 990873288056471572) (lf 3154255887) (lf 3154255887)) (lf 31339638464533) (lf 1925323) (lf 927833892684677148)) (node (node (lf 7822230220957885309060) (lf 801731997163995174) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 581699) (lf 3522845) (lf 954865386858905658)) (node (node (lf 270359) (lf 9003001997752602951730) (lf 270359) (lf 270359)) (lf 113813011087502) (lf 3424633) (lf 7896044233139708969014))) (node (node (node (lf 13355901063) (lf 990868890009862156) (lf 13355901063) (lf 13355901063)) (lf 8633913991695749628042) (lf 14832845012) (lf 783718704340123672)) (node (node (lf 44531361882121) (lf 9002956945263654748180) (lf 44531361882121) (lf 44531361882121)) (lf 134702591025301) (lf 2007157) (lf 810733702887145500)) (node (node (lf 84626873552489231146975240) (lf 936842186350526506) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 14430101703) (lf 3424565) (lf 117659019477078)) (node (node (lf 270361) (lf 990906273405468732) (lf 270361) (lf 270361)) (lf 120410819158163) (lf 98967321337908) (lf 117656066375756))) (node (node (node (lf 11342585993) (lf 8560226075896518934540) (lf 11342585993) (lf 11342585993)) (lf 96218677297294) (lf 1892547) (lf 6862999526919656341528)) (node (node (lf 5570453523) (lf 7674647265562168016932) (lf 5570453523) (lf 5570453523)) (lf 1515577) (lf 1693419988264484920) (lf 954848891231698972)) (node (node (lf 10537361547) (lf 120952453562416) (lf 10537361547) (lf 10537361547)) (lf 1908873) (lf 3342663) (lf 95665565302830)) (node (node (lf 10773132750418740527108) (lf 8560235113882099269700) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 64327135043605) (lf 6641530507245635469328) (lf 7231790284410349322248)))) (node (node (node (node (lf 2483101701) (lf 8117450172732132589576) (lf 2483101701) (lf 2483101701)) (lf 100616656707719) (lf 1761493) (lf 7896017190651223769104)) (node (node (lf 95118293049483) (lf 81367887380500) (lf 95118293049483) (lf 95118293049483)) (lf 1482805) (lf 15369543845) (lf 954846691403137048)) (node (node (lf 117110136283283) (lf 8117477209723059650596) (lf 117110136283283) (lf 117110136283283)) (lf 12550750362) (lf 3326221) (lf 981883686088294452)) (node (node (lf 86322065875085) (lf 9002839868166017318962) (lf 86322065875085) (lf 86322065875085)) (lf 12249052440094493458444) (lf 3514795) (lf 98964368621620))) (node (node (node (lf 7231862348606289805445) (lf 7674584201973245181964) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044936279962452104) (lf 8389369947) (lf 927820695592353808)) (node (node (lf 9731956871) (lf 7748515297854340235284) (lf 9731956871) (lf 9731956871)) (lf 64325524299813) (lf 1917100) (lf 92369446633500)) (node (node (lf 3691192343) (lf 990883183661121574) (lf 3691192343) (lf 3691192343)) (lf 1630403) (lf 3195173) (lf 113260972589132)) (node (node (lf 10551816850932691550222) (lf 7453367412465659838520) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 7583965263) (lf 3219847) (lf 100063880609846))) (node (node (node (lf 1188959098322862084) (lf 7674674273965792755724) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 24741897609229) (lf 23623073872) (lf 92369177903128)) (node (node (lf 82209907429036952849072140) (lf 747687702123823140) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1499191) (lf 68727329169461) (lf 819740902141902876)) (node (node (lf 10330428900450345598984) (lf 8117450191423830261802) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 8486466157489704943750) (lf 3522871) (lf 11275305080)) (node (node (lf 1319069) (lf 1098999263142838332) (lf 1319069) (lf 1319069)) (lf 8929206032956583854226) (lf 107214464286772) (lf 8322416716))) (node (node (node (lf 5033271307) (lf 738671705970737172) (lf 5033271307) (lf 5033271307)) (lf 62125695688749) (lf 1990851) (lf 810731503863889944)) (node (node (lf 14161191059) (lf 828752495416639524) (lf 14161191059) (lf 14161191059)) (lf 66524279119897) (lf 1711436586065756252) (lf 981870488995971100)) (node (node (lf 14698111123) (lf 936856480001851440) (lf 14698111123) (lf 14698111123)) (lf 43435877294091) (lf 3408207) (lf 819754095744565300)) (node (node (lf 88255274414894044026257412) (lf 9003056050843736145988) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 16443416787) (lf 783718703803252752) (lf 738665109706276872)))) (node (node (node (node (lf 2483200005) (lf 8117513223126915891208) (lf 2483200005) (lf 2483200005)) (lf 8486285992611741450374) (lf 1794139) (lf 810727106085814288)) (node (node (lf 95118293049477) (lf 1098959680723877908) (lf 95118293049477) (lf 95118293049477)) (lf 33538661834789) (lf 15503777959) (lf 83570937692184)) (node (node (lf 117108525670533) (lf 8560226089090658467876) (lf 117108525670533) (lf 117108525670533)) (lf 68723570810909) (lf 3277077) (lf 837769597523804214)) (node (node (lf 121506840682645) (lf 1044932977064640562) (lf 121506840682645) (lf 121506840682645)) (lf 12322920481182758518798) (lf 3285391) (lf 954862084565925940))) (node (node (node (lf 4765048839) (lf 7674593209172499939340) (lf 4765048839) (lf 4765048839)) (lf 102816082665643) (lf 8389369941) (lf 79172891181072)) (node (node (lf 13892706443) (lf 7674737328758622568468) (lf 13892706443) (lf 13892706443)) (lf 93091568007182266614972436) (lf 7449731119) (lf 783712105122873372)) (node (node (lf 10268893319) (lf 8117450189224807006246) (lf 10268893319) (lf 10268893319)) (lf 46734412128261) (lf 3162407) (lf 11275206732)) (node (node (lf 1269911) (lf 9002947957855609290808) (lf 1269911) (lf 1269911)) (lf 5436448785) (lf 3441021) (lf 963872582355566650))) (node (node (node (lf 9731907719) (lf 7453367388276404027404) (lf 9731907719) (lf 9731907719)) (lf 11611234469) (lf 23622975520) (lf 92369178296344)) (node (node (lf 114908697043081) (lf 828752495148138532) (lf 114908697043081) (lf 114908697043081)) (lf 93696104730989123407757334) (lf 134706416484532) (lf 954848888547278876)) (node (node (lf 10268876937) (lf 936846584397054000) (lf 10268876937) (lf 10268876937)) (lf 14027382921) (lf 3350935) (lf 810743595539005486)) (node (node (lf 303139) (lf 7674755369545411149892) (lf 303139) (lf 303139)) (lf 64327672045651) (lf 6641512492847125954576) (lf 117656066588758))) (node (node (node (lf 10403029131) (lf 7674584206371291693076) (lf 10403029131) (lf 10403029131)) (lf 32439284441139) (lf 7852597349) (lf 819738703387082776)) (node (node (lf 14161240211) (lf 936838887815741476) (lf 14161240211) (lf 14161240211)) (lf 12416639129) (lf 1007735) (lf 819750800967778350)) (node (node (lf 8043618171440365453450) (lf 936857579513495600) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1053955576127045770) (lf 3424597) (lf 7600896326860307644468)) (node (node (lf 99517413499013) (lf 8560226109981379395658) (lf 99517413499013) (lf 99517413499013)) (lf 16443482325) (lf 92368641032208) (lf 74770817613832))))) (node (node (node (node (node (lf 1204357) (lf 882780298319200264) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 9003002014245277368400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9003002017000365523092) (lf 92368641425424)) (node (node (lf 13624500363) (lf 7748380189865518874644) (lf 13624500363) (lf 13624500363)) (lf 102816485367955) (lf 6778560549) (lf 837753101896597528)) (node (node (lf 46731190542357) (lf 7674728330355460833316) (lf 46731190542357) (lf 46731190542357)) (lf 33539064487979) (lf 3219847) (lf 95668786888750)) (node (node (lf 51131384569877) (lf 990906273405468720) (lf 51131384569877) (lf 51131384569877)) (lf 51132458688581) (lf 3490139) (lf 837768494790950964))) (node (node (node (lf 11074084997) (lf 7231790286609372577804) (lf 11074084997) (lf 11074084997)) (lf 101716168335497) (lf 120960977617098) (lf 837748700628860944)) (node (node (lf 1171471) (lf 7674674278363839266836) (lf 1171471) (lf 1171471)) (lf 64324987412501) (lf 1621361843598311524) (lf 819747501627588636)) (node (node (lf 7822230220957885309074) (lf 9003056033251550101540) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1515681) (lf 3490073) (lf 100066833399862)) (node (node (lf 990878240020267148) (lf 7748569357542543196210) (lf 990878240020267148) (lf 990878240020267148)) (lf 936862535504150670) (lf 3539313) (lf 98964100481076))) (node (node (node (lf 11208351879) (lf 882782497342357516) (lf 11208351879) (lf 11208351879)) (lf 102816082649227) (lf 68725718556701) (lf 7822122132363240767512)) (node (node (lf 1187857) (lf 9002947938064399990804) (lf 1187857) (lf 1187857)) (lf 134702322573477) (lf 7718199347) (lf 7896017197248293535772)) (node (node (lf 14429905047) (lf 9002956955159259398182) (lf 14429905047) (lf 14429905047)) (lf 1630279) (lf 3309867) (lf 981901278274338900)) (node (node (lf 2214830105) (lf 1098986069003108412) (lf 2214830105) (lf 2214830105)) (lf 1728595) (lf 3408255) (lf 116555749425228))) (node (node (node (lf 11342520453) (lf 7674755338759085572108) (lf 11342520453) (lf 11342520453)) (lf 26941189316623) (lf 1876163) (lf 7822203197156533583896)) (node (node (lf 936836693155217544) (lf 1098968476816900132) (lf 936836693155217544) (lf 936836693155217544)) (lf 101167352135830) (lf 7986667575) (lf 85770229088284)) (node (node (lf 6107144219) (lf 107756703416368) (lf 6107144219) (lf 6107144219)) (lf 1613961) (lf 3342661) (lf 819750794793762862)) (node (node (lf 1368227) (lf 8560226106682844512324) (lf 1368227) (lf 1368227)) (lf 64327672045637) (lf 684626316250775568) (lf 7231754255613330292744)))) (node (node (node (node (lf 1204363) (lf 7305793433487435923464) (lf 1204363) (lf 1204363)) (lf 10847144912192639614982) (lf 14430134471) (lf 810727102864588816)) (node (node (lf 81000834017446539126980612) (lf 7453250299084138692628) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 8929043885775664726162) (lf 1876133) (lf 83571205832728)) (node (node (lf 86321931657363) (lf 7674737337554715590692) (lf 86321931657363) (lf 86321931657363)) (lf 94905178124558541550600218) (lf 3178761) (lf 98967321411636)) (node (node (lf 85837127663781805736280076) (lf 1098999263142838320) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 44535388872717) (lf 3440993) (lf 981883680853688372))) (node (node (node (lf 11074183301) (lf 738667308729532428) (lf 11074183301) (lf 11074183301)) (lf 128105521160329) (lf 1810525) (lf 954842291477512208)) (node (node (lf 5301739535) (lf 1044916484390223892) (lf 5301739535) (lf 5301739535)) (lf 64325255864357) (lf 1925291) (lf 954855490448949276)) (node (node (lf 1237015) (lf 8117369124431514189862) (lf 1237015) (lf 1237015)) (lf 614467) (lf 3359007) (lf 102265856589882)) (node (node (lf 221207) (lf 882806686598266936) (lf 221207) (lf 221207)) (lf 1712209) (lf 3449251) (lf 963870381587398710))) (node (node (node (lf 13356032135) (lf 1098955282677366796) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 121510666338460) (lf 810740302104395800)) (node (node (lf 44533509398541) (lf 8560280123490093989908) (lf 44533509398541) (lf 44533509398541)) (lf 1098979476296319140) (lf 68727597867093) (lf 810733703155580956)) (node (node (lf 10330320810210796666888) (lf 936842186350624810) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 13893165191) (lf 3359031) (lf 119858042732634)) (node (node (lf 270353) (lf 1098992666072973372) (lf 270353) (lf 270353)) (lf 120410953375891) (lf 98964099989539) (lf 119854284357708))) (node (node (node (lf 11342651529) (lf 9002947933666353479692) (lf 11342651529) (lf 11342651529)) (lf 11745444006) (lf 1990891) (lf 810731500911099928)) (node (node (lf 10134659219) (lf 8117369123332002562084) (lf 10134659219) (lf 10134659219)) (lf 31339772813337) (lf 8389615707) (lf 963856090218020892)) (node (node (lf 12550643867) (lf 127550328635440) (lf 12550643867) (lf 12550643867)) (lf 1044949476048404616) (lf 3293515) (lf 6863008549512073887796)) (node (node (lf 10773348927599370608674) (lf 9002956971651933814852) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 12544308438262509879316) (lf 6715317483540607893520) (lf 7748299118475156291592)))) (node (node (node (node (lf 4630585349) (lf 9002893888271801679880) (lf 4630585349) (lf 4630585349)) (lf 100617059360903) (lf 1761433) (lf 8043591143241168617488)) (node (node (lf 86321394720901) (lf 882786895388868628) (lf 86321394720901) (lf 86321394720901)) (lf 33538930286643) (lf 7047274567) (lf 954846691940007960)) (node (node (lf 86321931657349) (lf 9002920925262728740900) (lf 86321931657349) (lf 86321931657349)) (lf 33539064504349) (lf 3457297) (lf 98967321706548)) (node (node (lf 121506572230805) (lf 882803388063383602) (lf 121506572230805) (lf 121506572230805)) (lf 12249052440094493409292) (lf 3539297) (lf 927840486801653812))) (node (node (node (lf 1105927) (lf 8117306059743079727116) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 6241869853) (lf 954842293893496848)) (node (node (lf 11745239183) (lf 8117450179329202356244) (lf 11745239183) (lf 11745239183)) (lf 64325524299797) (lf 1867948) (lf 92369446699036)) (node (node (lf 5838675991) (lf 7453367402570055188518) (lf 5838675991) (lf 5838675991)) (lf 1663171) (lf 3260709) (lf 116559507521612)) (node (node (lf 1319067) (lf 7674728341350577111096) (lf 1319067) (lf 1319067)) (lf 5436465169) (lf 3375485) (lf 102262098198586))) (node (node (node (lf 1188963496369373188) (lf 882782497342455820) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 26941055082509) (lf 193520221159456) (lf 954855490180513816)) (node (node (lf 79724190736521) (lf 7305658340891777351716) (lf 79724190736521) (lf 79724190736521)) (lf 93694038668630720082395158) (lf 134706483601589) (lf 837755297698627612)) (node (node (lf 10330428900450345582600) (lf 8117504234619358806058) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 14027382981) (lf 3359035) (lf 810742498980167724)) (node (node (lf 10805780625) (lf 1099005860212703292) (lf 10805780625) (lf 10805780625)) (lf 8929206034056095482002) (lf 5756068777307456864272) (lf 8322482252))) (node (node (node (lf 5033385995) (lf 6567779561946705330196) (lf 5033385995) (lf 5033385995)) (lf 62125695688721) (lf 1597603) (lf 810731504132325400)) (node (node (lf 12013723795) (lf 7674674287159932289060) (lf 12013723795) (lf 12013723795)) (lf 12416639157) (lf 14020088513050675216444) (lf 85769960947740)) (node (node (lf 12550627467) (lf 945863679390810160) (lf 12550627467) (lf 12550627467)) (lf 99740291233317385788735498) (lf 3457359) (lf 819754096281436212)) (node (node (lf 99517413531813) (lf 8117504250012521594950) (lf 99517413531813) (lf 99517413531813)) (lf 14295916693) (lf 810740301567524880) (lf 7674584199774221926408)))) (node (node (node (node (lf 4630683653) (lf 9002956938666584981512) (lf 4630683653) (lf 4630683653)) (lf 8486322021408760414342) (lf 12765696388745191374874) (lf 819734302119346192)) (node (node (lf 702640716170477700) (lf 801722101559345172) (lf 702640716170477700) (lf 702640716170477700)) (lf 33538661834773) (lf 1908841) (lf 83571206127640)) (node (node (lf 117110136348821) (lf 9002947946860493013028) (lf 117110136348821) (lf 117110136348821)) (lf 68723570745373) (lf 3293461) (lf 100066833039414)) (node (node (lf 121506840682637) (lf 1098976173398392882) (lf 121506840682637) (lf 121506840682637)) (lf 114912858300559) (lf 3375473) (lf 954862085371232308))) (node (node (node (lf 9597689991) (lf 8117315066942334484492) (lf 9597689991) (lf 9597689991)) (lf 96218878664843) (lf 6241820701) (lf 756690509505986584)) (node (node (lf 11745222791) (lf 8117459186528457113620) (lf 11745222791) (lf 11745222791)) (lf 101716973740197) (lf 62129856913457) (lf 6715425576528734748700)) (node (node (lf 12282159251) (lf 9002893904764476096550) (lf 12282159251) (lf 12282159251)) (lf 11953940561512599404548) (lf 3309863) (lf 11275272268)) (node (node (lf 1269903) (lf 909834881834975292) (lf 1269903) (lf 1269903)) (lf 62127843418129) (lf 3506557) (lf 102262903865402))) (node (node (node (lf 11342520455) (lf 7674728317161321299980) (lf 11342520455) (lf 11342520455)) (lf 11611234445) (lf 942181) (lf 7822194189957278826520)) (node (node (lf 114909770817677) (lf 90163980402724) (lf 114909770817677) (lf 114909770817677)) (lf 101717107957927) (lf 134705476960436) (lf 963856087936237596)) (node (node (lf 12416393365) (lf 101159096746032) (lf 12416393365) (lf 12416393365)) (lf 1908935) (lf 3547567) (lf 7600869301964008489006)) (node (node (lf 319523) (lf 8117477227315245695044) (lf 319523) (lf 319523)) (lf 51132995624981) (lf 6715299469142098378768) (lf 119855089909850))) (node (node (node (lf 11476770955) (lf 7748371182666264117268) (lf 11476770955) (lf 11476770955)) (lf 32439284424723) (lf 7047258181) (lf 837753098675372056)) (node (node (lf 14161436819) (lf 990882084149493796) (lf 14161436819) (lf 14161436819)) (lf 12416622761) (lf 974959) (lf 837765199477293102)) (node (node (lf 1286173) (lf 990900775847247920) (lf 1286173) (lf 1286173)) (lf 1053962173196812426) (lf 3359063) (lf 7822257255745224917044)) (node (node (lf 125906229502117) (lf 9002947967751213940810) (lf 125906229502117) (lf 125906229502117)) (lf 14832803989) (lf 927833891879370768) (lf 990866690986606600))))))
set_option maxRecDepth 524288 in
private def p15409 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x29a6014809e94cf02d40724a65816e170611e82708a5b13e429685c094af010c10e4a1d943a063a529c171085529462778420949f0d8407245c58396171251fc4b90f3116ee2dd84c4945b05ec2154a23816e09c22e3c027040917165198a23031d170e4bc838f109916ee22e85930b4916e61c489068b6713e42d7c5830b1916a60b887a48b4f140c2c545a3807e01040e1451981aa131428c85a68b4300240384201804e08022cac8e10906239a2c3c44508b1156e2ad85968abf03fc2658290833700a40cd4537867229420c5c1cb031511d600a859a86ef07ac23a434b802e28fa135c32504d50d0e1958a2c865f007c1a14239895608e2196c01d0a6d08ee00f85a883db07740f641e183c208ea16ec32f06ed0b66196834a841f0c8c16e41df83be083a105c1df041508360ef820c85af0c8c16c428186460b5a0f9c1dd03e507be0ee81ee83eb07740fa41e383c60a0219fc32b067d0d261968348836b157c0da455b8abe156a2aac55f0aa914662af85188a57165429545798b2a15e22aec5950b0d149e2ca85268a77157429d45158aba1452289c55d0a2516162d185a08aef168c2bb457d8b5e15f22a6c5af0a9916062d785808b0716ec2dc457f8b7616122b8c5bb0ae114a62e285288a071714281457b8b8a160a2b9c5c50afd155e2e285728a9f17142ab45318b8a153a000c5b3000114be2d9857a8a03171c28045298b8614020dac5310369140e29781b48003140c00043c98396116c2c685bb0a5205940c685b909e213dc2c585c50aae0a9c186c32106190c3e190830e86630cc41e443338666295a112c22514a515260f38548941f0ccc5074033866600ca524c339149d081e0f282069467073c5194079895601e251ac1db146928a619b8a28945f132c5174a17866e285a50fc337143d1676196859c840b0794102420183ca0802124c1e904910d16199834486f70cdc1bd406383d6018a1e8c33907a1087e0f3821e8437079c10d422183ce0882125c1e904950a3e0f5828e87af0ce41eb421983ce08621aac0bb09bd0a4e0f58292851b07ac146429183d60a42126c1e904990cd619a835486fb0cdc1be437f866e0dfa1eac33907a90a6e19b829a92db0cd44b6402b891e00aa23bc1e91491003623b800c9477079451d499583d62652531c15114c3163c292c5af0a49297e13680bf016e01c22a8c5af0aa129760eb80e4910b05bc0d0483f910a20fa52dc3ff024d29660d081710899295e246834492db013c24e8354927702fc05d801086830cac1a0462d877618b2474c89b12da060c426488782ee23a2442c885110e0fb449d488587ca0f844424a5587ca27aa4f6c3ed07ca27b2296c55f0a5928262c785ad8b5e16b23f1ca09030e06243f14a098fe2060c3f4494780860094038488b91a227cc1f18a08907f222c4a383e3127d00ae0158261014911b6444883f030624d2006c46d001a087a529c027008601c2528c41707a100ce0198344949f03d41ea4a4d801601c22a4c043043d0f4e19c83d28a8b15142a4426b815a09aa525c16f0349292625880870495291e26884f6948b074c04d80e2948707541944a4188fe129a51fc47f068128f61c8838f070a277a3e7c02f024516263e784350fa901e60f08079047515962c485649477125401982048a3f162428f42078056081a51cc3fd09b90d0e1958393030a0d0c2d485218ace15742904965893a259251bc3c10a1b12ec286426989760c9413b80ad04d128d605b80e294670f0422d419b813602540cd80470021150e2a18532847301e411c4a3183ca0b240178204945f03fc1eb42db86460b6a288c5110ac528b600b833e94570cd402480c306a928a60b8816d06f5289e0a0801102d6070a316c3c1076a18b2512c5c50a91062e22d818b14471634510c5bb0a51080e0ed80b701c902960f282028143028400280a4843b079c10e4a1f81020df24b2c1e712c928760d880d494370cd40ed80e5009202e41aa40e783b6039a50cc0c30751285e040837e8b2716542c94a1383b603924cac4cb01fe0a3a2dac0b70353076c07041a7834e06dc0d445a9854e0fb4074810c8b3b126c01e834a8b3707c42b7c0550ad714d4288c5b50a210d0e241801f07da0d0a29bc485057207d228ec10d0a6e167428e412d837609ca093c12d000e049a2b4c3370962021c1be454181e203bc0e1419b832a066c04a81c301de079c04f8011032a066c509450b8a1615022a5c53f0a8f16242b545458b8a167a282c5050ad1150e2d985428a0f141c2cd45098a8e14242b7453d8b6614f228bc54b0b52151225bc591096b168c28b414182820514008413f896e118c25a413d828604fc008413b827a04ec0084965809e087a2dbc5570b8a16da286c5910a1a16842624063858203cc147405b80b6018c00844df847e09c226ec4df08ca137214dc16d02e20dfa14bc29b052e264c15089bc852f0aac14b89aa853726644d8829b139d23e60dd81bf034907c60ee81f085530aa447c896512060a644cf48e984860c52154c8e905560a5c15488f291bb237415582a911cd26460b7831292cb0a6c15788ea92b7237c152895a91f323a44c8447581e6004423a829091d323e415082b511d123e647c829d1329237646e82b512c9264647a8991054a26ca50ac0471427012c0e14a1182f610a2507c02d0689) (q (ReplayFast.packedGroup 6 0x165a125c00d03d2010c2a4801108d605ac125808b03851ed60ed80b704e608243da82f706510a1609e8011050a0b9a3daca1d016e076c1398a650406014c4b286cd06520bb43da8a450fb21f0c1da87d48fb30ec41dd87d88f6b1ed43f087d70fb604d41d9876294cb28745324a45839a11742c78551148929961d781cd08ba163c2a88755148b091c3944a1d83b60bfc19448f986d208d23e9c2f30f31091e179813509c6083a045c1e9048e022c189441f89de107a3d5c14708251e9e21a864a8f4b07340aa47a189c213aa3ccc1350ec51e4e235824a81f303f407c81c28f0f04dc3b146f58882110c21986f48c8b1e1c22084450c891e1e34784430c951bb6220844308761bb23bbc5b506d628d23b1c1cd14f51d5e0b781c28e3305bc18a46cd81860eaa2d1c1390b45092625782488c7b1b3431e83bb0c651b361de83c10fa507260e4808d1501085e05f821704e5169e09b85a708b919d624584da8c3700e40ef45d586b60eb22e9c1cb07762a0a262c2770989174613b86bc8ab315640c645cf888a11043724577873615dc2c844f78b5e13da2e2c3d7080d084e1398213042e0c122d9c93b04e516a606182728b47139c16d459f8016048a2bac4d502162342108c2fb0421156629585588a5b0594278852d031d15c60af8126879311141e4441f82ce107a108c21104e60704174451982f629fc508450d818609c2281c08f0a2a159a272c02d06650e5e01285a300210e562d1807086e316bc22c433b837e0392009c01314e61e9a054c1710385022e07b80108027004c09f40698166038a009c0690116026c0e98013148a06fc0d085d50ba202d405980e70aea19d408188f9085e014c19482ed039a02a422d4069827e1b343d5879303961124045801300d20c6c3c381db065208f4176876308b60c942c7858b0e32149417d83030eee19d409a85cf0b66284c053850280d31b343d580690f25028612184e480d3072c22480690112116c2c68a2104be063c0b18165014101a65418a610116004c07381db06520bb438c806905f619d43bb81350b9d09e62c0858e829b05bc11b8314819329e41a040a1862a1e1a045c61b011604fc0ea87a70f56290c17681cf0026028413b87190ec60bec18187770cea0c8c09a80c901121e4c2208a330b1616342c885570ae212d42c2814c819309dc3b187ab002616a4519858f0b1616342c885250aae15c425a858501921e4c0a6c397072a0cec1b88a190f3212e4057839d0986034c1a3849f00a60dba064c0c90196140c0a6816302060682050c1d50f4e073c54287630142022428c825f04e102863d585a9146616442c28793098a12e4547879881171e9c366861b002614343ab808b04f20284425450d8d9a14343b1823d0f0e05943c9808d0886171418d87aa8a1b073c0098277150e09dc4b5884b0a1a062451945998ae6162c22e457583a60184008816b021e0682272c2890021004e00981db065213940e6859f0ce913963c980130b321eac22081db06521e9c2ea85d108b6163c2c685510b0615d43ab827509ca1c643b186cd05f602dc1398777151a089c10984e701c21e840488097144d15d63c980130aea1b3404d87ab0882116c2c7852503b60ca4176871906060bec33a8777026a173c07081bf0342040c0a8457580261eac220845b0b16153c2ba8763016e29941388787046e0c3e0b2830e8aeb004c3d5844108b6162c0ed832905da0c9438c830305f619d43bb81350b6615d428145cf80a605522d9c7770b1a160c2b8858f0aa2058c0b381650f4a1e1c189827b132a0b6c21684fd06e213e40c083948b3316640e6867503961b34521859f86061c622ccc7a70b321e4a0b6c16b02da00422bac0b10ae9166600987ab0882116c2c88585098a12e42bac3c30f3113960ed87ab065209d418f87190ec613e405b84fd151a09ca187c31b061d0d560b881a4861315fc2ba427f8b3e1312055c45d015329840ab40139512186c0e78a1d0baa17442e985cf0f4e09e413b87190eae1d8c0ea8a4305da0bec18187ab047a0d543bb86750f0e0c8c09a84f10f260f1422080c3146616cc139858f0b1616342c88209042615442c18585041e0a0427a84ff09ce1394184827f09861e84281847d094e289c05580a90b32004c0004a3f909a211c1c388488a33029c0618a3f0a3112f61b984bd07352a2630d81cf15121e9c50e8793078a2a3c3d54a918a0e14d2547c0c304e61104519858f0b2215442c284c5148613fc38c8a8d85da082410883030eee19d409a820e95132a243b14a8b95160e4c1c58972951725e41c4898295131e9c30d8a1d150b2a14543c08915012a163d581d50b52143451945a9885e10d42d481a4950302b425d851894db0c6c5364a1d8f261b3430d87a7078a1eac2218a330b2212d42c68a21011a287413c82770eae1d8c06185c10f0e0c6c5404a1d8392287406a831f0636029c05687570f0e17043b14a83888a116a11ec23d062a06fc2e04a3784ee28da540c44509e216ca187c4f1061d29fe4ca83129083095c4204a7d822e043c0084a7b88ba29840aa45b38b6628ca53cc53b0acd29de2798373084129d609e82e894e70eec3c94a71888a072c1e08279011628cc2e28591036212d406a4a6f8132024c00843cb885a10ac1e5845294db13c422285b294d720d442082511095) (ReplayFast.packedGroup 6 0x71c22c858f0b1a1494510818d02a1291e222857f89a2291c22c45018afe1402527c35b149d2b4627084ec959f134c268874a948f163c2c685ad0b0613ac27e8a4686131f5c2698794816305a418480b0959b042408386ba9597073409a84569593133c2688670958f13540094ac189a2133c389437186e213e2554c4150e71298e1b784151435115e53184568ae7051c175414f820a0c741a584450b1e16342928a21029e06bc2b94aa1885a0fc42294a9b877a125a03fc4d100fd102e0358ac0827304e4205407f888a0d2c18e807e8da32ae436847219542247c43e82a711d9015601d8721153601523d2c045074d16c609a87d30f4a1304293c5270b622aa2540c3b5039a2a02562c13505b52b0e215842702ea0f4a2aac1cd0aa92a06540845c958302e41e18a5c8b830ed43e944b782f605cc1ea41ab802a2a0c01d856e832700840c940d3896e034a0c9c5c1154d06460c881ab032514ae268852b0b7e13ea0abc01d03e1054e0ab81ad02a506360d7818c957f25b4136ca2b04d9016e0b9805a8bff180c1da85fe8e8b1d141d8873c957b013c10e42e380960b8a31ac635076218c228dc4d10a36117255dc4e30a5d2ae60e684e3026a11742c785250aa216b416d8151054e13aa55bc8b9119e234a55ac4d109d51676021804105d5151e0e6845c8a7f14fc2a3859c85c70b8c10f4ab394c61172558c0f3051d2abe2a0812281c307040704aad820a148a555c16503152aa627184ec9413282422e4a818b221614261450f84ca143a53bc1b7037e0382287c0170072083428780548b4f074c0d0451383a60382252c0390ac2159c2b1853d0a26141c252419b83ce066a26fc5af09bd02ae0e680aa8aeb07342d34213817e084a2b5c277150107d600c81f48a6b0edc2b5426b897609aa25ec47f0a6907261df81c8888f111c2ba43c986320f22196c01d065902c605884bc82d305a453b4a71863e29c2553c487154d08560a182149507005428e47e780421f9a27fc31b09fd0d2e0e58a8286570cac1a54aa780420cfa552c1b7037e038a24bc3b70e690b6624b82d88847108c1bf412b8a8204aa0aec02502ba04a216dc4e305b52a8e007800701be067c04f40498092070a10ac21505d1233e1f383ed119d2a8655082a3057226aa550c8c7054a2282462c2c10345166605c81c28773231448d82b9140d0e7605783b909720e722b9c1cb03190a060e685990501150e2b985aa865b0ab40f9423983ba0cb42a18238953f2a4c54ec5470a71143e29e850e9537144c2b64a8d8a0a16723efc4330fbd11d601c8474892b03cc09142578032120412b81f0806712540194a8b804a2934094420d893200e4106433381e60a42018c03106652a262438a8c869300f424d8348945f04dc0e68a6308b11a6e36084370f1d132626482908d230ec41da868c8d131a241dd869084b3096421b84450d350ce619c84068f9f03cc3e74339867228ba51fc48f0b8d12962528a8900a91e9e0bd83148c932a2c51f452f887a133c22c851b941213aa12cc7a70c9107d612c81f486630434198852f0a35147624081f083eb0acc0c1851d03e92a66256837c952f12c41bf4a9582e210b2549c49700760d22547c4990c35129e24b84a6951b00840fa47e7803200543f34a8984ee0832543c3ff0ae1142e2858566950b001c007809e80af00e402b4a7f855e07ca53dc021019207c2288c0170682144402a4a4580422912539c263095e093238ec4e90e39299623584b289b3122c26c846f09651516079829284d709dc262854504d5287e2568a1e8a6b008429a81f289b711bc26d45358a6a141c38e4a45819207ca520c4b1010e093250bc22314611f6e1e9800706891f6624e804f04411f0e2568a168f6b002404f479387da0d023bbc0ff09960a4a391c4ad0965081e2478261040d1c8624b803b05b11c7624b8a408ddf009c2498204898b12ec26246d5864213c429445c194f207c22d7c1e903ce09ba27cc4f109f1137e008893b09bd07b600e81ec8aef138409b840c8ad7073c057857708b9154e0ec832880af015c2b581f28a47138409b81cd02a2148c29285270ae6163c2d8840d08ba13b41a383af093e0dba296c0b3016a0042030c06100b2004227fc16509e20c3223bc43306e60ec44fd400d816e00341384281826e1384205400d816e1ddc50e8089001a055418082810396197422284770a5a194a266c27b099a0b42140c155060200343bb8a1d0c7e096e04d813e82ab076c194408b888a1d2a03fc5af09f500360aa808b0f6a07340a481db016e1ddc03f8273041228740f48089027e026c04c825b047a173c19482f7001a259427f86f70db61b9436a84f1077604d422d858f0b1a15442c18281041e13d413d84e7099a1bbc1688141082615041fb812489ff173c0e684770e6105560ed82ed0651022e0ed832901161ed40e680b70eee09cc1048a1d01120bb417b815509fe02dc296c5c1027d05560e68135048e154c2c9852708ba05541d78053040513fe38e871f0d4e110423bc31b0a59092e2c785910b5a161427684ff0985022e3da81cd03b602dc3bb807f04e6082450e80971486026c17b89650496080c1d7845d0b1e162c2a8857b048e022c0b1817102de11dc1d687230e3a1c7c390843514ed022e0068a150386087c04587928aab117412385498aaa))) (q (q (ReplayFast.packedGroup 6 0x193413b85d888c311845324593890e29ea2a5c479095e09c2294c5a90a51136e23184da8a57044416845298ad209ba1bcc0bd06f114661de86188a030bbc3b444fb8e0e09dc30244f98caa1cfc39a871f0b821cf2248c2cb04561bba235c73d0e0209dc2fe415b804a056c094445f8602154a224c3cd08a10efe01381f700e10e6e05c80b306f90de61bc83a8868b121c522433187660e6a191c3bf09890906120826e841b2a4c2a5820c863f0a9415a82b9113d09fe13f82a30566267a13fc8b1053a229213ac2951129083e4ea83ed138507d61818552835f12441a241ad81d607d4159845f06610536012859a816f1a44344405b80b6178c34a80b70cbe05343238a710d3102de02d85e3029a191c34c84450d2a28cc2c68583016e1a040c7c31b09f102de02d85e3047a28dc333405b80b6076c19482fb0cad016e34c814d0c8e1a5402d865f031e0c6c05b8680831f1a5402d865f031e112405b84f90d0102de34b814d0c8e06b42c580b6835b08f433384bb03b60ca433d84e30646053429484ef0cae1a4c17f84530a31063e0a686470b7e164c05bc5d30d15016e22486950cf6076c0a686470b92172c18f846b04ea195c333800d016e1a5c33884e305e2074c26882730d02082429584fb0b7a154410781ad035e09fc0c7805b0a0111260a684490c8d11ae235865688931124345446b829a191c18f8697143a1374564897088cb11fc288427f825e070a0a6c697027e075434c814d0bc6026c194865705fe0bec338867b03a61a040b789910e320684122806304d31194259414d83aa1a64194814d047a1a0432b821105fe19ec33881d38632074a0a6c1d506521a5434c8667097609dc32b82ff0ce213745648971063209fc340814d04d1050e235846f0522050a27bc70f05ea1cfa184c4f70f920c223e5c97b109e0e3c4c545b989961eaa2d5c5ab0b72244a2d5c385071e2412298ca9d069111ce239885110aa0e04429447388e626dc1c289b488e70e3c4dc447188fe235a210c489084212ca234c47308d212ca233c47108ce12ca281c16d034106160c28825030e2112278c6dd088a1f2a1a1c503068509f62ef85e104fa1772253c48d0e450b6e2408a831522129a0e9c2f104fa138c27885ab0a62153c16d417983a6026c0d2417582f205d21d1c3a507460ea20bdc17b06252b1e0dc81a0866f0cdc2458ac682eb05d400843a3837e0e8c2164af382f610b2573c0b907550dfe256837e810b02141bf4ad5800a2b52567c4ad084d2b1e2568478944b002c092408180f602041d4459b81ea0042018c4030061103624381f081470054051809f049e031c2cd427988ba09e4206427f8782289413f4a97810e2a5a2acca15044105960b28559061d02fe05f821e8f93133c56344f78f961e2c26887c881772a642b480bb04e1135621e84d509e213dc22a493b83ee0b4a469c34d0d9922760e783c108b922565678894808716bc008893b008609ca44ac0130e9213543aa45a591a627d2261c89d12f2263c1f6889a895306ec0df809b0b4e26c408d852c8843122423584a887370dcc25c843909de130c2d2855d0af210840d8c1b1073506160c2818911291f3e1f680c8839309dc0e442c5858a1f3a562c2f315892af624e8abc814b009c0524add871a0e0c4b94aa791c603244ba4867870e219a0bec085084a05f2505c38f105d242641a83811065234e50583e311a521fe43f8909110521fe1f083ed10fd029624780a495130e441c989748e8b1d14490c3bb12412276544889d07ce225a544c3eb07d225ea53cc3f306892826240803b03e524861da873488af073422b40c99512121c01080c891af120c493481f807200ec46b4813951229e455347f385a6282416747ef87f613923f6c3f715b916562ca8485090e25ea1f2c3e50fda1fbc1f087f287cb0f941f683e3103d0f9640b83e5102524261f189208adf242443d83e5121911d6240847483e700542b781f287ab002c1ea44cb89962b9a3e2c4370f89232646483e1116d064e243819285af138c16b4a0981e604922adc55b071a0e0c4df455b93960e044e1434b8696156c18743cd82ea0f324dcc38913711e861fd8032861b28243d042db85b606bc1864af188ca0a4a01ec03d03bd1bde08f81a68ba3174437b45b78b6e0c3a577c2b3118d16ae2d58ab495db073c22e4aeb8b0613d2069c0d308b52ba65428a4695cf03fc1ea435386a6014211cc26504712b961a780508f6b000c3da4ae3834a0ffc0d049b1822206823efc9bd114e0adc4d84371888a0dc20bbc48b0965016e0bb805a8b9f173c3eb85cf0fbd2b864d5829d123d2b7e47e8999054a273a56ec0f50249298629e8a8e879b0f3421643a781720e9a3d8ca610d9d0f3621583cd08a50a1627084e30f61085610a828495b7003c14840e18372038256cc4d315921a62569c1b915a52a6e189824c8bff2a6c2ff4ad785220baa19dc1b706752b56007812494c3133c362478f837229822dbc5b709f11c8622084350f1d14060448a7689e70bcc3ac418b8886062a172c2df0e4105a60b484f30a01050e17382e5028608720c6c10503192b4e0e080e494c3070407146d589c21b520e3c1cb038d116653084588a5f07342974527839a04d455c81050982149c0a8418d888a0632523c0290245079e0f381eb05c9071e18e8a46831b) (ReplayFast.packedGroup 6 0x2820cfc939126e0e1441d4199833e06641ca44978bfa125c33f43718f2a1dec1b886c08703114c21e85a084ff0e0413f89810712212a390c0570d1516863e5889b12f20be44724245800a16820b9c17304891c0e4e789c107da22aa25cc2b5054223ba0e8c469097207421fcc42d08560fe4229468b870627ec435838913c90e0e1c1878287bf0f7c34589ee8de7002410e452d91ee164c4db41e783ce14b2122c469048a0c52042c08503851bb63908740863f1cb43a38743063e1c0a189c46909dd0a2e2b48262848b091414583128dd31dcc16846d18fb208ca0bac1750022114436846e58db61ba405886f28c7307e411944f18dca1f5c1e487b888b7222c31c8a5507b510f637684f1087a10fc37340ed81da116a3c1c783147a1e4a3e4c8ed1232244c46d807911f908e64b5894f139224cc47e89cf047222aa3e2c5810271046e08d80108f4b240415c88ae8f07279451e88608efb10cc22186b28e7f05c43e144778f061dec23b877c8e7304f400881c301f60baa042c17501091a060078a988b5716ac34088308e3f0b44442829287070e441c1838d10b916f621f843d0d7110c62de84308117022c355843b0d5d022e21f808a8d1f195439f85230e711a062d58908865f212c4ba898b1132257419789868cff1cfc32a87d30e3d19e623480108cd31a3c33f81d30cf10e0613f838f07022122331c4ef0a2514063b1866e84ab1a0412a82af118d0ab6156866305ea1402331c6630cd1190602e8a6682172b34320810b0cc1045608a80108f270e04434477781f20f5a331c2f10cc51dce3bb8406874f0e9c3a2430d89a20c3206fc0df01b2070a31bc0090c6d1da6229845107e22bca39ac03500211b761eb86dc8e431aac1a5872a868b20d41a2885e8deb0fa41f689588d170fa41ed463987b60fb4445463780061a2a314c0130aaa1dca310c6390c2618dc31081d30c51091e0098677048e1de2377c4150a5e0dba375c0f907a51b860ba842a8c6b18b41de86348dbb101c20d4253895e094a368c0f9080d1a6604180c483a307440d0441188220dba34bca770b4d081e17f82068d2b216406780cb10111a4e4468893070e223a2ebcaa108a1156e2ad85d713811a4610f816d027a070a345c00b00851a260cf819903851a0612a887c8be30a1c00845d78ab6175a145c28b04a5178e34089ce8baf27341c389c8825b04b419440e383b6038a279c24f027d0ac601f87a4820f0ac408385dd0216175a083c107021217b2158c5e30c2604142f842ad802613cc3304255855a0ac448f425194d6022412888e304aa2532340c2b911550a6634082ad05322282340c8a70546264a1f3c387071a0f9c4ff427f908e25d41c2897280d309fc03488788cf7123423345bf837e0eac514452188fa1e4a252c499094908ee1f6823b0a420b720cac00f025104ae09581950385167e0128aae87b7167c1ed88cd07ce22d21edc3db07ba22ea2cfc8c911a110de0ea888485f30ae43e7421585f208521bdc42906f5015e37a8436802b005402b44cd94da133228bc01b06810cae252832a892b000c2cf415d87fe0572037c02500de1252091c025024512d616082df060903562c884b501a910d63a084350e75111609b81e2861b073417a830c886f10dc37384350dc110de21b84450fa1139e3908794886310c421f87c488631b8421886dc8273139c09c439580460e5206ac1cf01a9013609a81370a7d0126026804882770f0c28b406980d2240a04bc0c10021024604880970275152e04e8095028114fe29f803c88cf119c2a545b388ce16ca0a6c467029905d623381748a07119c281404388ce010a0b6c46702d912a623384a88a5b119c53a40a188ce028210ac4670429137e23384de89df119c29644b988ce29f21cbc467072d11e62338a6e8337119c0cd443988ce289a09ec467027904ee233813a8283119c0a0401188ce0042129c46708f106c621c84b909de06c42df84f484a3094c128884084a7236c12988348b630bcc2d84671890229fa206c021081911c62438470865b1204196452785ea1b42069c1cf01a5072e17a8526829f072c0a74587852a2b622bcc4b9150115760b589b08a870304572452f8a1a2afa292c2f51571145e05c83a88a13151c17981510b1d0d560ea835489bb275447f82a5133501a615388ea80c30c0426e405988ce075c284805900c229bc034450988ce039c52e80b514dd13360e5858682a3138c09a85250aa216b40a88ac509d6040c26644c795a2150c2bb44ab89562b744c1838112f112ae4c08987070e25d224dc95b12e106160c288e88767072c22183bd011a034a0d6c18303590c2e24484b285bb120c1a041e1839e0f042b5407780ee12ac18581e10a120b72190c4e306410dce4f8886307162782190c2f30a5d05a6190816886e3072c1b84169897205a218fc3b1063d078e0e68ab2831b0c740c641b18af215741d9837303622942076caeb0b1901e626380ed060e078c28b807883bf0b540ef403d893600f218fc433016109fe18f827e8ccf073c2dd465f90e62084065898e8caf0eb41e2464781860eb2088c16b0222068a2e9c1d5034515260e685870a922b122e5c9650b5117262e482b504fd17262e48883054221da2e4c29f056e23ca2dbc31b0b6d16f6219844308761baa223c7370e821c3c22386aa8b37)) (q (ReplayFast.packedGroup 6 0xd2448d8505084605dc2b0887f0681055e54c8399081a164c299850502ae05741c983e9105105764a2834913ed055e54c8399095a108c0bb883f069222f417c89f881c70064000846b06c209143668a988033055c07180b302ba00620abc06506c225f44ba8021147e238c2438001095a09141be839902121b3444c81ef12520d242b6853b09e6055a0f2c59b0cb1077655b81e50ee501960ee815d00c908060ed859880cb01d403241ef88c2295a0eec00103ba038c0598a9883bb00041228a9882130094084804500e1019603285fd02bb02e4071414f8bee0f0438b4109804a01c401f83aa80cb023c07180b300332a64000c3670002019400c810908d2290c2a4412388920ac2084c367024600640108a3f0002019402e85ab09e604fc0a781090d15053e07180b3146a2a941318a73060a175c05089908033048c01080530caa13dc00c41318d1a1f540c686e282470d841d38000815f136c0bb400186ce00842488001147e0d8417683a50cf200840298131015e16ac17680211486048c2d9825509920a62057c5f70e2202bc52183b30d4904c6176802100a61c3c32a8a430d56053c3a040b78e361334352400189220d9c0108053000211cc00c403d93fe0e244374001804228fc000401984921c3a000c361074a12441b3836d007a13cc0108053016e16ac1d8800102620d9c2d584f30212006434541098876164c055c85f0716277200cc30505aa0d9c2d584810cf20d84279805302ba00640f885330a0a14f4055865b0bb2128413b820b0402067a055c0ab0ec6042409b81330b260b644ec41318cb202ac32c81090566164c4e040018902077427981ef0bee1c5c388864f0b9a14cc25f80ab0ec614d400e813102660dd400040b78922014c05b82498caa02ac3b18109026e2aa439b4201860a28e417240b780421c3a047c62d0c620edc3e04075877a0eec301403d807a0bb4010836706c209fc03a8989109625d44be801b08fe0cfc2b385630a76141c0aa808f11c6171c249871d1315023e19686711132262c2028a8a80eb00f41b083a506ce09fc01084f7016d00f6010836704fe12a44c4884b12ea26044b0847f00360cfc03a85670a2a00f40638a3501c6023c059824f04020924128403d804228fc1b389751096006c4c4847f04fe0cfc2b0853d06c225f401083bf060a238c16a82a3007a24a2151c94705be2264151895c895312441b083a6876b1e241da879089230d841d285fe88b30a8415a88ec82a7054c0e684588763279c25489fc872f0ec43cb438181422b6c53942258e2e17dc13b86fa83ff1404013c7910782183a010c367004d0066010801883cf24dc49e838b1075079655b88cf07d22832021c1bb0651009e013822500a604fc0aa8329048a19e40dd81e506c20e042568723153205dc0ff83ab05a60ebc01281e7008613ec248878287030d840138225065206ec0db815514860eb41e2835d8bae10ac39041e5804e089419481bb02aa09140f28a9906d60d841d541e584fe0d7432b40a58a521e4a013c2f7072e0b2401381e50702089424780a500ba076c281872306d6152655287470bae0ac61e68720814b029433f836b09f6009c038848f0e46014c158843689530e2443644378bfe1e343c1439786d608941cb800d03b62a943c780e3027e11a42cc80b30952098c53985690b650e5e1b5838106c20bdc1128053048a04fc1cb8a9906fe1b3427d8a7302f609ec16084370a9212462cd85b1077616821cbc225027e19e4122846906d6124453985b303aa0e5c21b45b38ed228b439044918cf2091424880250085124617b813f047a098c2578679092212cc57882d08b43151c2fc8a370df90e06112838106d609fc2478722896312c4126817b152d0e06112836b04fe12b43e7822504fe12b417b8295048a0df42e5813f049e098c3e58a7305860b0421b838107b21f1c2d9884712ea0fc41c885a08fa305ec4c884508f9f0e6c07147cb84c609fc2b48087152e172c0bd8a728b6709fc3e38a97112e10742d945cb8b961b320cfc19f107a0e244a143dd93c60f744f447c7819220b41c788e28f7325d44c583e11309079e1228025128e079a00cc019003a209a3c9ca9702f629023c1c7250fa619623a3c4ef01c50e5e0b783968e7b18bc1e087c68cff009c12e87468b83098c257830a877f13cc3c14225844a0efc0aa44f98b821ada1dfc36b044a0bdc0ed8053154a1e3c2cc84f8844b0dac09f867f077e011439e8225048a009c0f383290376014c1d584968cff04fc13184af0e7a19fc0bb82d28cff1cf41228025128e079c33f478d8b3616c42fc875584ee1bf23a8c6b50ea6133439747318d6e1d541a587308a931ad43a987250a92196227dc4fb0ea1170635686a70b8218fa3c1c8e3102625d239ec2f70cff014c33f85fd8e7a0f042fe4217842e137a3b9c9f507d627c23a3c22514bd1d0e4ba895d131608ec44c4491892204fc0bb867b895e098a134c46f04d119e60038a4c893b2af424e852e8a0314043c681370cdd16ce42388e112ce06b44bb43878b660e1c485838b10610e1e1c38389106d16ce4198905072624522d7c4690cf5119e23484668a0711a42814383875e0e0a290c01f0a4108ee00f823a89ab16bc2d9439580ce017c33c4343802e0d0a0d6c01d035907ae18c84d482cb0c6c0b240a183d6) (ReplayFast.packedGroup 6 0x2a7c54145319396216c1c489c280ab244402a89228a531984565875880e71924039451d891e1c8c2eb842a8a33164c0d5c9db0356205228bc3cf0835064e473819312f50e0e422896712d60e3c1c145158a2a228415b89aa8a2b0a7c15088c6811f18d4047450b8e06273c4cc88ab054e184a1c1c38300e50df60c286aa81fb101c32480fd06f9141e0658344895320b42c9884688ff238c0c98974871b17541e243438686170c4c343439512211c1c6884a82f3123c01782c9024e04a40bc80f509521132039c24f108a25bc3fe894b12ce01cc23f83428a0b20344eb8465138d14060df81bb034113de089811d0cc513ce49a880b1386254428789d289bb164c47144cb891e28c225cc6c7011a185218ec31d097105a6271816881631acc35180b10d59077e0ef82b3856a164c4fa41df8fce0ad415985930a3a037440b88bb127e14cc0318499007214f40ef44c98d560c743a043db87b62432240ca0b11f510de48080c913890fa61a484371202235447d87f5151e142c1f444378fce120421b44bb8fee032440844b986321aa2255c6e706321b5a1d6c09707591216459859310f902f605e864a88eb0c7418b87ba872712141c9868e8847157438f40bd8df2148c3784097817a025a0f3c3870fce079a1b8c42306e10e4e1f28475120e0e4c41a44758b260ad44f4439187220e34418443783e2164c29989c51262298440343e593ca164c48d42a5830e0ccc0cb40dd8b2603741524373862e06243db876b03c2189a06ec59301b90d26417859310ad079e1c384810b2607c40f383730a661264282853d0692186c407433986720b421dfc4370bd50e9e4e888ad07c6270a0cec3d107a61a045614197877e2b7a0cac19d032e070a002c0050329060e41f83a707ca11d40c1449389261f242c983de89531c8c21643db87b620e224bc431070e121c1598593116d0a9647d8997054a271a242c9c10b2623f2240c471090a12044fa449391fa03244e044919206064c4e341b180261c6c38b87110e1e1c5456081b0890f23fc2c989c288e72074402880b0ff601e440c445b934625544f5807913bd11663d384cb062110fe21d843f0d81083e10788ac87c327c4438838914010f765018a0707c227920bac003144903e60ba80f907b9113e36587a9099a1e1221cc749038e1d2a14ec29d09b905f60a787170bee1bec25d866681fb03f40be44378c0e0c6c2fd44238f2a1b0418d877a87d7220415b892687d311c428b43df92a626844ee807913c50f6e1c4891683931c5c2fb86fb03921a921dfc45915c10a7625c8925053a26b2042c3c50c8e12b41cf8084876f1d84362879d0c2607243c54027876e009a122c37f089e02aa0c3c245030d0ef636587a906361e121dbc3bb0a310916122891f056e21f21d3c5a513da232c1f088b88743114419c438b803e005c3f543858d2a033c06887e4870721144b580cd0ff90df61cf81c286eb152c04a809d002203fc20983a1154610e21a9c5f70c0e06342f54145828a0d4a1aec5f90c0a17640e6835c86db17ac30384cd0bf50d76284835c86a703041a9435d8a4a17da076c44101d90d2e256835c86831d0435584cd0e550cfe266870886630ffc229425584aa1ada196c8870be20c42179c88706220a1c18a8011037a06fc02842f18f6a0872177c70f0e561aac1e4874080470b3c2a282d28043008401142e58226137a157c065051d0246234809080eb01d42fe42a391ba0a8c1578970822b048408a40218042196c178865080430bd401042d9897616ea157c2af11bd0ac60328290854723744af429984a2114a12bc317063a1efa12ac6b90c7e0c84353425194b2069a124c4510eee101a122c2b515dd061e2f188fc830721fc2b740ab87061a2c02ec05d015505d64f28813123503e6409891907c2247a06ec2b5053a2692034c5c900d1036e4df89c1070a215a06bc0d710c2061c41340d78312060c45b405d8726219a022c1bd158d010650c896c80030d9c000403f88122a32000c041007e0c140aa80008047004c38582f30c9d0006020803f060a000401182451486027a01fc0410002008c09f803f00ba036c06b809b0126167c2348479027a03e40e18045083602bc0ba40718b72106a01fc0410002008c0388469048a04f433c87b5007e07543ab859d04d20a42020c0dd0002010406b80db00ba11a42a08479027d0376000804101ba0d8427980d701b6017414a802b027e026c12f846908f203e403282d109162b9c50f84b309b2112456783d90e8a015c3e480e313c906660a08361082501161b087aa80830dac000802300e2066402082f70002008c038803f008a014c31b83ab086e13ea020c001004601c4020819994861ed2020c36b05ee000401180710f6a00040118071007e0104022805303aa06640e185bf075612ac24b420b88b60f6c1f583de83df1b2436786c30d960cc436040b7816e1c320aec6770c860d2c33641578c7e193c32983c90cb904263a586af0b6e1cb207bc62b0be60f2431d40e389e6164a032c0fb01ee070a000c36b0001008617787268037237c2c9896680030d9c0004019888a1d32000c001095a1f3c1b68245004228fc00c836109e6019400080e315320e6408486cd03de006c4f389d9120e217c49c853104ad006e54c8399095a055c48e8835121e236423f801b0726)))) (q (q (q (ReplayFast.packedGroup 6 0x181c302830d0bb101361e284610836013412f850d043a030439f8a14809b0d6c1e280c9010e2b8a004c04705ee00141e283af05da00242d4801982ae07343a880ff05b20142004c00508c2006410e82f1001229ca00cc04705be118400282e305ee0f14234850d0426097c11f8019069a10543d58545024e0f3c39a4019878a143411b8213075e11a4176835b003200d419380848033040c198815705de073400c8441053a01340b2870c80a30d4c0ab4047800a0f141348461008e1054182805104c2123c12e84cb057e1c8c286831101820e340df85010796175c21880e3015a061426186ae815b02b4065826501ff1bfc19f86a2815b04a413285f480a30c1420a840906b60f141d7846905da014411e821b028a02b44c8816f03aa0b044628375034102b61ae829508a6073c045845d01fa23944bf87ff131a25e4495858f0b2a005425e81510a7d014620a835b078a11a402881d5015a16a40a280c9012a02742a58011082603fc29540c984c629cc5208083071902b610d821f142a021e0b8854480a303240ba8ad5043e29a40434047800a0c14023805104ba0afc188405188c20014023823d0436106c1ad826908d201440ea811f0846097c04e82f280a30ebc0028461008e08f410d835d08360d6c1e28399049e073c22e80fd0b22165c29a858500a2097c18887a70582114419c405188360f64234824f04c612a4121814105a200d41438097002201440978191064a02b40da8181098a1ad20c8c6a3011a1c020a0c2ed02060cc4160855d0d1d011e20d8005078a0ebc134804703aa047c0a08261091e14040c5c7230719050608f82d108461ba4149808904be10bc032850d014e0d7407e80d581aa115207ec4fb01fa07940e6850881fb1d543924047883611841348005078a0ebc234804701920984247825d03fa0afc391850d01820e3419381bf0382025c28e85d702020f1c07e805709f6038c0a080cb04ca1934140870481971fec06588428283050409440fd878a03f41be414189f6099430482810bb504a61df895081c724f44a4892f111211b411d40c985a20a4c007800b150a087c043c5a914e5011e20d83d9000a0f141d783310592011c14a824f0a1a08dc12f80870192073c1ae40c986821cc4220865d0a121ca2043c35d01c6021c47280c912f1021e065808681c7205406487f8810f20dc0718860809b1ac4517863e80970a9c16e8483125a26742528800808f0bb408182c906ba1a3c3a8889d0b22161419187070c9a148c3824005878a09a423082ff05f6011c1a68415009600140268167046608843da8086800b10541e2834d08c211a40ea800504a209842a58233082615842ac8107884a1f0a002c415078a0d34134846108d2001408384130a9605040fc8086820f292407a81710252156431c404d84d20a341e283af08d20bb42298571021601a4130848f044607e439181450dc210c402681390cbe22b415088a2809b041c0c781911112013445f410b88a60dc41db844f01ee10ec2618277021614a2025c3c5075e09a4176823d0a1a030c2d48545051a08dc12e825f0412012c0ea825106aa040c2178195025e062c22a81e30b1e163402d85ad0b06066c35081eb0d09066e2c384eb09fa138c27a867c8323115c0c7c5df0bce17840e985e88317004c07b81cf03c6016c33b8abb0cd503de00986210c3a182c19085dc809715c4034815c808f0bec1e2846101ee098412f82330a1a0884005804700961ed42b0819b03aa1a24256829b034503de23082fb04d20bfc17683c90836021c2478723071a059c19381bf15c603da0b3c25d091e0c440b9828e810f09a4230823304c608842b0808700160a3c25840f7883609a41d7824f051a142c247825d0e460e340df851d0bae059c0818407078e062c07b80570273197c15b82a7133503de07b805708aa163c2c085510272089413e862483170dc4227864900ae11542c5858d0af6160c0c582770eca1aec0c7875a8317185c2f6841f0c39059e1e28399075e168c2d2805700ef197c22a858d144201dc278866909a211143e640778c92169c046818b032221a4421816700ed169e05e84d10ba1169607b805708aa11142c785510449168e1b8844f0c92015c22a85290b1a09dc2c185ed0c3a063c306450b8466098c520856087930bec13482ff078a0ebc176823d0a1a16a4146823704ba08241ad841b0a8a04d42258354826b142c0ae829d00d2040c32281e3088a04d43d687b307921b4a0aec37100260574187855508821de2285c42f066201a4009830f88aa05742c585550a9e1de435f830f0edd0e161c183850a1516864c3886b0196206a16cc27705b1167e1c28382873b0e74262875e8aef004c2bb86148b3b01a40be427d8a4a188c55685ee844b177c2f2827d0b4505f6112817c8b3328ac139456f815e05dc165867a85e31184178455d89621922020c04106dd046e13184230aba08fc08d45458a1a2a5c323453b8a8a14ea2b6c495044113de53b84f70b4d015602a87f88acf2a9c283c5070975030623083c5071a030410e456380ae0a72172c11d05c9158623083c5071a030411045498e8a16f41ee454583e603244034249837e0e32078c1bf036e105412440df948e2ba407780f101bd14f615a859312f514ee47d85110fe90e9e1d384868a6b237c4b787fd12d2) (ReplayFast.packedGroup 6 0x31c234824f0786036450f87ed0a820cc42138479024a015c01b83d9090e116c23984710a21001613181a914ee12bc0418a9a8007093c001830105fa07d40ec846104d202bc002823d02ce01d420c815f02fa01a40c382af132a0f140df839f15e60c54226825f1496111c1058496800b000c18080af04d211840ec81f505fa0a3420c815f02b2105c002836f12ca1664023801f04a1011e2298269008e1c8c247859c808f2b0c1e8820b076e1cdc03482610155001620b841904d20a340ec81f5078a0d6c0028251010a007e130859c800b0f14134828d08a60014391839f091e1bac034820b00131dfc3cf84cd0d8900162298269051a191c56185370862082c31083b70d5e1cdc034808d04c204e44154003800600140bb80af095e0b0c18840058006122c1278177015e15bc39184af052a0b2c16182cd05fe0bdc26c808907b200141fa8075092500161d783c50a1a0d741fe838d037e174c07f81e10ea1000e2308269000a0024130848f04ba1c8c001817306221e9c18a8719057e0b14147845101e212dc17d80ab04161cda001c009091e1c8c2598261000a0dbc02384cb000610541a6840f011e0c9c1288299159e02ac10584310b4218ba001c009008e132c24780050e460974130836f08c2093c297849d08360f64024817f034e14041f883a9011e0cd40018205052a0afc3a1801f08d5012612e849d08c214bc24784b30e460984193807508c2017419a804902c603fc1a08751064a067c13f859b04ee099c2ba860080bb0ea40df804b86960d02023c009091e0014391825d04c20dbc134846905da0bfc17d822303f20a341378047082a0d342078351011e0c9c0258a9502da11340d2404b824e042c28a8384808f09a4004848f04ba088c13782fb05fe0a340fc800509661c8c130824f05da106c1ec8327008e05fc57181bd037e05ac0b883a907ae023c02e8077032a1454025874280ef02ac03b859f0b421624043827713160a844ae40878ece1db4292866480ef063c30f85250c6501761ec804f0e86007c01ec60f0f2209dc3ae401f833e0ec400f83df01b5007e24c803d0906017411d801f0656200a02ec82907122302027c10307fe02ac3b8866f09ce2b2a023c36f068e011c04780270c7a0ea40df834b026219a4027838300a311d4255404f8982131c3d781cb0dbd011e20d83d904d20a341b7834708c2011c0278335092a14541c1804b9382273c02588aa809f0dbc1a3804708360f64134828d08d20e641a78379075200440df8449079a0d2c0278103065e14544e089cf00970e2c025404f849e169403b859f06e612aa023c41b06e2113c055805d08a20fc422a83a30b1e162c2c885810aae16141ce85770bb90026002836f049e002411e804d00ea011c20a8411069a103c1a8804103aa1d5c44380c4808f08f4023816f03aa1c6420d825f15c5011e03a8461049e0bb402382f702fa106c0c383d902062ba452d8392808f011c182404d85f61b42004c00506de09a4127800905ee0bec0268415069a103c04782a50082013c50f828a809f2a540d8404d80120bec17b800506de09a42308469083601340ea804f00ea0a942cc817c809f2af424e804f14560b9412f823f006a1a42026c009000a106c1ec82fb05ee0dbc1348461049e0bb40288075009a006412f826c80a30024002841b07b20bec17b836f04d2093c176849d04be013603a8051054a159a004c00506de09a4230824f0012259403a8305052a011c1ae8415069a103c1a8804103aa013407e87b9154d0136234826f04be046a020c4530a920102023c24f052a0d7420d83d9154e141c12f852f01f90026002836f04d2093c17682ff04660a343ec8009082a234c207808f054a011405d8a95089a011c055855b04be0f7c24983e707b9011e07c878a808b049c229820b008310f41f2400986de1f641048269051a118420d80410a5e12b411b825f0012075414d8ae28013106c1ec824f026a009c03480dd14b60a741c881310012130424d84a9031212aa004c8f112020a844934005800a011c17b8009091e09742658723008a092418a404588c20f1412e850d091e0814001821d000e098413482910ae6013402282ea809b123c102800704d21c8c20d838d037e14742eb85c48013011c17b8005078a0ebc1348461049e002411e804d069a10543d583c708b2097c0438573028a05f413d80a104ea00d4081857103aa292c21780a7813a163c22a409d85da15342be82bd05760fbc0ef408785be08740bd83d4809b002402383c508d201344c8816f03aa0b8414481c30e32025c12f841b023a00d2026c009047a011c17b8005078a0e641348461009a05f41ad841b010e0b842a1809d04be2ba43d383a0813b0f6416a824f04c60fa412180a1099200d419883f703ce28441bf408782f61f442b1404d85ee0b7c10e817b0fa2002c24a86dc8013011c17b8005078a118400481d5009a051c1a687ab0abe0bac042821d019203040838a14810b030c0548544809b00240ea804705ee00141e28399075e09a423482ed009a16a40be80c90112025404e813d0a860bac0b687390666068c053842f010a035404284fb03ca073422e80d3019607840568705026e021a065c7530e5e0c642bf40ad8b1609ac12587050dfe1c2425f86d4810f07841258705041a138413c40858c02)) (q (ReplayFast.packedGroup 6 0x402f822704560dac028824f04be02941d28699011e00fc0cb803d01560ffc032404f84d219d42d4826f04e613542b4808f04be06fc0e080f5032e104c216804f083501de001816105fe0002039c899130a0f8c4ba40718c861e6435f406d8f32182a032c12702b603bc0ca405584860a1c1ca403f82c20004113822b12ea24a44be88e300aa10341ec8533007e106a02ec1ff068a00ec3c384b880b70584000405584561372028c06d00d60002026c34308fd01061b08002805f1184017403b8ce6177413b8660803f1c243a982770c0d000e00184890076007c39182690616026c12f8261093e04ec21082ff05f60c0c26d836906760c542eb828d0856158c1b881ef08ee156c18d83bd0f3615e433b401f80060134020803b04be000c185871909121c8c1348261093e093c17681d508420bfc17d84db051a0da41af83a5011e0a9400f83d9082a124c1f883f70346294c0b583d6803f004c07b8aed039e092c00f404180060104026c30308410106020803b0006097c130849f05da0c2c1348a8508422ba405782fb04520a3c120831100d2009c026841502150136009804d0092227422740418082000a026c58f0b5a092c14284ec809318742f684cd0c19011e1fe8a87030d010617f84208077000c2108003045a170201cc3a9011d00de122873c806b182c308860d0c32183c0b48616805f0bec2ac8232803f1ea43ba8abb0f39005e01a8017003e004c1e087e1031a1a7200fc02f082a00d400b814f0782071c34f8105003d00d62f583c10d6900be1d7836f08360d342ff401f8782148c3ee401786a61762006c17d047a02da005c1d50a05002628a88ab139e0a9c4cc40059156224445088c100f2230a001c0030016001404d8301015e07d413482ed0816287c0af8419082e114c0ce8ac3041606c421c86ae800b000c0058301015e07d417e826908c2031c2da81a914ee00e405a80b30172074454c8005091e09742658167040a0a340038419082e14742eb843107a6082c01b8009063e0142004c009002500160d480b301722a6405a8a7703a216d40fa82fd0602031c127800514e6265403187690832060c5088447092e1c4a005c00304d2118400680af00160984247825d0b6a06a40708a770e4602d418a8017003e0c14102821d000e2b5a00fc69714ee0c5407383af08d204ec07081a90b6a031c17682fb044607e414684ef020211241e683c7005e00d420a8057006e007c15b829f135900d621880e3006e014432483e1006a095c37286bc806b00d402d8527020a010406b4035808e134c4f9402f8026002420a805500ae1154140858f0f8a19aa004c3710c9210c4071803707c200bc0238008805f035c3d889f2802f002c12e800304c229dc18a80e7075e06a405980b508d2123c391800d018e093c17681030996285c017817906ee0bec27783d909ee0fdc20a83ff079a0d6c00b8057003f00dc00f803504ae1b6a01bc4f300e500d60288649003e11542c785ad006e00d43de403789c2148c55a8686806b1a0c3d681cb0db1007e18c83170179005e00983710c92015c1f084730a620ef422d84a10946119400b832b00762502005c46900060034057826903b6007c0058305006a097c0498099013604f401b82eb00921e9c18a80f1037e293c038404985621d4405b80d9017224840c34037800600d412f809b015e0b7c1888069016d00d613180350b6a06a400284af010602d4050824c8017007c001800d015e09a423080c7049e0bb417d8233041200e412f80930132026c511804d04420dbc01b800b075e0a3c1888069002601241ec841500aa019403b805d085e101c1e382810c8901de21b850508fa14ea032c76f0aaa19b202ec01308aa0c3c2c7858b060e15442a782d7048e13fc35f40558f461e0426686c680930dc400983af049e106c229840900aa10fc02440558c52016a024c1dd041e0ef42518049067a06ac485404980aa07c405181ab0a7220843f885650a4100e60ed85b514ee156200fc00d0006118400f809b024e037c531401f800600342308269003e040c23480af03b6031c12782ed04c606a407380e1000a12bc1d7827b096a0ccc259839b08f60d6c01c83d909ee0fdc20a83ff084e1a3c1c380570a320f8201cc1030836049c2098a4b078e10bc01c865506121c3c2a3809d0b1d00e6176803904ea029a01cc0130c9e1c6c560845702a60f6c09981f2803f0bec1198ab1000a097c04d8a230ad900162da8004801b000c1348461018e11a4127829505fe0bdc006821b003e05dc2b7833709b20b2c16182cd095e026c09d83d90e8a0ff41fa84270926015c1ad83a708e6116c2c98923103e119200fc2ff05ee000c230800d0436031c234801f04c2123c12e82bf099607f40d480e70d2e1c8c18880b909de0ebc22483cd00920f641a0875100ae0f84071805d007211944e180d701621aa202ec4f90fc6202a024c43101c610c41a08649063e0f84107804701ae0952023c04107da1bd4287882080831fc42878692803f0bfc17b800308c2003410d826903b6093c00f82d1008e097c04d8041013211a406c806505260d6c1794047801a11a41318035035212bc04184ef050e093200fc2ff05ee000c230800d052a09a40ed824f00c6001404d801f008303941b78a1b0172103c20a87450081007e04d809904be) (ReplayFast.packedGroup 6 0x1f6a003c00700210056005813e802710640304011940a206c4fb8a09123500363a28014800f0ed41dd8396800b04fc00280af0005001600284d90005001600183d90026122c20083f507fa005c00381f7000a093c391801b084e0f945218056800f005c001840507ea100414a8013049e001c130825f083200041ec8461084201d437780110a5a12ec242814b03c9001e00183fd0dee1064000801707ea135c24584610e460034213826300ae0b1c003831106d9005e00180130916010c0c540138006002c20084d8802301cc55340078b42001c023400f93ee206c48d82db140900360f48252801300a4095400586c20012003c0d1019e1fa2002c35f0469000e09f8003000a001c005803705fe0bdc0ea80090056097c27282d104d21c6414983fb022100260018007006e002c0d387a1000e00dc001800503aa0bdc1348422800b000c003800b006e0014130803307f6069a002c003000e002c24684b3095e00dc253817f049e098c27283d9001201a401383fb00a60fcc3e48005003a07b429c851f021a03ac07489a68013001c005848d096612bc13184e500061c640ea803704d20ac40df83fb0345001e5218003801211841348421001a123c12e84b3001e28ec1028a3f0006001c1948553036e06ec18a84670286008400b8018801f003412e82610012117c007800b057e01d401983110002123c25983630f420fcc5678010801f00342478723065206ec00783af0071003e006825d091e1c8c1308329036e06ec18a800908be000400783f9007a0046228836d06821df42d0400f801a123c19481bb04ba12cc0db831500121c8c130838d009500360048269001e0034005848d094e12cc2578263150a1ed4016809f09be011403e807b07520c5404782a503921c3a006c00f001209a423083290aa6071403a800d0546004427d81e5003e0bd403f84d10a361aac27e80ec80230ca40dd8553049e08f42d7827102ae08dc39882f500de0c7439983170d71003e1348469001e002c01b82f7091a0b4425984af04c62a143da802d065a0a4a007c00f0012117c210826908c2093c19482d3059e06e403a801104c612bc259848d00260a0c443821b06ba03f4198804d0662000423483c506b6150c08a808b007e258c03b865e8027008c53986f305d10046169826908d21ed412f82f100520cb41748022801f002422f8001001e002c17b848d009d003e11e832905a60b3c0dd8269020603cc1388023046e097c10b80750e6204841b6843d08a61bb432f8109099e1ccc35c808d15550026007800b006e0bfc17d848d094e118413484b3095e018c188801104560984019836306b21e841f9801b074a2b3c00480128023003c005848d096612bc134846105f60bfc0318311094e00dc127846904c601a454287b5005a009c01d8045002208e41bc807d07f2016c228847712ae0c1c4d4400f83ea0ca40db81bb001e00940fd826104ba12cc39183150a3a01c42eb838d011e00c401a87df0092096417a85ce8093281c15589cc806b01241b8805b06960d9c2d04031858a00c414b834b06e10096012800f04d20ca40dc81b7038a07d4127805501122a14574825f062a0174036829105520b9c0138049089e00d42b582ac80ab09a4230806504c6019c02f84af061608c4110838105cd00960078269065206ec0fa823d025a08441388209051a08dc12e82a9004e0572007c329036e07d4127846903ee24ec167802500aa03cc1ec8121042a00c4198805d0fda10a403c808f001e02041b0806480f3015c1f2407789d22632038c723071a0ea2037c8f5136626bc269859280db0d941b3823480ab09a407981f7052601b4032805504c501b613480f3052629a412f807d062900960fb893b0fe600a401280658b8208d2031c28f02e60a3202ec36b11f100d645389bd11ee0be44db4013811e004c02b803480b7016c34d4015940e246c4a289cd140a206c23e82b50029016e21984430d91014e016803d008a06fc0dd81a31509013e259846104d2090405f8466806b168401a40478ffe0334426404588d20d5c1d683c4807f00fc4c6404186ca002a01fc7ff11ca0b6c4bf403d86ae195a01dc4df044100de018800b8006002c117805a80371c8c1d2808e801f025c1d5400b8006058400082690082093c03b803b007a0bec4ca828f051a003c07d823d0016097c18a400b84d219d40b0800100ce017c115836b00a20bb4005803707b2101c228841d007e009c0228131008e130400d81930a7a0adc43a4047808e1e94248404785660faa022c045069212041c788a90572271a022c045008e27bc45d8865035a2432023c593071e20e2022c2b7056a208c1c7887a807f10541ec8161000208ac1b5805100a60bb401f804700b900de22980450416284401b403d80ce017c115806300de03cc199839501420254131403b84d201dc33a800302c20004033805f044e08ac1b5805108d20104029824f05da013c03482fb004e00fc032803b007a01b40b6800b012a075412f8395034601c41ec844b07e20dfc249407182c2106c2268517033101b6013806d00e21d8c0d983b280cb16a4137827309aa08f42b4825f0a02048c1b8404f84d201dc33a800302c20004033805f044e08ac1b5805108d2010417682fb009e01941318ae9012a0e540a681130332106a032c00302c2))) (q (q (ReplayFast.packedGroup 3 0x1cec220874e800700b400a8002800f031c5738006802b10040d7400f9376281c00784e91409000651d82ff000a00540158000802710cc21a400186c6002400080e6801b0034020813e801b0034009833b03b6080c0174013840e039c006c36300290026035800d0832075c00b80130232045c08780e70122002200bc00d0832075c0098119002e024400c40098626002200cc0d90011005e006851314ee02cc05a81d08027004c12d800c80271a5c006c55303ea105c035813f0832075c0a4801506c60d94234830105fa080c0098a131476114c20586410676016400b8219079a10c4006401781660e6c1bd846308de) (ReplayFast.packedGroup 2 0xd8c00b8007005a0054001800d000200241b2835915a60cec21483f30fda031c21e82010e8a0ee4008401784b6000a003c363002e001c001800d00020d941ac8ae7052a004c06387450021005e1fd844c800f12341b18003005a0054006800106ca0d64507840307f6004c573800d0e8a0ee400340138026)) (q (ReplayFast.packedGroup 1 0x4fc028800b06c6039c000802d002a0d941ac848d027e1fbc25984a706c629e41d2824f04c201b456780130e8a003a000c00300020fec12d84528003) (ReplayFast.packedGroup 0 0x502aa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15409 : (runProg 6 (evenMask 217) (s15409,get4 s15409 0) p15409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h48 h88 h94 h96 h100 h102 h108 h118 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s15409 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6807 u94 94),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z911,Z7812,Z911,Z911⟩,(R u108 Z2176 108),(R Z4778 u20 20)⟩,⟨⟨(R u65 Z227 65),Z7050,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1260,(R u49 Z2545 49),Z4995⟩,⟨⟨Z455,(R Z7245 u94 94),Z455,Z455⟩,(R u96 Z1432 96),(R (R u63 (R Z3247 u47 47) 63) u64 64),(R (R Z5213 u20 20) u102 102)⟩,⟨⟨Z679,(R Z7539 u88 88),Z679,Z679⟩,Z1925,Z3719,Z5526⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6880,(R u1 Z45 1),(R u1 Z45 1)⟩,Z969,(R Z2319 u47 47),Z4831⟩,⟨⟨(R Z297 u102 102),Z7100,(R Z297 u102 102),(R Z297 u102 102)⟩,Z1295,Z2652,(R (R Z5056 u124 124) u126 126)⟩,⟨⟨Z505,Z7282,Z505,Z505⟩,(R u63 (R u15 Z1569 15) 63),Z3420,(R Z5239 u20 20)⟩,⟨⟨(R Z718 u94 94),Z7590,(R Z718 u94 94),(R Z718 u94 94)⟩,Z2010,Z3829,(R Z5575 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6939,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1053,(R u48 Z2362 48),Z4906⟩,⟨⟨(R u79 Z344 79),Z7145,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1317,Z2878,(R Z5106 u102 102)⟩,⟨⟨(R u79 Z551 79),Z7366,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1736 u36 36),Z3506,(R (R (R Z5284 u20 20) u102 102) u126 126)⟩,⟨⟨(R u79 Z751 79),(R Z7690 u94 94),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u48 Z2050 48),Z3879,(R (R Z5793 u102 102) u120 120)⟩⟩,⟨⟨⟨Z178,Z6997,Z178,Z178⟩,(R u118 Z1121 118),(R u113 Z2525 113),Z4952⟩,⟨⟨(R Z400 u88 88),(R Z7205 u88 88),(R Z400 u88 88),(R Z400 u88 88)⟩,Z1370,(R u63 Z3024 63),(R Z5160 u102 102)⟩,⟨⟨(R u108 Z611 108),(R Z7505 u88 88),(R u108 Z611 108),(R u108 Z611 108)⟩,(R u108 (R u100 Z1853 100) 108),Z3632,Z5424⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7745,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2144,Z4739,(R (R (R Z5872 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6832 u94 94),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,Z7839,Z917,Z917⟩,Z2189,Z4807⟩,⟨⟨Z247,Z7064,Z247,Z247⟩,Z1273,(R u118 (R u113 Z2568 113) 118),(R Z5021 u102 102)⟩,⟨⟨Z475,Z7251,Z475,Z475⟩,Z1453,Z3326,(R (R Z5221 u20 20) u126 126)⟩,⟨⟨Z691,(R Z7549 u88 88),Z691,Z691⟩,Z1931,Z3756,(R Z5551 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6894,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1005,(R (R Z2344 u111 111) u125 125),Z4842⟩,⟨⟨(R u15 Z302 15),(R Z7118 u94 94),(R u15 Z302 15),(R u15 Z302 15)⟩,Z1299,(R (R Z2695 u120 120) u124 124),(R Z5061 u20 20)⟩,⟨⟨Z509,(R Z7313 u88 88),Z509,Z509⟩,(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),Z3452,(R (R Z5246 u20 20) u126 126)⟩,⟨⟨(R Z723 u94 94),Z7614,(R Z723 u94 94),(R Z723 u94 94)⟩,(R (R Z2027 u111 111) u119 119),Z3854,(R (R Z5585 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6951 u88 88),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1072,Z2368,Z4916⟩,⟨⟨Z356,Z7159,Z356,Z356⟩,Z1328,(R u113 Z2947 113),Z5110⟩,⟨⟨Z565,Z7394,Z565,Z565⟩,(R Z1788 u36 36),Z3536,(R (R Z5296 u20 20) u124 124)⟩,⟨⟨(R u15 Z760 15),(R Z7705 u94 94),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2108,Z4094,(R (R Z5800 u102 102) u124 124)⟩⟩,⟨⟨⟨Z184,Z7012,Z184,Z184⟩,Z1153,(R u113 Z2529 113),(R Z4964 u124 124)⟩,⟨⟨(R u1 Z414 1),Z7215,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1392 u95 95) u123 123),Z3086,(R Z5170 u124 124)⟩,⟨⟨(R u15 Z634 15),(R (R Z7513 u88 88) u94 94),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u108 (R u100 Z1861 100) 108),Z3642,(R Z5441 u124 124)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7753,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2154,(R Z4750 u126 126),Z6727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6841,(R u65 Z34 65),(R u65 Z34 65)⟩,Z948,(R u108 Z2224 108),Z4818⟩,⟨⟨Z275,Z7075,Z275,Z275⟩,Z1286,(R u113 Z2575 113),(R Z5033 u120 120)⟩,⟨⟨Z491,Z7261,Z491,Z491⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),Z3352,(R Z5227 u20 20)⟩,⟨⟨Z696,(R Z7567 u94 94),Z696,Z696⟩,Z1939,Z3761,(R (R Z5556 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6907,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1018 u88 88),(R u48 Z2349 48),(R (R Z4873 u102 102) u120 120)⟩,⟨⟨(R u15 Z320 15),(R Z7127 u94 94),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1304,(R u113 Z2745 113),(R Z5067 u20 20)⟩,⟨⟨(R u15 Z513 15),(R Z7343 u94 94),(R u15 Z513 15),(R u15 Z513 15)⟩,(R u49 (R u1 Z1679 1) 49),Z3467,(R (R Z5256 u20 20) u124 124)⟩,⟨⟨(R u15 Z732 15),(R Z7636 u94 94),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u48 Z2032 48),Z3863,(R Z5640 u120 120)⟩⟩,⟨⟨⟨Z139,Z6972,Z139,Z139⟩,Z1077,(R (R (R Z2398 u102 102) u112 112) u126 126),(R Z4924 u20 20)⟩,⟨⟨Z372,Z7169,Z372,Z372⟩,(R Z1339 u94 94),Z2978,Z5120⟩,⟨⟨(R Z588 u44 44),(R Z7440 u94 94),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u100 Z1800 100),Z3575,(R (R (R Z5310 u20 20) u120 120) u124 124)⟩,⟨⟨(R u79 Z785 79),(R Z7719 u94 94),(R u79 Z785 79),(R u79 Z785 79)⟩,Z2130,(R Z4414 u124 124),(R (R Z5810 u102 102) u126 126)⟩⟩,⟨⟨⟨Z188,Z7031,Z188,Z188⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),(R u113 Z2535 113),Z4972⟩,⟨⟨(R u65 Z437 65),Z7224,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1398,(R u63 Z3128 63),(R Z5182 u126 126)⟩,⟨⟨(R u79 Z648 79),(R (R Z7521 u88 88) u94 94),(R u79 Z648 79),(R u79 Z648 79)⟩,Z1871,Z3672,(R Z5512 u102 102)⟩,⟨⟨(R Z887 u20 20),Z7763,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u108 Z2163 108),Z4761,Z6744⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6859,(R u1 Z41 1),(R u1 Z41 1)⟩,Z964,(R u108 (R u100 Z2283 100) 108),(R Z4823 u120 120)⟩,⟨⟨Z285,(R Z7088 u88 88),Z285,Z285⟩,Z1290,(R u49 Z2598 49),(R Z5041 u126 126)⟩,⟨⟨Z497,Z7272,Z497,Z497⟩,Z1507,Z3399,(R (R Z5233 u20 20) u124 124)⟩,⟨⟨Z706,(R Z7581 u94 94),Z706,Z706⟩,Z1977,Z3793,(R Z5564 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6916,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1046,Z2356,(R Z4888 u126 126)⟩,⟨⟨(R u79 Z335 79),Z7134,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1308,(R u63 Z2814 63),(R (R Z5072 u20 20) u126 126)⟩,⟨⟨(R u15 Z531 15),Z7355,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u113 (R u65 Z1705 65) 113),Z3495,(R (R Z5279 u20 20) u102 102)⟩,⟨⟨(R u79 Z743 79),Z7660,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2040,Z3874,(R (R Z5678 u102 102) u124 124)⟩⟩,⟨⟨⟨Z172,(R Z6985 u94 94),Z172,Z172⟩,Z1093,(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64),(R (R Z4934 u20 20) u120 120)⟩,⟨⟨Z383,Z7181,Z383,Z383⟩,Z1363,(R (R Z3012 u124 124) u126 126),Z5132⟩,⟨⟨(R u108 Z601 108),Z7485,(R u108 Z601 108),(R u108 Z601 108)⟩,(R u108 (R u100 Z1846 100) 108),Z3595,Z5418⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z7734,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,Z2136,(R Z4734 u20 20),(R (R Z5836 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z7042 u94 94),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1198,(R u113 Z2540 113),(R Z4982 u102 102)⟩,⟨⟨(R u65 Z447 65),Z7237,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1422,(R (R Z3201 u54 54) u64 64),(R (R Z5192 u124 124) u126 126)⟩,⟨⟨(R u79 Z659 79),(R Z7527 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,Z1913,Z3686,(R Z5520 u126 126)⟩,⟨⟨Z902,Z7781,Z902,Z902⟩,Z2167,(R Z4771 u20 20),Z6760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6811,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z913,Z7819,Z913,Z913⟩,(R u108 Z2177 108),(R (R Z4781 u20 20) u120 120)⟩,⟨⟨(R u65 Z232 65),Z7052,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1262,(R u49 Z2549 49),Z4996⟩,⟨⟨Z459,(R Z7247 u94 94),Z459,Z459⟩,(R u96 Z1437 96),Z3317,(R Z5215 u20 20)⟩,⟨⟨Z688,(R Z7542 u88 88),Z688,Z688⟩,Z1926,Z3733,Z5527⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6884,(R u65 Z62 65),(R u65 Z62 65)⟩,Z998,Z2326,Z4832⟩,⟨⟨(R Z298 u102 102),Z7103,(R Z298 u102 102),(R Z298 u102 102)⟩,Z1296,Z2658,(R Z5058 u20 20)⟩,⟨⟨Z506,Z7287,Z506,Z506⟩,(R u63 (R u15 Z1572 15) 63),Z3432,(R Z5242 u20 20)⟩,⟨⟨(R Z720 u94 94),Z7593,(R Z720 u94 94),(R Z720 u94 94)⟩,Z2016,Z3830,(R Z5576 u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6942,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1057,(R u48 Z2363 48),Z4907⟩,⟨⟨(R u79 Z346 79),Z7152,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1318,(R (R Z2880 u54 54) u64 64),Z5107⟩,⟨⟨(R u79 Z555 79),Z7370,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1737,Z3517,(R Z5285 u20 20)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z7693 u94 94),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,(R u100 Z2063 100),Z3880,(R (R Z5795 u102 102) u126 126)⟩⟩,⟨⟨⟨Z179,Z6998,Z179,Z179⟩,(R (R Z1123 u88 88) u94 94),(R u113 Z2526 113),Z4953⟩,⟨⟨(R Z403 u88 88),(R Z7208 u88 88),(R Z403 u88 88),(R Z403 u88 88)⟩,Z1375,(R u63 Z3025 63),(R (R Z5162 u102 102) u120 120)⟩,⟨⟨Z618,(R Z7508 u88 88),Z618,Z618⟩,(R u108 (R u100 Z1855 100) 108),Z3633,(R Z5429 u124 124)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7748,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2145,Z4744,Z6713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6835 u94 94),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z939 u20 20),Z7841,(R Z939 u20 20),(R Z939 u20 20)⟩,(R (R Z2212 u44 44) u47 47),Z4813⟩,⟨⟨Z261,Z7067,Z261,Z261⟩,Z1280,(R u118 (R u113 Z2572 113) 118),(R Z5022 u102 102)⟩,⟨⟨Z478,Z7253,Z478,Z478⟩,Z1455,Z3328,(R Z5222 u20 20)⟩,⟨⟨Z693,(R Z7551 u88 88),Z693,Z693⟩,Z1933,Z3758,(R Z5552 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6897,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1010,(R (R Z2345 u111 111) u125 125),Z4843⟩,⟨⟨(R u15 Z305 15),(R Z7121 u94 94),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1301,(R u49 Z2719 49),(R (R Z5064 u20 20) u102 102)⟩,⟨⟨Z510,(R Z7316 u88 88),Z510,Z510⟩,(R u49 (R u1 Z1669 1) 49),Z3456,(R (R Z5249 u20 20) u102 102)⟩,⟨⟨(R u15 Z726 15),Z7617,(R u15 Z726 15),(R u15 Z726 15)⟩,(R (R Z2028 u111 111) u119 119),Z3858,(R (R Z5586 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6952 u88 88),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1074,Z2381,(R Z4920 u126 126)⟩,⟨⟨Z365,Z7160,Z365,Z365⟩,Z1329,(R u113 Z2958 113),(R Z5112 u120 120)⟩,⟨⟨Z579,(R (R Z7400 u88 88) u94 94),Z579,Z579⟩,(R Z1789 u36 36),Z3557,(R (R Z5297 u20 20) u126 126)⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z7708 u94 94),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,Z2110,Z4096,(R (R Z5801 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z7018,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1154,(R u113 Z2530 113),Z4966⟩,⟨⟨(R u1 Z415 1),(R Z7216 u94 94),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1393 u95 95) u123 123),(R (R Z3094 u44 44) u64 64),Z5173⟩,⟨⟨(R u79 Z645 79),(R (R Z7515 u88 88) u94 94),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u108 (R u100 Z1862 100) 108),Z3649,(R Z5445 u102 102)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7755,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2155,(R Z4751 u20 20),(R Z6737 u94 94)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6842,Z35,Z35⟩,Z949,(R (R Z2241 u111 111) u123 123),Z4819⟩,⟨⟨Z276,Z7078,Z276,Z276⟩,Z1287,(R u113 Z2576 113),Z5037⟩,⟨⟨Z492,Z7265,Z492,Z492⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),Z3359,(R Z5228 u20 20)⟩,⟨⟨Z697,Z7571,Z697,Z697⟩,Z1942,Z3762,(R (R Z5557 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6909,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1019 u88 88),(R u48 Z2350 48),(R (R Z4874 u102 102) u124 124)⟩,⟨⟨(R u79 Z328 79),Z7130,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1305,(R (R (R u118 (R Z2800 u102 102) 118) u120 120) u126 126),(R Z5068 u20 20)⟩,⟨⟨(R u15 Z517 15),(R Z7346 u94 94),(R u15 Z517 15),(R u15 Z517 15)⟩,(R u113 (R u65 Z1695 65) 113),Z3488,(R (R Z5257 u20 20) u126 126)⟩,⟨⟨(R u15 Z735 15),(R Z7642 u94 94),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2033,Z3866,(R Z5642 u126 126)⟩⟩,⟨⟨⟨Z141,Z6974,Z141,Z141⟩,Z1079,(R (R (R Z2400 u102 102) u112 112) u126 126),(R Z4925 u20 20)⟩,⟨⟨Z375,Z7171,Z375,Z375⟩,(R Z1340 u94 94),Z2981,Z5121⟩,⟨⟨(R Z589 u44 44),Z7446,(R Z589 u44 44),(R Z589 u44 44)⟩,Z1809,Z3578,(R (R (R Z5311 u20 20) u120 120) u126 126)⟩,⟨⟨(R u79 Z786 79),(R Z7727 u94 94),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2133,(R Z4415 u124 124),(R (R (R Z5814 u102 102) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z7033,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),(R u113 Z2536 113),(R Z4976 u120 120)⟩,⟨⟨(R u65 Z440 65),Z7226,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1404,(R u63 Z3140 63),(R Z5185 u124 124)⟩,⟨⟨(R u79 Z656 79),(R Z7523 u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1873,Z3680,Z5514⟩,⟨⟨(R Z888 u20 20),Z7765,(R Z888 u20 20),(R Z888 u20 20)⟩,(R u108 Z2164 108),Z4762,Z6747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6865,(R u1 Z42 1),(R u1 Z42 1)⟩,Z965,(R (R (R u108 Z2291 108) u112 112) u124 124),(R Z4824 u124 124)⟩,⟨⟨Z287,(R Z7091 u88 88),Z287,Z287⟩,Z1292,(R u49 Z2610 49),(R Z5050 u126 126)⟩,⟨⟨Z502,Z7274,Z502,Z502⟩,Z1510,Z3412,(R (R Z5234 u20 20) u126 126)⟩,⟨⟨Z708,(R Z7584 u94 94),Z708,Z708⟩,(R Z2001 u47 47),Z3794,(R Z5565 u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6922,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1048,(R u48 Z2359 48),(R Z4893 u126 126)⟩,⟨⟨(R u79 Z340 79),Z7136,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1311,(R u63 Z2815 63),Z5088⟩,⟨⟨(R u79 Z539 79),Z7356,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1712,Z3496,(R (R Z5280 u20 20) u102 102)⟩,⟨⟨(R u79 Z744 79),Z7669,(R u79 Z744 79),(R u79 Z744 79)⟩,(R u48 Z2044 48),Z3875,(R (R Z5679 u102 102) u126 126)⟩⟩,⟨⟨⟨Z173,(R Z6988 u94 94),Z173,Z173⟩,Z1108,(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R Z4935 u20 20) u124 124)⟩,⟨⟨Z390,Z7195,Z390,Z390⟩,Z1364,(R (R Z3013 u124 124) u126 126),(R Z5136 u124 124)⟩,⟨⟨Z605,(R (R Z7490 u88 88) u94 94),Z605,Z605⟩,(R u108 (R u100 Z1849 100) 108),Z3596,Z5419⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z7737,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,Z2141,Z4736,(R (R Z5837 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7043,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1235,Z2541,Z4984⟩,⟨⟨(R u65 Z449 65),(R Z7238 u94 94),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1425 96),(R (R Z3203 u54 54) u64 64),(R Z5208 u20 20)⟩,⟨⟨(R u79 Z660 79),(R Z7530 u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,(R Z1919 u102 102),Z3697,(R Z5523 u102 102)⟩,⟨⟨Z903,Z7799,Z903,Z903⟩,(R u108 Z2173 108),(R Z4772 u20 20),Z6789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6814,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z914,Z7827,Z914,Z914⟩,(R u108 Z2178 108),(R (R Z4782 u20 20) u124 124)⟩,⟨⟨(R u65 Z238 65),Z7058,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1264,(R u49 Z2550 49),(R Z5000 u124 124)⟩,⟨⟨Z471,Z7249,Z471,Z471⟩,(R Z1444 u124 124),Z3318,(R Z5216 u20 20)⟩,⟨⟨Z689,(R Z7546 u88 88),Z689,Z689⟩,Z1928,Z3735,(R Z5529 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6887 u88 88),(R u65 Z63 65),(R u65 Z63 65)⟩,Z999,Z2339,(R Z4836 u124 124)⟩,⟨⟨(R Z299 u102 102),Z7106,(R Z299 u102 102),(R Z299 u102 102)⟩,Z1297,(R (R Z2670 u20 20) u36 36),(R Z5059 u20 20)⟩,⟨⟨Z507,Z7289,Z507,Z507⟩,(R u63 (R u15 Z1573 15) 63),Z3434,(R (R Z5244 u20 20) u120 120)⟩,⟨⟨(R Z721 u94 94),Z7596,(R Z721 u94 94),(R Z721 u94 94)⟩,(R (R Z2024 u111 111) u119 119),Z3831,(R Z5579 u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6948 u88 88) u94 94),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1058,(R u48 Z2364 48),(R Z4912 u102 102)⟩,⟨⟨Z349,Z7154,Z349,Z349⟩,Z1322,(R (R Z2883 u54 54) u64 64),Z5108⟩,⟨⟨(R u79 Z556 79),Z7379,(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1763 u102 102),Z3521,(R (R Z5289 u20 20) u120 120)⟩,⟨⟨Z758,(R Z7694 u94 94),Z758,Z758⟩,(R (R (R Z2080 u102 102) u112 112) u120 120),Z3881,(R Z5797 u102 102)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z7000,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1130,(R u113 Z2527 113),(R Z4957 u102 102)⟩,⟨⟨(R Z404 u88 88),(R Z7211 u88 88),(R Z404 u88 88),(R Z404 u88 88)⟩,(R (R Z1389 u95 95) u123 123),(R u63 Z3036 63),(R (R Z5163 u102 102) u124 124)⟩,⟨⟨(R u15 Z621 15),(R Z7511 u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u108 (R u100 Z1858 100) 108),Z3639,(R Z5430 u126 126)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z7750,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2146,Z4745,(R Z6720 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6838 u94 94),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),Z7850,(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R Z2214 u44 44) u47 47),Z4814⟩,⟨⟨Z262,Z7072,Z262,Z262⟩,Z1283,(R u118 (R u113 Z2573 113) 118),(R (R Z5026 u102 102) u120 120)⟩,⟨⟨Z484,Z7256,Z484,Z484⟩,Z1470,Z3335,(R Z5223 u20 20)⟩,⟨⟨Z694,(R Z7561 u88 88),Z694,Z694⟩,Z1935,Z3759,(R Z5553 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6903 u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1011,(R (R Z2347 u111 111) u125 125),(R Z4868 u102 102)⟩,⟨⟨(R u15 Z308 15),(R Z7124 u94 94),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1302,(R u118 (R u113 Z2732 113) 118),(R Z5065 u20 20)⟩,⟨⟨Z511,(R Z7321 u94 94),Z511,Z511⟩,(R u49 (R u1 Z1675 1) 49),Z3458,(R Z5251 u20 20)⟩,⟨⟨(R u15 Z727 15),Z7629,(R u15 Z727 15),(R u15 Z727 15)⟩,(R (R Z2029 u111 111) u119 119),Z3860,Z5592⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6955 u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1075,(R (R (R Z2395 u102 102) u112 112) u126 126),(R Z4922 u20 20)⟩,⟨⟨Z366,Z7162,Z366,Z366⟩,Z1330,Z2965,(R Z5113 u124 124)⟩,⟨⟨Z586,(R Z7404 u88 88),Z586,Z586⟩,(R u100 Z1796 100),Z3566,(R (R Z5302 u20 20) u126 126)⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z7714 u94 94),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,Z2116,(R Z4199 u20 20),(R (R Z5806 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z7019,(R u100 Z186 100),(R u100 Z186 100)⟩,(R (R Z1176 u88 88) u95 95),(R u113 Z2532 113),Z4967⟩,⟨⟨(R u1 Z426 1),Z7220,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1394,(R (R Z3096 u44 44) u64 64),(R Z5177 u126 126)⟩,⟨⟨(R u79 Z646 79),(R (R Z7518 u88 88) u94 94),(R u79 Z646 79),(R u79 Z646 79)⟩,(R u108 (R u100 Z1864 100) 108),Z3651,(R (R Z5479 u102 102) u124 124)⟩,⟨⟨(R Z885 u20 20),Z7756,(R Z885 u20 20),(R Z885 u20 20)⟩,Z2156,Z4754,Z6738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6844,(R u1 Z38 1),(R u1 Z38 1)⟩,Z951,(R u108 (R u100 Z2270 100) 108),Z4820⟩,⟨⟨Z281,(R (R Z7084 u88 88) u94 94),Z281,Z281⟩,Z1288,(R u113 Z2577 113),(R Z5039 u120 120)⟩,⟨⟨Z495,Z7268,Z495,Z495⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),Z3380,(R Z5230 u20 20)⟩,⟨⟨Z702,Z7577,Z702,Z702⟩,(R Z1948 u54 54),Z3763,(R (R Z5558 u102 102) u126 126)⟩⟩,⟨⟨⟨Z87,Z6910,Z87,Z87⟩,(R Z1022 u88 88),(R u48 Z2351 48),(R Z4880 u120 120)⟩,⟨⟨(R u79 Z331 79),Z7131,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1306,(R (R (R u118 (R Z2803 u102 102) 118) u120 120) u126 126),(R (R Z5070 u20 20) u120 120)⟩,⟨⟨(R u15 Z518 15),(R Z7349 u94 94),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u113 (R u65 Z1701 65) 113),Z3489,(R (R Z5277 u20 20) u102 102)⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z7644,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,(R u48 Z2038 48),Z3868,(R (R Z5652 u124 124) u126 126)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z6975,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1082,(R (R u48 (R (R Z2475 u44 44) u47 47) 48) u64 64),(R (R Z4928 u20 20) u102 102)⟩,⟨⟨Z377,(R Z7177 u94 94),Z377,Z377⟩,Z1341,Z2984,(R Z5125 u124 124)⟩,⟨⟨(R Z590 u44 44),Z7449,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1817,Z3579,(R (R (R Z5312 u20 20) u124 124) u126 126)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z7729 u94 94),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,Z2134,(R Z4416 u124 124),(R (R (R Z5815 u102 102) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7039 u88 88),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1186,(R u113 Z2537 113),(R Z4977 u124 124)⟩,⟨⟨(R u65 Z441 65),(R Z7227 u94 94),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1410,(R (R Z3198 u54 54) u64 64),(R Z5186 u126 126)⟩,⟨⟨(R u79 Z657 79),(R Z7524 u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1875,Z3682,(R Z5518 u120 120)⟩,⟨⟨Z889,Z7767,Z889,Z889⟩,(R u108 Z2165 108),(R Z4769 u20 20),(R Z6753 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6870,(R u1 Z43 1),(R u1 Z43 1)⟩,Z966,Z2295,(R Z4825 u126 126)⟩,⟨⟨Z290,(R Z7094 u88 88),Z290,Z290⟩,Z1293,(R u113 Z2636 113),(R (R Z5054 u120 120) u124 124)⟩,⟨⟨Z503,Z7275,Z503,Z503⟩,Z1519,Z3417,(R Z5235 u20 20)⟩,⟨⟨Z710,(R Z7585 u94 94),Z710,Z710⟩,(R Z2002 u47 47),Z3823,(R Z5569 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6925,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1051,(R u48 Z2360 48),(R (R Z4901 u120 120) u124 124)⟩,⟨⟨(R u79 Z341 79),Z7138,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1312,(R u63 Z2826 63),(R Z5100 u124 124)⟩,⟨⟨(R u79 Z543 79),Z7358,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1730,Z3498,(R (R (R Z5282 u20 20) u102 102) u120 120)⟩,⟨⟨(R u79 Z747 79),Z7672,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u48 Z2045 48),Z3876,(R Z5695 u120 120)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z6993,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u118 Z1109 118),(R (R u48 (R (R Z2479 u44 44) u47 47) 48) u64 64),(R (R Z4936 u20 20) u126 126)⟩,⟨⟨Z392,(R Z7203 u88 88),Z392,Z392⟩,Z1366,(R (R Z3014 u124 124) u126 126),(R Z5158 u102 102)⟩,⟨⟨(R u108 Z606 108),(R Z7494 u88 88),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u100 Z1851 100),Z3613,(R Z5422 u102 102)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7741,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2142,Z4737,(R (R Z5861 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7046,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1236,(R u49 Z2543 49),(R Z4990 u126 126)⟩,⟨⟨(R u65 Z450 65),(R Z7241 u94 94),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1426 96),(R u63 Z3237 63),(R Z5209 u20 20)⟩,⟨⟨Z669,(R Z7532 u88 88),Z669,Z669⟩,(R Z1920 u102 102),Z3710,Z5524⟩,⟨⟨Z907,Z7800,Z907,Z907⟩,(R u108 Z2174 108),(R (R Z4775 u20 20) u102 102),(R (R Z6795 u88 88) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6829 u94 94),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z915,Z7829,Z915,Z915⟩,Z2187,(R (R Z4783 u20 20) u126 126)⟩,⟨⟨(R u65 Z239 65),Z7062,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1267,(R u49 Z2551 49),(R Z5001 u126 126)⟩,⟨⟨Z472,Z7250,Z472,Z472⟩,Z1452,Z3320,(R (R Z5220 u20 20) u124 124)⟩,⟨⟨Z690,(R Z7548 u88 88),Z690,Z690⟩,Z1929,Z3739,(R Z5530 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6891,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1004,(R (R Z2342 u111 111) u125 125),(R Z4840 u102 102)⟩,⟨⟨Z300,Z7111,Z300,Z300⟩,Z1298,(R (R Z2671 u20 20) u36 36),(R Z5060 u20 20)⟩,⟨⟨Z508,Z7291,Z508,Z508⟩,(R u128 (R u96 Z1651 96) 128),Z3437,(R (R Z5245 u20 20) u124 124)⟩,⟨⟨(R Z722 u94 94),Z7612,(R Z722 u94 94),(R Z722 u94 94)⟩,(R Z2025 u111 111),Z3832,(R (R Z5584 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6949 u88 88),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1063,Z2367,Z4914⟩,⟨⟨Z353,Z7157,Z353,Z353⟩,Z1323,(R u49 Z2932 49),Z5109⟩,⟨⟨(R u79 Z557 79),Z7387,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1765,Z3524,(R Z5293 u20 20)⟩,⟨⟨(R u15 Z759 15),(R Z7696 u94 94),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2083,Z3882,(R (R Z5799 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z7009,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1135,(R u113 Z2528 113),Z4959⟩,⟨⟨(R Z405 u88 88),(R Z7214 u88 88),(R Z405 u88 88),(R Z405 u88 88)⟩,(R (R Z1390 u95 95) u123 123),(R u63 Z3037 63),(R (R Z5164 u102 102) u126 126)⟩,⟨⟨(R u15 Z622 15),(R (R Z7512 u88 88) u94 94),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u108 (R u100 Z1859 100) 108),Z3641,(R Z5434 u102 102)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7751,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2153,(R Z4749 u124 124),Z6721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6839,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z941 u20 20),(R u108 Z2217 108),(R Z4817 u102 102)⟩,⟨⟨Z270,Z7074,Z270,Z270⟩,Z1285,(R u118 (R u113 Z2574 113) 118),(R (R Z5028 u102 102) u126 126)⟩,⟨⟨Z486,Z7258,Z486,Z486⟩,Z1471,Z3351,(R (R Z5226 u20 20) u102 102)⟩,⟨⟨Z695,(R Z7563 u88 88),Z695,Z695⟩,Z1937,Z3760,(R Z5554 u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6906 u94 94),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1016,Z2348,(R Z4869 u102 102)⟩,⟨⟨(R u15 Z309 15),(R Z7125 u94 94),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1303,(R u118 (R u113 Z2733 113) 118),(R Z5066 u20 20)⟩,⟨⟨Z512,Z7328,Z512,Z512⟩,(R u49 (R u1 Z1678 1) 49),Z3460,(R (R Z5255 u20 20) u120 120)⟩,⟨⟨(R u15 Z731 15),(R Z7633 u94 94),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2030,Z3861,(R Z5619 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6958 u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,(R (R Z2396 u102 102) u112 112),(R Z4923 u20 20)⟩,⟨⟨Z369,Z7167,Z369,Z369⟩,(R Z1336 u94 94),Z2977,(R Z5114 u126 126)⟩,⟨⟨(R Z587 u44 44),(R Z7437 u94 94),(R Z587 u44 44),(R Z587 u44 44)⟩,(R u100 Z1798 100),Z3572,(R (R Z5306 u20 20) u126 126)⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z7717 u94 94),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,Z2122,(R Z4413 u124 124),(R (R Z5808 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z7021,(R u100 Z187 100),(R u100 Z187 100)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),(R u113 Z2534 113),(R Z4970 u102 102)⟩,⟨⟨(R u65 Z434 65),Z7223,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1397,(R u63 Z3127 63),(R Z5181 u124 124)⟩,⟨⟨(R u79 Z647 79),(R (R Z7519 u88 88) u94 94),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u100 Z1867 100),Z3668,Z5509⟩,⟨⟨(R Z886 u20 20),Z7758,(R Z886 u20 20),(R Z886 u20 20)⟩,(R Z2159 u44 44),Z4755,Z6742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6847,(R u1 Z39 1),(R u1 Z39 1)⟩,Z960,(R u108 (R u100 Z2277 100) 108),Z4821⟩,⟨⟨Z284,(R Z7085 u88 88),Z284,Z284⟩,Z1289,(R u49 Z2597 49),(R Z5040 u124 124)⟩,⟨⟨Z496,Z7271,Z496,Z496⟩,Z1506,Z3395,(R (R Z5232 u20 20) u120 120)⟩,⟨⟨Z704,(R Z7578 u94 94),Z704,Z704⟩,(R Z1950 u54 54),Z3764,(R Z5563 u120 120)⟩⟩,⟨⟨⟨Z88,Z6913,Z88,Z88⟩,Z1023,(R u48 Z2352 48),(R Z4887 u124 124)⟩,⟨⟨(R u79 Z334 79),Z7133,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1307,(R (R (R u118 (R Z2805 u102 102) 118) u120 120) u126 126),(R (R Z5071 u20 20) u124 124)⟩,⟨⟨(R u15 Z519 15),Z7354,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u113 (R u65 Z1704 65) 113),Z3493,(R (R Z5278 u20 20) u102 102)⟩,⟨⟨(R u79 Z742 79),Z7645,(R u79 Z742 79),(R u79 Z742 79)⟩,(R u48 Z2039 48),Z3873,(R (R Z5677 u102 102) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z6982 u94 94),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,Z1088,(R u48 (R (R Z2476 u44 44) u47 47) 48),(R Z4930 u20 20)⟩,⟨⟨Z380,Z7179,Z380,Z380⟩,Z1362,Z3001,(R Z5129 u102 102)⟩,⟨⟨(R Z591 u44 44),Z7470,(R Z591 u44 44),(R Z591 u44 44)⟩,(R u100 Z1845 100),Z3589,(R Z5338 u124 124)⟩,⟨⟨(R u79 Z789 79),(R Z7731 u94 94),(R u79 Z789 79),(R u79 Z789 79)⟩,Z2135,Z4733,(R (R (R Z5816 u102 102) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z7040,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1192,(R u113 Z2539 113),(R Z4978 u126 126)⟩,⟨⟨(R u65 Z446 65),Z7231,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1421 96),(R Z3200 u64 64),(R (R Z5190 u120 120) u124 124)⟩,⟨⟨(R u79 Z658 79),(R Z7525 u88 88),(R u79 Z658 79),(R u79 Z658 79)⟩,Z1897,Z3684,(R Z5519 u124 124)⟩,⟨⟨Z901,Z7778,Z901,Z901⟩,(R u108 Z2166 108),(R Z4770 u20 20),Z6757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6873,(R u1 Z44 1),(R u1 Z44 1)⟩,Z967,(R Z2318 u47 47),(R Z4829 u102 102)⟩,⟨⟨(R Z295 u102 102),(R Z7096 u94 94),(R Z295 u102 102),(R Z295 u102 102)⟩,Z1294,Z2647,(R (R Z5055 u120 120) u126 126)⟩,⟨⟨Z504,Z7277,Z504,Z504⟩,Z1520,Z3418,(R (R Z5238 u20 20) u102 102)⟩,⟨⟨Z712,(R Z7587 u94 94),Z712,Z712⟩,Z2007,Z3826,(R Z5571 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6928,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1052,(R u48 Z2361 48),(R Z4904 u20 20)⟩,⟨⟨(R u79 Z343 79),Z7141,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1316,Z2866,Z5102⟩,⟨⟨(R u79 Z550 79),Z7361,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1735 u36 36),Z3505,(R (R (R Z5283 u20 20) u102 102) u124 124)⟩,⟨⟨(R u79 Z748 79),(R Z7689 u94 94),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2046,Z3878,(R (R Z5707 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z6994,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u118 Z1112 118),(R u49 Z2511 49),Z4945⟩,⟨⟨Z394,(R (R Z7204 u88 88) u94 94),Z394,Z394⟩,Z1369,(R (R Z3017 u124 124) u126 126),(R Z5159 u102 102)⟩,⟨⟨(R u108 Z607 108),(R (R Z7501 u88 88) u94 94),(R u108 Z607 108),(R u108 Z607 108)⟩,(R u108 (R u100 Z1852 100) 108),Z3620,Z5423⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7744,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2143,Z4738,(R (R Z5868 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7047,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1247,(R u49 Z2544 49),(R Z4993 u102 102)⟩,⟨⟨(R u65 Z452 65),(R Z7244 u94 94),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u96 Z1431 96),(R u63 Z3241 63),(R Z5210 u20 20)⟩,⟨⟨Z671,(R Z7535 u88 88),Z671,Z671⟩,(R Z1922 u102 102),Z3716,Z5525⟩,⟨⟨Z908,Z7802,Z908,Z908⟩,(R u108 Z2175 108),(R Z4776 u20 20),(R Z6802 u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15409 ok15409)
