import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s21927 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8264961079325340647440) (lf 57349) (lf 57349)) (node (lf 133053122240658) (lf 981890277923520576) (lf 133053122240658) (lf 133053122240658)) (node (lf 12839366271999406669900) (lf 945863680263340100) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 17248952545) (lf 8707854098070271393852) (lf 17248952545) (lf 17248952545))) (node (node (lf 1140973579) (lf 7600923333064909127704) (lf 1140973579) (lf 1140973579)) (node (lf 516155) (lf 1135043453861691468) (lf 516155) (lf 516155)) (node (lf 8255266891) (lf 97860293378056) (lf 8255266891) (lf 8255266891)) (lf 3547567)) (node (node (lf 1677893641) (lf 9150422825756193669166) (lf 1677893641) (lf 1677893641)) (node (lf 8634058124478159274122) (lf 666609717040283660) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 9002920912068589207564) (lf 16846315731) (lf 16846315731)) (lf 3441009)) (node (node (lf 6509830169) (lf 1135020364117164084) (lf 6509830169) (lf 6509830169)) (node (lf 7852499029) (lf 14966128678) (lf 7852499029) (lf 7852499029)) (node (lf 68726792364093) (lf 909820588183715882) (lf 68726792364093) (lf 68726792364093)) (lf 117661167542358))) (node (node (node (lf 1597579) (lf 1116971880478834704) (lf 1597579) (lf 1597579)) (node (lf 30239992635415) (lf 117661166649420) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 122608834904134) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 990899677141106756) (lf 3293449) (lf 3293449))) (node (node (lf 1224996691971784716) (lf 927825091357147160) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 614467) (lf 1117010363385823316) (lf 614467) (lf 614467)) (node (lf 110016824881924623630630988) (lf 103361072824328) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3260747)) (node (node (lf 12550627475) (lf 8855401021365870575662) (lf 12550627475) (lf 12550627475)) (node (lf 12322920488879339913230) (lf 1004411577950584844) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104933028069) (lf 7231925398996240449556) (lf 139104933028069) (lf 139104933028069)) (lf 3391869)) (node (node (lf 417827) (lf 1117024657037197364) (lf 417827) (lf 417827)) (node (lf 1108007568553951430) (lf 105014769811498) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664527069) (lf 9002857882564526833714) (lf 139104664527069) (lf 139104664527069)) (lf 1135020368882270286))) (node (node (node (lf 2617319431) (lf 9150368770466037219352) (lf 2617319431) (lf 2617319431)) (node (lf 66524816023605) (lf 981902379933450326) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892547) (lf 1062964968028889170) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 1062970465587101788) (lf 3522847) (lf 3522847))) (node (node (lf 12013707411) (lf 1080947480969510936) (lf 12013707411) (lf 12013707411)) (node (lf 125357547602052) (lf 8855446081551400173658) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943823) (lf 882782497342275596) (lf 16040943823) (lf 16040943823)) (lf 3408215)) (node (node (lf 14832607373) (lf 102260219002932) (lf 14832607373) (lf 14832607373)) (node (lf 131956429406408) (lf 1004396185324437524) (lf 131956429406408) (lf 131956429406408)) (node (lf 16577781975) (lf 7748515297854340235284) (lf 16577781975) (lf 16577781975)) (lf 107212584943640)) (node (node (lf 7315365931) (lf 1008906378532192310) (lf 7315365931) (lf 7315365931)) (node (lf 1549291054145634328) (lf 1062947375842844722) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 909407) (lf 1098981670956531768) (lf 909407) (lf 909407)) (lf 1117024662070427760))) (node (node (node (lf 9597722763) (lf 819738700165857304) (lf 9597722763) (lf 9597722763)) (node (lf 35738222026805) (lf 1008919572671742028) (lf 35738222026805) (lf 35738222026805)) (node (lf 2007269) (lf 666609712007053320) (lf 2007269) (lf 2007269)) (lf 3506479)) (node (node (lf 83572884127876) (lf 9298275989428408090648) (lf 83572884127876) (lf 83572884127876)) (node (lf 13490503876) (lf 14965735432) (lf 13490503876) (lf 13490503876)) (node (lf 16175194349) (lf 846753702739410956) (lf 16175194349) (lf 16175194349)) (lf 3514795)) (node (node (lf 86441664369572614215221262) (lf 13422460980) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 102158438020456222074355730) (lf 122605479460884) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332443) (lf 882803388063301670) (lf 8255332443) (lf 8255332443)) (lf 837769590745808950)) (node (node (lf 1974447) (lf 1008908577555447866) (lf 1974447) (lf 1974447)) (node (lf 9224371956933029675210) (lf 882810542942093372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067577) (lf 134148204068920) (lf 8658067577) (lf 8658067577)) (lf 9297843639466133225488)))) (node (node (node (node (lf 548869) (lf 9150449830861283524624) (lf 548869) (lf 548869)) (node (lf 31339638579221) (lf 1135012667535818816) (lf 31339638579221) (lf 31339638579221)) (node (lf 16980353243) (lf 107764958167108) (lf 16980353243) (lf 16980353243)) (node (lf 3162371) (lf 9003074060844199149628) (lf 3162371) (lf 3162371))) (node (node (lf 5301723147) (lf 8265006119719660945432) (lf 5301723147) (lf 5301723147)) (node (lf 1564859) (lf 1117005965339295822) (lf 1564859) (lf 1564859)) (node (lf 15906726091) (lf 107756703383560) (lf 15906726091) (lf 15906726091)) (lf 3260741)) (node (node (lf 87971199107220) (lf 109962840342574) (lf 87971199107220) (lf 87971199107220)) (node (lf 59929625469003) (lf 765688908842614796) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727329415221) (lf 8707854071681992327180) (lf 68727329415221) (lf 68727329415221)) (lf 3539313)) (node (node (lf 1319065) (lf 131948912214068) (lf 1319065) (lf 1319065)) (node (lf 7852433429) (lf 134155384815654) (lf 7852433429) (lf 7852433429)) (node (lf 114852675792889672121417788) (lf 1098971775351849002) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 136352865214584))) (node (node (node (lf 872488965) (lf 9150593946049359642640) (lf 872488965) (lf 872488965)) (node (lf 135801968418967) (lf 136352864600140) (lf 135801968418967) (lf 135801968418967)) (node (lf 1153045214564941984) (lf 990902975072010314) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408145) (lf 1098986069003403332) (lf 3408145) (lf 3408145))) (node (node (lf 1187981) (lf 1008889885857775640) (lf 1187981) (lf 1187981)) (node (lf 1663171) (lf 1135026961187029076) (lf 1663171) (lf 1663171)) (node (lf 138554573168874) (lf 990899676335603720) (lf 138554573168874) (lf 138554573168874)) (lf 3457357)) (node (node (lf 12684845205) (lf 9298167915131978907694) (lf 12684845205) (lf 12684845205)) (node (lf 16040714439) (lf 1004418175020449804) (lf 16040714439) (lf 16040714439)) (node (lf 136355885498596) (lf 909808493555810324) (lf 136355885498596) (lf 136355885498596)) (lf 3506557)) (node (node (lf 1400875) (lf 900825490804703286) (lf 1400875) (lf 1400875)) (node (lf 9076798001593970114710) (lf 1098971775352168490) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345131228) (lf 8117450195821876772914) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 131954482479188))) (node (node (node (lf 13355901063) (lf 864774695634239512) (lf 13355901063) (lf 13355901063)) (node (lf 33539064487979) (lf 1135024767264325718) (lf 33539064487979) (lf 33539064487979)) (node (lf 1089999768121016514) (lf 122610311299164) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3309863)) (node (node (lf 14161240211) (lf 8265105198911463276568) (lf 14161240211) (lf 14161240211)) (node (lf 12027736546106338197510) (lf 9298240000213807661152) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040714415) (lf 846753699786588172) (lf 16040714415) (lf 16040714415)) (lf 3359067)) (node (node (lf 990895282853200012) (lf 1135009369000722484) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 131956429357200) (lf 882810540257738772) (lf 131956429357200) (lf 131956429357200)) (node (lf 8121131113) (lf 9002893894868871446548) (lf 8121131113) (lf 8121131113)) (lf 1008889885857439768)) (node (node (lf 164933992267788) (lf 1116992771199762486) (lf 164933992267788) (lf 164933992267788)) (node (lf 67626206978123) (lf 107764957872184) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105583) (lf 107759119401016) (lf 2105583) (lf 2105583)) (lf 6715299469142098378768))) (node (node (node (lf 11476787339) (lf 8855256894083166552088) (lf 11476787339) (lf 11476787339)) (node (lf 68723570860085) (lf 131948912214092) (lf 68723570860085) (lf 68723570860085)) (node (lf 6912794663) (lf 909804095508938760) (lf 6912794663) (lf 6912794663)) (lf 3359031)) (node (node (lf 3691192343) (lf 1008901980485484590) (lf 3691192343) (lf 3691192343)) (node (lf 58829979639883) (lf 122608700391432) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974509) (lf 7453367388276404027404) (lf 1974509) (lf 1974509)) (lf 3228003)) (node (node (lf 1564833) (lf 136352864600116) (lf 1564833) (lf 1564833)) (node (lf 1089990970752647314) (lf 105014769303590) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599019) (lf 108856349229094) (lf 16980599019) (lf 16980599019)) (lf 109964250579008)) (node (node (lf 1974465) (lf 109964048302144) (lf 1974465) (lf 1974465)) (node (lf 9224371956382669815962) (lf 1004423675799896124) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658034801) (lf 7748515319844572790844) (lf 8658034801) (lf 8658034801)) (lf 819734300642934800)))) (node (node (node (node (lf 1106053) (lf 1008916277358231568) (lf 1106053) (lf 1106053)) (node (lf 64324987412501) (lf 8855446067257749012544) (lf 64324987412501) (lf 64324987412501)) (node (lf 794719) (lf 1062972120760156228) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 7748542345840383574084) (lf 3285391) (lf 3285391))) (node (node (lf 13892706443) (lf 109961363947544) (lf 13892706443) (lf 13892706443)) (node (lf 11806208975238779568160) (lf 8265123242996786741326) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15772246187) (lf 120952453529608) (lf 15772246187) (lf 15772246187)) (lf 3211591)) (node (node (lf 10738671764) (lf 927837186387722286) (lf 10738671764) (lf 10738671764)) (node (lf 51132458639373) (lf 76972189745164) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727329169461) (lf 801722100888158228) (lf 68727329169461) (lf 68727329169461)) (lf 3277173)) (node (node (lf 10805780625) (lf 1080981565829988404) (lf 10805780625) (lf 10805780625)) (node (lf 64327135043605) (lf 1004406082405629994) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067245789) (lf 846774590507515954) (lf 139105067245789) (lf 139105067245789)) (lf 13086916684))) (node (node (node (lf 4630618117) (lf 7084333434206809341976) (lf 4630618117) (lf 4630618117)) (node (lf 135252682399894) (lf 981897981886939214) (lf 135252682399894) (lf 135252682399894)) (node (lf 942187) (lf 1062960575552520266) (lf 942187) (lf 942187)) (node (lf 3522835) (lf 8707809069770579001418) (lf 3522835) (lf 3522835))) (node (node (lf 3422724115) (lf 927825091759816728) (lf 3422724115) (lf 3422724115)) (node (lf 11953868503918561476612) (lf 1117024657037197396) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7584211051) (lf 1062970465587003400) (lf 7584211051) (lf 7584211051)) (lf 3408207)) (node (node (lf 14832607387) (lf 100060658843700) (lf 14832607387) (lf 14832607387)) (node (lf 16174932169) (lf 76972794044428) (lf 16174932169) (lf 16174932169)) (node (lf 8121147479) (lf 1062930883168108564) (lf 8121147479) (lf 8121147479)) (lf 3506559)) (node (node (lf 90068884532267569981440010) (lf 8265006136212335362102) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8120967255) (lf 1004406082942500914) (lf 8120967255) (lf 8120967255)) (node (lf 9335178535360133824700) (lf 1098976173398753330) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 1008923977362178134))) (node (node (node (lf 9739988966106397196292) (lf 963853888912785432) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 94905178124558541550600218) (lf 1117015866312949856) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 129755190755432) (lf 7047258181) (lf 7047258181)) (lf 3309867)) (node (node (lf 46732801155093) (lf 8265123213309972791320) (lf 46732801155093) (lf 46732801155093)) (node (lf 127008023060679) (lf 76972189384712) (lf 127008023060679) (lf 127008023060679)) (node (lf 70926084186217) (lf 990868890009927692) (lf 70926084186217) (lf 70926084186217)) (lf 3244381)) (node (node (lf 270359) (lf 105558753935412) (lf 270359) (lf 270359)) (node (lf 63228026200147) (lf 909808494965243924) (lf 63228026200147) (lf 63228026200147)) (node (lf 140754200477940) (lf 8707809040083765051412) (lf 140754200477940) (lf 140754200477940)) (lf 1116999920173121560)) (node (node (lf 25841409253391) (lf 9150593966940080570422) (lf 25841409253391) (lf 25841409253391)) (node (lf 104576584825608357357895706) (lf 122609640030264) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056431) (lf 990902974870536248) (lf 2056431) (lf 2056431)) (lf 684626313297985552))) (node (node (node (lf 7453250302387237781643) (lf 837753098675372056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8389140541) (lf 1008923970718318668) (lf 8389140541) (lf 8389140541)) (node (lf 13282196226605860044900) (lf 81367618715656) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3391803)) (node (node (lf 12282175639) (lf 7084369475098456277038) (lf 12282175639) (lf 12282175639)) (node (lf 99740291233316286277107722) (lf 120952655151112) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7852679219) (lf 8707745985290935238668) (lf 7852679219) (lf 7852679219)) (lf 3211625)) (node (node (lf 1564827) (lf 123151745384500) (lf 1564827) (lf 1564827)) (node (lf 7852433491) (lf 12818251814) (lf 7852433491) (lf 7852433491)) (node (lf 16846315707) (lf 990895278289027110) (lf 16846315707) (lf 16846315707)) (lf 963877535526600768)) (node (node (lf 32439284441139) (lf 1117002671636545600) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057755) (lf 1062952873400983612) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657838145) (lf 9002893916859104002108) (lf 8657838145) (lf 8657838145)) (lf 79170474770448)))) (node (node (node (node (lf 1138823) (lf 1008885487811264528) (lf 1138823) (lf 1138823)) (node (lf 64325524299797) (lf 9298239982621621616704) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843423) (lf 909835982755938374) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 9002920942854914785348) (lf 3350935) (lf 3350935))) (node (node (lf 1187857) (lf 1008916277895102488) (lf 1187857) (lf 1187857)) (node (lf 11806492703664705568800) (lf 9298276019115222040654) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68727060930637) (lf 882808885621522440) (lf 68727060930637) (lf 68727060930637)) (lf 3342663)) (node (node (lf 1269907) (lf 1080959575597416494) (lf 1269907) (lf 1269907)) (node (lf 12249124504285601153036) (lf 882810539720867852) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 112434528969722038816768052) (lf 1098959680723795988) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3449251)) (node (node (lf 15100813457) (lf 1135026961187029044) (lf 15100813457) (lf 15100813457)) (node (lf 135804116164807) (lf 891806191083634730) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719085) (lf 97863514652722) (lf 141304224719085) (lf 141304224719085)) (lf 138551552344140))) (node (node (node (lf 13221601413) (lf 783709903683698712) (lf 13221601413) (lf 13221601413)) (node (lf 35737953558553) (lf 123158724870228) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990885) (lf 1099000918181838922) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 1062960569982451786) (lf 3359007) (lf 3359007))) (node (node (lf 5570453523) (lf 9298086838244058185752) (lf 5570453523) (lf 5570453523)) (node (lf 125357748953282) (lf 8855446079352376918102) (lf 125357748953282) (lf 125357748953282)) (node (lf 7449731119) (lf 7453151215494289850380) (lf 7449731119) (lf 7449731119)) (lf 3195219)) (node (node (lf 14832377997) (lf 1008906378532012084) (lf 14832377997) (lf 14832377997)) (node (lf 16175079625) (lf 1098955282677751820) (lf 16175079625) (lf 16175079625)) (node (lf 16712130791) (lf 846758100785922068) (lf 16712130791) (lf 16712130791)) (lf 878301993096364056)) (node (node (lf 128654538793098) (lf 109963377279030) (lf 128654538793098) (lf 128654538793098)) (node (lf 6510256153) (lf 1004423675128807474) (lf 6510256153) (lf 6510256153)) (node (lf 1056863) (lf 945859281344233528) (lf 1056863) (lf 1056863)) (lf 1080983770423492698))) (node (node (node (lf 1812045835) (lf 1116976278525083672) (lf 1812045835) (lf 1812045835)) (node (lf 9224227824150620029082) (lf 1135043458961997944) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443613413) (lf 134148204068959) (lf 16443613413) (lf 16443613413)) (lf 3359023)) (node (node (lf 10182981059645083369476) (lf 9150593950447406153752) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8486430125394151096454) (lf 14965587976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657395039200723052) (lf 7231970430594467725324) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3408225)) (node (node (lf 221199) (lf 1080969471201902644) (lf 221199) (lf 221199)) (node (lf 63228026183699) (lf 990873288258060308) (lf 63228026183699) (lf 63228026183699)) (node (lf 17181909236) (lf 9003074038853966594068) (lf 17181909236) (lf 17181909236)) (lf 13086916660)) (node (node (lf 16040452267) (lf 864793388674187322) (lf 16040452267) (lf 16040452267)) (node (lf 121510733373595) (lf 129755190755384) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023647) (lf 1098993765584617528) (lf 2023647) (lf 2023647)) (lf 8043465042451602014224))) (node (node (node (lf 5167521805) (lf 9150422813661565763608) (lf 5167521805) (lf 5167521805)) (node (lf 16980091067) (lf 1080987063388209228) (lf 16980091067) (lf 16980091067)) (node (lf 1621361844068098150) (lf 3758407688) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3440961)) (node (node (lf 14429905047) (lf 837765193303277614) (lf 14429905047) (lf 14429905047)) (node (lf 1053962173398212802) (lf 129755190755336) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846332147) (lf 7748542315054057996300) (lf 16846332147) (lf 16846332147)) (lf 3244397)) (node (node (lf 1826967) (lf 113255335444532) (lf 1826967) (lf 1826967)) (node (lf 64327135158341) (lf 122608834625574) (lf 64327135158341) (lf 64327135158341)) (node (lf 2072701) (lf 801734195918815274) (lf 2072701) (lf 2072701)) (lf 1135014321366990912)) (node (node (lf 92487031319406406334308386) (lf 1080969471202000960) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 68725987057749) (lf 1004411581708681284) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050817) (lf 909830485801779260) (lf 17249050817) (lf 17249050817)) (lf 1116971880478572560))))) (node (node (node (node (node (lf 90117) (lf 9150404794865009737744) (lf 90117) (lf 90117)) (node (lf 133053390676114) (lf 1008911876090396736) (lf 133053390676114) (lf 133053390676114)) (node (lf 12839492374438441861204) (lf 1004418178778546244) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17248952513) (lf 9003002003250161090620) (lf 17248952513) (lf 17248952513))) (node (node (lf 1140973575) (lf 864774696976515096) (lf 1140973575) (lf 1140973575)) (node (lf 516151) (lf 981897974504915022) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 846774590507466760) (lf 7181262891) (lf 7181262891)) (lf 3178821)) (node (node (lf 3825410069) (lf 9297996778346138517550) (lf 3825410069) (lf 3825410069)) (node (lf 51132458688581) (lf 1004384090159480844) (lf 51132458688581) (lf 51132458688581)) (node (lf 16309182643) (lf 8707809035685718540300) (lf 16309182643) (lf 16309182643)) (lf 3457393)) (node (node (lf 4362346513) (lf 117653516222516) (lf 4362346513) (lf 4362346513)) (node (lf 6241820693) (lf 129755190755366) (lf 6241820693) (lf 6241820693)) (node (lf 114852675792889672658419804) (lf 990885382684344362) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 119860190797914))) (node (node (node (lf 1597587) (lf 8265105194513416765456) (lf 1597587) (lf 1597587)) (node (lf 65424633258023) (lf 119860189937740) (lf 65424633258023) (lf 65424633258023)) (node (lf 12987084341976450695200) (lf 1062958370959122502) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326217) (lf 8707854102468317904964) (lf 3326217) (lf 3326217))) (node (node (lf 1224996691971784712) (lf 83568521478168) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 680003) (lf 1135024762163740756) (lf 680003) (lf 680003)) (node (lf 1135039063399416036) (lf 1062952873400696840) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293515)) (node (node (lf 14698111115) (lf 9298122879135705120814) (lf 14698111115) (lf 14698111115)) (node (lf 13893198023) (lf 909804096918732812) (lf 13893198023) (lf 13893198023)) (node (lf 1135043461982863588) (lf 801722104512135188) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3416479)) (node (node (lf 1867908) (lf 1135039055815114804) (lf 1867908) (lf 1867908)) (node (lf 999917328870719638) (lf 93465468461098) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664527037) (lf 7305793456577180106802) (lf 139104664527037) (lf 139104664527037)) (lf 117660831105108))) (node (node (node (lf 4764803079) (lf 9297942723055982067736) (lf 4764803079) (lf 4764803079)) (node (lf 66524279119897) (lf 1008923977697722454) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990891) (lf 1099000918718709842) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 9003074078436385194076) (lf 3162407) (lf 3162407))) (node (node (lf 14161191059) (lf 1116976278525345816) (lf 14161191059) (lf 14161191059)) (node (lf 1630279) (lf 9150593986731289870426) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 765688906225369100) (lf 16040943791) (lf 16040943791)) (lf 3178841)) (node (node (lf 846764701211852940) (lf 1008908577555300404) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 123159128375440) (lf 81368088772628) (lf 123159128375440) (lf 123159128375440)) (node (lf 16577650871) (lf 8117450179329202356244) (lf 16577650871) (lf 16577650871)) (lf 963853888912646168)) (node (node (lf 7315218445) (lf 1080963973643862070) (lf 7315218445) (lf 7315218445)) (node (lf 1549304248956272664) (lf 1099000916571226162) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 115457138689183988937637950) (lf 909834881834975288) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 1135043458626453624))) (node (node (node (lf 10403029131) (lf 819738700702728216) (lf 10403029131) (lf 10403029131)) (node (lf 4362575931) (lf 117653516222540) (lf 4362575931) (lf 4362575931)) (node (lf 1876165) (lf 76969572139016) (lf 1876165) (lf 1876165)) (lf 3162419)) (node (node (lf 1237015) (lf 864786790262145070) (lf 1237015) (lf 1237015)) (node (lf 1663051) (lf 105015977410568) (lf 1663051) (lf 1663051)) (node (lf 1974511) (lf 8707709956493916209164) (lf 1974511) (lf 1974511)) (lf 3539297)) (node (node (lf 1319067) (lf 117661166649396) (lf 1319067) (lf 1319067)) (node (lf 1089990970954113218) (lf 1062930883168428052) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255332411) (lf 1098976173398310950) (lf 8255332411) (lf 8255332411)) (lf 107214598209590)) (node (node (lf 12953444497) (lf 8265069188806141919290) (lf 12953444497) (lf 12953444497)) (node (lf 8191345281055680184474) (lf 882808887433527356) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067569) (lf 1099008059235991608) (lf 8658067569) (lf 8658067569)) (lf 783705503489703952)))) (node (node (node (node (lf 155655) (lf 109960827076624) (lf 155655) (lf 155655)) (node (lf 64325255864371) (lf 8265105220901695832128) (lf 64325255864371) (lf 64325255864371)) (node (lf 16980386013) (lf 107759119622212) (lf 16980386013) (lf 16980386013)) (node (lf 3187075) (lf 7453376426261984362564) (lf 3187075) (lf 3187075))) (node (node (lf 5301723143) (lf 8855301930079440338968) (lf 5301723143) (lf 5301723143)) (node (lf 1564855) (lf 1135020364117213262) (lf 1564855) (lf 1564855)) (node (lf 15906726059) (lf 108856349229064) (lf 15906726059) (lf 15906726059)) (lf 3293509)) (node (node (lf 87971199107220) (lf 109962840408110) (lf 87971199107220) (lf 87971199107220)) (node (lf 51132458688525) (lf 801717705861644300) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727597867093) (lf 1062926485121990668) (lf 68727597867093) (lf 68727597867093)) (lf 3424627)) (node (node (lf 1319057) (lf 136347495596084) (lf 1319057) (lf 1319057)) (node (lf 64327672045637) (lf 93462716678186) (lf 64327672045637) (lf 64327672045637)) (node (lf 114852565098911132447113276) (lf 7453367404769078444074) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 138551888470140))) (node (node (node (lf 1409359877) (lf 9298167898639304491024) (lf 1409359877) (lf 1409359877)) (node (lf 104465887019158) (lf 138551887888460) (lf 104465887019158) (lf 104465887019158)) (node (lf 843877) (lf 1004423676739420234) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 9003074065242245660740) (lf 3457297) (lf 3457297))) (node (node (lf 1204243) (lf 1080947480969445400) (lf 1204243) (lf 1204243)) (node (lf 1728707) (lf 1080987063388209236) (lf 1728707) (lf 1728707)) (node (lf 138554371817700) (lf 1062957271447273480) (lf 138554371817700) (lf 138554371817700)) (lf 3490125)) (node (node (lf 14832328853) (lf 9298276001523035996206) (lf 14832328853) (lf 14832328853)) (node (lf 13893165199) (lf 990868890211549196) (lf 13893165199) (lf 13893165199)) (node (lf 138554908754148) (lf 945837291111645204) (lf 138554908754148) (lf 138554908754148)) (lf 3359103)) (node (node (lf 3959808043) (lf 864791189114060854) (lf 3959808043) (lf 3959808043)) (node (lf 6510272597) (lf 1099000916034355242) (lf 6510272597) (lf 6510272597)) (node (lf 9445872513900345131196) (lf 9002893911361545863218) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 136347495596067))) (node (node (node (lf 108861718642823) (lf 109961363750936) (lf 108861718642823) (lf 108861718642823)) (node (lf 32439015923739) (lf 1008926176720978010) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 1062970465587028060) (lf 1876069) (lf 1876069)) (lf 3326247)) (node (node (lf 14161436819) (lf 8855401009271242670104) (lf 14161436819) (lf 14161436819)) (node (lf 12027736550504384708614) (lf 9298276029010826690656) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8855513644349823500462) (lf 882782497342423052) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391835)) (node (node (lf 990895282450497676) (lf 109964048203828) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1728595) (lf 882786897200971796) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 909808495569223700) (lf 66528306077753) (lf 66528306077753)) (lf 1008889885857701912)) (node (node (lf 1351139265865924620) (lf 9150548930943806783542) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 51133398212635) (lf 107758515421240) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105567) (lf 1062957271447273528) (lf 2105567) (lf 2105567)) (lf 6862873421732043227152))) (node (node (node (lf 13624270987) (lf 9150404799263056248856) (lf 13624270987) (lf 13624270987)) (node (lf 8389107771) (lf 136347495596108) (lf 8389107771) (lf 8389107771)) (node (lf 16040911047) (lf 990868890009567240) (lf 16040911047) (lf 16040911047)) (lf 3424567)) (node (node (lf 5838921751) (lf 1116988373152989230) (lf 5838921751) (lf 5838921751)) (node (lf 99740291233317385855918146) (lf 122609103093768) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2105585) (lf 7748515293456293724172) (lf 2105585) (lf 2105585)) (lf 3309923)) (node (node (lf 1826977) (lf 138551887888436) (lf 1826977) (lf 1826977)) (node (lf 8929206034056095482002) (lf 122606955348006) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599003) (lf 129749620293670) (lf 16980599003) (lf 16980599003)) (lf 107215269232704)) (node (node (lf 1974417) (lf 109964048367680) (lf 1974417) (lf 1974417)) (node (lf 1810525) (lf 105015977771068) (lf 1810525) (lf 1810525)) (node (lf 8658034753) (lf 8117450201319434911804) (lf 8658034753) (lf 8658034753)) (lf 837748699420852240)))) (node (node (node (node (lf 1138821) (lf 1117002668415320080) (lf 1138821) (lf 1138821)) (node (lf 33538930286613) (lf 9150593972437638709312) (lf 33538930286613) (lf 33538930286613)) (node (lf 778331) (lf 1098986074036666436) (lf 778331) (lf 778331)) (node (lf 3293443) (lf 8117477227315245695044) (lf 3293443) (lf 3293443))) (node (node (lf 11745222791) (lf 109961364013080) (lf 11745222791) (lf 11745222791)) (node (lf 11806492703664705601592) (lf 8855419053356566134862) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9224444023324234301610) (lf 6979780616) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227975)) (node (node (lf 1269787) (lf 963865983540953134) (lf 1269787) (lf 1269787)) (node (lf 59928551661581) (lf 122604942196748) (lf 59928551661581) (lf 59928551661581)) (node (lf 112434676557187077582389332) (lf 81367618863124) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3309941)) (node (node (lf 12953329817) (lf 1117010363385823284) (lf 12953329817) (lf 12953329817)) (node (lf 1761367) (lf 882810541734133802) (lf 1761367) (lf 1761367)) (node (lf 139105067245757) (lf 882803388063350834) (lf 139105067245757) (lf 139105067245757)) (lf 117660831105100))) (node (node (node (lf 4630683653) (lf 900815593186639896) (lf 4630683653) (lf 4630683653)) (node (lf 35737953558581) (lf 1008919579651211342) (lf 35737953558581) (lf 35737953558581)) (node (lf 106994141370981130044981282) (lf 1062960569982378058) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 9002956974950468698186) (lf 3277077) (lf 3277077))) (node (node (lf 5570207763) (lf 7896134288639582126104) (lf 5570207763) (lf 5570207763)) (node (lf 11953940561512599404548) (lf 1135039055815114836) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584211047) (lf 666609714423037964) (lf 7584211047) (lf 7584211047)) (lf 3457359)) (node (node (lf 10805747853) (lf 100061195714612) (lf 10805747853) (lf 10805747853)) (node (lf 13893181585) (lf 122604942589964) (lf 13893181585) (lf 13893181585)) (node (lf 8121147447) (lf 1098959680723943444) (lf 8121147447) (lf 8121147447)) (lf 3539327)) (node (node (lf 102816082649227) (lf 8855301946572114755638) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510272537) (lf 882810542271004722) (lf 6510272537) (lf 6510272537)) (node (lf 9445872510601273245884) (lf 9003074055346641010738) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 1080981571400237142))) (node (node (node (lf 1188959098322862084) (lf 981868287690702872) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 103916399648939) (lf 1135030264822464608) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852630117) (lf 129749620686943) (lf 7852630117) (lf 7852630117)) (lf 3326251)) (node (node (lf 10182981044251920580612) (lf 9150566928849641881624) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 127008023109831) (lf 122604941836296) (lf 127008023109831) (lf 127008023109831)) (node (lf 13577380161132323242088) (lf 76972793724940) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3277149)) (node (node (lf 270351) (lf 963875879145439284) (lf 270351) (lf 270351)) (node (lf 50033483997203) (lf 1004413777510744084) (lf 50033483997203) (lf 50033483997203)) (node (lf 140754200477940) (lf 9002956945263654748180) (lf 140754200477940) (lf 140754200477940)) (lf 1135014318682636312)) (node (node (lf 11142328850567594852366) (lf 9298167919530025418806) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510733439179) (lf 122610311200824) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056415) (lf 1062960569982206008) (lf 2056415) (lf 2056415)) (lf 7600743184681767469072))) (node (node (node (lf 1155085) (lf 837753099212242968) (lf 1155085) (lf 1155085)) (node (lf 8389107765) (lf 1117010363385823308) (lf 8389107765) (lf 8389107765)) (node (lf 13282196226605860044900) (lf 846758097832804360) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3350935)) (node (node (lf 14429659287) (lf 819750795330633774) (lf 14429659287) (lf 14429659287)) (node (lf 99740291233317385788735498) (lf 122610311200776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7718199347) (lf 9002893890470824935436) (lf 7718199347) (lf 7718199347)) (lf 3260777)) (node (node (lf 1826971) (lf 131948912148532) (lf 1826971) (lf 1826971)) (node (lf 5704933397) (lf 14965735462) (lf 5704933397) (lf 5704933397)) (node (lf 16846250203) (lf 103361072824358) (lf 16846250203) (lf 16846250203)) (lf 981891934036115520)) (node (node (lf 32439150206995) (lf 1135017070146060352) (lf 32439150206995) (lf 32439150206995)) (node (lf 68725718605909) (lf 1062972120223285308) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050873) (lf 7453376421863937851452) (lf 17249050873) (lf 17249050873)) (lf 963849490866274320)))) (node (node (node (node (lf 1204359) (lf 8265069165716397735952) (lf 1204359) (lf 1204359)) (node (lf 11363716799950966136882) (lf 9298276011418640646208) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1827035) (lf 1004413780866187334) (lf 1827035) (lf 1827035)) (node (lf 3178761) (lf 8117513256112264724548) (lf 3178761) (lf 3178761))) (node (node (lf 9346855575561) (lf 1080973871933161496) (lf 9346855575561) (lf 9346855575561)) (node (lf 1153027620231151776) (lf 981902372551442516) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8389533805) (lf 909830483788398600) (lf 8389533805) (lf 8389533805)) (lf 3162443)) (node (node (lf 1269899) (lf 1116988373153251374) (lf 1269899) (lf 1269899)) (node (lf 12249124504285601103884) (lf 882782499154460684) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 112434676543674628493180980) (lf 765693304271880212) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3187075)) (node (node (lf 15101075617) (lf 1080987063388209204) (lf 15101075617) (lf 15101075617)) (node (lf 118211661586583) (lf 909820589593149482) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719069) (lf 1062947375842525234) (lf 141304224719069) (lf 141304224719069)) (lf 113262784577614))) (node (node (node (lf 1220741) (lf 8043564126041450856472) (lf 1220741) (lf 1220741)) (node (lf 66524816023607) (lf 131954818023508) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876163) (lf 1004423677276291154) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 9003074068540780544074) (lf 3440927) (lf 3440927))) (node (node (lf 82814444134824463330082835) (lf 963853888913047576) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 109964384813188) (lf 9150593984532266614870) (lf 109964384813188) (lf 109964384813188)) (node (lf 16175194347) (lf 8707529812508821061644) (lf 16175194347) (lf 16175194347)) (lf 3227987)) (node (node (lf 12684796045) (lf 1116992771199516724) (lf 12684796045) (lf 12684796045)) (node (lf 15101141137) (lf 1099000914021089292) (lf 15101141137) (lf 15101141137)) (node (lf 16712130775) (lf 8707709960891962720276) (lf 16712130775) (lf 16712130775)) (lf 109964250251288)) (node (node (lf 128655344099466) (lf 1117002670965456950) (lf 128655344099466) (lf 128655344099466)) (node (lf 8120868889) (lf 105015306682418) (lf 8120868889) (lf 8120868889)) (node (lf 1007727) (lf 990895278289027128) (lf 1007727) (lf 1007727)) (lf 1117012567442522202))) (node (node (node (lf 2885787659) (lf 1134990677303001112) (lf 2885787659) (lf 2885787659)) (node (lf 9224227824150619963546) (lf 113255335444556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15906676933) (lf 134155384815720) (lf 15906676933) (lf 15906676933)) (lf 3408175)) (node (node (lf 10182981059645284720644) (lf 9298167903037351002136) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8486466154191170060422) (lf 105014769303560) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1657395039200723048) (lf 7305757406889440149516) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3440993)) (node (node (lf 188431) (lf 1116998268757737524) (lf 188431) (lf 188431)) (node (lf 102158438020456222141603906) (lf 1004423673115541524) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2056315) (lf 93462246801446) (lf 2056315) (lf 2056315)) (lf 123151745187875)) (node (node (lf 1071961176664260750) (lf 9298023806540972556346) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407855819) (lf 129757338239032) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023615) (lf 1062970465587003448) (lf 2023615) (lf 2023615)) (lf 8264825971336519286800))) (node (node (node (lf 9887797105876965343236) (lf 9297996766251510611992) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16980123837) (lf 1117015860944044108) (lf 16980123837) (lf 16980123837)) (node (lf 1621361844068098148) (lf 103358119854088) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3473729)) (node (node (lf 7896026202252887867526) (lf 837765193840148526) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 981897982089117834) (lf 129749620613128) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662547) (lf 8117477196528920117260) (lf 16443662547) (lf 16443662547)) (lf 3285391)) (node (node (lf 8191210140627507527822) (lf 1008919572671742004) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 46734814781461) (lf 122609103093798) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329366109) (lf 7231925411090868355114) (lf 68727329366109) (lf 68727329366109)) (lf 13423370316)) (node (node (lf 92487031301390908245950482) (lf 1116998268757835840) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725987057741) (lf 909834889686761540) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249018097) (lf 8707773033276978577468) (lf 17249018097) (lf 17249018097)) (lf 1134986279256490000))))) (node (node (node (node (node (lf 155653) (lf 900825488254566416) (lf 155653) (lf 155653)) (node (lf 1089973376620322962) (lf 1080969471202066496) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 139103322218715) (lf 990899676537126980) (lf 139103322218715) (lf 139103322218715)) (node (lf 17248821441) (lf 1062952873401057340) (lf 17248821441) (lf 17248821441))) (node (node (lf 3154255887) (lf 7896071238244798824472) (lf 3154255887) (lf 3154255887)) (node (lf 516143) (lf 1008919572671791182) (lf 516143) (lf 516143)) (node (lf 16040960235) (lf 1098976173398310920) (lf 16040960235) (lf 16040960235)) (lf 3195205)) (node (node (lf 3825410057) (lf 864786791604420654) (lf 3825410057) (lf 3825410057)) (node (lf 59928551710789) (lf 76972189597708) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007157) (lf 9002956940865608237068) (lf 2007157) (lf 2007157)) (lf 3482023)) (node (node (lf 6509830161) (lf 119852807913524) (lf 6509830161) (lf 6509830161)) (node (lf 7852433477) (lf 129757338239014) (lf 7852433477) (lf 7852433477)) (node (lf 114852675792889672658419772) (lf 93465468141610) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 123158725681248))) (node (node (node (lf 873778601320824964) (lf 9150548910053085855760) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 93696104730989123407855638) (lf 123158724870220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17248821469) (lf 1098987168514957382) (lf 17248821469) (lf 17248821469)) (node (lf 3326221) (lf 9003002007648207601732) (lf 3326221) (lf 3326221))) (node (node (lf 1224996691971768328) (lf 963853888912982040) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1614019) (lf 1008926169741606996) (lf 1614019) (lf 1614019)) (node (lf 1135039063399416036) (lf 1098981670956531720) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342667)) (node (node (lf 14698373275) (lf 8855446057362144362542) (lf 14698373275) (lf 14698373275)) (node (lf 16040714443) (lf 1004413776973873164) (lf 16040714443) (lf 16040714443)) (node (lf 1135043461982863588) (lf 846758097833099284) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3441021)) (node (node (lf 10847144907794593103878) (lf 1135043453861691444) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1108007568553951382) (lf 122606955855914) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664395965) (lf 7453367409167124955186) (lf 139104664395965) (lf 139104664395965)) (lf 119859854393428))) (node (node (node (lf 4765048839) (lf 819738698689445912) (lf 4765048839) (lf 4765048839)) (node (lf 66524816023577) (lf 1080981571735781462) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925315) (lf 120959097700444) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 1099008059235991656) (lf 3211559) (lf 3211559))) (node (node (lf 14161207443) (lf 1134990677303263256) (lf 14161207443) (lf 14161207443)) (node (lf 12027736550504854511682) (lf 9298276025712291807322) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911055) (lf 801717703244398604) (lf 16040911055) (lf 16040911055)) (lf 3211609)) (node (node (lf 990879889287708812) (lf 1080966172666970164) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 131955221397648) (lf 122605479067668) (lf 131955221397648) (lf 131955221397648)) (node (lf 2039929) (lf 882786897804951572) (lf 2039929) (lf 2039929)) (lf 963877532842246168)) (node (node (lf 7315365901) (lf 1116992771199696950) (lf 7315365901) (lf 7315365901)) (node (lf 1794139) (lf 105015977410616) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 945863679390810168) (lf 2105595) (lf 2105595)) (lf 6420151563962208682000))) (node (node (node (lf 11476770955) (lf 8043600154838469885976) (lf 11476770955) (lf 11476770955)) (node (lf 68723839311931) (lf 119852807913548) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274567) (lf 846753699786227720) (lf 7047274567) (lf 7047274567)) (lf 3277107)) (node (node (lf 1677910035) (lf 95662612316206) (lf 1677910035) (lf 1677910035)) (node (lf 50033081294923) (lf 107764957872136) (lf 50033081294923) (lf 50033081294923)) (node (lf 17248952557) (lf 9002857861673805905932) (lf 17248952557) (lf 17248952557)) (lf 3162467)) (node (node (lf 1319063) (lf 119860189937716) (lf 1319063) (lf 1319063)) (node (lf 981902380672499858) (lf 1062972117538930708) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255135803) (lf 103358120001574) (lf 8255135803) (lf 8255135803)) (lf 1116999922186387510)) (node (node (lf 16174669969) (lf 1080966172667183162) (lf 16174669969) (lf 16174669969)) (node (lf 9224371956933029675162) (lf 909830485197799484) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067553) (lf 7305793462074738245692) (lf 8658067553) (lf 8658067553)) (lf 6862972500923845558288)))) (node (node (node (node (lf 155659) (lf 109960827142160) (lf 155659) (lf 155659)) (node (lf 33538661834773) (lf 9150548936441364922432) (lf 33538661834773) (lf 33538661834773)) (node (lf 138553499295962) (lf 122608700686404) (lf 138553499295962) (lf 138553499295962)) (node (lf 3195139) (lf 8707755023276515573828) (lf 3195139) (lf 3195139))) (node (node (lf 5301985295) (lf 9150449835259330035736) (lf 5301985295) (lf 5301985295)) (node (lf 1564847) (lf 8043744299713359953998) (lf 1564847) (lf 1564847)) (node (lf 16040943819) (lf 111055640920072) (lf 16040943819) (lf 16040943819)) (lf 3342661)) (node (node (lf 10268885140) (lf 95663149383726) (lf 10268885140) (lf 10268885140)) (node (lf 59928551710733) (lf 1004400582834143244) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867061) (lf 1098955282677825548) (lf 68727597867061) (lf 68727597867061)) (lf 3178869)) (node (node (lf 1581217) (lf 138546787287092) (lf 1581217) (lf 1581217)) (node (lf 51132995510293) (lf 105014769418282) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852675792886373586534460) (lf 882798992432857130) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 5637767203))) (node (node (node (lf 4630585349) (lf 6715398552731947221016) (lf 4630585349) (lf 4630585349)) (node (lf 135252682399922) (lf 113263120121934) (lf 135252682399922) (lf 135252682399922)) (node (lf 942181) (lf 111057654505546) (lf 942181) (lf 942181)) (node (lf 3490065) (lf 8707773038774536716358) (lf 3490065) (lf 3490065))) (node (node (lf 1543675923) (lf 1116976278525280280) (lf 1543675923) (lf 1543675923)) (node (lf 1613893) (lf 1117015860944044116) (lf 1613893) (lf 1613893)) (node (lf 138554573168868) (lf 111057654333448) (lf 138554573168868) (lf 138554573168868)) (lf 3539277)) (node (node (lf 12684845197) (lf 864791188308672564) (lf 12684845197) (lf 12684845197)) (node (lf 8781650092016033906830) (lf 1004423672578670604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138555110105316) (lf 990873288056438804) (lf 138555110105316) (lf 138555110105316)) (lf 3383707)) (node (node (lf 3154468875) (lf 864791189650931766) (lf 3154468875) (lf 3154468875)) (node (lf 8120885333) (lf 97860763189298) (lf 8120885333) (lf 8120885333)) (node (lf 9445872513900345000124) (lf 9002920932959310135346) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 136352529055828))) (node (node (node (lf 13745036271623) (lf 83567984410648) (lf 13745036271623) (lf 13745036271623)) (node (lf 67623924949035) (lf 1117012567778066522) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315726437) (lf 1062972122370768988) (lf 7315726437) (lf 7315726437)) (lf 3162411)) (node (node (lf 1220629) (lf 9150548914451132366872) (lf 1220629) (lf 1220629)) (node (lf 98531217821735768159698950) (lf 9298276037806919712880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974385) (lf 909804095509299212) (lf 1974385) (lf 1974385)) (lf 3490139)) (node (node (lf 990895282853150860) (lf 105558217064500) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 50033618231379) (lf 1004410478975811604) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121131065) (lf 8707773011286746021908) (lf 8121131065) (lf 8121131065)) (lf 1008913529116033048)) (node (node (lf 164933992415244) (lf 9298122883533751631926) (lf 164933992415244) (lf 164933992415244)) (node (lf 104576584825608357357961290) (lf 122608700391480) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105535) (lf 1098986069003108408) (lf 2105535) (lf 2105535)) (lf 7084234350616960499728))) (node (node (node (lf 13624369291) (lf 9297978751853001097240) (lf 13624369291) (lf 13624369291)) (node (lf 4362575925) (lf 138546787287116) (lf 4362575925) (lf 4362575925)) (node (lf 16577781959) (lf 1062926485121237000) (lf 16577781959) (lf 16577781959)) (lf 3522871)) (node (node (lf 10268893331) (lf 1135002771930906670) (lf 10268893331) (lf 10268893331)) (node (lf 99739700883462732043010058) (lf 115455096930312) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1990771) (lf 8117450174931155845132) (lf 1990771) (lf 1990771)) (lf 3342691)) (node (node (lf 1269911) (lf 113254932774964) (lf 1269911) (lf 1269911)) (node (lf 6241820755) (lf 105015306240038) (lf 6241820755) (lf 6241820755)) (node (lf 16980598971) (lf 134148203675686) (lf 16980598971) (lf 16980598971)) (lf 927848738507571264)) (node (node (lf 131954281660560) (lf 963880284305670208) (lf 131954281660560) (lf 131954281660560)) (node (lf 53332555817045) (lf 122608163815484) (lf 53332555817045) (lf 53332555817045)) (node (lf 8657969249) (lf 882808888037507132) (lf 8657969249) (lf 8657969249)) (lf 864770297587728400)))) (node (node (node (node (lf 1204357) (lf 1135017066924834832) (lf 1204357) (lf 1204357)) (node (lf 64325524332597) (lf 9298167925027583557696) (lf 64325524332597) (lf 64325524332597)) (node (lf 778327) (lf 1098986069003329604) (lf 778327) (lf 778327)) (node (lf 3318163) (lf 909834883848290372) (lf 3318163) (lf 3318163))) (node (node (lf 13892706439) (lf 963880281621315608) (lf 13892706439) (lf 13892706439)) (node (lf 96718788228421268288241696) (lf 9298140911126400680014) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941613) (lf 129749620293640) (lf 1941613) (lf 1941613)) (lf 3260743)) (node (node (lf 3959644179) (lf 981880382318870574) (lf 3959644179) (lf 3959644179)) (node (lf 59929625468941) (lf 846753702135431180) (lf 59929625468941) (lf 59929625468941)) (node (lf 112434676557187077582389300) (lf 846758097832951828) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3342709)) (node (node (lf 15100813465) (lf 1008926169741606964) (lf 15100813465) (lf 15100813465)) (node (lf 5839151175) (lf 882798991828877354) (lf 5839151175) (lf 5839151175)) (node (lf 139105067180253) (lf 909824986230226994) (lf 139105067180253) (lf 139105067180253)) (lf 119859854393420))) (node (node (node (lf 10000375941) (lf 783709903146827800) (lf 10000375941) (lf 10000375941)) (node (lf 31339772813337) (lf 117661166649428) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892581) (lf 1062972121162809418) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 990902975675990090) (lf 3293461) (lf 3293461))) (node (node (lf 3422773267) (lf 8265069170114444247064) (lf 3422773267) (lf 3422773267)) (node (lf 11953940565910645915652) (lf 1135043453861691476) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584211023) (lf 6936642381429482881036) (lf 7584211023) (lf 7584211023)) (lf 3490127)) (node (node (lf 12684894357) (lf 963870381587218484) (lf 12684894357) (lf 12684894357)) (node (lf 16175079631) (lf 1062926485121916940) (lf 16175079631) (lf 16175079631)) (node (lf 7986667575) (lf 7231970434992514236436) (lf 7986667575) (lf 7986667575)) (lf 878285499884830736)) (node (node (lf 102266259726474) (lf 9150449851752004452406) (lf 102266259726474) (lf 102266259726474)) (node (lf 8120885273) (lf 909824987639660594) (lf 8120885273) (lf 8120885273)) (node (lf 1056891) (lf 882808885621522488) (lf 1056891) (lf 1056891)) (lf 1117010368419266646))) (node (node (node (lf 1188963496369373188) (lf 1008889885857579032) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7010609527555859234970) (lf 1117024662405972080) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693637) (lf 129757338239080) (lf 7315693637) (lf 7315693637)) (lf 3391789)) (node (node (lf 10182981059645284720658) (lf 9298140881439586730008) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 8486466157489772093634) (lf 81370235961352) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13577380161132323242088) (lf 1062926485121597452) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3318163)) (node (node (lf 778273) (lf 981890277923356724) (lf 778273) (lf 778273)) (node (lf 63227623530515) (lf 945837291984273428) (lf 63227623530515) (lf 63227623530515)) (node (lf 16712122612) (lf 9003001981259928535060) (lf 16712122612) (lf 16712122612)) (lf 878307492130979886)) (node (node (lf 11142328850567594819598) (lf 9150666024534118629430) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138003542139091) (lf 12818645048) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056383) (lf 1098989367538040888) (lf 2056383) (lf 2056383)) (lf 684626313834856464))) (node (node (node (lf 1140957195) (lf 8043618169236979400728) (lf 1140957195) (lf 1140957195)) (node (lf 12953559227) (lf 1008926169741606988) (lf 12953559227) (lf 12953559227)) (node (lf 1621357445551800420) (lf 1062930883167813640) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3375425)) (node (node (lf 14429642899) (lf 8264961095818015064110) (lf 14429642899) (lf 14429642899)) (node (lf 129207314800843) (lf 6980100104) (lf 129207314800843) (lf 129207314800843)) (node (lf 111830139851395719213236274) (lf 7453376395475658784780) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3309929)) (node (node (lf 1237135) (lf 136347495530548) (lf 1237135) (lf 1237135)) (node (lf 51132995625029) (lf 105015977410598) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846250171) (lf 1062952873400696870) (lf 16846250171) (lf 16846250171)) (lf 1008913531800387648)) (node (node (lf 63225878437907) (lf 105558754033728) (lf 63225878437907) (lf 63225878437907)) (node (lf 68725718605901) (lf 1099000917242314812) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050865) (lf 7748542341442337062972) (lf 17249050865) (lf 17249050865)) (lf 1008885487811067920)))) (node (node (node (node (lf 1597575) (lf 1008885487811330064) (lf 1597575) (lf 1597575)) (node (lf 1499191) (lf 113263120072780) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 945864779774967878) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 8707809066472044118084) (lf 3211529) (lf 3211529))) (node (node (lf 18143082815497) (lf 1117002668952191000) (lf 18143082815497) (lf 18143082815497)) (node (lf 565315) (lf 1008923970718318676) (lf 565315) (lf 565315)) (node (lf 7584194637) (lf 945859281344233480) (lf 7584194637) (lf 7584194637)) (lf 3195211)) (node (node (lf 1532059) (lf 1135002771931168814) (lf 1532059) (lf 1532059)) (node (lf 1695823) (lf 1004410478438940684) (lf 1695823) (lf 1695823)) (node (lf 112434676557187076642734132) (lf 801722101290909716) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3219847)) (node (node (lf 319523) (lf 1117015860944044084) (lf 319523) (lf 319523)) (node (lf 135804116164759) (lf 1004418177033715754) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224719037) (lf 1098976173398360114) (lf 141304224719037) (lf 141304224719037)) (lf 963883583041880142))) (node (node (node (lf 13221666949) (lf 8264925054926368129048) (lf 13221666949) (lf 13221666949)) (node (lf 66524279136281) (lf 136352864600148) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925351) (lf 115455701016658) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 9003002015344788996178) (lf 3473695) (lf 3473695))) (node (node (lf 10134659219) (lf 981868287690965016) (lf 10134659219) (lf 10134659219)) (node (lf 1026930679425286276) (lf 9298167937122211463254) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194343) (lf 9002677717688710758412) (lf 16175194343) (lf 16175194343)) (lf 3277139)) (node (node (lf 14832279693) (lf 1135007169977434164) (lf 14832279693) (lf 14832279693)) (node (lf 16174882961) (lf 105013292875796) (lf 16174882961) (lf 16174882961)) (node (lf 16712130743) (lf 9002857866071852417044) (lf 16712130743) (lf 16712130743)) (lf 107212584878104)) (node (node (lf 1053944579064422538) (lf 1135017069474971702) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8120967193) (lf 122607492726834) (lf 8120967193) (lf 8120967193)) (node (lf 1007711) (lf 103361072824376) (lf 1007711) (lf 1007711)) (lf 1135026965952036954))) (node (node (node (lf 5033271307) (lf 7084369463003828371480) (lf 5033271307) (lf 5033271307)) (node (lf 9224227823600260169882) (lf 963883575726948428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1941733) (lf 1099008059235991647) (lf 1941733) (lf 1941733)) (lf 3440943)) (node (node (lf 10268876947) (lf 9150666008041444212760) (lf 10268876947) (lf 10268876947)) (node (lf 8486466157489704943750) (lf 4228317192) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657395039200706664) (lf 7453331359479384997900) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3473761)) (node (node (lf 516111) (lf 1135012667535654964) (lf 516111) (lf 516111)) (node (lf 102157552558725185994768402) (lf 105013293416468) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615707) (lf 882798990016725030) (lf 8389615707) (lf 8389615707)) (lf 123151745310772)) (node (node (lf 1581231) (lf 109963645714490) (lf 1581231) (lf 1581231)) (node (lf 120410684874907) (lf 134148203733048) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958111) (lf 1098999263142838328) (lf 1958111) (lf 1958111)) (lf 8855121781696298680336))) (node (node (node (lf 79174300680324) (lf 900825488791437336) (lf 79174300680324) (lf 79174300680324)) (node (lf 138551351550138) (lf 1135030259721961548) (lf 138551351550138) (lf 138551351550138)) (node (lf 7315742795) (lf 93462246801416) (lf 7315742795) (lf 7315742795)) (lf 3506497)) (node (node (lf 1253401) (lf 8264979110216524578862) (lf 1253401) (lf 1253401)) (node (lf 1053955576127045770) (lf 134148203995144) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662515) (lf 909804097522712588) (lf 16443662515) (lf 16443662515)) (lf 3375473)) (node (node (lf 2214797329) (lf 1080977167783411764) (lf 2214797329) (lf 2214797329)) (node (lf 64327135158293) (lf 122609640030246) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329366077) (lf 846770192461004842) (lf 68727329366077) (lf 68727329366077)) (lf 113263121031246)) (node (node (lf 102266796662930) (lf 1135012667535753280) (lf 102266796662930) (lf 102266796662930)) (node (lf 68725718556749) (lf 909834883244310596) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249018081) (lf 9002956967253887303740) (lf 17249018081) (lf 17249018081)) (lf 7084369458605781860368))))) (node (node (node (node (node (lf 286725) (lf 8265006115321614434320) (lf 286725) (lf 286725)) (node (lf 33538930286643) (lf 1116998268757901376) (lf 33538930286643) (lf 33538930286643)) (node (lf 15101305051) (lf 1004423676336767044) (lf 15101305051) (lf 15101305051)) (node (lf 9482761497348356702400) (lf 1098981670956892220) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 5301739535) (lf 8043645190834743672856) (lf 5301739535) (lf 5301739535)) (node (lf 1581247) (lf 1080977167783460942) (lf 1581247) (lf 1581247)) (node (lf 16846266603) (lf 103358120001544) (lf 16846266603) (lf 16846266603)) (lf 3227973)) (node (node (lf 87971199107220) (lf 8265006131814288850990) (lf 87971199107220) (lf 87971199107220)) (node (lf 42336231399437) (lf 122604942049292) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727329415253) (lf 990868890815528972) (lf 68727329415253) (lf 68727329415253)) (lf 3506545)) (node (node (lf 6510092321) (lf 123151745450036) (lf 6510092321) (lf 6510092321)) (node (lf 5704818709) (lf 134153237332006) (lf 5704818709) (lf 5704818709)) (node (lf 114852675792889672658288700) (lf 1062942977796014122) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 131954818703472))) (node (node (node (lf 1089541) (lf 8265123208911926280208) (lf 1089541) (lf 1089541)) (node (lf 93696104730989123407757334) (lf 131954818023500) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304993) (lf 1004418179181199434) (lf 15101304993) (lf 15101304993)) (node (lf 3375377) (lf 1062957271447568452) (lf 3375377) (lf 3375377))) (node (node (lf 1187983) (lf 981868287690899480) (lf 1187983) (lf 1187983)) (node (lf 1630403) (lf 1117012562409111636) (lf 1630403) (lf 1630403)) (node (lf 131957302051044) (lf 909834881834975240) (lf 131957302051044) (lf 131957302051044)) (lf 3391821)) (node (node (lf 10403094669) (lf 9150593962542034059310) (lf 10403094669) (lf 10403094669)) (node (lf 13893197967) (lf 945832893937762316) (lf 13893197967) (lf 13893197967)) (node (lf 138555110105330) (lf 882786895388934164) (lf 138555110105330) (lf 138555110105330)) (lf 3473789)) (node (node (lf 10847144912192639614982) (lf 9150422830154240180278) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1108007568553853078) (lf 1062954526829281322) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104127525053) (lf 7748515314347014651954) (lf 139104127525053) (lf 139104127525053)) (lf 123158389325908))) (node (node (node (lf 13355835527) (lf 837753097467363352) (lf 13355835527) (lf 13355835527)) (node (lf 1531963) (lf 1117010368754810966) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 120953259155548) (lf 1990851) (lf 1990851)) (lf 3260711)) (node (node (lf 12013756563) (lf 8043744270026546003992) (lf 12013756563) (lf 12013756563)) (node (lf 12027664488512300269574) (lf 9150666047623862812768) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911023) (lf 9002812825677532119052) (lf 16040911023) (lf 16040911023)) (lf 3277145)) (node (node (lf 990895282853200020) (lf 1116994970222805044) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 131956429406352) (lf 1004406080929234964) (lf 131956429406352) (lf 131956429406352)) (node (lf 8121147497) (lf 8707745989688981749780) (lf 8121147497) (lf 8121147497)) (lf 981891931351760920)) (node (node (lf 164933992415274) (lf 1080963973643927606) (lf 164933992415274) (lf 164933992415274)) (node (lf 51133398278219) (lf 122608163455032) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105591) (lf 990899676335603768) (lf 2105591) (lf 2105591)) (lf 684626311687372816))) (node (node (node (lf 13624254603) (lf 8264961083723387158552) (lf 13624254603) (lf 13624254603)) (node (lf 4094124085) (lf 123151745450060) (lf 4094124085) (lf 4094124085)) (node (lf 7047274535) (lf 882782497342062600) (lf 7047274535) (lf 7047274535)) (lf 3375413)) (node (node (lf 1677910023) (lf 95663149187118) (lf 1677910023) (lf 1677910023)) (node (lf 43435877294091) (lf 107758515421192) (lf 43435877294091) (lf 43435877294091)) (node (lf 17248952557) (lf 7305793435686459179020) (lf 17248952557) (lf 17248952557)) (lf 3195235)) (node (node (lf 1319055) (lf 123158724870196) (lf 1319055) (lf 1319055)) (node (lf 1089988771729391762) (lf 1099000914557960212) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599027) (lf 107756703383590) (lf 16980599027) (lf 16980599027)) (lf 878307492936286266)) (node (node (lf 1581201) (lf 8265123232001670463546) (lf 1581201) (lf 1581201)) (node (lf 9224371956933029609626) (lf 1004418178241675324) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067521) (lf 7453367414664683094076) (lf 8658067521) (lf 8658067521)) (lf 783705505637187600)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963880281084444688) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64325524299827) (lf 9298140903429819285568) (lf 64325524299827) (lf 64325524299827)) (node (lf 1826911) (lf 1062957271447494724) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 9002902928456405270596) (lf 3219847) (lf 3219847))) (node (node (lf 11745222795) (lf 9298023787849274884120) (lf 11745222795) (lf 11745222795)) (node (lf 1581121) (lf 8265105228598277226574) (lf 1581121) (lf 1581121)) (node (lf 16846250187) (lf 115454224302088) (lf 16846250187) (lf 16846250187)) (lf 3162439)) (node (node (lf 10738671766) (lf 1008901980485681198) (lf 10738671766) (lf 10738671766)) (node (lf 59929625468997) (lf 105012756152332) (lf 59929625468997) (lf 59929625468997)) (node (lf 66528305913909) (lf 9003074034455920082956) (lf 66528305913909) (lf 66528305913909)) (lf 3195253)) (node (node (lf 1843361) (lf 1008923970718318644) (lf 1843361) (lf 1843361)) (node (lf 64327672045589) (lf 122606955462698) (lf 64327672045589) (lf 64327672045589)) (node (lf 139105067245805) (lf 9002893906963499352106) (lf 139105067245805) (lf 139105067245805)) (lf 5637767235))) (node (node (node (lf 1409392645) (lf 6862972505321892069400) (lf 1409392645) (lf 1409392645)) (node (lf 1107989974220161174) (lf 963883583377424462) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 876647) (lf 122609103339594) (lf 876647) (lf 876647)) (node (lf 3522833) (lf 945866979402203210) (lf 3522833) (lf 3522833))) (node (node (lf 1812111379) (lf 1134990677303197720) (lf 1812111379) (lf 1812111379)) (node (lf 11953940565911115702338) (lf 1135030259721961556) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1957999) (lf 1062960569982205960) (lf 1957999) (lf 1957999)) (lf 3359055)) (node (node (lf 14832328845) (lf 109963377033268) (lf 14832328845) (lf 14832328845)) (node (lf 15101190345) (lf 105012756545548) (lf 15101190345) (lf 15101190345)) (node (lf 2023543) (lf 81370840236052) (lf 2023543) (lf 2023543)) (lf 3473791)) (node (node (lf 7181033515) (lf 8043645207327418089526) (lf 7181033515) (lf 7181033515)) (node (lf 5839167513) (lf 122607492333618) (lf 5839167513) (lf 5839167513)) (node (lf 9445872513899808129212) (lf 9003001997752602951730) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 138551552344148))) (node (node (node (lf 13745036271621) (lf 83568521281560) (lf 13745036271621) (lf 13745036271621)) (node (lf 94905178124558541550665754) (lf 1080987069293920352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 1099000919389798492) (lf 7852597349) (lf 7852597349)) (lf 3244331)) (node (node (lf 46730922074131) (lf 9298122867041077215256) (lf 46730922074131) (lf 46730922074131)) (node (lf 118211393167559) (lf 105012755791880) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129856946281) (lf 945832893065134092) (lf 62129856946281) (lf 62129856946281)) (lf 3178845)) (node (node (lf 270363) (lf 927847081589604404) (lf 270363) (lf 270363)) (node (lf 47834460741651) (lf 891794096455729172) (lf 47834460741651) (lf 47834460741651)) (node (lf 8121032761) (lf 9002920916466635718676) (lf 8121032761) (lf 8121032761)) (lf 1080971123154092056)) (node (node (lf 1433647) (lf 9298140897932261146678) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 122609103093816) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 1062958370958917688) (lf 2056439) (lf 2056439)) (lf 900803498021683216))) (node (node (node (lf 13624500363) (lf 7084387477402337886232) (lf 13624500363) (lf 13624500363)) (node (lf 68723839311925) (lf 981902372551442508) (lf 68723839311925) (lf 68723839311925)) (node (lf 66528037642341) (lf 801722100888010760) (lf 66528037642341) (lf 66528037642341)) (lf 3359035)) (node (node (lf 10268893319) (lf 6863008546213539004462) (lf 10268893319) (lf 10268893319)) (node (lf 99740291179273090748661770) (lf 122609640030216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852679251) (lf 882782499758440460) (lf 7852679251) (lf 7852679251)) (lf 3178857)) (node (node (lf 1269903) (lf 5637767220) (lf 1269903) (lf 1269903)) (node (lf 5704933445) (lf 122607492284454) (lf 5704933445) (lf 5704933445)) (node (lf 16846315739) (lf 882808885621522470) (lf 16846315739) (lf 16846315739)) (lf 107215269298240)) (node (node (lf 1466419) (lf 1008916280579457088) (lf 1466419) (lf 1466419)) (node (lf 53332555817037) (lf 1062954528037240892) (lf 53332555817037) (lf 53332555817037)) (node (lf 8657969217) (lf 8707746011679214305340) (lf 8657969217) (lf 8657969217)) (lf 79169937899536)))) (node (node (node (node (lf 1597573) (lf 79170474967056) (lf 1597573) (lf 1597573)) (node (lf 64325255864341) (lf 9150666030031676768320) (lf 64325255864341) (lf 64325255864341)) (node (lf 778319) (lf 1099000917779185732) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 8707773037675025088580) (lf 3326211) (lf 3326211))) (node (node (lf 13892968591) (lf 981894680130830360) (lf 13892968591) (lf 13892968591)) (node (lf 11806492703664705601568) (lf 9150593980134220103758) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584194667) (lf 134148203675656) (lf 7584194667) (lf 7584194667)) (lf 3293511)) (node (node (lf 6107389979) (lf 1008901980485746734) (lf 6107389979) (lf 6107389979)) (node (lf 12249124496039062568972) (lf 1004406080392364044) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 112434676557187077582258228) (lf 882786895388786708) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 3252619)) (node (node (lf 12953329809) (lf 1117012562409111604) (lf 12953329809) (lf 12953329809)) (node (lf 103367511432038389123694614) (lf 1004410480452206634) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139105067180221) (lf 990889780730855474) (lf 139105067180221) (lf 139105067180221)) (lf 136352529055820))) (node (node (node (lf 1155205) (lf 7600842268271616311320) (lf 1155205) (lf 1155205)) (node (lf 66524279136309) (lf 119860189937748) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925349) (lf 1098989367538212938) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 8707854105766852788298) (lf 3326229) (lf 3326229))) (node (node (lf 5570256915) (lf 8855364980474223640600) (lf 5570256915) (lf 5570256915)) (node (lf 97926681115943859833552900) (lf 8265123247394833252438) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584210991) (lf 7231790286609372577804) (lf 7584210991) (lf 7584210991)) (lf 3162451)) (node (node (lf 14832378005) (lf 981884780365135924) (lf 14832378005) (lf 14832378005)) (node (lf 15101190289) (lf 1062972117002059788) (lf 15101190289) (lf 15101190289)) (node (lf 16712130803) (lf 7453331363877431509012) (lf 16712130803) (lf 16712130803)) (lf 878307490117713936)) (node (node (lf 128655344124075) (lf 9298023804341949300790) (lf 128655344124075) (lf 128655344124075)) (node (lf 8120967253) (lf 1004418177570586674) (lf 8120967253) (lf 8120967253)) (node (lf 1056879) (lf 909830483788398648) (lf 1056879) (lf 1056879)) (lf 1135024766928781398))) (node (node (node (lf 1138699) (lf 1080947480969248792) (lf 1138699) (lf 1138699)) (node (lf 9224227824150620029098) (lf 1135039060915486832) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564549) (lf 134153237332072) (lf 7852564549) (lf 7852564549)) (lf 3457325)) (node (node (lf 83418980840614172431630340) (lf 8855446045267516456984) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7896134315035445444742) (lf 12818104328) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1657386792662171752) (lf 1098955282677432332) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3375457)) (node (node (lf 221207) (lf 1008911876090232884) (lf 221207) (lf 221207)) (node (lf 50033618214931) (lf 1004418175557320724) (lf 50033618214931) (lf 50033618214931)) (node (lf 17181909238) (lf 1098959680724336660) (lf 17181909238) (lf 17181909238)) (lf 13086851124)) (node (node (lf 11745452175) (lf 9298276005921082507318) (lf 11745452175) (lf 11745452175)) (node (lf 138003542139083) (lf 14966128696) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023663) (lf 1062964968028782648) (lf 2023663) (lf 2023663)) (lf 7895891089861657165840))) (node (node (node (lf 1140957189) (lf 8264979098121896673304) (lf 1140957189) (lf 1140957189)) (node (lf 139101174472891) (lf 1135026961187029068) (lf 139101174472891) (lf 139101174472891)) (node (lf 1621361843598311524) (lf 1098959680723648520) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3408193)) (node (node (lf 14429642887) (lf 7084387489496965791790) (lf 14429642887) (lf 14429642887)) (node (lf 120410416439435) (lf 14966128648) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577896691) (lf 8707754992490189996044) (lf 16577896691) (lf 16577896691)) (lf 3342697)) (node (node (lf 1564823) (lf 138546787221556) (lf 1564823) (lf 1564823)) (node (lf 64327672045651) (lf 122608700391462) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846119099) (lf 1062957271447273510) (lf 16846119099) (lf 16846119099)) (lf 1080971125838446656)) (node (node (lf 92484965266054652776169490) (lf 1008911876090331200) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53332555767885) (lf 891820484734795844) (lf 53332555767885) (lf 53332555767885)) (node (lf 17249050849) (lf 8117477222917199183932) (lf 17249050849) (lf 17249050849)) (lf 1080943082922737680)))) (node (node (node (node (lf 1204363) (lf 1080943082922999824) (lf 1204363) (lf 1204363)) (node (lf 31339772796967) (lf 13422461004) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 108858631249990) (lf 1827023) (lf 1827023)) (node (lf 3260681) (lf 9002956971651933814852) (lf 3260681) (lf 3260681))) (node (node (lf 1224988445433233416) (lf 1135017067461705752) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 581699) (lf 1080981565829988436) (lf 581699) (lf 581699)) (node (lf 8389501005) (lf 990895278289027080) (lf 8389501005) (lf 8389501005)) (lf 3244363)) (node (node (lf 1794203) (lf 8265105211006091182126) (lf 1794203) (lf 1794203)) (node (lf 12322920488879339945998) (lf 891789698409218060) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104933028083) (lf 6936777493816350752788) (lf 139104933028083) (lf 139104933028083)) (lf 3375485)) (node (node (lf 352291) (lf 1135030259721961524) (lf 352291) (lf 352291)) (node (lf 135804116066455) (lf 1004423674591936554) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224653533) (lf 8117414167024857743410) (lf 141304224653533) (lf 141304224653533)) (lf 1080977173353726030))) (node (node (node (lf 1613957) (lf 8855220865286147522584) (lf 1613957) (lf 1613957)) (node (lf 35737953542169) (lf 138551887888468) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990887) (lf 122609640210514) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 9003074072938827055186) (lf 3490079) (lf 3490079))) (node (node (lf 10403094675) (lf 1008889885857841176) (lf 10403094675) (lf 10403094675)) (node (lf 1026930679425286276) (lf 9298276023513268551766) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194319) (lf 76969572352012) (lf 16175194319) (lf 16175194319)) (lf 3359063)) (node (node (lf 14832607381) (lf 864793387331960884) (lf 14832607381) (lf 14832607381)) (node (lf 16175079569) (lf 765693306889125908) (lf 16175079569) (lf 16175079569)) (node (lf 16577880279) (lf 7453367392674450538516) (lf 16577880279) (lf 16577880279)) (lf 927848735823216664)) (node (node (lf 4093992973) (lf 100061195894838) (lf 4093992973) (lf 4093992973)) (node (lf 1549304248956272724) (lf 1062954527366152242) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 974959) (lf 1062952873400696888) (lf 974959) (lf 974959)) (lf 1117015865977405536))) (node (node (node (lf 5033517067) (lf 900819991233216536) (lf 5033517067) (lf 5033517067)) (node (lf 1548349) (lf 981897974504865868) (lf 1548349) (lf 1548349)) (node (lf 16443547845) (lf 1099008066416705644) (lf 16443547845) (lf 16443547845)) (lf 3457327)) (node (node (lf 10268876933) (lf 9298239960631389061144) (lf 10268876933) (lf 10268876933)) (node (lf 13490512069) (lf 12818251784) (lf 13490512069) (lf 13490512069)) (node (lf 16175194349) (lf 7748479264659274694668) (lf 16175194349) (lf 16175194349)) (lf 3490145)) (node (node (lf 778255) (lf 13422395444) (lf 778255) (lf 778255)) (node (lf 102158438020455122562727954) (lf 81370840555540) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615675) (lf 97860293378086) (lf 8389615675) (lf 8389615675)) (lf 138551552344116)) (node (node (lf 1433745) (lf 102260219150394) (lf 1433745) (lf 1433745)) (node (lf 138003407790235) (lf 134155384815672) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445859000902036996286) (lf 129749620686904) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 9150269686876188377104))) (node (node (node (lf 1171471) (lf 864774696439644184) (lf 1171471) (lf 1171471)) (node (lf 532543) (lf 1117024657037197388) (lf 532543) (lf 532543)) (node (lf 7315742763) (lf 846770192460890120) (lf 7315742763) (lf 7315742763)) (lf 3522881)) (node (node (lf 31337759285257) (lf 8855274920576303972398) (lf 31337759285257) (lf 31337759285257)) (node (lf 1053962173196812426) (lf 134155384815624) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880275) (lf 8707773006888699510796) (lf 16577880275) (lf 16577880275)) (lf 3408241)) (node (node (lf 4362346521) (lf 1117005965339246644) (lf 4362346521) (lf 4362346521)) (node (lf 6241820741) (lf 122610311200806) (lf 6241820741) (lf 6241820741)) (node (lf 68727329235005) (lf 882798990016839722) (lf 68727329235005) (lf 68727329235005)) (lf 13423370324)) (node (node (lf 133053390700723) (lf 927847081992372288) (lf 133053390700723) (lf 133053390700723)) (node (lf 105181121531399715726983244) (lf 1004413780731969604) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17249018049) (lf 990895279094595644) (lf 17249018049) (lf 17249018049)) (lf 7896026197850478526480))))))
set_option maxRecDepth 524288 in
private def p21927 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b161558ec49db7061474a4d8f8be2363a740c2a91d013a0e1548e829d1b140c7464e6d855239b2322c29d0c8935de1408d7685970a7c16542bd854a0af20edc28d03b50cb620f832c87c3106c1f042b9854a0ae2180c2a906010bee15482fa85f30aa417c422d851608b2118c28b04610d8e155836284bb0a2412e42578512095a12ac28904a90dae155836a86cb0aac1b242db854e0b6a1d4c41d07510e9e20e83a6874b10741d2422b851608aa117c28b045d0b7615382dc85b30a9c16c42d5854e0b5216bc2a705ad0bf615482fc85ff0aa417f436985560da21d0c41d07410e8e20e83a285370a1c14d4429883210a21f4c41b07d10f9620d83e487c7106c1f143e788360f9a727c2a91c9d3b0e1558ec28c671074319469b85161a6a351c03d0d453b6665f8d6b0386356a76bc03305691c4e75282b48cd71c64335463583ae01a603481b8824718d438940bf832a043a049c123017d023e049808f00490ad614e82b49a830dc41c483851a8123262b584090b590d9e1558366897b0eec1db83ad119112ee25e84bb0891340618283131a013b566a483731c3d3b4e2e385cf0b513b4614e803301ae3a9415a43678a060d9a767cb6718860dec60b436781960d9a766c2e106460b72765c419032a17dc214425985120962764c1950851194e3398652858300fc1604ec78df206240b681469d8b030c1b44ec3883610741b141fb834207ea760c2ab01860d9a75fc56d04b13af62fc829a9d770aac1b34eb980aa39de37a86218daa188232cce770cb1096e144825a9a130a242b6825a99ff04740a44cf1892201bc0dd4ced88c2068a263c45108ed130e26384c308910ac614e82b099d304140808cb2927724ec6748ced060a3422674c93b19d20c0c6784cfb88a20ad2674c309127733fc67d830f19d124b663e81011a35216642e88591d7224b4122893a9d7308e411e895a90b3217442c88450476212275bc5cf0b8a155a711c30b060e388a75ac0311d61058e0b18eb382da0422758c455056d1a2e36a868a9d5f058c0b6810e9d5b118429246358daa18d2755c03703453aa62d285269d4f0a7418886451aba3a9634686378ce618da751c30f062231b2750c2870c0a066c14d4e9f8bf216ba74ec4b7050a02140e94e9b8bc6157424c83f50b12136474cc7210e461bfa74bc4b70936136274ac4110bda108a749c2a7083e107416e4e91820a04046934e8f82020e2406b46638e36198a088c49b093a29f2086c10d02ca0442746c0cb06d5089614182249d1718743424e8987560ecc4514d8f84fe363a743c02d05653a161d583b311893a0e03382fa9d03047c08d82fa81ef107407b8025023205ea73fc72d0cb139f6079810e9cf739dc35745698ad2159c2244e718ad610242d74e6d80ce0bfa734c411030e363c2118df18cfa1b7e37086de9b1f061c14c4d778aca045c1274d6f88360a242bb85de829b140c06582008297052c0b1814c9abb08441c880b101b10b2e2348045059535160c8810e8c3b1c7430e4d17815201f22acc56d0bbd15562ac85c70aa9330634786828df3062408546bd8e2e1be234dc54301f208ba325c69b0e361a0a322c45700660e4415b46338a8603e41d2460b8df618ca15ec039057902fe2b583e4817b0aa4248806f05f9002605f80bd02f5001e04280091ce2182c01680270346112c230845d1c56372c2a58d7708ce001c321c4770c1f39b4321460b805a39a401381a2801302140438099001233022d9c41f09920cb215dc2a5057516c62d885c50b6500263258e711a8a00b4015802700fa01940338d3f0d7a345c22680090006119c00386430c8a182c30786ef0d3a11d424e82ee9a8b009c0d18461005a3514013807d027601946f881c11b1d3516016802700fa04ec0328d451aba35ba6a2c44d08ce001c321860b0dde11dc2a58db5038235fa325ce711a89186630c864a9cf3192434bc6d50d2d3516015802d1a8a00b4013807d027601946f68d8d83823632660c085198139de39686fc9cc71c6c34d468f8c161a3a003c0070002119c0d24cc1804e398c7378cc09ceb1a3c736c71b0ddd330601680291cda3302354c7050d51193638d864c9ce7116c1604d8b81e605ea6aec1c11ab91af623f847d1b15184630886bc9ce3009c73746f18c1e1bc2332c6110cc91a4630786909cdf118c0d14e6d8002001c23381a50c86182c377802d0052009c66581a30896118423b854b19e50afe15282be9cc700a401680271cc539ae15282c09cd3118c22e8e268d470a9422f82c08c2b18543514e678e36190a327c7170c9d399623384769cc7068c2318cee9cc30294315c6dd095b1c1431540f781ea03dc01244a9895a10dc25440ed81de03b401249b5893e01e418c415d82ba05642af82510b1221ae337872d0e3d0a5e13f82968a5b030410045278a5a10e4293485d90d626d4121823710b926d643589b5046a2232435c241046608fc4354e5f87720edc1d588cc9cbb099c4ec4e5b8182396627e82009caf05940b681489cab39546e383071ba1395618583111b85394e4568a7b076629ca728c18901e2043a727c11b023e0bfa6fecdfd1ba60c4c6e14dfd861a0c1c6e54ce58626379a3cac2ab054a37f46728df11c120c4c3c88795069a1e4a726c5cd0b8a047412c4e4b80720b02724c29d070e0ac2723c1870529) (q (ReplayFast.packedGroup 6 0x18be08c811b0049078e0f183eb07de39222dbc49d09b108a63fc872f045213ac274833512ea25fc2db8183131516de04381e30c5e01e405086270d5e07a44ad8f3f134a16bc78e856d0b6e251c1318f068c5f021c03c8f3d014218bc35642298e5e1fe40f18d5d0e5e268411485e3134a102c2f7895b031e3422475c4fb1d8108a63fc872f1e8a3d1c3fc89a112ea01e424e8f2b11d63bc4146872f031e10640f187331e8612bc4d281dd0bee256c7838263128e047475f856d028e05ec2d685df0452396a7a3c7f90e5e102c4d28f431e8b021c4bf832f12d13d0e3fc89a112ea01e424e8f2b11d63cfc0ee895a8c7712b431d46b18d961ac276ac6fd09b134260ee8d089abb060c750895a9a1307b44c9c60508511cbe3fc899d0e5e13ac274897500f2264c76a818503c602140508627095a39fc36e82c50b6e17940e989a5035206ac4a38997823a34224c9c1e307f60fbc4d28e71132d262e0f4895a8e5f26741a383490e5e025c26489751342262c24e87f900f23b6c36c86a706320b8c19682cf1aba264a397c9a10ff2078c47581ed031a1cbc75e89a48e5f17b40c28f310e5e3b6a798c4b7010a1b5c36e8e7f095a1c0c74e8f3101413d062e385cf0b5d3cfe2f382711e0d3cf61f584070816265c4d282e513693bc603f80971de21cca79dc53f0bbd3ce61728f3789720c7a79ac4b903a53cce0c68cfe9e63070c26c4f2f8076068a2bac57504b5392672481489e5b15ac20285ae9e57021425b87329e5302140504f2783523a72734c48b036d078e0f181eb1cd1362e20e8d8a9e37179c7924e699e3639a2792c2971e471624790c6fb0ced3c7e33983ce9e3b0c7c17182e5132e15ac77c4f07830601e47834f1b83c60ce44b44e698ff239a44ce4f1981be03740124ed583c223aa734c25f030a3b544ad85f103c625d44b48079066239a47834ed583d2078e76a87f903c63c5e19d89689e2b12dc0ef88ea9dab25d44d0825f1daa09ec4ad8183093a01e432bc6571ddd3b564ba89a104be26942f184991e2a256c0c18ed49e2b268478a89a483c7097c4ce81e304f6256c0c38ee5131625d20f1c9a5133a268412f897507f6078c4ad8e87830e3b920f1c49907f617b412f8275128e157c77f8e870b12053c3fc871f0cde078c1284f1584be09d44a38ecd03ba23aa743c5ed1d0e3b6a789ce7f0c4d3c462b282e507a13c3e04683209e1b15dc1f44f0b88720802784c0851e0f0a5c77580a09e0b3b8426c4f0382ce05d40844f0181e208c277fc5e507f6127c77ece8705893bee22d82b89df3047c1f34ef7896a0c7a77ac55d07a13b5614b86770cf61bec38184d90b763b542c44ef38ce61ca2778c4b512fd3bb62f18eed1db53b362af871b096e06ac37e8e7f0cde3b340e9415d8abe16240ae871f1cfe074a26ec1250aee0f9a0f1c1ab03c5135e26e85b709ad078e0f188ea9ddb1b6436e86fb0e063bb2777c5ef052d3bb62c485bb09b13bae316867c93170fdc4c54ee9852e195e0e686570cf53b9e2f882969dcb17c414b8df19be20b12771c56b07cd3b8633f87089dbf18243414ed587fa262a766c15904a13ad616287318dbe1c1a051c73101453ac630886889d4f15741e74e979d321622747c175021d3a1e2c486fb0db139a6043897e9cc31a2c31e4e49823e265a723c18500f239841624e238c2618f26aec3ab131533ee0b086e88e67028426c87318c5e1c22397c3f913151cb616783a68e57032c28182028e470aa476647219a823b5238ec02b1d1d1c6e2f18e968e3309fc7344717861a388a388c3131d691c2e0168cfa8e0b0a7475846e1853a3a1a36ac0331d4d108e0198d5c83ef06840fb429984fe0a620e9c28503a506c60cf81b085e70a8417942c58822108a14fc29f0589089e1418226834f06740d341a5833a06920eac28503a90bbe15082ee83f306840fc46cd84fe391a14ac27f05290a4e13f8292852309fc14842b3853a0aca340c0331c910abe14e82ae856f0a7415b42c7853e0b1a164c29f05910b3614f82cc86b70a8c1ad436185460d821aec2a306b90f4620983d0863f105c18f43cd88260f3231cc6810c7102ee34080ba8cff1a0433f466d8d0219b2317c6810c5d058637081608d571b8435546b58dc21ad2339c6e10d9918b6370862c801f19cc00746258ce61892311c6730c45184e36a86128e071c1438146b38e0a1aca32fc7050cbd195e382865689eb1c6427a46fb8e461c82365c7230d951a9e39186a68ce31c8c33846558e461952373c72d0dcd185e39686168d931cb436446bf8e5a1afa357c72d0d5d19be396866e8cd31cb433446ed8df61c42369c6fb0da51b1e37d86c68da31c5c368469f8e2e1a7a362c71d0d89190638d86408c131c6c30446b78e361ada2e1c72f0b851bae39985c28dd31cc42e146e78e56170a27ac70b09e910ce37484328dcb1b9c21946418dca10ca31fc6ed086518f6375843282c318fc0b0463b8c7a058231cc64102c118c631d81608c2f18e40b040bb8c6202ea007c617001d184e309800e8c1b183400746098c12003a76ec03d1cd5093e140824e84a30a0412843cf88260f3a1cbc415072d0c8620b832085db0a8417642f185420bc2175c2a105d50d7e151835e9ce70a9473940938836024a75ec2871d793b2620c8ec89c970a9472542c1854a0b0275fc2891d7d) (ReplayFast.packedGroup 6 0x40cc46d83f3117d40ce1f883ed1189214e20d885510a60fb4427502f88c23dfc817503189fa14aa817c16b02e63aac0a24f35811a3cd2816c5d30b96141480785a8916740a4459502b8ba6172c76e813f0d46116c2d5502982f205ac08750279d4a034a812c3c120471b1434250218836107c741900d16660c4c62a501f87220dec62d901da02630fa80dc5ef052522ce20f841d1166106c46388a5203a406c1728b3318aa30bc0e180bd1749406e20f841d1166106c463900d2035407620f841d1166106c4638e83203722941728c2ea00f2ccc80d901d203e2ccc14e90070dea1a2c3858ad2a03f0dbc80a8b28a03b2ccc581803308a20e1c15a86850de2401c80dc54f162540661da898ea02f107420d80ab016602c45948b0d0a060daa80ac41d0836030a809c4fb1d85030e0618364a0230aac746500f88ba3cba806c41b083e402e24482f8a013106420d85a70819401e2288e65160d40162fb840b1eb5400e2bb812504b5400621582b49e4b179c2ae8f249fff17ec2ab45598bea15627fec97f08e93e3e2288fb6904b3e3c4124ffb808a06920ddc203088606ea7fcc5490a250f861a583eb07c20f1c1858a649fef0f1c5324ff5891612aa7f9c48b094d3fc627484a69fdf122417e4fed91460ef453340b789220bfa02cc2a3016e01643044feb823e10327f4c40d1fcf047c1f44fe588ce01040d24fe384f2080a177c05d08fa0bba7f0c46500860b227efc56d0b553f762338efc9fb7119423b4fd9861a287a177c30d05dd3f5e24c8a3a81af18dc06b4fd586260aca7a6c5431e993f4e21b843506460b6400c82fc9fa313ec7e7c3d31d893f3610f8bd89f9702e4279835e9f9316847e3c4590a553f1608080549f87116424484aa9efb11647be4fc18d120ad27dfc32300ce0f4c17d46198c321a320fec289051607f40ff80150872068a5b6c37316d93ef600f801500f93e26144828b1f11014602080ff00a13bb6144828b1dd93e9621c8fa49f7702a47ba4fb980a639dc23a4fb78a9e11da7dacfb5005a00a458c4fb595ca00c45674fb388ca11d27d8c9a9047a27c27d7c05b00ba2e4c7cd8bfa9f5b00b434686850c461bc402a823d098d3eae2a288589f5310f4251452588b214927d3c435087a129a7c2cf85159d3e9622184aa9f4711642d085228a331bb428c4fa1808601527cfc54b03c5149625184430a493e76008801b01c13e6e144828d037b124403781bc933b267423b4f9988fe1902064cf9314e203244524f9789060bba7cac8ad13f727ec4e24f938726394c1d883b511513e4621e82fc93f708e411e89fa9f1f0ed41de8822904b20943ef83b310513e3620b808d02c13e2e3e4823b0f993e1e2448e6c9f0b0a3414384e9015207b27bdc10500a939a619180bc9c970e545504b8788ca0a7a5bac3d31cd92dc602f848305e12db608180d696d3117c72542058196140c10249b3942e08f44d94b3d85120a347344ad796d22cf45c38b7516da05dc1448169050e2b5c0838b7101fe21241318846970f2da45c381770b9a05a40b8828b0bb60a1c7bd8f85020e2dc442c81450b4a154a7c2c5d50b9a3aac23081410b512e1e14482871f0a09f45c18f8696db0a241458219041a2e1c5b68f8989fa07fa7c2cb831f0a3e1e0b4817102853e165c1816902e23e062d38144970711747554b699efe0a2c1448eed16da00ec2ea85cd051a0a1c0d1843708ba06dc5c18b691f023e0e09f85a904f93e0624a8b870baa0a242e68b750b56083c2be824912913dfe01d8cec9efb13ec2d0852a9ef70a24143827c9ef301940da4f7788ca131a7bac28d050e07b27b9c0c301c13dc6497884b0472252a7b7c4fb1d893db625b84d89ed7157c2c44f69832a03cc21485c7074d3d9e24584a29e6f023479b4f6581e604227b1c041005a015474582b09ec304942bb83e49ebf17f47ad4f5d9dd60a627adc18f08513d660c2872e957f0ef41d98abe9eaf12d426c4f55992a04046984227847a03a4299822682230444564849f14f13d4e7a98ddf0a9a39127a9c5490a9e378a7a8c3b507762a727a3cf4711393d3e24d858c9e9b03e41d44e378232050a709c93b0e2e384c1898e3681930ef472940c5819203140bd4f4b893a237a7a4c3b914793d1e1db88929e8b05fc13785e7047e0a527a1c5e70aba0fd47924f3d851204740bd4f1d823a096a4d2c0eb134919c633886769e2f019478b498b93160aca78bc48b0371265e13c89969dcf061c7734ebf823a3afa78ac4fd0a51196e2b2865a9dab1b9c76a462b8c56028236fc5ed030a1b7a31dc63b01413bf602081a69de315742c440a3810a028c38d4d7783e235da29ac0eb0a693bb606081fc8dd703e41d3466d87f2268229ac415050214d40f882250cda1baa0aec1ab02b939262f28efc9abb0aac15483e28cb706ac74e865b04a134260d58e9c934b14d4112465b8ce2196a4d0c49b1dd908be02084671c45038e140866f0c2e093c07181ef045d267637886e4822b0454127498b88ee25fe378868492eb00e47394969886e110c294495b83d612a24a3c45d03451fe60d4825a8d971b2c36c472f810e028236fc4b5010e1cca356c4991e5508a636f82c483c708a40f1833d12d1078e1148f17133a08a40f1818703ce256a0f1c975134226742f68229031602a40f182c50dba1c0c24e8f1509b1))) (q (ReplayFast.packedGroup 6 0x2d36807807a95ef119c23a48b39886152c5e846bd89fa3f22250c307056501ee1c78b5311662d34018800308a20c1c15986870d7a1a34312805d00e6106420d841f081a411c2bc8b6500f611f457b84a0916701cc04588b3061a411c5b248b382f205ac08488b28117106420d86d5011522ce00185cb083210742ec8b670aa2152472943cb88c600fc81643598c120d64320438f80e605ac0b98145071e22cc1e58ba516ae0c2c80a85cb0bb2106c2a88bbd078e0db45534bbd98860e045354b5791660e3c1e58ba5202a106420e841b177a310c1b68b56977b15240014ba5800630e45db854917492ede2e585d90aa12e9661c9015184e0ddc80a8c27147a107416f8e4b18352d861888031013a01ea599c46716ed0f2e459838f0006172c2ec855116662ffc60b854907020f2c1e3901518050f2e20d8aa687930f2c1e48cfa966717641c785cb0aa222cc0018b610a922cca5b0c0030bb2172c2a88b330a9e2f7a5abc3c7154a0ec454d4b33966630e41bf90150836310c1e38aa6966700c422885d30b96106420d838b206a1a243769015154e2ab41f88513156a13b427884ef0b5a09e41018bb691670e3c4594af7813213341a348b39856403c80a8c3b189a0c3462780030b9617642a883710a9229aa1c7cf7f071d0f865bf804115e50e3e5a98b5b20262d5c2e983e120260db45ab42038182080a1b2c41b083e3a0a045cb6902d605cc35181428007022c1c78c0d00061a8c5b0400386ca000a429c41908361b562d2840c871f022c8098c3f06de0e3a164c04508d20b221c7c5d90b960e3c20c841d00063d442ab8aac871f000c2e5841d0bb20ecc1de855715410d3e51a83b31471022e1a7838f181a40840458c2f18aa0c1c5c18b32871f0d3c20d841f071e2ccc7418c2f10a6315418486d51891214e1a7838f12ea2cca1c7c003207e30bc1868c5520a22d841b2c10115ed0d7e01c8e730da90d3e1a7800301fa10747c98a628037107420d83651d86006c21f8e9286af0d0c0f58340869f316c1a7838916c10d3e62d901506e230fa160c3bd1ea1048e31b842280072e94617812308fa0b046068305069e31241c78c3f078e0dd4001835718b613bc1af800d000a0bc4325870486af0e3c61f834f18922e9461783c7058230341ba812300063f2c5de835716c2214c72d4003860a11f435d86110d3e1a2417880030e09214e0bc85d904610d5e1608c0d069e31241c78c3f06ea2e946178123060a00cc05990270e090d3e0918ba5185e0b046068305092a22cc2e985cb0832106c206834f166604f40a08b610b5600cc80f90130e0a299461f868d06ae18dc069434f8836106420683eb02460b046068ba5185e0c140e28bed027e09ec5b0901f14ce3a1c4fa42c18832106c160840d20560d3a36ac5d30b96106420d840d028216aa160c38f187e0b0462d8123092a2e9461785d30b96106c62485a906ee0f1c2bd8aa8871f40541a7c85302f205ac08442c1a03a117c42988b302f205ac1ca8c21021200f4816412385822ccc62a841d08360d3c61f82ab1d1a40541b28ec320262ef45b08015015613b421c8c5b0422048c624838f1cd6303422b8ed08247084420c841b12ea1b542068c0d0af2115c28d812308450d3e1608b3318aa106420d834f18b613bc8248c4912ea10348048c0d0af204f45f6845706f22d8410c803317ae036a824c34f18b62e9461788b3078e0ddc826434f98aa2e9461788b308360d3c62483c706da0e546108a3705be29941818c0c858331545d28c2f08360b041a78c49061641246069013187e0f1c1ba8a64a0930d3c039816b02e641063518144869f168482042c1974a30bc02e8c5518b60b046249049202a30fc1a79051181a0de40188457209e412c341505188b63b72827c307056d0d3e80a8c3f11660d3c1ab904d8832106c55285cb0bb215441d88aa6a0972e040ce8ba5185e0a84304804115ed4126039904782d605cc80481428dab107420d839106fa303461f8e73002a0d92160cc55058200bc36a8b608583316c16086d5974a316c80a8c3f06ee30bc2e983e085832d8436a8c0d08b60b0236ac38f174a30bc18586d50c8a2ef434690390c6e30fc05980d281af035c3464ba58836107c5d28e8316652e961808ba5201a070c62a5045827e41042e985cb1efe16aa180c41b083e01bc2488300a087030427e8202914f00bc05982a306f6409c3884853914e15e442990418832106c206502d85be0afa453d02d10a622cc20e841b2082229c451834d187e3b0c1b3901509f62ef45b08c5b04222132820c4190836103462a85d30b96022c606903f185e0c34599814116d216aa81fc41b083e0bec17c8013086e39aa045d021060a30ba044c08901161822816c853083640fc46a85a1205940fe8068c2f207e22cc20f901520820d3461f4f938b9610642ec8f92a07f106c20f900d185e40fc46a88b905ca22ba81fcb61201a30bc429841b083e16842d38c5b207e25d46068391117a410645182e5116140b620c841b11a222cc2e585d90aa240b27c9c5511f2540fe0b58173028540f62308eaaa077094c13e5039883a106c80850379efe16a281ac311056d40ce06080e0a05b0ec44694bd78246146a429d02f2066316c5eb8c490832214c10b902d16c140ce62484192066312420c841b11a223541fc88bca067) (q (ReplayFast.packedGroup 6 0x37de71c8d0b060e389a6f5c66b16811c76058871c9bcf379c6f587c7046e1f226f5c23d04861fa26f3c80303c608d43ef4a179116090c50b4d0f94d2126c5364cdd893627f266cc49b093a28aa62fcc3f11ba2ac41dc8ac698b7223450983b9140d3156092825c989301046104c4388ce3f94307c60f08e930fe61f88d7076e230261fc3bd07762aaa61ccb731e8d1b8618286e08d2f192434b82ca985f0c3418f4c279cee014a1b5c0c506d530860168053181b3a2c3704bf9823a09625fac68b16c92fce66e830519b12fb61838ce297d3019403e4bd79c5638ec1838d0e97a700b40208fe5177b2a640294bab8316050a5d2cffd05652e7e0588300931711444c54ac580662b12250c03109412e760188fd4972f178c7a74b9184d63b325c4c1831e112e161c28b52957712f455d4b818062413a5bec4511dad1566144855896f7119c7c74b79806240d25bbc2851f192dce1de8f48811b023479c4b6f822e3c425b6c1831e512dae0c28ee496d3065473e4711853a1c42385c29d0e151b362f886cc8b0303342c042e985d22e025b3c27d023a09725b2c4510dc12d5e1c382b496a7115c15a4b4d87a60bfa375c5430dd52d06299822487cb047c1f242d780920b5a59dc16d02ca0512599c04702f5069623381a48e8b1d142244b2996520c3c1828df6965337ac1848de69577397c46c8e5f075e2aea586c49100de102417f44c18982112238cc5f10e312c1e24d85e309b12b6604384b50641264e0cd8992955317cc2a84aa787de3b6a4bac18d05350d7e11d823911b10c0627881fa81170d7c180816b02e6022c820436580f603340a2435f96d20c061038aa700360b0c20c841d05c20d3c066816b02f2042400d82c305c22a9c44942e982f205ac1808207019a2a9c56c810905d1000600082b486030c0400d82c305c10c061b28b0706022dfc5b4835e86030d94583803906022dec4ba8b850612172c2ec8e6b0872117c761855117122aa45be837114d50d960b5817300e601ec066814500f603340398365208e2e121b2c07b154e0c045bd830d0116172c2ec8551155229aa180c30116d640345c2836503862c1a554c54917112a9e3d58aa7070e0e2460b4aa786e61eac809838718051eae01f8e6e8037006c2288b77007e112c735401b80362de2174c1011125006e1038ad900362df41518aa905d200fc3d542e9840e0ba45c484611552006c5be82a315b240b43d5cb770e161a3431b8b2915b200ac069c10101a50ba600d8b7d040e0df400d8b7d054615241538b0d0a0a172c2ec8551119a11dc20f8a8908362a9c3d58ad9119a1bbc37a86410d160ba43858b7b207e2dda594c0b301622ca45be850316dd2aa61c4837315512ca620e841b015602cc1b58b7c961b107420d84ef09e22df47468b6e960702cc5b64ac586f6413a554cb8920262df2466c20702f205ac066810b08ce2dcc08185d90b96155c2a7841911b2107446683ab11852a66733861a941f00d407049cf808211dc30781a4926f24d449b46998c461a621bac37506063fda428c85120322152428c3b1077a214249bd007163924d620c841f09d21b921bbc1e500f9081e103903d06ed1b96054834686ef000c2c0820706ee172c2ec855316ce2d142a5841b083e3a0c5a98b8302822d945b385d30b96106c20f8b470b5615f454c8ac505ca2a022c0c377027a081e1bb807b1606000c0bc85cb0bb22c4c1188b07040e154c59d854b040e2cec0f1813f042a2c5a103d0151652107420d813f1cb62c5c5868207043e24dc49a834d1265144e0cf844d1f310dde2e985cb0a261b9481b86e50a2601ec1bb8581165a2cdc2bd8f7f1675160601d8ced0276273c62f8c4f0b022fd24e7c9cf0af615fc59b813b17e5273e5968c4d0afa04ec5f443778dca00ec289807b0006172c2ec8ced0aa60ddc6278bd30a962f4c0bc85d904622dfc4eb821f177222ce0608f0b1e5d0dde2e585d9007633b42a9800302f20ddc797844b08c608c409d8b3716762c745838ad3061e119c02086e11626152c7d689d686ef172c2ec803b19da154c00184191666273c80a8a0f06ee22cc56583ed15690dde1e3800306ee0d9461c43778a960ddc55a4a0f97a20d941e38bce939f05ac2e5829b007633b420d8ac5141e405445989cf17be0ddc55449cf82f2176420d823b0462273a599c16b02e60522372cb5b0a262d943728b670af6174c2e585a9000617645998b4107da2d142a9854b15692d065b380030b96176420d8b450aa6152c5624b3396ce000c2e584190bb22d142a9854b15951b9603d903d1605144e03d900f17062c0a1c7c4e9095101ee03d900d071e144c03d830103862d02289c003071e113403d83010836107c81f9015169a144c5cb8b331806067c23f82a30dca1a4417d82f9003210f47498bf9072a0b2c5bb4513800601ec1c78b57169a40541808b9f0a260dbc5ce451386023dfc5d5844d00620c4c15986890dda0c042a485130afa04fc5c84b9f83860e3a5a6d01506022e7c2778b4c973f0c040e18b9c92ff25fc2634b57a07e000c226830116ae070c5cf8b97053a40545ce83750e221a2434286ed0de22e942778bbc974b000c5d284c6977b15ec2894ba58006119c7bf8b8896af000c2a48301169b3dfc0e18baa871f01ec5b2841b083e0be421b8f2e80f72d3403d9045071d) (ReplayFast.packedGroup 6 0x86e3d58c07040e00cc10d829d033a0f843044b2d833e016c30440d38f56301c0018451040e00cc159868d0c6e1eac60382070066086c06942bba02630ea01fc03f057519a620c841f0dc9199e1c8837916b6405461d4567965a24d4626421b816602c45dc90391875036e2f3849b0ace036a0abc23703e2157c28681570cce086a0abc6690cde055a857c11f031e101c0a3463b810a18ea856c53b074142ae07986f8935f414c2004865935e091411d8864935f221c11e89aea033161c7909018a153116425143e78ade112417a83e6a14f13e427d83e4a14b04942bb8258a147064c14d50a198820dec607445f88be0ae284bc2a908b2425a7ebca3f1fae287a84fc38916bd42661c09098a13b0e141c08371180a0f4c6004f279cfe3c9a791cf2305290ea60ba83a89e1b15ac1f44573824a3c322b7c56f0ae61122842c4572109426e24c8c0ea1330e245ac50978912112284ac03105da192c15944e189c2177a849c4170826017c24182f2a0e30bac8389080a12317ec847c53b0aa1423609e8b62885f10bc23b508b80ce00d403e508980ce01f2176c41708260bb2840c41308224202842c3792109421e75882b4a10b0ad4758908388261054277835aa10315ec1ff507f882a10440808373078241d435b86c2a0fb1b1c34a42eb882e104c23e82eaa0f704041e04b87882e10545c350798d8e0f02176c05d05d941de019837b05623ac483ac413082a02cc1ae507385da41c673186ce9f5b010c1634efd88fa0bc2746c02900a518c623380410d063eb47338efc815f061c74640ad815e02b405886309e170a2c29e85de816f01bc05b475f872a1a5a3accf0b1dca25842868a3c8a1f1d643d787c30a1e1d7a3accee50f5a14343ac4ee58a163b9227fc50109fe177a837ca6d12de1434535486b86222d92128c86b04a141b627c84f70bbd41ae230852aa0d315741f985829d27060c14bc271052d15a629c85370891159e2dd858485a315ac2b385cf1552148474982d10ad10bde17b832c8b5317cc2d450678a3e2aa2832c53b074d14d61198534a0c711b42ef506182c6051282fc5fd0851417606f80dd051a023c0bd811b1e31416e0c1904ea0b3060c14b40e381c619d232cc4b709b219640ea500987e60d3471e4f5d9eba02821b1c4fb06c5397672e826d04c6250272ece5d12a13ea67d4894b04e225aa7d4c26d04e627ca787c4b5209d3c1621a8fa8807b00f415d4ecd891e0be275fc19304f63af2729cf351e6e1ad43304b9d8116000a06dc5ef1e0a0a4a06ac0db000a0352269c2e5096a178c24c83f50aba134c38386730d6a0f4418fc159063d2d5e0158b56894311442504051805601425c2c4551739187611e861c957712e47874aad805a2e12550c56b1d99291e2a18e52946b09e475f43c988260f221acc2a306b122ee51a900914a20eac52342c195760b045508aac85830b0445d5009946a0edc8044a35947228f41d88a34a0af1ecc3dc834d0f51354e24682f89a830b3c37547218e4235041c3836f1aa53a2e7458aaaa0ab0ffc829c6d10d0d3a2e74588c111970eac4654e8b87723a2a75ac5ed1d6a1362824d0492099413e77790499dc241127cbc05f1f2d024e0498fee8a3713bc28d5009875a290a803ca43075e22627c5c0ed021d38fe71f8e2b06e2387271fc36f070a38fa281c5031f15384e7098a7a9ea305fc122904c98b7316c7a890489c2722a41dd8a669873401c8048a3d075e291a1afc35f1c2609144334b7398722dcc44c504d8bde0a62824d0491111412e11d824510c11cc639884d6a0930edc441504782023492550caa10766230a25ec2c1097a22ee45d88bea08b17bc26c5041854e0a941704e1786321a9c36c4e1386be27425a0c8e10472275a49dc3fb0589093e246832505f1055e5a08157049d1c5e49d8e130e2e0c541888e16a06f101c77c50359b6a36fc1828db6a05b18dc37b502b8df6160a80fd01f10f93e2e0658368901310142d442cd859a3e2c40482430f993e2e11f82410fbd0b360f187ed048a1f1a022c0450599200e4018f8b048a08f43fe480390121f7c11c880296e703f461c8b73077628e2810c3bd076a247a412c0fd1049407e121894a9e1317442eb8f08a03b377c66983131b9140662f5829493ab0c1c6a3486990d208ec44549b393aa26ca804c3bb076a28d2803c893112a0eb444e4a17942e25627fec19908513fee1068d9c9fef370469282111b21212e122824110953e6612089ba9f2727b44f883ad13d53e3e27e8eac80c7018c030817a934b07c44d24f8d8022068a45dc3b111752dce5b98a509ea30ef41dd8a029e9f126c24e89769e931ad433e4d4581e23512265c43f0886132a6f5c23f03c518c66f586309e8f0b3c1d04f45890a1292262c485094d130626284c097db37ec5f68dee9aa335441b78d469e730aac15383a09e2309e42d54e93874e3a4c1d04f0b94b228fc287896a96df2a0428789768d632dbc358808c9e130fa40b683a89dcb14440f14ed187fa14442c64df18be205fc1fd8df11e893b362048ef88d2f1a5c7254ec394aa0eec51d49d5848a08e44ea4e9381ea0da230ec0e91681183630e860c9d1b17c46f886cc9d170ecc54f4e738086309c7d94dfd9bfa3354665830519990b3623482cc9cbf0c143824121824a04841b44e5381f208c2725c4691ff5)))) (q (q (ReplayFast.packedGroup 6 0x1e9419c8791065e1ebc3d481f30f3612641728c0d9c620e5471647658eca30341838cda9beb0a9415482ab1c660c1c70f4df3854a0a9c1b78371072a383a6f4c2a505560aec675837119e537963a883af0f59337e70883951c15336e15282a7055637a41ca8de4981b0a9c1558cdb072a337a3b2c2a705520aac6f983951be91d8e011801d0042005c2394739854e0aac7d78f9b1e9a1ce43b283bb0ec51de67d78f9b0ef21df43a883b7200a1d323becf9b07760ee480287be8ef33ebc3a08f3b200a1e9a2c3c55d0bce161a3bbc1730bbd1dd629e822c8ee7047412a4361882a104c1b04771801e1a94179476f888e10ec295476d8efa0d0c1728fd30f051dae3188b648ed314f47ff46e188aa1b823b3ccc105691d566068054878f0f1c5b847378aa616de2e785aa8a2b1cdc011801d0042005c3b483330a2a16dc3b9876b0ef21ddc0b6876f1e1a1dd415382ab07561dc22dbcf0d0eda1dd43b587790b6e1d541f782e50d621d9c4cb81a91ca53c367db87378b6e07b400e80170046008428a87371fdd1dde15482ab1e191cde7bd87750e6e06142db875505520aac03c8f291e26189c0d586af0ece02347c1476b8eee127c3b547778ed63f7c3bb85b70eaa3e446ae877320ba1b5c357808d1fdf1db419887689f233fbc2bc8f91078a103282ecfef0eea0fec2f2905d058941be0c2862b8c560b127c8cfef0eea1dac1fd8f9105520aac3b985730ece41bc1358e48a0df3fbc3ba8fdf0eee41760c28737067a1da20aec26b02b93f7e2bc84cd03e63f7a81cc4b71d693fbe7bd876b0af21ddc0f984991fbf1dbc2bc844708760a94155852b1c7d3e4615482ab0abe3e427dbc33b0ed116de0ef85b69f6b061475a479d854e0aac20a84170e7e3e843ce45b783ba16da7bdc3390ed116de0f085b68ee30e8c3b845b79f6a1dac7bd876d0eee12d439b8fb71fbe1c1c2db4fdf810e1ad477b82e50ee63f4e2038d5c9f6f178c80287789f6b3dec1a34faf854e0aac7d0c0f3074506560ca905e9f3714ec79c4f7b89923dea7c8c7670aba3e0e2b987729ef70a9c15480970659357608f8d5c9c8b3dac7bd84e91c893dee15282a90e2e1e42722c43b088a0a941548e450f213c4e7ac8f131e693dae0548021002e01f279ec6011eb53cee1de83b31e761eb429d87a29e770ecc79c87a28b67025c2d94eed83123cf275ec459094d16562cf85950bbd39ee1918fee9c8b129c38b4da998a20c4c5974da784ca3daa618c313060e30c2242c485090e177a6d2c5f30aad368e1dc8ab89af713ec1b44d618bae17242ab4d518bfe191a085c18920ba042a6a1c5f91fbd345e6e283711b9934166a483811a85313e2d2906a989b0e1c1c28d58987711b429d82dc98573dfc2aa4c1380660aca604c45108ce2e92441c73d1105301e2d090a88d371cac34d47138a760e9226ac5831d321352069c4f10416034a06ac71301a925fe4bf8b6497f70f4c28142699bc609a466b4bb388ce3eda3afc0411ef501be3d58313061a36943af806f17652f8673b84768ebf1eac1898d61061a369418a8da9176612447348b4d1b4606e46d381cf0ebd06e6037849103712f2627f8368977341e434a432780d60c9c17d4bb3838635ea34cc6991f410f5e1eb8ecc857f3f4c19182bf0022004c7c882d8972716942954b7f89f62de61e9836896df3bac04f4b5b8bfe428a5a4c437088614aa58cc0671a2d25264a4826312b92bce144816902e20a1c7c0827c95cb0e2c5bc4acd88860da24d3c41d1e7523c61fd8e4891df10e42514153873e0b72052c9b311b9027e04f8153014918e614180e90c711b2e0b4817702110f4616286cb07a120b62b68e9e8ec309cc4d047318e623b6a39ec1dd0e7909a60e18d8882af09a40ab473d914620e433288c503ce07a43ea88c100f2178c5c886ad10e6061413a8ea1117d199e73d808c845317b4114466584f6063475e46478a7a155a2eacd3106f6372a2b3d06f1dca2dba28ac76b004911ce39e802487c321fc4d5823512990c0622a845108ae391215dc36f070a34120fcc49d093e2aca0fbc49d093e2b320f9c4450876128a0d3cad703fa2ecc6048ae51792119c020821f034e191c33281f3057607dc0fc80b109e22d247bf8c1285770aec5e481fd1766082c81e8c1283e70aec56b8c0908ce07f45d98bc9043e2b9402081a70c8e19940f9903d1826082c18042bb95ae302423381fd17662f2410f8ae50082069c32482bb033a2c647da8faf07c207cc30982a117f606ac7cd8b9283e72b5c604846703fa2ecc5e4821f15ca01040d38e670dde191c37682bb03e607d40588b491efe304c2a5844f0a2a2e4423943e196323ebc7da8ad71812119c0fe8bb31792087c5728041034e19240ce82890b9a0a2c2ed87610c2602c45a48f7f1826154c2a589a685772b5c2ea82890b9a0a2c146828717920aec0fe8bb3043e23c41318be107c2403c7bf8f8287c32b945e4817702d20a2c1468b49020e03fc41642bb97922b5c0bb828902d20a2c146828711de23dc10f8239176620bc7768106843735441c383731c3907ee0bf81830fb5034e233821f08ee1bbc7338663034e002c0fd405785761eac60382070066000c22882b501a61a0c5bf87ab180e106c20f821b00ae0bec6158307060a159a15dc2070f56301c333837b0576313a069c0d315e5) (q (ReplayFast.packedGroup 6 0xe42b98b9d040e00ac0ce80430542106420f83470132014c30d868f1fc20b9c3048935202d15ce10380cd02f2172c20c841d02d617642a8836582120b0215ec2bd068740342b9433d857a0fac0b58173126a0d9459242bd8072106420f86e50f2900e620c841b083e133401c82f9067a000c2748795186a02a415e844d06860b7c60d8aeb0086000c46684750dea18843bf820680370104021801a867b13a418483030f56304201cc4e90bba174c2b984930f2a00e415e8c350606304215ec30f06122ffa01cc039086e0af419e8be88f2b1e5459b830b18691e5618a8309164915ce20d841f1d0640fc2b98c11062a2c722b9c30f06222cda2adc3fb0e31139e1f78e9489c3139c270447b88f620e41de891a88f70edc1dc884084b311ec07a83a2824b04942bb900304b206e40a6857284bb156c12e4793893e0614478479187f63a1a3c5c5e309323db23c4c6fd1cfe34223c3c49920911e160248b328f070fec74a47819f0e0bfc24785ae8ea312d43a84095812a00921bbc0651e2e0ddc7f9447b87421bac29f820080470fd425a802288f3178c24c8ef0885711ec21584788eff00ac7e2446b88d6418a085ce791c95005e00b810a87cf005c1f3456f802e15ba317c0170c5d0b4600b82d08ad3005c2b4477d802e3e2a260c01709811dee00b8f188987005c26144bb802e12ea07bc01701ed03b600b80ec804b005c0124449802e11222c5cf210b151de642881e2856300c415847778a763ffa3b7c1710eed1ab62f186ac8edb060c14c450f8702143a3b2cb8315e51d8e183909482a711b40a9475788ae2b920fdc18703f51d4e29b9066857f0b7c15f408f802e023a32dc1170cb51d4624e904e8e9f01e424e873289a717b4269474d8bee3cb23a3c4b7209d09462af85e71b4e094478d424d8bfe25d2111c24d0442088c67d47458bce3a4a3a0c18320991cfe0ba81da8e7717147ad473983063c3a39ac0871e7d1c7e0c3904e8b6b178c24d85848b1b16341b783731a4d163669583871b89162e2c685b50b151ace13a90028ccf09ec74f460d89be1394836451580661452297c0330166145681382b48a1f0e141b88e1a86db0e041bf836d1c3d134e0c28f2a88e70fdc38c4447896e199c82244458bf6154a220c5fd0aad10ee29e8230879b09d44ba4395805a1d5219fce5519a10c7e5eb8d011c320c346794251829e0942172cb291bf637bc1818e008557183402a42a982fe4132153ce751fb50a960ba832c83e7021c3b140238d6a19cc172831f1de9007681586d8802f00747d780170552005c00e8faf1f360cfa00bc2a7055600741d18165002e3ce42e384291f5e3e6c3a684d30f7d007600e8757002e3d7c01183ab0f09008e820877e803b007401181f3002e3574223843b055614a472283ad0f7e1eec76587c30a1e4022011c01d002e111c21d82a50556008c3d187b10f023b2c19c87b70a461c7a00ec017088e10ec2228441003a0f343a287b11ebe0e521e6c77b002e3d7c1e6422984521c1a00bcf6b002d0e563da83bb0f450e4e68b838506de3762010c1891d66050a00bc017004207cc0118faf05520cfe1dc876e85533cec3a041f387560ec43d640238f460edc3da4021802e3e6c82087830f01007621084470876111422083cd0f460ee43a240178f0a007400b843b088a40143c884ab0729007600b8393067e111c15282ab027e313c3904017802e3ebc00e4017802e3e6c00ec7650f45005e00b87a30f5a1dfc19c8791200a07ca00bc0170f6a1d443b6877d067214543cb4017888e008c00e843b004211142208017054e0aa415583bb0e8a1cec79c83a30e720ce429785cf0bae05b40ba82830e9e0cec1f4832d0bd21cd43a3873f0f3a11cc1728087096a3bdc35985c30aba1de43a94785a0821e123c1c3ab0efd0e5615282a705560e543c18789061a1e2c6754395854e0aac3c38c0d060e340c1ca8cf68f170e546734789854a0a9c15482ab19bd1e0e18983050f051e1e15282a7055638741ca8e0c8f070a9c15482ab19ea0e5467c477b9bca0eb41da874089a70eec79d87a683e707cc1538f390bae0aa415583a302ea0cb40b685cf07d23e6c223843b0f4a1e6c3d487af0a460b9426984990a9238ea28ac1f3088e10ec15282ab0776148c3e185150f811dbe1db87508edb3e6c3b683bb0f111db67d7873a8ecb1d9419c87808ecb40143db8793054a0aac3d981f31c1d1d8e1728ef68eaf41043c0471f8f6607cc3c98515893238fa1e6c3cd0f4e0ecc3a043cd87560ebc3a6433fa00a0a9415482ab067e1ebc7e987bd0f321e2c1a6833903e60cbc3d082e51c2233e41898c0c867f0cfc1d6877f1fa60ce43d2879103e6382c197879e867f336c19f87630f2e2d6c28a87910ef60ce40f983cd1fa61dbc3ab826f0f290f362888756867f111c21d833f0f5a148c6f48df31dca37d219fccdb07d61d9415282a905563f4c3dc87830aba1e1c19f83351c5a0d3439d876d19f20f347088b5b0d920c4c1c285150e3e179c2c14e2d8e822d6c13885148f0f1ee43bf81f3054a0aac70787868f733f4c15282ab06720cbc0f98e0b0f3e1e943dc8e0f89321dbc71f479f854a0aac172879b0f3e0d3424c8d03060e3872705c2a505520aac606849920ae33e41898e10981b0a9c15482ab1819336e15382a905560ebc3bf8fd3200a) (ReplayFast.packedGroup 6 0xe6410348218926112240ec83d1e6e22d23f4c72b1aa91f0e033832c8f830df425247bf8aee3152207c459081e14aa3dec5ff08391eee00182dc8f7306d40db8013086e068a34dc69b0c651ede19e8eac85b7000c16d47b5886a3cba3d9c18b02891ec62b98a66826304c438b4259829a096208bc957022e22222b8c4870ae211223d7c9a70a8211223d6c96b113e08d44de45958b2a284a3d4c7ed0f8e08e43f4461f8c3e286a3d3ca9900a91e9601b8be88dab26c436a8a128f4706043e647a187f239223cfc105020631d23cecce9020631823cdc341018a3aea3cccce918c5155e2a48cd2847b155c11e479793aa35323caccb719760c1465c423d847a26aa3c2c49f1e951dfe41083bd10391cae1c383890706389238fc41b05b1123e24782068deb122c224401b803627ba372c9a9046e27c236ac23d1111182e082860a8cc7198c2a7854d1c0d19a60c481428ccf00b42288e728cc737042a48dbc81a7152c22780d286870df41a184aa8c5f14f42a9461f936e08f4447460d98560432305c10318e5177e8238c86841b08346b7840c8a2b0e1c0808b570a2a1a3400586230efd17760c48d8a88572ab42a4842b0d09176619e84488ba711445d245cb8082119c7dc406380c601f22d6c0c10049165611b89b082e305c40b48144814b26cc43480a48b0341f41df45658d8e0efa2acc72b09ba4042215c6f10855155e11c8245138914d614580f102f514a680185028a333bc47798ea68a270dfc1e044ff8bee1014214408f811e076a27cc0371cdd13862278e64897b291c1b3448588ae3b5a235c01f01c10f1e18183c688c7063408e82750285111666c8a27093e295a20fc62f02f5106622c8fc7169213dc27c84190949107629d85568007000c3c2441b800611aa20cc00309c1103e001860c86fb000c242436b80062f221b2c0031dd90d0e0018594802f000c00b40638006018a1a0c00309fd0cf6001906c85d3000c785420d80061562062c003018900260018008840f000c2ef417b800605ea0ddc18920c105e600184ff06d505ae2d384a88117000c3c282d880f70edc1d6898e8073261c1d889828057401c1d583b91129006e4f683b310f9000e0bc8419083a05ac001858106c9000e5db8003040e160403d81bb0b02081c03d808b2026006c3d58c028037081c07f801b0056015430f860b00722c0a045c2070b0201ec3d58ae880f7022c809820d08a201ea106c03300722b845778b7b205a2c0a0f2c4ef0a2505ce21f852880f7000c00d88cd02f2106420e816b040e04243bf84bd17c1015e2288ac4807307940b98bdf00722f1c10c82068073079420d841d00f62ebc8088bd102e62f7c27782a3083e000c466844f041a00e41038eab06fa2c4c02b8b8f033e0ba45ed900b179e1eac2418bcd0c821a0c5c042e983ca05cc5ef88cd0836107403d8baf20222f4427782a30a261a0c38881bb8f562f3202bc253034609f400981dd036900e60f2841b083a01ec5d7901117a205cc5ef87ab179a0de401c80570b4e2f6c1068003119a13bc1518eab16261c443418513171e094c0d18013002a06ea106c1730bb2172c2a981e50836107403d8baf20222f4401c80570832081c22e846317b62f340a08b13114e03f4160417383ca01ec0b98bae80f701ec106820680f707945e3807b03ca08445ef803910a6015a03dc1e500f62d1401c813f00ad01ee5a3803900ae01ec09e8b1684ff1f2411987cc83cb0ba41038209042e1604001841d083607945e190110f563b3c60b827f15fd079610382090426079213fc6310e15079601c80570832106c0b986d5176105ce23085d902f208c40a8c4fd040200540d140d78c8a1a0c33180b109e22e7c22b864501ae1a2411e8518822f08d44d840d58066035206bc6450066035a075caaf1d0a2a8a071c3b1156900e61a08419007225c41f5902f067a106401c834102e6038c13f84190bb209042228a7a81c7106401c8341083629d42e985cb07d616b408b825f083a29c420785d903ca056c0a880eb138209ec13c89f713c20a442b280e283cb106401c8341083629d42e985cb07d616b40f28117822e09e44f041e58682106401c85d30b960fac2d6825f02e609ec4fb81e5030607ac40c427f83d227da0f2c27f0832107c530840f052219f45bb8161121e021c0f28818868340a401c85dc82e705cc19ec0390832106c173834314e905ce0b9833d0072107c1a086670a6a125433483ed14d2296c4b789f5096a09b438f46698072106c3348a648a6b0cf41f5803902e60d042e985cb0b5e09e429a86698072107420d83ed075629ba29ac41d0bb2106c20f8a6914c6299452d896f13ea277c2f684b50aca14d478089be8ccf00e419e81730682177620e85739d1222941dc8a628683106453c89f706821064454841d14e20ebc53343418bde106420f8a61096a106c53a841d14e2176480a8a6712e20d341368be704f227842b285351e0227020b9c41900720d0420d8a7502e60d0e53e83f314cd0d0601c841b05ce05ce1f585d302d605cc333827b126a0522173c2e707f20fb453b433d87d605cc0b5866902890b9e53683f114c90af62218439094d00e61a1833d06160af449b82bd06860cf4185803905ce106420f834105be24d459042e7857a0d0c19e830b05ce24d456942e7857a0d0c19e830b0006))) (q (ReplayFast.packedGroup 6 0x13342ea89e91212202c5148a1d0bd6060c14c808500ee12e433e86750d6a39fc19081d303aa11a40d481c3119a174c6ef484b867203223b6c1e1019207a40f58073006e01f403383390eda0b140a0840b027a40d4590884a8edb07ac4f48909101628a42f5876c90bf3dc442f887d046a26a2432d0a508190b5e29c82d69097227c138887c847b07ac2668bc90479211e2468e6c90070c4c65447c39006212c43681e280c301843e14667805a114433385cb1ad1042e08582c8903b27b46314803a03e27c22eac5d519a51e5e1088d928edb1db47758b6c8bab318c665802d197e119c66985d3199511ce2ea879708e622223cbc243047e284a1a7c34f0f2e0c441898dda8f2f33541878cd08e57052c7bf85b08dbb3c748018ecc841f083c10c8d1c8bab078c4ab824510a911ce12088d886bf223c1218a1a858b0b145d7830f14ad0b166e58ddb0606374a11ecdbd190e36d46b2802d181107362ea8dd6819313a40f481cd01922dcc7ff87690a76006e42f801a81930b84198847305c20b0c2758331039a07a40f081eb0192316c16081fb148e0d7c40185f108f601e47948b890c4e12b412f86af0dba2aec16283f707de26ec5448e7110c9032611e8a470191138e01b9088839b07342718fff0a7600aa271cb73039b0b8419881cd08e73ffc2aa8c3b002233b20e6c1cd058101ee80e807b19950a465bc888f04d621ba0e6c33103d61ddc0e6803b041a3cbc0708437003e3ef43cb41cd8eee0cc417081e903c207ac62d81fb039a0834271825f052219f431686b50e5611cc4238dfd05c639a440e88cd0a3a0c4c3cc4847828240f45ab472b86620b840f584cd179e01cc01b8b21117e1f547ac88b089c72f3443487a504c609b44968997108d083649b8e1307720edc45641cd85c213ac271877703d2316c0f581fb0a4e2f445e9825f04fa0a4433b8655039a1c845a38399041a1caa0e6c2e103d613340e68bcf9bfa4074734807b119907360398037179e07325e9cbcd10d21e94138826d125a216a5e8c527126e159c5a38dcc979f2c8424f88c490d32f2401b886893fb09cc13689fc96432c8428e8b77060a0c4c3cc807d00ce34a428a8c8c925b14740e0892c979b37f473488f0979340d48448868978f3ae423a4baf9b8e0c246e1434f9b96371c18a8cca80f72ddc5a682b50d0a1bc423a8467175e32fa015c02b069d00e60f1807b00712f0e0f183b7077621525dbcb0f171a070c5ec4bb18b4212a25d7c3131ad52e765ce8ea0974b0ce45cfd00509512e764c9882189d205aa301c141132514de4c182e082ef064c301829a82d305a40bb810e85af173c29b882085ab059c74740398072078a116ca4705aa0b5c236823083b73fcc26281da84573f945e9864900f22fd2024c22d009208aa264c4c9012f025c0ed4b8f85c20cc416e4b7984e2098c43d4b7788a211546ef4b57968e1caa5a6c02d006631c25a3c385070e34ca5a2c8ab093622ba59bcd311667346c0e18cb291e322944788cd493f333744fc4b29838a1e622b2c6890a921592592caaf07762b2a28ec79f1ea9145e28e842d0a2d2c867488c88963b19ec3818b028aaf155c66b42298452135a58bc07919a92c4e6c786770df6036a581c49b09ad031e063825a95ff180c4ba47e98fd21caa261c4c303b52bce1d583b9119d2bbe55e83af11b51ec63d8857314e20ebc454416582da05923b2c765095123be00480e08c8f17f42fb85268b9b17f432345538bb617342a9433f9caa0cfc477830319991e5e17e8dfc8f2b1e543cb830d062634fa252c45906fa163c25243a187423a2a575c48d05f12ba624c8aae95cb110c17c4ae1969a110c5bc44cb891a0bfa247c4cb06791236246848e869f0d3c4494ad3969242a2562c2451bd5154625485f30eca154255acb0f06262f62477ce551995232e2dd8f1a81af0e4406b43a18742232c46b43a1875e368a07ac3a7074203d45bf476588b216641be84a68a5f110c477416582ca050a06bc21101ad0dee1bd852e88f30fd423c4153a01e1d92024c04902a51dc61e9843705fe007c21c836885070a843b842658bc6135206dc27101b502b614180ac84a3099412847e986fe1fa2395c72b1a091fa61c287e89533178480c4a778486281a537c241047e230a436c23f11391b9637282331f311b56122823b10d90d7e1af86d4822f045c53788550466219a537c239047e24e242fcf71046608fc42f4a57860a37424fdc3b114cd27b66448313192927562f38f2282af24a447a892711d2055c47e49c593e20edc4f54821897620824e0c18110fd26f64de8c69060a31b24dec313060e32ba1b5c0c506d500762f2801d058926ee1fd83f7151526de29d8da48f5f1ebc10349b380da0bea2d7c5d10b5d0a4e2f582928f7f3d841b387be82633a0409849b186ce1c82291c4590a4526ae1008b668a470cf429149a7944228a41d88a249307012407982dc8c1f119c3078fdc926f3fb4535443d887a0b7249ac2711dd123c666181c1199123366e58ccb038635fa453cbf3061a3392452c8a5038a06fc6c348a59b7e070c6be489598fa070c64a48699b7e33241898db48b2f21a444e885f047621f2243c597090e12aa07dc53b01f521a67d88239048a26ea3ceca670e3227d211ecf95047a412c43f423d847a27ea3ccc79d0f31214e1de898690a3) (q (ReplayFast.packedGroup 6 0x412433e862d0d6a30bc05049db89123af24e0c9c113ee05fc45449c1830e27024ecc9f7115208fc4b84931847208fc49845af8b9216ba4eac0c516fd12f62038f5a840b12f410249d185a60e9a4e5d005069127265cf8348935b27e424f89ac937b35d41158dee935326a442a817f12ad26ee07c82c083f307e468749ad893a28624d4c181030e21224d3ced3155126660c88b7283ef07dc540849b14fd1e160c881eb0f0a06440f58b44932f064461c49958a762aa23b7c76f02021e524c8cbbd1fb92616613847691e306fc0e28ba68a6f25c41f98e871299022e16b823700720edc0454191815214dc086803d03223dfc08641918a6e06440864663869e287a0c8c6630aaa064473e81e71a8a3cbc80784391d82095450f8237069d198e09f8d4503be22cc0f38985200a0cdc4ad88f10dba3ea42aa8663114e28a24c2c13f10ca23c680788f090cb28d443248f18aaa23c22d5c5c90ba216aa29bc33303221eac29b452b8aaa369429548a58bee3ff23b7c9bd114911360208c8685ff01b417f876e847727ac4dc823b1479034e6dd8d9f1ae2380c0698dfe87bf11747f942ff87be0bfa0b9c43502e50c06180844d1c52114c713444d889a113c71546b18d62078a29bc10d1e5e10d429b48f18f7209fc478492f842e3e7a1ecc3d9136508f611e830d1c2910f600c843c914f229c5f6492d925a33bc685830f1a0d24b64968e2706223902496c31506263882252c5cf0b8a1292458c44f1ff11e8e0fd87a2900f07ec458817d100d22c60fd87a3111111260be8448915b0f7417d48a59956329c1868c6684b31bac12c486f88a20aba3d1c1850f4521b613889d490d309c478d437d88ba3e32031c03500c50b161be82c490a70ce425448518b4e076a234c46903c51fce2088415082e2a3a3b6c54f131517862f085828d531db44ab458986361624354872688d31fd41d887f2815f2534057897087e70fcc4c3899f07fa25c21f9c3f312de0fe44bb43f387ee0fec4c643e987d234d21f6c46907da267c1f989948dbb02f436e484b84ea3cca14bc5fd08390a062f38296844709dc6a141318502088a096c12d02611e060338780901706fc6c147c1896212cc320446988d2261a29fc53f1d891eee4588a85077a2a222b8c5711e391cfe66b8dc1037e3622365c73f046107fe136826704e6276a063c201018e07fa0b1c6cb02c50e7e1cf817a82c7058c1708f650f75076e5c181da8a5b00d47de80e086cb080c29680f106c9076e807816708ba12a433281db03d914060f18bc30a01146e1bc851a81170eac045476d830a1fb2205c40b1fed1da6170832f05b914de29b810e8eab0edc1d68a708e57152427046b18762264231dc5bb1d690db61a0836c8c3310943e045f594d627ec53145d58a5e3c1422c90971e8a0cb22b7c6191fb9059e0b78167028514a61dd883c812b024404a40938126402a084c109026f04dc095817a88d7004c235436d9d8a0f54428836c8a1f280448289d90d6227fa280c853109d0db61a08ec084ab0db412a4469931a0fc44c243ed87da0fe44cc442b8856413212bc18908d104868018503024109562878e2506de38f2090c25704aa140409043e3823e0f8a234c14b19fe080a224c2850c7510ae77084d687d332d41838d36840b14a410242c588361122071caa301c62aba11ec307062638e2031c13300c505a67518cab062a319a03bc56f07d101a6034860d00ed01a60b4900f02d201a403b818902c608f47c08020847b2e0c0b4c0690cca01dc23481691e5e10d411e81290ba908f6234807700d219940b48f2f086a0b14395812b0ba905a60348469058a08f409f8129069e3cbc21a80770312401473e8169134d08f603485f51ce201dc23480df0cca3cbc7bf84390b5608f4762856d07263972162c13d027640f42d84237846e10ac1208233139101a627482c500ee11a406f80690ed207a43b681290eaa01da3b6c1891cae043a3b4c469058a01dc06f812702762bfc3aac76903450b1603b846901be01a407e81eb0eaa0d3c84482c48eab149c2b38de31b9a37846b68c97089a00b402087548e6b27ac50f880d147e1cd4516406989d207a403b806908d204ac7978769886a17560c48e5102d209fa11bc42b135a08dc503406980ee01a4092c13f021901a6266807701fa1da42ea81e103d2062401080df02563cbc11e843700d2103419c8fa880d322940db80690a6a04920b4ce7d02d20b840018b8e8ed301dc372c13d0219199e4b38a51048227ba2eaccd31996318c65f8451005a01042338bc68ba73d4c0e286628b2b15342a78d0c88d3043403b42d785ae078c4ab823b127110ae0f18951047624ca205c40b042e082c68f440b9a7a08246d042e7806600b4639408b939608cc5064025800605ec045809100490b5e2ca82330482274213fc6e503c624bc11d894a83ab0b9c53341d39186220c120884e819309fc3d4407b8e7e10ea03bc07701920ce40f487c30ed2217a03bc4e900ee032403d81d3069e15547ff84610ad2102c5a441d380ee07ac01b87a500fa019c2aa8fff08c20b5a03dc0c900ee0ce44488a1f1ffe0ebc29d8a2080ef078406481e90c0213343b6884b066a01dc6fe901d069e06e45db807b13da101c17d8ecd003201e4466871f0ccd01ee80e8ccb18c610ac1348f7f19660e1c03d407783d6) (ReplayFast.packedGroup 6 0x3140c8883902fe1d4419989108dc3031436ec26d11cd196e11f88e68c87126c75a40c583ce077c482405180a203121cfc051073d18c602888ee890b0144242417380a205ca151c0510545186602889d48213014408442c580a20b122fbc0510c310db6028836c826f014409b45dd80a2211a012c0510049132e02884ca894b0144252455180a21542246c0510919176e0288aea891f014424745cf80a21d921b5c05106d5103e028840e8b9701443d742db80a20b6a2b5c0510f6d158e028871e8aa701442ee434380a20d0a20cc051083105e6028817880070144001441b80a2106a1a0c05106810cf6028833c8a6b01446c540f780a203da103c051040d05ee028817a8a5b01443cd452381521e92104c20900a5131e7b18cbe883f060c25a808713da1d021f4c1dd11c90a36426823310c10a2e49883e0851301440c4841e802f03c400b42578162082449f421f84ae40ca0fec1fd0f5634d20fecc731a72087c69d8289196a0c4c0fe4289843e34ec1448d391a2a18c469242898dc201f469b421f843e31ca143c45d0751087e10f8b831969087e69c87ab1a6a117403983a907d207f6692876b1a2906f67cb831d095240141a341a788ba129a0b8c4670ac501463d5805082a7119c3b640ff86261db2028c051037a0a2c143806915be3dd40c8821f10b203fc81e855281ff0a2414585db050e216413e875f02e101460de81a715ae0a2c143804100d23dd404c8191098e01cc028845103fa30842a2885902a62ad2028cf750322026456b8bd5051a087c5ae805101fe188c5dd868d1f12191462b421f85160a1c7bf855310b103fe56b821f051603fc1048844898f01a47ba81a7098e02a459744c78322026456b828b050e07f42a2885901522c3a146c0731b520c440b58c44837b06f459e828d15c62b6c0df8f84851b06f459e828d171a2f140df8643161d0a360d381bd167a2b5c37b8beb174206fc3218b2e83fb0104016845108ce26120dec52d00d23dd404c81a715ae06f40fe828d15f2131c016804113210a362288ad705120a341bd8acf15c63de40e08ada837b114456b81bd038a0dec57141bd85120a345f7852311e206f4618452d98a22fac0348f7501520714597452395ae2be43b58bd8898f2b5c7e68bbe8887122460343e383c21a3431b871c87bb0f4c05b411982320f745668e4e875312247f843a58d1612745b2437b808200b42e5849d18410dde0d4900286eb0edc39e4369960e126c2f18e9686cb13f45c942618ee239ac009801515c1030606080e1040604fc36e809506c908f611e8305061209843d58e2084c31eac13042f781520022130c23d060a0c3467781411bda09843d28d8c84c30c1418680a919dd08f61308cfd092a1eac11e42618f5638541878e350dca02a43d58e15061e38d409e8d4b08aa05043d282f704c238ba17bccad02020dea130c3871bf20484656810101aa220c130887285cb11447d941d58bee075213bc27710590b662a089d08123024417b4267900e10843d1406d80da22b2125c1eb07bd04c6125813083ab15ac404415d8aba2a6209cc191041904ce0c88348824f178c0ae40e3874a0e8c23682d881a724345348a6d1722277a062cb7507a6110c193836902720312033c0e30f5635240338d5908aa31dc68c8d5701a634ca071c7ab1a9200b463b407d806e2c62033c7ab00fa019c65e407d9aae038c3d58d4918ee2d9403e8d1881c711743d58d4914320c1c25384891a9d034e2638bb280fb18c46994067806e0e3c22e837700d21314332852280cb3c247f3832d0b9e0ea2031c95f047e224201cc2670cb500267978437007204cc32180630c6a0022031c039141e04cc03280350ef900e67bf8b83027604f42d88133024e3cbc21c87ab0c8600d40318fbd00fa05d4033852d06ca14d40798ebb0aaa1dcc3bd83e306ea3a84071803904e6034c17281d486eb397411b8374942711541ca46439f7613e403445638c863f7208ac56303ea04524a4c99b03d61fd249fc38d0066036475282b686cf0f14281425984b20d9a338c6711aed07fe0ff894904d609c449f439f873e081a226c44d1ac9065e0cb829a82bb12dc24d815c8ebf169455446f7805a2dec263ce770ebd12160ba80631e05023e00f80130366023a0f0c391090901be29e8aa880a7321402987ab1b5607846638b831b66131c6d8806f1b39131e18781411b5d07866d88c851b3a1eac6d580531ac601a43b583130622284c6d9406f8ed6358a029cd9d00a632143d58dab03ce07a46d88d630ed6076c6d9806f060a331c2718dac80a736c402981e11b3a32143d58dab08a2014c0e781df1ac61dac62181db093a36ca029c7ab1b563674642802d1b62358c034804108ce07b404c819100a6186c3118e670dee3f74263821d1f5528663d58068942705ac6d740d582020e1c06a4a0d96de1d02107c20f1ff634ca2ecc32305c1074e0e985d914de29da2ecc1e3048a254214cc4fd06ca40ca0fdc1fb053116de2e385b682e705cc23085d88987130c0f64a07a0a60ada500c0a90a5927fe33281ec93f312d44fc477b9d760952300c55516e5148e05481ed1f7a023a151c5a10a45079615181e486eb36dc6dc8dbb06ea36d2174c77b058103ee17480fa868b10a4300834493f7178c24c8f568f0f12d43c349f9810e05f41228f5113db))))) (q (q (q (ReplayFast.packedGroup 6 0x42748b11082a104422e83df094e2c241c2854d09120efc59186c31cc6424a000c00102be12240d38195882e10440f583310672298403c881a82bf13a401b815d01e2115c3b184a90af2057c61485a7032908de1c2812a82bb116c0008061006e0b7c11b83a902b908de16f845b082e104c20a8411046e2c7c60f805d0a9209bc1df86c30d8a398c387909305e62e642188ff50af222c2137c38920a22d3a11bc417082a08dc5c382c700862bd211bc6950d261a3c363869f0dde424c11b8109174508de232844f08b610542088549077e11c41c484cd20a23fcc59f415d882a10446168c190a922e1c34a86c7077e0e248288b5081e3018458d8001006e302c2a48ba5082203c42aa882900f229ea078c001082e10440f5833309521fcc4ca8a96800308dc77d8061006e00040788457070a05745958303166203ce20a84110a920efc811886e81e3104c2088b1b180a0c2c1c082ed0d421b4c2004001806e018477d823708ba03c414382db05120a541a182bb00022d2c079837118020d0476085410dea09ba079c0f304df2e54849869d0d2209565c38c0a81e7122c07984aa80030aec22e845704aa0e14000909304de2c22000c417082a1a7473186910d06000416342bb97ee095458f428985b6117414a823701e23bec030803705d60db41448c0106e2420c35d869f212609bc5ca428985b6117414a803700c23bec078823705d60db41a1846d04aa2c9c15d908305121aec2bc869f1f4a424c37a8b0885d72d2c12a8b0085b713942cf84a8852b137c2624289806e0e1403084ef21061adc38688b11661095622b838502b908de77d828700c200dc5918bfd00620e140958c2c832b0f7c5f281bf173503c677d828700c200dc11b80f1005e06545fe839102571054208812a832b00dc03082871df60e2411b844f01e2065412a86a1212604245ca425581e208dc084825484df13a47f94255889e0654369823b180a20845ca81bf17c508ee209841106161002078c23716362c8c1c88033089e3f0427486d30dda0e44254857901e22cac0b58b150432152428b423796620e246168c0b08ae05720cac39102b9057e20984110eae0c441c5905482bb0c1c176864b170105566608b86825715945a9406181520182079c413082240145508aa481e3104c208830307fd018627484e300e6125425485c1082605540af85b9082240145508ac10e66209a01bc03718ba03c40798061167104962bb903680c313a403040f381e630dc01b828718b9042627483de81e703c401b8c5d01e63bec60a40f395fa0c1c1768e630d062d9462c40f1806e317422e84e9075203c4197833309522a842e0841302aa057c2dc841114ea209c3a78ac081e300dc62e845d075213a45d28417082610445488aa1095100de01b80f1186e01f459c8e6903862ea2078c0f1182a11543b1830501862ce434f8687182602a4004806681e30f2c01bcc2515fa105c20a8043058e1a4c34f80f1167200dc061807d186d00de0788b39006e39bc60a40f1882e105402182c70d1e1a0c01480ed0f563052076c4551fa9038e20b84151f59030e18282ea817f1ec43bb820c812b3d3c4b9849f1345024611e8df680c302a44e4404b8e823d2456c404783063d72012c0bf021a009407780f31e5e1eac21a8768804b00940c48b69021a3abc3da82da804b009402381bb031210a42e48191068a3c0c271832c808f00947b4818903220d1421485c90b8a065479e8993200a037406f803d0a4e0254196804707ca095405b806100960a22030c03d01be03740ca9005031205b407880ed046e01840a489ab0a5e198a023c0df01ba025419681890186046404880ed02f5009620380e301e6009402340e38c1a0424071840707d640140c88e51051e1d6413f8125075a292440789631482060c137815c824b078c526881314b209bc0c185e7052a3c842c3410981c60a3c20383eb200a1834728823b051e064451f880d146e1cd40c1855d066a111443640e3824a17c2023c3a71f4214fc855402581e6062437c810901ba037c0958047012a0094071843f1d89196e802838e8be317ac7c990050bfa155419ecd61067a41aa2f5c1891cf914d6802852682c70cbc0b1441d839e031203fc5351072107403f865b1209110658e874480ff199403f841d0a6a20e4473823511e614f42f58441122d17ae48e807f0bfe25d41e688fb0abe097c06287e70a6a20e40be85ea883b1b7448b807f0be224142ff853510720ecc20e89128dbb1b74802891c8dbb1b7448580c50fce021c29a883902fa0ce44868919096a178c3a746dd92220cbc48545f1921617c4197833912221b8448c45f1922e03143f386dd0be21bdc48880871e0e243237bc90b018a0a3c19881ec8dc303143f3841f121917ae77f890c8a6b183403fc71d0dc2242c38e807f0672245a03fc47b123617ac37b80c50fce062447383b112261c64136890d07de3c1c48a807f023e14d237bc91b0e3e1bdc482471f83d21c7638e80c503d91c7648c871d10721c7c23d89168e3f242c38f832f12211c7e06287e702fa246c2f48087096a1d3c486471d8e3a18147648125824a3a8238ec9170326246c73e83b112251bde12088e68dc307a448240c583be0312119c6e110c608cc42746e584da09c44c646e1847e08e449940c58dc2243448581eb1232) (q (ReplayFast.packedGroup 6 0x2d2c00284170826104407881210256292c5198a25147204f60008373180213ec1e98261181e11647d184c1054a4192095c413080e009444b8a3701a22592090c417082604842138425080e28c451b832906560dcc1b58c008243105c2098411149628cc08f832b0aa62264079c103179503c63d58005082e104460280f101e628cc1918bfd06162892079c7ab180a00d400284170826063c0a2811f14620c8c511830b17f903c63d58c05006a00140008417082603c4802818f028a05bc08f8a31066a288c2ea8315181d03c601a8b3b0002105c2098411149628cc853811f08c20b641f340e387d6052c12f80050b82104c20a8411156e29c43f9811f062a0cc419981451572208c0c6905b1415030e2d18ad2808b00ec21380250c6100d67bf8000800b000401a8b01000a1a8c58d4005808a2c9c00280e3006a2c040008413082a10445988ad10e161a0c34486b70d8e3f2c1df8b0b0a8a396c293846b1f3a18cc80282e8808b00d458080e300763dca002c005163e00d45808001082e10441bf836f16562c9c47584fb1ede0e6c7e78b231f922cd409b840701e1001601a8b0100020114349869f000a0dfc1b78b2b164e13ec7e78b2301863f2459a4005808a1a3c34186950c22038c01a8b010826105401d8f73164e0d6c1ae842d000a0ad2022c0451609038e0718b2b06fe03f420a84110a261b1c3448b310e162b42071c0e3163e104c20a8b3108a203cc36186c71cc61adc3448121164e0dbc15a800506b9048601a8b01000223ac27d8f6f07323f3c1ea8b230186424c59a8b0908b2168416284e51ecd03ce59880fd082a10441e1854f162103c6182832b14c1038e07e8ad1005a1a6407140b989e602e41b040b788a20ad2030c451210e41d201ac0350f562c6a01ac387006a2b42021c15516f900f600080378b420e3a01ac03516361054208810107821b1c344870b166100d6000845f05be2b440198b1e80031eac0004033882a10440808bb901c5000601b8033000200d41c08c04806b0184000c0f3007a00cc0008037024200b407880b7006a010c8458c33060604aa01ac033024203cc01680f1007a02dc01a8001189601b48448c28825700dc22b82b70d121b4c00084130822010c1ff857f02762fc205bc033024203cc0168037016e000401b8b5900862d8a090c033000200dc2098411181e30142bd81210d9e100a090c0370d1e00046078033180a04845fe857b01e6105c209841102562fdc1918a8515060754545412b882e3f8460540f381e62b9a090c30920e103ce01b838500662bc40008afb006e115c187812b0da61a24157403d81e602a401e8ad081e700cc01e80f30241010e22b804281e700b401b838501e504ae1879080824302a458d40f3815203c601b8457007a000459a8b2b00870c3c5039080806700040198c0f008605045f181c1172a148c0214033808603cc078813d15aa00dc1c2803302562bd2078c037005a2ab405b8683210a1a3c07180f1027a2d447df8b5481e700dc1c2800101e600b405b806d211903ce01b838500022bec18280f315e903c609e8b4e808700f401b8b1b00862c04019839102562cc205bc391082a10445568101204901b6061864b1cbd010e01e803700862c9c1bc90830c221a245568ad0808700f409f806d00862c8a036c03d162a104c20883d307ba2fec7e7824f161204845858341049210944f34043806e00f40008b35162a15f42098411060a01845328a6d0e9a299a01ec03d00da010c18980f1143d01b603680f1007d01b611d803d006e03c45fe806d1802420c35c8691016e0d5c191825517ed02de01b8043007a01b460090830d761b440ae8c05080e00f40788413146d01b611d8bfd007a010c000803700da30142bd831503862e540bc80b703aa29b20bcc41114cd01b611d8bfd007a104c20883d3154a08ec5fe83d3049e0c9c01e8037084a109c0bc806d06462fdc0d38c0a80db01b42ed839d02f508ee01e804301e23f6201ec0f1006e08ec1378385213200f4602426f808603c401b838504de00f409f81c517c509be1c28389007e2d2a022c417082a0112130c30d06262ff211dc381006d08de02e841708260c2c839823a808700040218afa834f105420885490b022e1a021c00101e2069c6078261046e308c01b8417082a104402182c70d2a1b1c1df854918a509860008037071200f45b142378002069c60782bf186600040d38c0f01e201740008037082e104c20a84110572112c6298549077e1b0c3638e630de610bc17941a78062000401b823718a5057618a908081e30574000803701e2303c16f8c2318a62e1c2278549054d03c60ae8037082e10540d3826f1816307c57a8043058e1a5434986110d8e1a7c1778c2d051203c41b883811dba30f43b88c4681e3420c61e826101e20c546234289882a10445af909f20f509be16f8c0a834f057401b8417082a10442a481a705be2b9c137838906e20e045a58c01180a0a245fe82ef0d421b1c1e1810517950a26191909d15ca3f3a137c1a705be00dc0ae8549082e105420883bf0d86398c1778bfd1cd2070c5ca41a7806e05740d387ab17ed069e2a48453054e2e1a0aec037006208dc0ae415f82aa03b20aec037070a0004078831318a503c620880f1065e299a078c41714b501861c28036800300dc030815d01e2) (ReplayFast.packedGroup 6 0x29b4132833514d101de01b8043080a00d40028417012601dc619831314b60cd41978fd680ef00dc0498043080a105c4298a2d006e010c20283350951010e01b8035000a00042098415008603041838313186611642d08a9b00ee149429d85f68183104c5324043806e001401a84170826024c18380428127004c01a838716a1010e52f832f144500f60098035070e2d7a01bc03d006a0ab420a8411006e010c09e8a71144a0b3c1704043802600dc0a580010826104422c85a30956121c2448ef900d629d201bc001006e010a03bc5a1081d010e208804300ee28940098035055a00142088307062630cc5b183d3214228e203bc4130822292a021c013006a00142098411008629d41898b63070e2a92021c03d06620fac01a8005000214142e085bd0822102402180f114f229f424d8c3304ca11443b14043881200f419883eb08220c8c1e98111002600d415680010a0a17042de85b908222d8c61190a100862aac26a8aae807b004c01a82ad000a105c2098411152200f45308357062601dc1e98409150a024c8508b6281270014060800080ef0d5c20b841108262a4408f8013000a1ecc095406586fe2d6201ec411082e004c01a800514c20c1c5a883871509004e01a80050002105c2088013007a024c183831300d630cc35e84590b422ed409f886517ca01944f18ff504922e6a032c03d0026024c0358001000a00d41838313186616847f580f300ca038c19884a880cb11647be807705a60192049c001012613ec76080f3007a004c20b841114c203e408c8ee302da03d427d8ec10bae0ca41d340f582de105c2088a6101ea0cb208cc001012613ec07c803d0822105c5308ec101e6004c77c85d10232048419641198002024c27d8ec1007a105c20880f514c103e601e8411082e2984000809309f63b0408c81210002024c27d8ec1007a105c2088a6101e6046409f8a7d07d6004c09b839b01f216cc1968e5b121e12fc8528a79024e2782090c17506564194293411981e6004c5504093802600f40798411082e2984049806501eb0b3c51240f3807a104c2088a4b0826104401e84171522004c19880f114e901ae01a8005060e0c44614403d8026105c209803d065e0ce40788a5f00d6105c209840714bd03c601a800500020c1c189831118662ec4614403d802600d400280f1060e0c4c1888c33007a30a2078c4131446101c2098a23002601ae39d903680270004009806b0c8e3d6a035c01300d604f420b841114c2004c035813d006a0ab420885d91449024e20a841114e101ae00084890172116403584fb1d823dbc1ed85cb09761312035c001091202e4009809300d60cc44ed40b988b2166427284a280d700040098093064a01ac071848908b202e42c785ca81c710542088a4281733f0c00040938912116404984aa80d7000419a89da802700047e8806b064603c419783350172110c00940b9800a00d41898a1f06de30740718c3c802700047e88013017103c603580011fa200d40028413082a10440788a71156e2a7418982f514860cc4603811881e301ac191832500023f440098035000a03d48568fa10b8e0a8c05c8313041901ae0008fd1002601ac07880f30822105c54290ad1f422a5c1dd88b481e7004c0008fd101e201ac1d18175008903c603583d707b203c42138425080e0c9c127839e81e3000401a8005082e10441ab8a61062602e42d080c18912065485440b9800a00d40188c411782314c05c836f1d6202da035c4170826105454684070fe5004e01a8005000210542088e5b09fa410c0358fd10d7a030400980f101e60c8c1978f4d14e22a74189811986de3102079c3d905fa02f421b83650ae903c60008fd1082e10540788633145d03c60008fd10826105420883231e9a29042038a4280d7000472d904308261054079806b1ec204640788a4080d701ac00040f38002396c821812d002613f40908ec10a86051407980011cb6410c09680130242051412c8e7b027a105c2088a60828b000472d84fd208604846a08ec0827b00d400283130622312a090c413082a10447b0811906460cbc090412da08613f410f903304f2183429341219e9a2ada08cc417082610543198a8c80d70464009806b0531046627e8e5b1d82150c07c811906460e9a08cc35701e70bf4323848c81e30c8c7a640e3800a00d4018815e806b00043d580f101e60cc40968bb1181e00143d580f101c604840798331025a0514167800104c203d429d80050f5603c409080f3066204b40a282610826104401a8aa5155610245744035800a1eac01a8b4b01e2038c09080f3066204b40a282cf0002104c208813d06e610345618c010b4a0eec08c866911a10516209841114ea29e42048a7d0952126c607412d8f56038c07880f30242001401a8b4b000210446028b3b0e5a0b641c184f7046e2ff484b8c0f062a299a079c121000a03c4079812b832a0d1a079c0350f56104409084171696064407988b4824300d43d580f1082e104c1978339200a214c60781211526297c24c8a9481c703c43d5841708261054071812b065e101c546412b882610542088ab70fe610241988a71157a12a484d8ab881c703c43d58035180a038c0a58417082a0ce41979005031e12a452e812d028903c601a8413082a10440788a4114860486203811f031e0512078c0350f56))) (q (ReplayFast.packedGroup 6 0x3b409581391fca33140d684f104421904117861b016a000402a409b80c200b40138cd508aa0a74661819f013609a467680151db201040558cc5016204ac7f281ad0c121a0c08c412b805a11543248e670d16046637782b3093a2bda076c4551fba183c1d28648815700447c78e590a8a08740b8409b804e01846618cd503c21a0c04d8cc502623b6204dc21107c50186669802780c209a43d58ced1efe233400a802700863b645bb8895013636140e18dde81370a74020809d1cce3f7410e8e590136070c59680b11b35027630d8132813701040ce829d1b0e35e41bd80ed016201d476f406180c21eac4664061853a00c409b809b192a361c6ef819f00b6018459b88b3007604e410e86491db21884020812b00aa02ac30940618136361c02d819f1bbe3254018829d03c21a0c34686851cce188c3788ed9045601047ee84e103a21824746809d00c1026e09b8313038631f46c28b650d06399c09c804306262d9434286f10d06399c22b8031053a3b640ce837b00823f74270809d00ea026c08c4139916608747ee8ed8826f115c018829d026e0c4c0e18c7d1af206842788d8516ca1a0c76c84671812125c32041379b3613c46c3819f192a115c018829d1bbe3b64115804108ce06bc31f86410c4604ce3418e8d00f20aca098ce6708ce3f740f2821d029a333a096cea102ee04ca01ac6b5006904ae2b7870a811f080c04785ac81e716842aa84e901e640145b981218bd622ea08dcdb5037e35fa070c4a90a7a173c03740cf842a084c03340ab81fa02ac06780e100850466030860881f30cbc54340f587ae26cc6a98327073d02e619984a901ea02e46d2837d187502e63d584a901521174253848901e603e40c880b881f32e9409c40f58f560b8205cc0b9067d03ce0798333049606441f58ba5092a062c22e816b17620b6c2548fa7052a065c46485710aaa02e40ef80a706d603d407c9051072503e63d5872081eb064449b80c50a1e1c643dd8aab088e2a92079c851095103a61fd83fd117d01464708841172221e2021c0430f56349a021c0f91966010c698811900a20f7c0b58d1b037e3492028c04309d234c2021cb4d00a21a14378804301e632ca021cc711a5e0c4c0188455053a2d0c5b286830d1a399c31180f5013a026c689819d08ce30240208fdd1fca25fc02a80e90a66073c08d81a903723a74694865d0cc2017433580430c1202d4112411b80e62cca08ccc71023634c408c8cb30f56349c0188d2f01da1a1437886831cce1154696831100d203d4689809908ce3f9423b81cf0a8a07b42a480670a4e070c13b87b91a35046e697845d075234a46388495023232cc3d58d271a5a2d0c689806b80ba21ac346862516c21a0c7318e6708a200c41888467008230246248fdd034a25fc1ca85e9013603a429984b700d60f2424082f082331eac69380f9970634c45a680510d0a1bc4079c0f3207a019a07acc491a2503ce697872b1a25014622a82b3056a1eac6938313060a0c3c6598d291a5a01442c640f19362074a071c0b90183002c2aa40b98172401406085430581030680289bb046102e63328858816f0fe445140ad815a09c42dd904e815b126c4344093960e09cc74c8b9680a717d43aa8a73075629ea015c2c30b65004e3ac89b912c227740f880528023118478a800b8016168c2d08b83201e052a005c5210a3e002c2eb852a801740f400585a50a424014009853b0a723cbc0dd87ab19da004404987230055024e38b87b080ef004400c877d1f39002e0058a350a42369429e8150801717cc738851f0a424014332903d1efe059c010800b136e0d8c3d58069098633c43d883a1114e127410d8e5c801717cc81e8f7f02960084738818b175638dc6bd800b0e26046c2c88521200a077c0da80770bae15a424983d9066600aa03bc51f0a4214aa000c001089101b6000813080d7000476a4065800218e2030c0010159010e0008160807b000430b40378002170a01ac0010dd100ce00086e6802716742c98206801705942d28b3a800b15b47884001800a40f40004005802601ac0308005006a00c420b8413082a0dbc019835d06b6002c2168767058d00ce01a806b00c2004c1b780050062105c20a86b90c221a443449001053d004e0358061000200f40218037084e0194009803516aa0e1c0198aec80d7000401e8043006e109c0328425002600d41568005082e0c8c1ec83d70006106c2b1816306722ec40358b5515da31040808313114101ae0008037007a0c8c02183d7084a109c1ec80030ac60ce45d88013006a001420b836f00d62d8c1898a5a80d7000401b803d0646010c1eb8425084e0f64001856306722ec401a800520ee41fc1898afa80c3000401e8043006e109c0328013000a00d40188b4f183a0e1c0308c1e80cb0f4c19386188087001401a806b00ca0c4c0218a1e80d7010c01e80370002105c197833913b604f452d406580ca00dc000803d091202e47ad40658086001401a80310826104409e8c4b18a626bc05b40438026019401a403d802600d401e804300cb0e1c0324043800a00f4035804305da398c34182b10069010e01e806b002600d4209841118522d4404984010da61a24340403d806e010c20283eb006a001403b830705da398c34184a1007a001401a8307006e00c400085050b8216f420b806d14b6) (q (ReplayFast.packedGroup 6 0x66053808d00e2109419d803f03ce02a40cc8337032237f400c83d3003e01142c6408d867600fc0f380a9066e064404685971bfa02f4000408d86760cdc11686eb132d01c619d80a90332417c01f80710266064449681050a9e227200fc199032207ac51d808d018900661eb83d905f6093c193817b0032007c07d408d912628b44f5817f05521e1c33e8a3f0d6a13fc0468a36827b237c55983b9159104e600980e2826f255c4a4874711d104ce1a7824b000104b62758606825304d4318412787f602da08cc0a91bf9041e25b85e909b5008e01187071ead03e65c8807e81a728ec06980dd1181034e08c8a0501a62aac8028ab3020e207c0178f3f010e03e2069c0d3084203f462f87bd0741034e5028989005e08fc2ad80d31565048e1fd8e468233041c40f802f00f2077403f808502322acc09188c1004a2aac0c28120824700bc0ee8107103e01fc03c817d1e5200bc0ee81191566041c40f807900fe02140be81211556048c30281f90c5219540e581ab079a2792091c273131104862f283fb0c5504664ff810783ce28ec05c8191118228144c4823f024209b455586cd023219e4559866b024617cc005800500de27944e38107134a2a7a091c1911182048455583bd1561048619d8a3a820f037446089b7052e2aac0838a048233156c0174107956626246f8802e81a7108406e8c5f136e0e82039ca191395014e2f98736805f28645348a1f005e27d40298107200a05fc53681f904e2413c25a832f14b5014e01789f5143229a408c8a1f0f1a1e3c533879d1b1e0fac33d870300a6151406e85730a7615440398a6d16262c1c581844f096212cc4ce850912dd01ce168800b0b51014e10685eb00a500be50c8a69005e034c039820c81a700bc50c900503f212a409081dd01a50486536827512de149c2b382731c1100be50c85ff03ba19940174119823227d409081e914d1048608c89f5024201ce0ee8ebf00fe064440b84cd03f2034c039802514cd048608c89f5024229ac6a889bf024625ba090c0b7048625ba08cc0dd016e08fc4b7410f88c240c2083c025023103d630585de81a314ec7a340cf819e102a017c3cd01a5009e012819b0c0a10a4750813f1d422e740cd86050852009c01f81e901a240142aa84451ea600bc51e40d18b4a0cf475440278f56009a048c7dd0fc21f2c09387c4804f0cbc0ee819b0c0a10a47508603173a07a417080f50aaa03440488407004d03462aa81dd01a2019c802856681a302dc5ce81e90c0a40141e680d3005e034404a40f5891e313a013c0f5004d037e0098189028d024618f87951bfa24bc04840218026008206ec0130219022e0098ec680e305a40384077877601fa038cc6b100632c2009c08b03ba022c75f8c2b0a4e037406f81890322002479787ab086a10dc21c8107027e04a413a80770efa080c0db8e5105aa39f4038877b0e46004a083c08b1e5e10e421a87ab0322002475f80dd004a0624096829b1cfa3abc2e282e11d76052408783231fd1022e6158e5101160094090408b81be00940c481911cfa022c03b87ab0012251c79784350e4637f402940b983d602e2077c0ef020d04c60c88484819f033c107412b891a0bfa091c235016d03ee07d8206821f064c4c1810e823712641fe80c79196413a039c4b709a63ed403983eb109502fe2f2893a816f031c45780bf10fe09c405b80bf10fe046474388a8816f031c4578119016e22a205fc1191152031c45780b7023222a406388af017e22ac0f387d10ec2213208cc11910fe077441a80c7115e02fc455811910fe18145c883cd10e1046644880bf1156031c457849b04e204643e88739065e228208cc33b112103b6792814f0a31031e802820d200a002c45485f3211e15ca05fc0c7017d035629d90910bf60b443a985210976081a063c3391121030e43f83b913e902d656288e10482216a059c3870085026e1fc8e8680d7285c562885704822372030c18302fa222a02fc3e105160a3202dc5fd0c5d00be6268d47071238aa013c2f9087a0bea000c00109d2018406180611efe010c00084e9094a1eac02f8027050e395424a80d502360e340358d7d033e016c226802f016602c46dc8d9109f6031c5238558805f0a7401786090d060ac2035c0ed037e360404d81bf171601ac6c240618f56009c030811b0002117405a8f2f008503564058dba816b018439f8027000203b43d5805f050e395424a86450d1a18dc21180b501aa026a076cc7d037e321a06ac0610e7e115c0768d7d04320352076c04100c21cfc02f80010f56009c1438e550c8a1a0c7318031053a06fc5968db701662dc41b38db88137356c0df8d6480c3000422e8f2f00861eac143805f004e125404d8061015602d41088de11ada2f746ee8c9700d6375205acbad190236546cb8d9900d6357a055c7971b990186000845d09d201840d18015057a3f8a04dc45d1e5e2d5c72a896e80c30e3c000405f800203cc1c74027800213a401380f30951009e0008cc30f56009c22e83a9199a0cfc807848300be334466b8ccb00861914341868d1cc60bc41e383c5199e140c0918cc4804f1eac66584e91762116466883a9067e3dfc021838d18c63dfc3cc84c68003009c00087ab199500060138c6300c2009c66a8455053a330c23f819f005a026c59b8f7f04d23b64233804106f6) (ReplayFast.packedGroup 6 0xc40318495103a119c0ce816b099e13444c585470a8a152464b8f7f008611841618c8915ba3c5464080b1006a39a464640359cc600c422a829d00ba11f41778efd01ca02242b08035064105ae63c8c9308ce1a143788c8908aa11d2066c0cd01663222031cc63038631f201ec065007a3f74031864881ab254406e884901aa0ee44ab40d582d60c7406a81b9080e3d7c06e88490776078a0b5c94f037a252c197816b018225720b5c94d02d601e406a8959093a064c4ab85790f060fec0dd86d91342195412f81ff06ee07220dec94f1296078c1978957076e254206ac0d5129e0cc44a540d582d603540df895c81ab06f418e835712ae037406a8848837f021c4a681bd12ae05ac06e884902fa03120dec339129506ee0dc894d12aa25644ae81bb11c605ac03c8499099206a40de818509ce1b6432a81c8837b255c197894a837705ac03c86ad01ba05f442441b9929a05ac4ac8955129e07cc35786fd037227ec4ae41b982d625544ac894d129e07cc35786d7154e40144ab40d5877a0ecc0f180d512a502f650c80bc80a7002c0d58052836b115c28d41238bca048a070c18301c1001604e8004835f004c33440bf813a02fa0d6c09d04f617e4738409da00a0422016c02d013906ae32d8108834f04ec00041a5973a042627484a90212117433284e9052a03ac04b8178832316542ab40fb945201e409940198322006411f823501f5051624f8144834306840bb40c98ed2000c1704039907a234401c88768033006406441a180321dfa039c01900e5024600c8090833700644ff4199803207ea0cbc01904cd065600c846883270064354419180321ea20c5c0191049060600c82cc82f700646f34179803207b20bbc0190fa905d600c87dc82e700643f2417180321fc20b7c0190fd505b600c87fa82d700643f6416980321fd20b3c0190f8d058e00c87ca82c300643f1415f80321f4a0aec0190fc1055600c882882a700644064151803220520a6c0190f9d052e00c8810828f00643ff41458032206209ec0190fed04de00c880082670064409412780321fba08cc0190fb5044600c87d6820700643e440ff80321f7a07dc0190ff903ce00c87cc81d700641a340e7803220aa06bc0190fb101a62c5901a80af09d472683cc801303ac0048c6500d231fc0e18ca308ba0a1c64d80d7193a015c79781fc80af0024632830709d202e400c80570d06398c0de40d7801231940348c7f0386328c1438c9b060e13a464380b908a2039c3418e6316e20f1480781fd01ae2ec464f8257040a320a06bc1fd194a035c2818c8281cf0024632828719360c1c01880b908a20aca034cc870012319401880b918f6119c03480ff194501a6156806907bd002607380f30f560022079c07d19360c14075c7ab1931002664c801900120b9c64380b902a631ea073cb831945030e50c80c281cb0a747308b8481c306140be89ef004a21f206cc9c513dd031603c81208187036444d80c3018a034c1d782971489031652780d3018a036630680c394aa034c0618025076e293a062c3b91135030e761889a817f28d413c80110b6102f600c8348817336f405e87ab1bda02e41898ce100fa08f205ec0bd03fa040c08680b6817b32848078e051ae6010400c800919c21eac6f68313020a284a05cce0509d200640ed400d801a0362057c96902e502a600c8804812b025404cc7c3004a199a04ac42104fe291c45d4093876e01fa046c2710f2101c61fd8e17017d018e07280e70c25006e31d801c803301c400c81910036018c106403f8352000200dc03f00361eac054834f00022c3408c4071807e06440714063818200fe01f81e700320644031807113b2079c0c880c280e3018c01f8071047e25dc038827100c608fc01f81e7003214da038c03f032202da031c191003200fc0f389c1016e018c0f5802f077228944fb8a7902220ccc82784b514c1018e031803f03ce27f2031c03f03ce00641f980af129a09c44bb403f83d600fc04a81e7003206444d4806312ba267c4d1885b03be23b43a383b90dc9018e01f81eb012a077c0f38019032226a40f5809900c6255c4ac88e307f612dc321406384e21e4409b403f80361eac01f8063093e09cc6df80a902320d3c000813f03720f740e6841c80c700fc0f3801b0f56018c0548119000202f419989f280c700640c881eb027a09b401f849d203619dc0548655000206a40e3403f803206440f58071007e08fc136878511b6237c74381df00c500fe0c881e7003200fc50a407183ce00640f58093047e01c4508808d012608fc0f581e7003201c450885e304e6127c26c86ff0df63b4450140718126127c1fd80708127079c00c819103d602e44458093096e077c418409391120fec0498511110502e6139849f003206440f585e70f22235c05c8b070dfe1bec76888be8173064425b81df107900fe50483b9111d006e05c80190322006c20c8600803702a401f81e7049602e400c819103d603844db801b000100fe05c803e814f1274114408d896e077c483407183020ee40f580d320720312031c191030e1d1c0938842808b2e4443b403f8032266200fc0eb15e62bba00cc1e70676077c00c8909066e287425c801f03d64014222401f83d6289c4f48191016e05fc0319048803300644ad80f31149006604680190676079c0c885cd10bd)))) (q (q (ReplayFast.packedGroup 6 0x5c007803f001e03ac00b860d0bd60742007c0190036014c0f1800f093a00bc00b401b9e9e003e00c800f07d6012c00d80df023e0fb200dc04b0036216c00b83b91319012e00c80530a02006400783eb0115003e007801b0032012c0f1805312ed012e00b804b1db61b8c33f81850bda3cc4398800f0a9e363c1f480d48097006c00c804b002d003e00b801b001e0064025c16d00a6012a026c05d1541003e2f681851db63ed439880791c8e1b6c36b86d90dc63cc42df85bb096a12cc258906f0cde1b2432a86a702b2056c0408083000e0c6418d82a108a2016402783cf05e60a0c3528615009a18f40fa8115001e13d2027c2a1009e0bcc1418e630c2a1a0c31e8355056901660cf81c8809f0d6434182b506a60d44711400f88a20a84027804d0392067c124800f00b20bcc3508e630dda1a0c0da81e1017501661e783590e1a06d2027c6a50e2a0bcc0da83ce809b194c010c1b10391006e00b85ed093600840c2804d009e3b6c4d08fb50e62006c36c8f3104d612cc258844f0caa1a9c1f48079024603144da831b0102001c15081c9033e06c4328864f0d1610cc28382b4809f15e41f9404d802e15e406a82710f2214da010c49b002e049c1fd802101aa061c0564021803201340b3808b16b60654027812f0041013e0d781310aa5013600b83b902e1012e0f183b702e10066025813d002e006433280b304be09d40df855f0f2601f2025c019009a012c332816c8097013400b85ed0096006433281dd11da12dc042874f12ed013600c8275002e097c026866d009e03e44a0404f83ba0062026c04b002e097c24d801904ea05bc2af87a102e1012e00c8017030a00f609e866504ea05b40c681dd02c100be1db802e8033006406e85008033030400c860d007a005c075803f8772034a01ec25f002e035477386770df63a1c01f898d01b614142aa40198c1a097c00b80d501c609f401e801916d608cc01fc3f90772216a01ec1790a7a1dd41298d610d95005e016803d0096215401f899f0272005c06082d6802f0624077801702f100fe016803d009621540b480d5030603942f7844104e2126c140904f0cee16ec37d85850a9618340f1403d83aa00f4332899f01ca05a438d8b910dfa250c73f8975023a3a742e287f8807b00f413a8942807b039433281e9133d00b608b801310aa012c0ee801310aa042c06a802d0f7a263c1d78986805b05a44748085002621540be80e5005a02843138e7f05ee00ce01f8e9c805b03940f185e902d223a404284b7050a004c42a817d007a00b41da8107131e1c0437e8709148e19ac73f89391d3a14cc30e8065035201b401981ef022609744a1403d81ca078c2f4810b01aa05a447480850cb2039424d8665133d00b6072846f021603540b488e9010a12dc142800d00262154026804f02fa1d6c3ae810900761eac03a8665133e126c5838dcb0dfa1c247b9802d007a01646eb410b8026042a08bc043001a0434080885482170a3c42a804b92ce035407e80e502d205e40e781eb1272045c3a086790cd607b40f18779044e0ed408586970095042e0e780e5021225ec167810b12e212746e741ed82d203943a086770df61554060850501b6267a0f5c1eb148e07b407e8779020215547bf804283db04140f5c0d501ca05a40be80fd001a11cc0f584ad0cf63bbc12f80530e8a267a0f5c169013e01e44b841e9972207560ee88e8821f043c3ba418d972205ba0a4c183004a059a020cfe500821e9a0a1c5271dca390a095c61f0daa2d0204ec8e9107a08d447a405d80ba05e40f49005099200da02ec09d00ba052204ec27b035a17e40c6809d0b6e16ac0ea812b0996050c0d7846a8293027413d8f410b5e06b42fc818d0f0204ac0a441e9961a02fc67841d5813a09ec2fc81ad0b6e17720e6c1d5048a07320f3c3bd1649069624d817482a3054444f81db004a294a0a8c15101fa076c529896b0f5a090c2e68a5882a3076c529815103ce3a840d286031456071c58b41e782a2030c4f987410cfa18b4515838f038e01e466a809f02020bdc02141e5839e05e20efc0750102011a0edc4210179054e1db815281a72864069409194320242030ca1900c101ae50c806a83ab28640fb419b9432066a0e8ca190d61073650c89ac814b286405241c7943211120e1ca1918bd070650c8c3e82f328640bc4175943205d20dfca19128906f650c883e837728644be41b9943222da0ceca1911b9064e50c88d682d72864490413d943204f2075ca1910ad039650c899a819b28644e140cb943223fa059ca19134502c650c8924815f286456340899432222a03eca1912e5018e50c88de80bb002c02e859b015d017650c8325049e10140754037943203aa01ac00b134d00c62a480da801b00343d58c88801b00340d58c94801b0ab463c8c9308ce06746448455053a00c417b8b4d00fa3234182847d01661c14341864109da40f464b84f109de320464780cb001a00240a08559148e0802006c3050e0a1a3431b86831cc6010c10c800d06ce3bf2018cc8918c600c406680431efe325c1c58c91027e071400440319912324c63c8c6300c606a424a881d08ce067422a8add0e221a0c342868f1cce398c378803119160b2c16482e51eee392c29884b509a23cd4729865f00ba11f477e80370ac20392018cc8918c61c443418c9318f2) (q (ReplayFast.packedGroup 6 0x7e10b82088037033c0074007800e118a008c0bd004e02f48028fa9018602f480281510bc6071c008813313e2038407d8ee8802f06ac6b5800b1bbd004605e8011200a071c0d587ab0c1a173442f8d6b1bbe372c5bb800a802310840068099001a4014306885f021e016a005c179039e119c4e7400784ea04741e685c50a46096a002c0b7000a001c0c9800b00c6034c1fb80d30326038c38c808904f6014c1db819c8017007400280070326061403c808d0242022404281dd0379001e002900500c6127c00e8079004e05e40308089050209c433e86770c5a195439781cb037206a42644005803e007403c849d001600140088017000e21f400e801f00f2127400580050022005c003888f003617a40108b0711061bfc37d87070d560ff428590690632221c17181248043007400f8079093a002c0028011002e001c00d84b5065e2202003c24702f2073c2f48545003a008433d870309b212c400340218e8a02d43a04007830619f433b862d0caa027c05080070102020c02a861b0c9a008200dc49d032e222446d82710055005e2f4801d200a038c05f87490e96065c44481df141a0fac20487412092011c00388bf11a219f42dd815901060aac1a98f1e8023001400585e9093a007403c801f0022401407187490e96065c444887703be28343a090490856011c13180070cea11bc0418055055619bc30d81150f81004600f800b000a0a4400885e9093a007403c8065093a0e3c0028291003e002c0088545001e09f428685351c11004600e888f11b6060c0254005801617a424e801d00360014802801110f6005c3c48f6c802301b4002c01b003e236c2fc8023146a004400240238036007c46d81ad003a077401c800e8037002c24e801f0046006c01681dd107900b600e8b910e3621dc37e8f270d65006e2bc838f0a8a101c2bc801b0e79008e005849d005a00d41fa855d00461cf428585e10e4e1c0c3c581dd106d00d600f8034805b007c016803591a218140ee883b17220f3443a402d803e0774016805d1d3612dc1978832805b20f425b805d1d35008e2f1849d0045002e00f801d009e097c0228035007a00dc44488db0bde41640718279001619d4016804d00de21dc33788d11aee219a01bc01f006a0074027804504be127403c9005111e060c32b4035803a007c027804504be00dc00f804f008a00d42f1825f093a007403c829700a201644438883110a0fd423c834d0e5214643168159029e0282028c5fd097900d600f804f008a097c24e8034808b077413d8275004e236c022883c809f007c02781dd049a014401e405d84e6003a028c57900a201b446c404f893a007403c801f009e01740344037911a060c01b40698bc601960cb89351111017600e8079093a15e41c7800f04e6338c2f18a01215e07f402c8883110e0ff42ae83870b11016624e801d03063d0c08d88bc809f003c00e801f007a014c46d888f030609b4025c75111720cbc0a8403d91c2401446c40378236230a01ac197111200ae07480c6803f007403c801d093a134c00f817900561994421402b803a0fec3b0800e803f108401b849d003a061400f81db059e16cc171805d00e2007401a802b1db500d636c86a7063200ae1fb88c4803f007c01588cf0e86127400e86df030a17b402688c707de2a9c0538e4720de3ed436b86d902b2020404180070b7612cc25886c90d4e0f441e7831b08a2013a015c08d03ba221200fc49d003a06140ed802b0d821afc35386d71db62a9c3c183eb003e176417182ad062d00ae00e802b07d60fec1fb83ef003e0174462401f884204241d880351542007a01ac8d5006a234a015c49d0dbe06142f68edb014e391c8378fb50db2056c0408083000e16fc25984b10caa1a9c02c831b0632114402782e300560e5a00ec04b03ba01a402585ff003a01340ae803d02320f3403a809080970074026815d001e09cc01e806501e500760348175007a04642f6800f01ae00740ae80e30016014c2f9800504be09ec0b180f300de06643388102803b069406b800f003a14440bb401d807a04641f8855d00d205340ba85ed0b0600743948727029e19cc3818ea7069601f408880d1009501f601e8119075605da034c03d00d2046203ac3f902ed00f6013803c80db09d4750406580ca05da034c06902ed00f605b8177200a0574079827100da00f40b1406da00a05742af817901e605d424e83fd04a20da40d484af096a025c0af4069876e03fa025cf5702bd00f601e83fd016d00f6079804b00ca01a414b80f3009605e403280690bfa063c088803d01ae101c26e87bf1ec2124431a81d90a5900f60ba849b069a00f2034c1750936012c07980ff0a160604034406581360462025c27101e500f60ba85e301da03ca00bc1dd1085003e0078017004e035200dc3fd0285005e00d800f065e003c0129005002e216c01e8980802f012c00b818300ca06ec4b6811b12f10196025801700ca126c39c406580fa012c2f38017010e3c1a025c00f200a012c13889808097003c012900504e2216c01ec977001e4014059801713f2107c0f182390b9a24f2017c28f02f1006e00b80c3001e40140c1828f12d6257c4b08fa902350066138811a802f003c00b900502da05c41fe8126802f005c01e8ea1001d005e09e800f200a05b406a849b04e2031c0bf8148801f) (ReplayFast.packedGroup 5 0xb424d8273001100563d581ab03ca15540608eb7207a3dfc0088003002a003400dc043002600ac00f401588c2068c00a8f7f207a1eac0b2843b003639645fc402d81c602d41af401b8036001459480f4803700243cf8290800f006c0034029839e1ee2011c1cf036d000e001802301ba038a011c17901ba00a40eb802d004500ae5bb8514805303740d38022803f332c6e480291acd000e0bc87ab01ba0b8400185551efe33b481e8015003e40ec3ba8023000a39a43b7805e803f35842aa803500f63962001c00f0f560b8406e8179000604b4015903b03b2075c2b58301003e00b601d8128803f1eac0168181003e01e400d802e805b00340218515015500ae13e811d02f21324015813b1e5e04d421a802d148e2174000402b89921eac0118859148e01247c780f080071eac17080dd04fa04740bc818f000600ac01d8f2f006e10d40eb81b301ee0322015c005002600ac3cf403780763cbc09f84391eb617142e4808f16cd004e0098042806b030475b8b6680630644018402f821a1e64002402583ba001a00cc0dd0009001e003817900da0062009c1010019001e0bc803502f2093400380930049001e01b807f005e241c00c824d000e00940098528806f00bc483803584ea0062012c037124d00660cd80350032009406e801d037a20f44218185093601fc2af826b0f41009601a8025000900d60208035007200f403b892a808300e48028035007a01dc493403d804e0304494403981fa11ec06087bd006a0ecc4914035806a006413580270072157c07e803d0f7a15546a8891f0a0a23d42da87250cd6003c04e89a4807b15e4013892720421a6c0ab4039816200dc3de83b302d5006600c8901012623f40128077105d006600c860d105d006600c803511f900660139005120601fc0b988f70306032c00c88f8806f024c06e8841006b0ee403f402b839a0012004c1ab017200240158ce28063334c65f8cd7089e002a016c00305b9007e007801f0f56019c1058d231a2234843b58c6e805706ac4de40298052010200dc2f7021a006c011c00d00860404002401b8f5640f40ee82f7021a06ac2aa801b000a008c3cf401b80560bdc00d855503ba043452380f08057077417b810d207a155427c81410fd2074a011c0a501c6126c095401180460044138802c8023008c7d480110a8a401406c402380e6008c01580c302a200c44f7866d13d500c6011802510fa00441dd89ea8047008c016c07302a1008e01180c30022151404a802c8057008c0088545012a030c054802b029640140a8802d84e20a4c33d87030cee1bec01884d68057054c008402380e6071a010c14501cd))) (q (ReplayFast.packedGroup 3 0x1400c80fd0cca1514004400d8006003c0128019001a087411a801305ee22cc79784370002015c011400d80060064002800d0cca2b2c4eb8a47157d00360018019000a1ef46a880c1139a0ecc4e940058006009c002400b84860062002c00b000a03740e0400581ba002c00281ab001a14747bf8555007e02ba006c00f000a127c0e18555001a3dfc11a8012801b000c6a880cc8017000c012849b035600640be851d05ee1c6c05186fd020a39fc019400983ce000c1ba88da800f0ee40d0400381ba079400781ab0f5600540088003000e0024006800b1efe006a005c3010062174c00b81c50172002c6b2400980d6) (q (ReplayFast.packedGroup 2 0x1c004801900263dfc17b83bd004a00140d58f530002008411180288013002c00740078006009c0028009003203f40098f7f0aaa001c0aa400981ba0014007801d046a0024001800f000a007411a83b3001a05ec3de8146801b000c0028a471aa2062a004c003000a05546a88136800b000c0138003001a) (ReplayFast.packedGroup 0 0x180070012006400980011d4204fc4c940018006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21927 : (runProg 6 (evenMask 217) (s21927,get4 s21927 0) p21927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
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
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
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
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h78 h82 h84 h86 h88 h90 h102 h104 h106
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s21927 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4834,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5733 u106 106),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2370 u14 14),Z6547,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨(R u127 Z3298 127),Z7728,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z302 15),Z5004,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5816 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2717 49),(R (R Z6806 u68 68) u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3620⟩,⟨⟨(R u44 Z580 44),Z5452,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1923,Z6031,Z1923,Z1923⟩,⟨(R u113 Z2955 113),Z7015,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3828⟩,⟨⟨(R u15 Z765 15),(R Z5565 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u44 Z2148 44),(R (R Z6284 u83 83) u116 116),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3197,(R Z7426 u92 92),Z3197,Z3197⟩,(R Z4568 u36 36)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4887 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1355,(R (R Z5755 u36 36) u102 102),Z1355,Z1355⟩,⟨Z2454,(R Z6592 u116 116),Z2454,Z2454⟩,⟨Z3357,(R Z7763 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5021 u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5841 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2774,(R (R Z6836 u68 68) u116 116),Z2774,Z2774⟩,Z3666⟩,⟨⟨(R u79 Z656 79),Z5496,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z2002 u40 40),Z6068,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3002,Z7097,Z3002,Z3002⟩,Z3874⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5584 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2236 u108 108),(R Z6338 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3220,Z7587,Z3220,Z3220⟩,Z4648⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4964,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1407,(R Z5774 u36 36),Z1407,Z1407⟩,⟨(R u113 Z2532 113),Z6667,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3467,(R Z7849 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u65 Z440 65),(R Z5039 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5863,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u127 Z2846 127),(R Z6922 u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3718⟩,⟨⟨(R u78 Z717 78),(R (R Z5525 u90 90) u106 106),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6112,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u127 Z3061 127),Z7131,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4096 u106 106)⟩,⟨⟨(R u22 Z1085 22),(R Z5621 u102 102),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6443,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3244 63),(R Z7642 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩,Z4724⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4982 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1501,(R Z5792 u102 102),Z1501,Z1501⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6713 u68 68),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3542⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z5056,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R Z5984 u68 68) u92 92),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u88 Z2889 88),(R Z6989 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3763⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5544 u36 36) u90 90) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2109,(R Z6160 u116 116),Z2109,Z2109⟩,⟨(R u63 Z3136 63),(R Z7322 u83 83),(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4423⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),(R Z5676 u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2342,Z6494,Z2342,Z2342⟩,⟨(R u63 Z3265 63),(R (R Z7686 u92 92) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4857,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1291,(R Z5737 u106 106),Z1291,Z1291⟩,⟨(R u78 Z2384 78),(R Z6558 u116 116),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3317,Z7732,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z315 15),Z5008,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5821 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2732 113),(R (R Z6819 u68 68) u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3637⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R Z5464 u36 36) u102 102),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1932,Z6043,Z1932,Z1932⟩,⟨Z2972,Z7032,Z2972,Z2972⟩,Z3832⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R Z5569 u90 90) u106 106),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u44 Z2152 44),(R Z6292 u83 83),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3201,(R Z7433 u92 92),Z3201,Z3201⟩,(R Z4584 u36 36)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4899,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1383,(R (R Z5759 u36 36) u102 102),Z1383,Z1383⟩,⟨(R Z2503 u108 108),Z6615,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3393,(R Z7767 u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z5025 u102 102),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5846 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6844 u68 68),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3675⟩,⟨⟨(R u78 Z703 78),Z5505,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u104 Z2009 104),Z6080,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7110 u92 92),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3878⟩,⟨⟨Z1023,(R Z5598 u36 36),Z1023,Z1023⟩,⟨Z2241,Z6347,Z2241,Z2241⟩,⟨Z3224,Z7593,Z3224,Z3224⟩,(R Z4664 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4968 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1452,(R Z5778 u36 36),Z1452,Z1452⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6692 u116 116),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3505⟩,⟨⟨(R u65 Z450 65),Z5043,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1788 u36 36),Z5870,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2852 127),(R Z6971 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3733⟩,⟨⟨(R u78 Z721 78),(R Z5531 u90 90),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6130,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u44 Z3085 44),Z7136,(R u44 Z3085 44),(R u44 Z3085 44)⟩,Z4105⟩,⟨⟨(R (R u22 (R Z1099 u18 18) 22) u24 24),(R Z5636 u106 106),(R (R u22 (R Z1099 u18 18) 22) u24 24),(R (R u22 (R Z1099 u18 18) 22) u24 24)⟩,⟨Z2303,(R Z6454 u92 92),Z2303,Z2303⟩,⟨(R u127 Z3250 127),(R (R Z7649 u92 92) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4738⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4988,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1507,(R (R Z5799 u102 102) u106 106),Z1507,Z1507⟩,⟨(R u49 Z2610 49),(R Z6723 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3572⟩,⟨⟨(R u15 Z518 15),(R Z5427 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1885,(R Z5992 u68 68),Z1885,Z1885⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6993,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3769⟩,⟨⟨(R u79 Z745 79),(R (R Z5549 u36 36) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2134 u106 106),(R Z6234 u83 83),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3152 127),(R (R Z7334 u83 83) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4516 u36 36)⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5708 u36 36) u102 102),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2347,Z6520,Z2347,Z2347⟩,⟨(R u63 Z3269 63),Z7691,(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R Z4813 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4864 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1298,Z5747,Z1298,Z1298⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6564,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3324,Z7742,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5012 u36 36) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1627 u24 24),Z5828,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2745 113),(R (R Z6825 u68 68) u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3644⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),(R Z5481 u106 106),(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨Z1942,(R Z6055 u92 92),Z1942,Z1942⟩,⟨Z2984,(R Z7055 u83 83),Z2984,Z2984⟩,Z3847⟩,⟨⟨(R u79 Z789 79),(R Z5574 u90 90),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2156,Z6308,Z2156,Z2156⟩,⟨Z3209,(R Z7567 u92 92),Z3209,Z3209⟩,(R (R Z4596 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4955,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5763 u36 36),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u49 Z2518 49),Z6622,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3410,Z7806,Z3410,Z3410⟩⟩,⟨⟨(R u1 Z414 1),(R Z5029 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1734 u36 36),(R Z5850 u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u63 Z2808 63),(R Z6879 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3682⟩,⟨⟨(R u78 Z707 78),(R (R Z5512 u90 90) u102 102),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u104 Z2062 104),(R Z6091 u116 116),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z3024 63),(R Z7116 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3885⟩,⟨⟨Z1049,Z5604,Z1049,Z1049⟩,⟨(R u44 Z2248 44),Z6408,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3228,(R Z7631 u116 116),Z3228,Z3228⟩,Z4680⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4973 u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1471,(R Z5784 u36 36),Z1471,Z1471⟩,⟨(R u49 Z2544 49),(R Z6702 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3524⟩,⟨⟨Z475,Z5047,Z475,Z475⟩,⟨Z1799,(R Z5955 u68 68),Z1799,Z1799⟩,⟨Z2870,(R Z6978 u92 92),Z2870,Z2870⟩,Z3745⟩,⟨⟨(R u15 Z727 15),(R (R Z5535 u90 90) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2089,Z6139,Z2089,Z2089⟩,⟨(R (R Z3118 u108 108) u116 116),Z7161,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,Z4116⟩,⟨⟨Z1141,Z5648,Z1141,Z1141⟩,⟨Z2319,(R Z6472 u92 92),Z2319,Z2319⟩,⟨(R u127 Z3254 127),(R Z7663 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4742 u102 102)⟩⟩,⟨⟨⟨Z244,(R Z4993 u102 102),Z244,Z244⟩,⟨(R u22 Z1515 22),(R Z5803 u102 102),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R Z2668 u36 36),(R (R Z6736 u68 68) u92 92),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3591⟩,⟨⟨(R u79 Z544 79),Z5432,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1896,(R Z6015 u68 68),Z1896,Z1896⟩,⟨(R u49 Z2921 49),Z6999,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3794⟩,⟨⟨(R u79 Z749 79),(R (R Z5555 u90 90) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u44 Z2139 44),(R (R Z6246 u83 83) u92 92),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3163 127),(R Z7349 u83 83),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4532⟩,⟨⟨Z1236,(R Z5715 u36 36),Z1236,Z1236⟩,⟨Z2351,Z6527,Z2351,Z2351⟩,⟨(R u63 Z3274 63),Z7696,(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R (R Z4819 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4872 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1307,Z5751,Z1307,Z1307⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6571,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3328,Z7747,Z3328,Z3328⟩⟩,⟨⟨Z353,(R Z5017 u36 36),Z353,Z353⟩,⟨(R Z1631 u24 24),Z5837,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2767,(R Z6829 u68 68),Z2767,Z2767⟩,Z3651⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z5491 u106 106),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R Z1948 u40 40),Z6062,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2989,(R Z7067 u83 83),Z2989,Z2989⟩,Z3861⟩,⟨⟨(R u79 Z793 79),(R Z5580 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2229,Z6315,Z2229,Z2229⟩,⟨Z3214,(R (R Z7575 u92 92) u116 116),Z3214,Z3214⟩,(R Z4620 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4959 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1400,(R (R Z5770 u36 36) u106 106),Z1400,Z1400⟩,⟨(R u113 Z2527 113),Z6628,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,(R Z7815 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u1 Z426 1),Z5035,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5857,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u63 Z2826 63),Z6893,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3699⟩,⟨⟨(R u78 Z712 78),(R Z5517 u90 90),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u104 Z2073 104),Z6099,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z3049 127),(R Z7125 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4072⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R (R Z5610 u36 36) u106 106),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u44 Z2255 44),Z6436,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3235 63),(R Z7637 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4700⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4977 u90 90),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1496,(R Z5788 u36 36),Z1496,Z1496⟩,⟨(R u113 Z2572 113),(R Z6707 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3536⟩,⟨⟨(R Z484 u14 14),Z5052,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1814,(R (R Z5968 u68 68) u83 83),Z1814,Z1814⟩,⟨(R (R Z2883 u24 24) u40 40),Z6982,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3759⟩,⟨⟨(R u15 Z732 15),(R Z5539 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2102,Z6155,Z2102,Z2102⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),Z7172,(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩,(R (R Z4396 u90 90) u106 106)⟩,⟨⟨(R u88 Z1159 88),(R Z5656 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2330,(R Z6486 u92 92),Z2330,Z2330⟩,⟨(R u127 Z3258 127),(R Z7677 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩,Z4746⟩⟩,⟨⟨⟨(R u22 Z263 22),Z5000,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u78 Z1536 78),(R Z5811 u102 102),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R (R Z6767 u68 68) u83 83) u92 92),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3616⟩,⟨⟨(R u79 Z557 79),(R Z5445 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1918 u102 102),(R Z6022 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2943 113),Z7010,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3813⟩,⟨⟨(R u79 Z753 79),(R (R Z5559 u90 90) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2144,(R Z6260 u83 83),Z2144,Z2144⟩,⟨Z3177,(R Z7411 u92 92),Z3177,Z3177⟩,Z4552⟩,⟨⟨Z1257,(R Z5722 u102 102),Z1257,Z1257⟩,⟨Z2360,Z6536,Z2360,Z2360⟩,⟨(R u127 Z3294 127),(R Z7709 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩,(R Z4824 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4836,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5734 u106 106),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2371 u14 14),Z6548,(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨(R u127 Z3299 127),Z7729,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z5005 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5818 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),(R Z6807 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3632⟩,⟨⟨(R u44 Z581 44),Z5453,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1929,Z6032,Z1929,Z1929⟩,⟨(R u113 Z2958 113),Z7025,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3829⟩,⟨⟨(R u15 Z766 15),(R (R Z5566 u90 90) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 Z2149 44),(R Z6286 u83 83),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3198,(R Z7430 u92 92),Z3198,Z3198⟩,(R Z4572 u36 36)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4890,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1356,(R (R Z5756 u36 36) u102 102),Z1356,Z1356⟩,⟨(R Z2478 u40 40),Z6595,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3359,Z7764,Z3359,Z3359⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5022 u102 102) u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5842 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2800 u102 102),(R Z6837 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3668⟩,⟨⟨(R u79 Z659 79),Z5498,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z2004 104),Z6071,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z3012 u106 106),(R Z7104 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3875⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R Z5585 u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R Z2237 u108 108),(R Z6339 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3221,Z7588,Z3221,Z3221⟩,(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4965,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1410,(R Z5775 u36 36),Z1410,Z1410⟩,⟨(R u113 Z2534 113),Z6672,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,Z7851,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z441 65),(R Z5040 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1765,Z5864,Z1765,Z1765⟩,⟨(R u127 Z2847 127),(R Z6934 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3725⟩,⟨⟨(R u78 Z718 78),(R Z5528 u90 90),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z6121 u92 92),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u127 Z3063 127),Z7133,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4097⟩,⟨⟨(R u22 Z1086 22),(R Z5622 u102 102),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6448,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R u63 Z3247 63),(R Z7644 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4732⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4984 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1502 22),(R (R Z5796 u102 102) u106 106),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6719 u68 68) u92 92),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3553⟩,⟨⟨Z512,(R Z5420 u90 90),Z512,Z512⟩,⟨Z1871,(R Z5986 u68 68),Z1871,Z1871⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6990,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3764⟩,⟨⟨(R u79 Z742 79),(R (R Z5545 u36 36) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2130 u106 106),Z6163,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3137 63),(R Z7331 u83 83),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4444 u106 106)⟩,⟨⟨(R u88 Z1216 88),Z5683,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2343,Z6495,Z2343,Z2343⟩,⟨(R u63 Z3266 63),(R Z7687 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R Z4799 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4859 u36 36) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1292,Z5739,Z1292,Z1292⟩,⟨(R u78 Z2390 78),(R Z6559 u116 116),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3318,Z7733,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z318 15),Z5009,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5822 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2733 113),(R (R Z6820 u68 68) u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3639⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z5466 u36 36) u106 106),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1933,Z6051,Z1933,Z1933⟩,⟨Z2977,(R Z7034 u116 116),Z2977,Z2977⟩,Z3837⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R (R Z5570 u90 90) u106 106),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z2153,(R Z6301 u92 92),Z2153,Z2153⟩,⟨Z3202,Z7445,Z3202,Z3202⟩,(R Z4588 u36 36)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4900,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5760 u36 36) u102 102),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u49 Z2509 49),Z6616,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,Z7768,Z3395,Z3395⟩⟩,⟨⟨Z406,(R Z5026 u102 102),Z406,Z406⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5847 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6846 u68 68),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3677⟩,⟨⟨(R u78 Z704 78),Z5508,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u104 Z2010 104),Z6087,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7112 u92 92),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3880⟩,⟨⟨(R u22 Z1025 22),(R Z5599 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u44 Z2243 44),Z6348,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3225,Z7596,Z3225,Z3225⟩,(R Z4665 u106 106)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R Z4969 u36 36) u90 90),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1464,(R Z5779 u36 36),Z1464,Z1464⟩,⟨Z2541,Z6695,Z2541,Z2541⟩,Z3506⟩,⟨⟨(R u65 Z452 65),Z5044,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1789 u36 36),Z5871,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2855,(R Z6972 u92 92),Z2855,Z2855⟩,Z3735⟩,⟨⟨(R u78 Z722 78),(R (R Z5532 u36 36) u90 90),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z2083,Z6131,Z2083,Z2083⟩,⟨Z3086,(R Z7149 u116 116),Z3086,Z3086⟩,Z4107⟩,⟨⟨(R (R u22 Z1100 22) u24 24),Z5641,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2304,(R Z6455 u92 92),Z2304,Z2304⟩,⟨(R u127 Z3251 127),(R Z7650 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4739⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4989,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1509 22),(R (R Z5800 u102 102) u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2632 113),(R Z6727 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3575⟩,⟨⟨(R u15 Z531 15),(R Z5429 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1892,(R Z6000 u68 68),Z1892,Z1892⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6995,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3773⟩,⟨⟨(R u79 Z746 79),(R (R Z5550 u36 36) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2135,(R Z6236 u83 83),Z2135,Z2135⟩,⟨(R u127 Z3153 127),(R (R Z7341 u83 83) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4520 u102 102)⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5710 u36 36) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2348,(R Z6522 u116 116),Z2348,Z2348⟩,⟨(R u63 Z3271 63),Z7693,(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R Z4814 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4866 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1300,Z5748,Z1300,Z1300⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6566,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3325,Z7744,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5014 u36 36) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1628 u24 24),Z5829,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2750,(R (R (R Z6826 u68 68) u92 92) u116 116),Z2750,Z2750⟩,Z3645⟩,⟨⟨Z618,(R Z5488 u106 106),Z618,Z618⟩,⟨Z1943,(R Z6056 u92 92),Z1943,Z1943⟩,⟨Z2986,(R (R Z7056 u83 83) u92 92),Z2986,Z2986⟩,Z3848⟩,⟨⟨(R u79 Z790 79),(R Z5575 u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2189,Z6310,Z2189,Z2189⟩,⟨Z3210,(R Z7568 u92 92),Z3210,Z3210⟩,(R Z4600 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4956 u36 36),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1395,(R Z5764 u36 36),Z1395,Z1395⟩,⟨(R u49 Z2524 49),Z6623,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,Z7807,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z415 1),Z5030,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1735 u36 36),(R Z5851 u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u63 Z2811 63),(R Z6889 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3684⟩,⟨⟨(R u78 Z708 78),(R (R Z5514 u90 90) u106 106),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u104 Z2063 104),(R Z6092 u116 116),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z3025 63),(R Z7117 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3886⟩,⟨⟨Z1063,Z5605,Z1063,Z1063⟩,⟨(R u44 Z2249 44),Z6410,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3229,Z7632,Z3229,Z3229⟩,Z4684⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4974 u90 90),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1478,(R Z5785 u36 36),Z1478,Z1478⟩,⟨(R u49 Z2546 49),(R Z6703 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3525⟩,⟨⟨(R Z481 u14 14),Z5049,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1808,(R Z5956 u68 68),Z1808,Z1808⟩,⟨(R Z2880 u40 40),(R (R Z6979 u92 92) u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3746⟩,⟨⟨(R u15 Z728 15),(R Z5536 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2090,Z6140,Z2090,Z2090⟩,⟨(R (R Z3119 u92 92) u116 116),Z7162,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,Z4120⟩,⟨⟨(R Z1153 u24 24),Z5649,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2326,(R Z6480 u92 92),Z2326,Z2326⟩,⟨(R u127 Z3255 127),(R Z7665 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4743⟩⟩,⟨⟨⟨Z247,(R Z4995 u106 106),Z247,Z247⟩,⟨(R u22 Z1518 22),(R Z5805 u102 102),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R Z2669 u20 20),(R Z6737 u68 68),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3613⟩,⟨⟨(R u79 Z545 79),(R Z5436 u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1897,(R Z6016 u68 68),Z1897,Z1897⟩,⟨(R u49 Z2932 49),Z7000,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3797⟩,⟨⟨(R u79 Z750 79),(R (R Z5556 u90 90) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u44 Z2140 44),(R (R Z6248 u83 83) u92 92),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3164 127),(R (R Z7350 u83 83) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4536⟩,⟨⟨Z1241,(R Z5716 u36 36),Z1241,Z1241⟩,⟨Z2354,Z6528,Z2354,Z2354⟩,⟨(R u127 Z3291 127),Z7697,(R u127 Z3291 127),(R u127 Z3291 127)⟩,(R Z4820 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1310 u18 18),Z5752,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6572,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3351,Z7755,Z3351,Z3351⟩⟩,⟨⟨Z354,(R Z5018 u36 36),Z354,Z354⟩,⟨(R Z1655 u92 92),(R Z5838 u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u22 Z2768 22),(R Z6831 u68 68),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3661⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z5492 u106 106),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R Z1950 u40 40),Z6063,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2990,(R Z7070 u92 92),Z2990,Z2990⟩,Z3866⟩,⟨⟨(R u79 Z794 79),(R Z5581 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2230,Z6319,Z2230,Z2230⟩,⟨Z3215,(R Z7576 u92 92),Z3215,Z3215⟩,(R Z4624 u106 106)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4961,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1401,(R (R Z5771 u36 36) u106 106),Z1401,Z1401⟩,⟨(R u113 Z2528 113),Z6660,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3463,Z7817,Z3463,Z3463⟩⟩,⟨⟨Z429,(R Z5036 u106 106),Z429,Z429⟩,⟨(R (R Z1760 u102 102) u106 106),Z5858,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u127 Z2834 127),Z6899,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3701⟩,⟨⟨(R u78 Z714 78),(R Z5519 u90 90),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u104 Z2074 104),Z6100,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z3050 127),Z7126,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4084 u36 36)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z5615 u36 36),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u44 Z2258 44),(R Z6438 u116 116),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3238 63),(R Z7639 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4704⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4978 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1497,(R (R Z5789 u102 102) u106 106),Z1497,Z1497⟩,⟨(R u113 Z2573 113),(R Z6708 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3538⟩,⟨⟨(R Z485 u14 14),Z5053,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1815,(R Z5970 u68 68),Z1815,Z1815⟩,⟨(R (R Z2884 u24 24) u40 40),Z6983,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3760⟩,⟨⟨(R u15 Z735 15),(R Z5540 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2104,Z6156,Z2104,Z2104⟩,⟨Z3124,(R (R Z7295 u83 83) u92 92),Z3124,Z3124⟩,(R Z4405 u90 90)⟩,⟨⟨(R Z1181 u83 83),Z5662,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2338,(R Z6488 u92 92),Z2338,Z2338⟩,⟨(R u127 Z3259 127),(R Z7683 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z4747⟩⟩,⟨⟨⟨(R Z269 u14 14),Z5001,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u78 Z1542 78),(R Z5812 u102 102),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z6768 u68 68) u83 83),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3617⟩,⟨⟨Z562,(R Z5447 u106 106),Z562,Z562⟩,⟨(R Z1919 u102 102),(R Z6023 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2946 113),Z7012,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3823⟩,⟨⟨(R u79 Z757 79),(R Z5562 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2145,(R Z6264 u83 83),Z2145,Z2145⟩,⟨Z3194,Z7413,Z3194,Z3194⟩,(R (R Z4556 u36 36) u102 102)⟩,⟨⟨Z1259,(R Z5723 u102 102),Z1259,Z1259⟩,⟨Z2362,Z6538,Z2362,Z2362⟩,⟨(R u127 Z3295 127),Z7710,(R u127 Z3295 127),(R u127 Z3295 127)⟩,(R Z4825 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4849 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1287 u81 81),(R Z5735 u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2377,Z6555,Z2377,Z2377⟩,⟨(R u127 Z3300 127),(R Z7730 u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z308 15),Z5006,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5819 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2727 113),(R Z6817 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3633⟩,⟨⟨(R u44 Z585 44),(R Z5457 u106 106),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1930,(R Z6039 u83 83),Z1930,Z1930⟩,⟨Z2965,Z7026,Z2965,Z2965⟩,Z3830⟩,⟨⟨(R u15 Z767 15),(R (R Z5567 u90 90) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u44 Z2150 44),(R Z6288 u83 83),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3199,(R (R Z7431 u92 92) u116 116),Z3199,Z3199⟩,(R Z4576 u36 36)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4892,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1364,(R (R Z5757 u36 36) u102 102),Z1364,Z1364⟩,⟨(R u104 Z2494 104),Z6599,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3380,Z7765,Z3380,Z3380⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5023 u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5843 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2801 u86 86),(R Z6838 u68 68),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3670⟩,⟨⟨(R u79 Z660 79),Z5503,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 Z2006 104),Z6072,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3013 u90 90),(R Z7107 u92 92),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3876⟩,⟨⟨(R Z940 u20 20),(R Z5586 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2238 u108 108),(R Z6340 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3222,Z7589,Z3222,Z3222⟩,(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4966 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1413,(R Z5776 u36 36),Z1413,Z1413⟩,⟨(R u113 Z2535 113),(R Z6690 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3500,(R Z7852 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z447 65),(R Z5041 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1786 u36 36),Z5868,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2849 127),(R Z6959 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3726⟩,⟨⟨(R u78 Z719 78),(R Z5529 u90 90),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z6124 u92 92),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z3071,(R Z7134 u116 116),Z3071,Z3071⟩,Z4100⟩,⟨⟨(R u22 Z1096 22),(R Z5623 u102 102),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2295,(R Z6450 u92 92),Z2295,Z2295⟩,⟨(R u127 Z3248 127),(R Z7646 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4736⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4986,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1504,(R (R Z5797 u102 102) u106 106),Z1504,Z1504⟩,⟨(R u49 Z2597 49),(R Z6720 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3559⟩,⟨⟨(R u15 Z513 15),(R (R Z5422 u90 90) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1873,(R Z5990 u68 68),Z1873,Z1873⟩,⟨(R u104 Z2899 104),Z6991,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3765⟩,⟨⟨(R u79 Z743 79),(R (R Z5546 u36 36) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2131 u106 106),Z6164,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3140 63),(R (R Z7332 u83 83) u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4464⟩,⟨⟨(R u88 Z1218 88),(R Z5690 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2344,Z6503,Z2344,Z2344⟩,⟨(R u63 Z3267 63),Z7688,(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4861 u36 36) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1294,Z5741,Z1294,Z1294⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6560 u116 116),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3319,Z7739,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z320 15),Z5010,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5823,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2738 113),(R (R Z6821 u68 68) u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3641⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),(R (R Z5474 u102 102) u106 106),(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨Z1934,Z6052,Z1934,Z1934⟩,⟨Z2978,(R Z7035 u116 116),Z2978,Z2978⟩,Z3842⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R (R Z5571 u90 90) u106 106),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z2154,(R Z6302 u92 92),Z2154,Z2154⟩,⟨Z3203,(R Z7450 u116 116),Z3203,Z3203⟩,(R (R Z4593 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4953,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5761 u36 36) u106 106),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u49 Z2511 49),(R Z6619 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3397,Z7774,Z3397,Z3397⟩⟩,⟨⟨(R u1 Z408 1),(R Z5027 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1712,(R Z5848 u106 106),Z1712,Z1712⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6860 u68 68) u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3679⟩,⟨⟨(R u78 Z705 78),(R Z5510 u90 90),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z2029,Z6088,Z2029,Z2029⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7114 u92 92),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z3881⟩,⟨⟨(R u22 Z1026 22),(R Z5601 u106 106),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u44 Z2245 44),(R Z6401 u92 92),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3226,Z7611,Z3226,Z3226⟩,(R Z4668 u106 106)⟩⟩,⟨⟨⟨Z146,(R (R Z4970 u90 90) u102 102),Z146,Z146⟩,⟨Z1465,(R Z5781 u36 36),Z1465,Z1465⟩,⟨(R u49 Z2542 49),Z6696,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3517⟩,⟨⟨Z459,Z5045,Z459,Z459⟩,⟨Z1791,Z5872,Z1791,Z1791⟩,⟨Z2859,(R Z6974 u92 92),Z2859,Z2859⟩,Z3739⟩,⟨⟨(R u78 Z723 78),(R (R Z5533 u90 90) u102 102),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z2084,Z6132,Z2084,Z2084⟩,⟨(R u44 Z3087 44),Z7150,(R u44 Z3087 44),(R u44 Z3087 44)⟩,Z4108⟩,⟨⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),Z5642,(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨Z2316,(R Z6456 u92 92),Z2316,Z2316⟩,⟨(R u127 Z3252 127),(R Z7651 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4740⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4990,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 Z1511 22),(R (R Z5801 u102 102) u106 106),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2634 113),(R Z6729 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3579⟩,⟨⟨(R u79 Z539 79),(R Z5430 u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1893,(R Z6007 u68 68),Z1893,Z1893⟩,⟨Z2912,Z6997,Z2912,Z2912⟩,Z3774⟩,⟨⟨(R u79 Z747 79),(R (R Z5551 u90 90) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u44 Z2137 44),(R Z6242 u83 83),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3154 127),(R (R Z7342 u83 83) u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4524⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),(R Z5711 u36 36),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2349,(R Z6524 u116 116),Z2349,Z2349⟩,⟨(R u63 Z3272 63),(R Z7694 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R Z4815 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4867 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1301,Z5749,Z1301,Z1301⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6567,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3326,(R Z7745 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z344 79),(R Z5015 u36 36),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1629,Z5831,Z1629,Z1629⟩,⟨Z2753,(R (R Z6827 u68 68) u92 92),Z2753,Z2753⟩,Z3647⟩,⟨⟨(R u15 Z630 15),(R Z5489 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1944,Z6059,Z1944,Z1944⟩,⟨Z2987,(R Z7057 u83 83),Z2987,Z2987⟩,Z3849⟩,⟨⟨(R u79 Z791 79),(R Z5577 u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u44 Z2191 44),Z6311,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3211,(R Z7570 u92 92),Z3211,Z3211⟩,(R Z4604 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4957 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1397,(R (R Z5768 u36 36) u106 106),Z1397,Z1397⟩,⟨(R u113 Z2525 113),Z6624,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,(R Z7812 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z423 1),Z5032,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1736 u36 36),(R Z5852 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2814 63),Z6890,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3686⟩,⟨⟨(R u78 Z709 78),(R Z5515 u90 90),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u104 Z2064 104),Z6095,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3037 63),Z7118,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3976⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z5606,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u44 Z2252 44),Z6419,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3232 63),(R Z7633 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4688⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4975 u90 90),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1494,(R Z5786 u36 36),Z1494,Z1494⟩,⟨(R u49 Z2547 49),(R Z6704 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3528⟩,⟨⟨(R Z482 u14 14),Z5050,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1812,(R Z5959 u68 68),Z1812,Z1812⟩,⟨(R Z2881 u24 24),(R Z6980 u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3756⟩,⟨⟨(R u15 Z730 15),(R Z5537 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2093,Z6147,Z2093,Z2093⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),Z7169,(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩,Z4328⟩,⟨⟨(R Z1154 u24 24),Z5650,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2327,(R (R Z6482 u92 92) u116 116),Z2327,Z2327⟩,⟨(R u127 Z3256 127),(R Z7666 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4744 u106 106)⟩⟩,⟨⟨⟨(R u22 Z250 22),Z4997,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u78 Z1529 78),(R Z5807 u102 102),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6746 u68 68),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3614⟩,⟨⟨(R u79 Z551 79),Z5439,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1911,(R (R Z6019 u68 68) u116 116),Z1911,Z1911⟩,⟨Z2935,Z7001,Z2935,Z2935⟩,Z3799⟩,⟨⟨(R u79 Z751 79),(R (R Z5557 u90 90) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2141,(R Z6250 u83 83),Z2141,Z2141⟩,⟨(R u127 Z3165 127),(R Z7351 u83 83),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4540⟩,⟨⟨Z1254,(R (R Z5718 u102 102) u106 106),Z1254,Z1254⟩,⟨Z2356,Z6532,Z2356,Z2356⟩,⟨(R u127 Z3292 127),Z7706,(R u127 Z3292 127),(R u127 Z3292 127)⟩,(R Z4822 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4885 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1341,(R (R Z5753 u36 36) u102 102),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6579,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3352,Z7757,Z3352,Z3352⟩⟩,⟨⟨Z364,(R Z5019 u36 36),Z364,Z364⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5839 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u22 Z2769 22),(R Z6833 u68 68),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3663⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z5493 u106 106),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1977,Z6064,Z1977,Z1977⟩,⟨Z2991,(R Z7095 u92 92),Z2991,Z2991⟩,Z3868⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5582 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2231,Z6328,Z2231,Z2231⟩,⟨Z3216,(R Z7577 u92 92),Z3216,Z3216⟩,Z4628⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4962,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1404,(R (R Z5772 u36 36) u106 106),Z1404,Z1404⟩,⟨(R u113 Z2530 113),(R Z6663 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3464,Z7839,Z3464,Z3464⟩⟩,⟨⟨(R u65 Z434 65),(R Z5037 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1761 u102 102),Z5859,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u127 Z2837 127),Z6900,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3703⟩,⟨⟨(R u78 Z715 78),(R Z5520 u90 90),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u104 Z2075 104),(R Z6106 u83 83),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z3051 127),Z7127,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4088 u102 102)⟩,⟨⟨(R Z1075 u81 81),(R Z5616 u36 36),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u44 Z2261 44),(R Z6440 u116 116),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3239 63),(R (R Z7640 u92 92) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4708⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4980,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1499,(R Z5790 u102 102),Z1499,Z1499⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6711,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3539⟩,⟨⟨(R u78 Z486 78),Z5054,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1817,(R (R Z5981 u68 68) u92 92),Z1817,Z1817⟩,⟨(R (R Z2885 u24 24) u40 40),Z6984,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3761⟩,⟨⟨(R u15 Z738 15),(R Z5541 u90 90),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2105,(R Z6158 u116 116),Z2105,Z2105⟩,⟨(R u63 Z3127 63),(R Z7297 u83 83),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4407 u90 90)⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5665 u36 36) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2339,(R Z6489 u92 92),Z2339,Z2339⟩,⟨(R u127 Z3260 127),(R Z7684 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩,Z4748⟩⟩,⟨⟨⟨(R (R Z296 u86 86) u102 102),(R Z5002 u36 36),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5813 u102 102),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2706 49),(R (R Z6781 u68 68) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3618⟩,⟨⟨Z565,Z5450,Z565,Z565⟩,⟨(R Z1920 u102 102),(R Z6027 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2947 113),(R Z7013 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3826⟩,⟨⟨(R u15 Z763 15),(R Z5563 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2146,(R Z6272 u83 83),Z2146,Z2146⟩,⟨Z3195,(R Z7423 u92 92),Z3195,Z3195⟩,(R Z4560 u36 36)⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R Z5724 u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2365,Z6539,Z2365,Z2365⟩,⟨(R u127 Z3296 127),Z7722,(R u127 Z3296 127),(R u127 Z3296 127)⟩,Z4827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4855,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1289,(R Z5736 u106 106),Z1289,Z1289⟩,⟨(R u78 Z2378 78),Z6556,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3316,(R Z7731 u116 116),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z309 15),Z5007,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5820 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2731 113),(R (R Z6818 u68 68) u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3635⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z5460,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1931,(R Z6040 u83 83),Z1931,Z1931⟩,⟨Z2971,(R Z7031 u116 116),Z2971,Z2971⟩,Z3831⟩,⟨⟨(R u15 Z768 15),(R (R Z5568 u90 90) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u44 Z2151 44),(R Z6290 u83 83),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3200,(R Z7432 u92 92),Z3200,Z3200⟩,(R Z4580 u36 36)⟩⟩,⟨⟨⟨Z35,Z4894,Z35,Z35⟩,⟨Z1366,(R (R Z5758 u36 36) u102 102),Z1366,Z1366⟩,⟨(R u104 Z2495 104),Z6608,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3392,(R Z7766 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z5024 u102 102),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5845 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6840 u68 68),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3672⟩,⟨⟨(R u78 Z702 78),Z5504,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u104 Z2007 104),Z6079,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7108 u92 92),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3877⟩,⟨⟨(R Z941 u20 20),Z5596,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2240 u108 108),Z6342,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3223,Z7591,Z3223,Z3223⟩,(R Z4660 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4967 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1447,(R Z5777 u36 36),Z1447,Z1447⟩,⟨(R u113 Z2537 113),(R Z6691 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3503⟩,⟨⟨(R u65 Z449 65),Z5042,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1787 u36 36),Z5869,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2850 127),Z6970,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3729⟩,⟨⟨(R u78 Z720 78),(R Z5530 u90 90),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6128,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u44 Z3079 44),Z7135,(R u44 Z3079 44),(R u44 Z3079 44)⟩,Z4104⟩,⟨⟨(R (R u22 (R Z1098 u18 18) 22) u24 24),(R Z5635 u106 106),(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R u22 (R Z1098 u18 18) 22) u24 24)⟩,⟨Z2300,(R Z6452 u92 92),Z2300,Z2300⟩,⟨(R u127 Z3249 127),(R Z7648 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4737 u90 90)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4987,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1505 22),(R (R Z5798 u102 102) u106 106),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2598 49),(R Z6721 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3563⟩,⟨⟨(R u15 Z517 15),(R (R Z5424 u90 90) u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1875,(R Z5991 u68 68),Z1875,Z1875⟩,⟨(R u88 Z2900 88),Z6992,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3767⟩,⟨⟨(R u79 Z744 79),(R (R Z5547 u36 36) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2133 u106 106),Z6168,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3151 127),(R (R Z7333 u83 83) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4472⟩,⟨⟨(R u88 (R u84 Z1225 84) 88),Z5698,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2345,Z6512,Z2345,Z2345⟩,⟨(R u63 Z3268 63),Z7689,(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R Z4806 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4862 u36 36),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1295,Z5746,Z1295,Z1295⟩,⟨Z2401,Z6563,Z2401,Z2401⟩,⟨Z3320,Z7740,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z340 79),Z5011,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1606,Z5824,Z1606,Z1606⟩,⟨(R u113 Z2743 113),(R (R Z6823 u68 68) u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3642⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),(R Z5477 u102 102),(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨Z1941,(R Z6054 u92 92),Z1941,Z1941⟩,⟨Z2981,Z7036,Z2981,Z2981⟩,Z3843⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5573 u90 90),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z2155,(R Z6304 u92 92),Z2155,Z2155⟩,⟨Z3208,Z7452,Z3208,Z3208⟩,(R (R Z4595 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4954,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1390 u92 92),(R Z5762 u36 36),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2514 49),(R Z6620 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3399,(R Z7805 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u1 Z411 1),(R Z5028 u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1733 u36 36),(R Z5849 u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2806,(R Z6861 u68 68),Z2806,Z2806⟩,Z3680⟩,⟨⟨(R u78 Z706 78),(R (R Z5511 u36 36) u90 90),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u104 Z2061 104),(R Z6090 u116 116),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3018,(R (R Z7115 u92 92) u116 116),Z3018,Z3018⟩,Z3884⟩,⟨⟨(R u22 Z1027 22),Z5603,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u44 Z2246 44),(R Z6404 u92 92),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3227,Z7629,Z3227,Z3227⟩,(R Z4672 u106 106)⟩⟩,⟨⟨⟨Z152,(R (R Z4972 u90 90) u106 106),Z152,Z152⟩,⟨Z1470,(R Z5783 u36 36),Z1470,Z1470⟩,⟨(R u49 Z2543 49),Z6700,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3521⟩,⟨⟨Z463,Z5046,Z463,Z463⟩,⟨Z1796,(R Z5954 u68 68),Z1796,Z1796⟩,⟨Z2860,(R Z6976 u92 92),Z2860,Z2860⟩,Z3742⟩,⟨⟨(R u15 Z726 15),(R Z5534 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2087,Z6135,Z2087,Z2087⟩,⟨(R u44 Z3091 44),Z7151,(R u44 Z3091 44),(R u44 Z3091 44)⟩,Z4112⟩,⟨⟨Z1129,Z5646,Z1129,Z1129⟩,⟨Z2318,(R Z6464 u92 92),Z2318,Z2318⟩,⟨(R u127 Z3253 127),(R Z7658 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4741 u36 36)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4991,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1513,(R Z5802 u102 102),Z1513,Z1513⟩,⟨Z2658,(R Z6735 u68 68),Z2658,Z2658⟩,Z3589⟩,⟨⟨(R u79 Z543 79),Z5431,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1894,(R Z6008 u68 68),Z1894,Z1894⟩,⟨(R u49 Z2920 49),(R Z6998 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3793⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5552 u90 90) u102 102) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u44 Z2138 44),(R Z6244 u83 83),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3162 127),(R Z7343 u83 83),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4528 u106 106)⟩,⟨⟨Z1235,(R Z5713 u36 36),Z1235,Z1235⟩,⟨Z2350,Z6526,Z2350,Z2350⟩,⟨(R u63 Z3273 63),Z7695,(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R (R Z4817 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4869 u102 102) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1304,Z5750,Z1304,Z1304⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6568,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3327,Z7746,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z346 79),(R Z5016 u36 36),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1630 u24 24),Z5833,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u22 Z2757 22),(R (R Z6828 u68 68) u92 92),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3649⟩,⟨⟨(R u15 Z634 15),(R Z5490 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1947 u40 40),Z6060,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2988,(R Z7058 u83 83),Z2988,Z2988⟩,Z3854⟩,⟨⟨(R u79 Z792 79),(R Z5579 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2215,Z6312,Z2215,Z2215⟩,⟨Z3212,(R Z7574 u92 92),Z3212,Z3212⟩,(R Z4616 u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4958,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1398,(R (R Z5769 u36 36) u106 106),Z1398,Z1398⟩,⟨(R u113 Z2526 113),Z6627,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,Z7813,Z3420,Z3420⟩⟩,⟨⟨(R u1 Z424 1),Z5033,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1737,Z5853,Z1737,Z1737⟩,⟨(R u63 Z2815 63),Z6891,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3697⟩,⟨⟨(R u78 Z710 78),(R Z5516 u90 90),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u104 Z2065 104),Z6096,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z3045 127),Z7120,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4008⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z5607,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u44 Z2254 44),Z6428,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3234 63),(R Z7635 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4692⟩⟩,⟨⟨⟨Z194,(R Z4976 u90 90),Z194,Z194⟩,⟨Z1495,(R Z5787 u36 36),Z1495,Z1495⟩,⟨(R u49 Z2549 49),(R Z6706 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3531⟩,⟨⟨Z483,Z5051,Z483,Z483⟩,⟨Z1813,(R (R Z5966 u68 68) u83 83),Z1813,Z1813⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6981 u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3758⟩,⟨⟨(R u15 Z731 15),(R Z5538 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2096,Z6148,Z2096,Z2096⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),(R Z7171 u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩,(R (R Z4388 u90 90) u102 102)⟩,⟨⟨(R u88 Z1158 88),Z5652,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2329,(R (R Z6484 u92 92) u116 116),Z2329,Z2329⟩,⟨(R u127 Z3257 127),(R Z7676 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4745⟩⟩,⟨⟨⟨(R u22 Z259 22),Z4998,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1530,(R Z5810 u102 102),Z1530,Z1530⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6747 u68 68),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3615⟩,⟨⟨(R u79 Z556 79),Z5443,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1912,(R (R Z6020 u68 68) u116 116),Z1912,Z1912⟩,⟨(R u113 Z2940 113),Z7007,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3800⟩,⟨⟨(R u79 Z752 79),(R (R Z5558 u90 90) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2142,(R Z6256 u83 83),Z2142,Z2142⟩,⟨(R u127 Z3166 127),(R Z7360 u83 83),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4544⟩,⟨⟨Z1256,(R Z5721 u102 102),Z1256,Z1256⟩,⟨Z2359,Z6535,Z2359,Z2359⟩,⟨(R u127 Z3293 127),Z7708,(R u127 Z3293 127),(R u127 Z3293 127)⟩,(R Z4823 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4886 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1343,(R (R (R Z5754 u36 36) u102 102) u106 106),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6591 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3355,Z7758,Z3355,Z3355⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5020 u36 36),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5840 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u22 Z2773 22),(R Z6835 u68 68),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3665⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z5495,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z2001 u40 40),Z6067,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2992,Z7096,Z2992,Z2992⟩,Z3873⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5583 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2235,Z6336,Z2235,Z2235⟩,⟨Z3217,Z7584,Z3217,Z3217⟩,Z4640⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4963,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1406,(R (R Z5773 u36 36) u106 106),Z1406,Z1406⟩,⟨(R u113 Z2531 113),(R Z6664 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,Z7842,Z3465,Z3465⟩⟩,⟨⟨(R u65 Z437 65),(R Z5038 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1762 u106 106),Z5862,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2840 127),(R (R Z6920 u83 83) u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3716⟩,⟨⟨(R u78 Z716 78),(R Z5521 u90 90),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u104 Z2076 104),Z6111,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3056 127),Z7129,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4092⟩,⟨⟨(R u22 Z1084 22),(R (R Z5618 u102 102) u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6442,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3241 63),(R Z7641 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4716⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4981 u36 36),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1500,(R Z5791 u102 102),Z1500,Z1500⟩,⟨(R u113 Z2575 113),Z6712,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3540⟩,⟨⟨(R u78 Z496 78),Z5055,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u104 Z1845 104),(R (R Z5982 u68 68) u92 92),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u104 Z2888 104),Z6986,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3762⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5542 u36 36) u90 90) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2108,(R Z6159 u116 116),Z2108,Z2108⟩,⟨(R u63 Z3128 63),(R (R Z7320 u83 83) u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4420 u90 90)⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5673 u102 102) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2341,(R Z6492 u92 92),Z2341,Z2341⟩,⟨(R u127 Z3263 127),(R (R Z7685 u92 92) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩,Z4749⟩⟩,⟨⟨⟨Z300,(R Z5003 u102 102),Z300,Z300⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5814 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2707 49),(R Z6782 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3619⟩,⟨⟨Z579,Z5451,Z579,Z579⟩,⟨(R Z1922 u102 102),(R Z6028 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2952 113),Z7014,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3827⟩,⟨⟨(R u15 Z764 15),(R Z5564 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u44 Z2147 44),(R Z6280 u83 83),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3196,(R Z7424 u92 92),Z3196,Z3196⟩,(R (R Z4564 u36 36) u106 106)⟩,⟨⟨(R (R Z1283 u81 81) u90 90),(R Z5725 u106 106),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2369,Z6540,Z2369,Z2369⟩,⟨(R u127 Z3297 127),(R Z7727 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩,Z4832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21927 ok21927)
