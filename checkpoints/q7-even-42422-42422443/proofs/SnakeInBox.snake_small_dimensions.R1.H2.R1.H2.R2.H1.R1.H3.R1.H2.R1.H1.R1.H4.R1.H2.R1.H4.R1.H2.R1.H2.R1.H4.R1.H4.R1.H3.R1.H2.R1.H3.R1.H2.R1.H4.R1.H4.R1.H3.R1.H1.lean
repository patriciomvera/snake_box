import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s35179 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 6272640659568023879692) (lf 57349)) (node (lf 1269903) (lf 1135002774548742190) (lf 1269903) (lf 1269903)) (node (lf 43435877294091) (lf 7896134290838605381660) (lf 43435877294091) (lf 43435877294091)) (node (lf 15906726091) (lf 882786897200971796) (lf 15906726091) (lf 15906726091))) (node (node (lf 22541129293829) (lf 3162451) (lf 8560036929110215540756) (lf 22541129293829)) (node (lf 57728185999369) (lf 1080981571400237142) (lf 57728185999369) (lf 57728185999369)) (node (lf 680005) (lf 1135043453861691432) (lf 680005) (lf 680005)) (node (lf 7986896979) (lf 1098983323579875366) (lf 7986896979) (lf 7986896979))) (node (node (lf 1224996691971784716) (lf 878287698908119056) (lf 7748515306650433257508) (lf 1224996691971784716)) (node (lf 2007219) (lf 1134986279256686608) (lf 2007219) (lf 2007219)) (node (lf 9224371956933029675162) (lf 927847081589702720) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332411) (lf 1098987168514957382) (lf 8255332411) (lf 8255332411))) (node (node (lf 101715094462613) (lf 981891931620196380) (lf 7748515314347014651954) (lf 101715094462613)) (node (lf 1581243) (lf 8855301930079440338968) (lf 1581243) (lf 1581243)) (node (lf 1990851) (lf 860278797419986952) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 7453223270889304653832) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335431) (lf 3506479) (lf 6789203536828359393292) (lf 1335431)) (node (lf 6510092321) (lf 107214866579514) (lf 6510092321) (lf 6510092321)) (node (lf 51132458688525) (lf 5100634152) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016824881924623630630956) (lf 860278799299035172) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2885902347) (lf 3440993) (lf 9002839851673342902292) (lf 2885902347)) (node (lf 1053944578863022218) (lf 1135039058432458864) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241689621) (lf 927847081589604396) (lf 6241689621) (lf 6241689621)) (node (lf 139104933028083) (lf 882810542271004722) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570207763) (lf 981891930814890000) (lf 8707908128071660404772) (lf 5570207763)) (node (lf 31339772796967) (lf 7895909108658213191704) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321693) (lf 9298239982621621616704) (lf 6510321693) (lf 6510321693)) (node (lf 14020102025499227619436) (lf 1044957723190165586) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10537361555) (lf 107215269134376) (lf 9002956965054864048184) (lf 10537361555)) (node (lf 1564859) (lf 9150548914451132366872) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 945860934235734024) (lf 15638241477) (lf 15638241477)) (node (lf 9482761497348356702400) (lf 8560054936911655288840) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 7453376395475658784780) (lf 2483200005)) (node (lf 1368227) (lf 1080969474624847936) (lf 1368227) (lf 1368227)) (node (lf 16040714443) (lf 1080966172666970152) (lf 16040714443) (lf 16040714443)) (node (lf 7449731119) (lf 1004418176631062564) (lf 7449731119) (lf 7449731119))) (node (node (lf 42334217707533) (lf 3178861) (lf 8560280123490093989908) (lf 42334217707533)) (node (lf 11745452175) (lf 7600761199080276983824) (lf 11745452175) (lf 11745452175)) (node (lf 1108007568553853078) (lf 1117005965339246636) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130743) (lf 945857083193573432) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182728842672787832836) (lf 864774695634100248) (lf 8560172046994641551398) (lf 10182728842672787832836)) (node (lf 35737953558569) (lf 1134990677302902808) (lf 35737953558569) (lf 35737953558569)) (node (lf 138553297944732) (lf 1135043453861691468) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980549869) (lf 1099005860212703327) (lf 16980549869) (lf 16980549869))) (node (node (lf 10478164982626875768844) (lf 5100634147) (lf 9002956971651933814852) (lf 10478164982626875768844)) (node (lf 680003) (lf 981870486713860124) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 738667311078342668) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 8560199052099731406856) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 9003056020057410568204) (lf 4764803079)) (node (lf 100617059360903) (lf 131954482479180) (lf 100617059360903) (lf 100617059360903)) (node (lf 6107619411) (lf 1008919572671741992) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792662171752) (lf 882796792805621798) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3154255887) (lf 3375485) (lf 7231889378995314442276) (lf 3154255887)) (node (lf 1466419) (lf 963849490866208784) (lf 1466419) (lf 1466419)) (node (lf 67626206978075) (lf 9150449851752004452406) (lf 67626206978075) (lf 67626206978075)) (node (lf 141303956283625) (lf 1044942872669577284) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159251) (lf 107212853018652) (lf 8707691958588081111082) (lf 12282159251)) (node (lf 136901614297241) (lf 7084369463003828371480) (lf 136901614297241) (lf 136901614297241)) (node (lf 876647) (lf 8855446081551400173658) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 9002641686692668473352) (lf 2105535) (lf 2105535))) (node (node (lf 8117288054694580748428) (lf 138551552344108) (lf 8707809069770579001418) (lf 8117288054694580748428)) (node (lf 14430101703) (lf 783712102170083356) (lf 14430101703) (lf 14430101703)) (node (lf 13282160193960349040680) (lf 1044912086343999500) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473693) (lf 7453151215494289850380) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 90119) (lf 3424553) (lf 7453232280287582666764) (lf 90119)) (node (lf 1564823) (lf 100066497495094) (lf 1564823) (lf 1564823)) (node (lf 99740291179273090748661770) (lf 8265105201110486532124) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 909808494965243924) (lf 16846250187) (lf 16846250187))) (node (node (lf 9740061028098481635332) (lf 3359063) (lf 8707628896098669903892) (lf 9740061028098481635332)) (node (lf 32438747504683) (lf 1008926176385433690) (lf 32438747504683) (lf 32438747504683)) (node (lf 7852499027) (lf 1116988373152940076) (lf 7852499027) (lf 7852499027)) (node (lf 7718199347) (lf 1004403883382341674) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956873) (lf 783715955024183312) (lf 9002893903664964468772) (lf 9731956873)) (node (lf 1515685) (lf 9150548910053085855760) (lf 1515685) (lf 1515685)) (node (lf 6510321755) (lf 1080969471202000960) (lf 6510321755) (lf 6510321755)) (node (lf 16980599003) (lf 990902975072010314) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715094446217) (lf 1080971123422527516) (lf 8707908135768241799218) (lf 101715094446217)) (node (lf 2072763) (lf 963853888912982040) (lf 2072763) (lf 2072763)) (node (lf 7315726437) (lf 860285394489851912) (lf 7315726437) (lf 7315726437)) (node (lf 8657969217) (lf 9002749773083725561864) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597579) (lf 3326259) (lf 7453313345080875483148) (lf 1597579)) (node (lf 15100813469) (lf 1080971125435793466) (lf 15100813469) (lf 15100813469)) (node (lf 59928551661581) (lf 131948911886376) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399416036) (lf 860285396368900132) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476770955) (lf 3539297) (lf 8560172037099036901396) (lf 11476770955)) (node (lf 59926403964941) (lf 684626311150501904) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839151175) (lf 1135012667535654956) (lf 5839151175) (lf 5839151175)) (node (lf 16980582645) (lf 1004411580500721714) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013707411) (lf 1080971122617221136) (lf 7305676356389798494246) (lf 12013707411)) (node (lf 101717107859607) (lf 9150287705672744402968) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369933) (lf 1008919572671742028) (lf 8389369933) (lf 8389369933)) (node (lf 14020102025498824900700) (lf 1098993765584724050) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 12550627475) (lf 117660831105064) (lf 8707908139066776682552) (lf 12550627475)) (node (lf 1441187619047669792) (lf 9150566928849641881624) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15906676901) (lf 990866691188293640) (lf 15906676901) (lf 15906676901)) (node (lf 3219847) (lf 8117396129536604045320) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 8117477196528920117260) (lf 10000343173)) (node (lf 24741763391493) (lf 1135012670153392192) (lf 24741763391493) (lf 24741763391493)) (node (lf 1843407) (lf 963875879145439272) (lf 1843407) (lf 1843407)) (node (lf 16175194287) (lf 1044940127917113380) (lf 16175194287) (lf 16175194287))) (node (node (lf 81000834017453136196747268) (lf 3375473) (lf 9003074038853966594068) (lf 81000834017453136196747268)) (node (lf 96218744414351) (lf 819734300642836496) (lf 96218744414351) (lf 96218744414351)) (node (lf 712729) (lf 1117010363385823276) (lf 712729) (lf 712729)) (node (lf 16577781943) (lf 1062950674377728056) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537345173) (lf 89620398833688) (lf 8560199068592405823526) (lf 10537345173)) (node (lf 66524279136297) (lf 864774695634173976) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 8855419053356566134862) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 5460866824533992112136) (lf 1056891) (lf 1056891))) (node (node (lf 10537361549) (lf 113260637044780) (lf 8707908145663846449220) (lf 10537361549)) (node (lf 1728707) (lf 1134992876326158364) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 1004400582834143244) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 9002956938666584981512) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134560903) (lf 3260747) (lf 7231862348601457147924) (lf 10134560903)) (node (lf 1035923583015338118) (lf 138551552344140) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 63228026216531) (lf 1008923970718318632) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194349) (lf 909832139229970470) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745239183) (lf 3506557) (lf 8560054952304818077732) (lf 11745239183)) (node (lf 63225878437907) (lf 1116971880478507024) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357895706) (lf 8265069186607118663734) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284712) (lf 1099000917779185732) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429905047) (lf 819744752848519196) (lf 8707746001783609655338) (lf 14429905047)) (node (lf 136902151184537) (lf 8855256894083166552088) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892581) (lf 9150666047623862812768) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 6789068426640514777096) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 878307492130979886) (lf 8707908148962381332554) (lf 778273)) (node (lf 13356277897) (lf 864776895462899740) (lf 13356277897) (lf 13356277897)) (node (lf 16712016103) (lf 1062972117002059788) (lf 16712016103) (lf 16712016103)) (node (lf 3408159) (lf 6125057699778824273932) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 6789167508031340363788) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 981884785264377910) (lf 2214830097) (lf 2214830097)) (node (lf 981897982089117834) (lf 9150593952646429409308) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 990873288258060308) (lf 1941613) (lf 1941613))) (node (node (lf 9731907719) (lf 3277145) (lf 9002812830075578630164) (lf 9731907719)) (node (lf 90068884532266470469812234) (lf 1135026963804553306) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7852417045) (lf 1008906378532012076) (lf 7852417045) (lf 7852417045)) (node (lf 16577880275) (lf 1004411579963850794) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940489) (lf 864780748316999696) (lf 8707773020082839044132) (lf 9731940489)) (node (lf 16443187365) (lf 9150593946049359642640) (lf 16443187365) (lf 16443187365)) (node (lf 6241869901) (lf 8265105220901695832128) (lf 6241869901) (lf 6241869901)) (node (lf 16846250203) (lf 1062960575552520266) (lf 16846250203) (lf 16846250203))) (node (node (lf 828750302635278484) (lf 2953117731) (lf 8117450199120411656248) (lf 828750302635278484)) (node (lf 16980123805) (lf 1116976278525280280) (lf 16980123805) (lf 16980123805)) (node (lf 7852630117) (lf 882780300131205128) (lf 7852630117) (lf 7852630117)) (node (lf 17249050849) (lf 7453232278088559411208) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1089541) (lf 3211577) (lf 9002839847275296391180) (lf 1089541)) (node (lf 15100813457) (lf 107215269232704) (lf 15100813457) (lf 15100813457)) (node (lf 12249124496039062568972) (lf 1116988373152940072) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 138554573168868) (lf 891817740586237988) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 11476885643) (lf 3260771) (lf 7748542319452104507412) (lf 11476885643)) (node (lf 11068532857727317475340) (lf 8264825971336519286800) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 103367511432038389123694614) (lf 123151745384492) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 1062972119552196658) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 702645107102547992) (lf 7231952430489609371686) (lf 12013756563)) (node (lf 135801968418983) (lf 837753097467265048) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218715) (lf 1117010363385823308) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067180253) (lf 1062970471157170268) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698373275) (lf 131954482479144) (lf 8707755023276515573828) (lf 14698373275)) (node (lf 1581241) (lf 9298167903037351002136) (lf 1581241) (lf 1581241)) (node (lf 9003074085041038983332) (lf 1062954524547579912) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293443) (lf 7453367386077380771848) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 8117513225325939146764) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 113262784528460) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15101190289) (lf 1135012667535654952) (lf 15101190289) (lf 15101190289)) (node (lf 16040911023) (lf 1098968476817285156) (lf 16040911023) (lf 16040911023))) (node (node (lf 702640716170477700) (lf 3482023) (lf 7231871364596804927524) (lf 702640716170477700)) (node (lf 16174669969) (lf 1008885487810969616) (lf 16174669969) (lf 16174669969)) (node (lf 991329) (lf 1117015860944044076) (lf 991329) (lf 991329)) (node (lf 8121131113) (lf 1004411581708681284) (lf 8121131113) (lf 8121131113))) (node (node (lf 1677910023) (lf 963877532842246168) (lf 8560280133385698639910) (lf 1677910023)) (node (lf 66524816023577) (lf 1008889885857513496) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 9298167932724164952142) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 6789032397843495747592) (lf 1007711) (lf 1007711))) (node (node (lf 121506840682645) (lf 119859854393388) (lf 8707773038774536716358) (lf 121506840682645)) (node (lf 1630279) (lf 85767007600668) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 891817738975625228) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 8707908112678497615880) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3391821) (lf 8117306064141126238228) (lf 13355835527)) (node (lf 22542605918217) (lf 1008919579315667022) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410953375891) (lf 1008926169741606952) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175177961) (lf 1004418176765280294) (lf 16175177961) (lf 16175177961))) (node (node (lf 11745222791) (lf 3408255) (lf 7231952429390097743908) (lf 11745222791)) (node (lf 12550856883) (lf 9150404794865009737744) (lf 12550856883) (lf 12550856883)) (node (lf 138003542139083) (lf 9298167919530025418806) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315186360) (lf 945864779774967878) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 31337759285257) (lf 878307490923020316) (lf 8707773023381373927466) (lf 31337759285257)) (node (lf 11585104751532957843482) (lf 837753098675372056) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876131) (lf 122605479125012) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 8707529810309797806088) (lf 1958111) (lf 1958111))) (node (node (lf 778255) (lf 927848737299611694) (lf 9003056058540317540434) (lf 778255)) (node (lf 1908933) (lf 9298023790048298139676) (lf 1908933) (lf 1908933)) (node (lf 1117024664621465828) (lf 1004392886789505044) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178789) (lf 7231862344203410636812) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 8117333081340843999244) (lf 1335429)) (node (lf 4362346521) (lf 1135007172595253302) (lf 4362346521) (lf 4362346521)) (node (lf 51132458688581) (lf 95660598984744) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930605) (lf 1062930883168428052) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 684626317392527492) (lf 3539291) (lf 7748461254658811691028) (lf 684626317392527492)) (node (lf 129204361715851) (lf 1117015865977405536) (lf 129204361715851) (lf 129204361715851)) (node (lf 958533) (lf 102259682132012) (lf 958533) (lf 958533)) (node (lf 16309182643) (lf 1044928579018416170) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187977) (lf 927831143100301328) (lf 9002956954059747770404) (lf 1187977)) (node (lf 2007189) (lf 702645107706527768) (lf 2007189) (lf 2007189)) (node (lf 51133398229021) (lf 8855446067257749012544) (lf 51133398229021) (lf 51133398229021)) (node (lf 2072701) (lf 1099000918181838922) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 95668450738216) (lf 8117477220718175928376) (lf 3959660571)) (node (lf 516155) (lf 9150512885654113337368) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 1004411577682149384) (lf 7852564517) (lf 7852564517)) (node (lf 17249018049) (lf 6789167505832317108232) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 8117450174931155845132) (lf 4630585349)) (node (lf 319523) (lf 981890282822516800) (lf 319523) (lf 319523)) (node (lf 12322920488879339946054) (lf 1080963973643681832) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584211023) (lf 909817291058266148) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 3211625) (lf 8117513229723985657876) (lf 1155085)) (node (lf 61026049810471) (lf 702640709391581200) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116066455) (lf 963883575726948396) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 1004410481391730744) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 89620398571544) (lf 8560118003799113007142) (lf 1220629)) (node (lf 9076653869361651925142) (lf 963853888912687128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553499295962) (lf 1117015860944044108) (lf 138553499295962) (lf 138553499295962)) (node (lf 141304224653533) (lf 1099000919389798492) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127537679366701088780) (lf 100066497314860) (lf 8707773037675025088580) (lf 85837127537679366701088780)) (node (lf 12953526433) (lf 85764860084252) (lf 12953526433) (lf 12953526433)) (node (lf 7047274535) (lf 1099000913752653832) (lf 7047274535) (lf 7047274535)) (node (lf 3178761) (lf 8707745983091911983112) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 8560280119092047478796) (lf 13221798021)) (node (lf 30239321546759) (lf 119859854393420) (lf 30239321546759) (lf 30239321546759)) (node (lf 1974417) (lf 123151745384488) (lf 1974417) (lf 1974417)) (node (lf 62129856946281) (lf 1004400584578973734) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 85771571798148) (lf 3449251) (lf 8560036937906308562980) (lf 85771571798148)) (node (lf 16107552912) (lf 819734300642869264) (lf 16107552912) (lf 16107552912)) (node (lf 1549304248956272664) (lf 1135043453861691436) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 113643749955258445950943288) (lf 1004418178778546244) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10268893331) (lf 1080971123154092056) (lf 7231952432688632627242) (lf 10268893331)) (node (lf 12416639129) (lf 783709903146827800) (lf 12416639129) (lf 12416639129)) (node (lf 12987084341976450695200) (lf 9150593984532266614870) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 7748263089678137262088) (lf 2105595) (lf 2105595))) (node (node (lf 10537312397) (lf 136347495268387) (lf 8707908146763358076998) (lf 10537312397)) (node (lf 12027664488512300269574) (lf 1008892084880769052) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642341) (lf 1004418175020449804) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293461) (lf 6124985642184786214924) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7305658333200028598407) (lf 3408207) (lf 6272640663966070390804) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 1135020366734786638) (lf 57727112241161) (lf 57727112241161)) (node (lf 1089988771729391762) (lf 1117015860944044072) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2105585) (lf 1044940128051331110) (lf 2105585) (lf 2105585))) (node (node (lf 1187857) (lf 95668450910254) (lf 8560118002699601379364) (lf 1187857)) (node (lf 1515699) (lf 963849490866470928) (lf 1515699) (lf 1515699)) (node (lf 120410684874907) (lf 8265006138411358617658) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615723) (lf 1044943972181205062) (lf 8389615723) (lf 8389615723))) (node (node (lf 3825475609) (lf 107212853313564) (lf 8707908131370195288106) (lf 3825475609)) (node (lf 12550758555) (lf 864774696439644184) (lf 12550758555) (lf 12550758555)) (node (lf 1892515) (lf 1004384089891045384) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 6567779555349635563528) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319055) (lf 1008901984982138926) (lf 9003074085033454960744) (lf 1319055)) (node (lf 127556637982856) (lf 1008892084881031196) (lf 127556637982856) (lf 127556637982856)) (node (lf 8255266891) (lf 1004396185324437524) (lf 8255266891) (lf 8255266891)) (node (lf 3309861) (lf 8117306059743079727116) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 6789149493632830849036) (lf 90117)) (node (lf 1564827) (lf 837769597188259894) (lf 1564827) (lf 1564827)) (node (lf 58829174300683) (lf 8043708243428550230044) (lf 58829174300683) (lf 58829174300683)) (node (lf 15906726059) (lf 1004410478975811604) (lf 15906726059) (lf 15906726059))) (node (node (lf 22541666230281) (lf 3195219) (lf 9002758786880050085908) (lf 22541666230281)) (node (lf 10920940896786378440712) (lf 1117010368419266646) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 958547) (lf 95662612267052) (lf 958547) (lf 958547)) (node (lf 7986896947) (lf 1098969576328912934) (lf 7986896947) (lf 7986896947))) (node (node (lf 1224996691971784712) (lf 89619861667856) (lf 8117450188125295378468) (lf 1224996691971784712)) (node (lf 12013838485) (lf 7896134284241535614992) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956933029609626) (lf 963875879145537600) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 1099000917913403462) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094462601) (lf 1008895937198424092) (lf 9002893911361545863218) (lf 101715094462601)) (node (lf 12953542813) (lf 9150449835259330035736) (lf 12953542813) (lf 12953542813)) (node (lf 1990819) (lf 1004393985495842824) (lf 1990819) (lf 1990819)) (node (lf 8658034785) (lf 8117306057544056471560) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597575) (lf 3522863) (lf 8560090967907697573900) (lf 1597575)) (node (lf 10805813401) (lf 927848738104918074) (lf 10805813401) (lf 10805813401)) (node (lf 59928551710733) (lf 113254932512808) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016382146554406048989228) (lf 1004393987374891044) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5033517067) (lf 3473761) (lf 7453367392674450538516) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 1135043458626453624) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7852498965) (lf 1008911876090232876) (lf 7852498965) (lf 7852498965)) (node (lf 16712114419) (lf 882803389875388466) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570453523) (lf 1008895936393117712) (lf 9003056033251550101540) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 8043483061248158040088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057741) (lf 9298276011418640646208) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020102025499227619420) (lf 1062964973599031378) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10537361547) (lf 10939367464) (lf 8560280143281303289912) (lf 10537361547)) (node (lf 1564855) (lf 9298122867041077215256) (lf 1564855) (lf 1564855)) (node (lf 15638241445) (lf 945830694914506760) (lf 15638241445) (lf 15638241445)) (node (lf 3162371) (lf 8707628889501600137224) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 8560181039900245147660) (lf 4630683653)) (node (lf 1400995) (lf 1080971125838446656) (lf 1400995) (lf 1400995)) (node (lf 13893197967) (lf 1116994970222805032) (lf 13893197967) (lf 13893197967)) (node (lf 16175194347) (lf 990896932388569124) (lf 16175194347) (lf 16175194347))) (node (node (lf 42334217805837) (lf 3244397) (lf 9003001981259928535060) (lf 42334217805837)) (node (lf 16040452267) (lf 8264843985735028801552) (lf 16040452267) (lf 16040452267)) (node (lf 9076798001593970114710) (lf 1135020364117164076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 1004418177973239864) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321931657363) (lf 864780748853870616) (lf 8707745999584586399782) (lf 86321931657363)) (node (lf 35737953558553) (lf 783709901133545496) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553499295900) (lf 8043744299713359953998) (lf 138553499295900) (lf 138553499295900)) (node (lf 16980549853) (lf 1099005867393450088) (lf 16980549853) (lf 16980549853))) (node (node (lf 86322065875085) (lf 10939367468) (lf 8560280149878373056580) (lf 86322065875085)) (node (lf 1614019) (lf 1008892084880736284) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1004392886252634124) (lf 15638257863) (lf 15638257863)) (node (lf 3178765) (lf 8707773004689676255240) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764852231) (lf 3162443) (lf 9003074034455920082956) (lf 4764852231)) (node (lf 127005875364007) (lf 136350381572172) (lf 127005875364007) (lf 127005875364007)) (node (lf 7718264915) (lf 1080977167783411752) (lf 7718264915) (lf 7718264915)) (node (lf 1657395039200723052) (lf 1004410480183771174) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5301739535) (lf 3391869) (lf 7305676355290286866468) (lf 5301739535)) (node (lf 32439284424723) (lf 981863889644126224) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357961290) (lf 9298023804341949300790) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956283577) (lf 1062957271447494724) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642899) (lf 89620667007004) (lf 9002839863767970807850) (lf 14429642899)) (node (lf 12953526425) (lf 819738700165857304) (lf 12953526425) (lf 12953526425)) (node (lf 942183) (lf 9298167939321234718810) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 6051198663690790535176) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 819750800632234030) (lf 9002956974950468698186) (lf 270363)) (node (lf 15503909063) (lf 819740899189112860) (lf 15503909063) (lf 15503909063)) (node (lf 13282196222757368004648) (lf 1044957718492545036) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490077) (lf 8559955859918876213260) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3162411) (lf 8560036924712169029644) (lf 155655)) (node (lf 1826967) (lf 107214598144054) (lf 1826967) (lf 1826967)) (node (lf 99740291233316286277107722) (lf 8265123215508996046876) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 1004413777510744084) (lf 16846250155) (lf 16846250155))) (node (node (lf 9740061028098951421958) (lf 3408215) (lf 9002776801278559600660) (lf 9740061028098951421958)) (node (lf 32438613270539) (lf 1080983768276009050) (lf 32438613270539) (lf 32438613270539)) (node (lf 6241804309) (lf 864791188308672556) (lf 6241804309) (lf 6241804309)) (node (lf 16577896691) (lf 882798991828877354) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187983) (lf 819744752043212816) (lf 8707755005684329529380) (lf 1187983)) (node (lf 1515669) (lf 9298122862643030704144) (lf 1515669) (lf 1515669)) (node (lf 53332555817037) (lf 1116998268757835840) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980598971) (lf 1004423676739420234) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715631349897) (lf 1116999920441557020) (lf 7305793459875714990136) (lf 101715631349897)) (node (lf 16980074653) (lf 981868287690899480) (lf 16980074653) (lf 16980074653)) (node (lf 7852597349) (lf 828737104602660872) (lf 7852597349) (lf 7852597349)) (node (lf 8657838145) (lf 6272640657369000624136) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335443) (lf 3359031) (lf 8117396131735627300876) (lf 1335443)) (node (lf 10805780625) (lf 1135009371618508858) (lf 10805780625) (lf 10805780625)) (node (lf 59929625468941) (lf 136347495268392) (lf 59929625468941) (lf 59929625468941)) (node (lf 131957302051044) (lf 882810541331480612) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624254603) (lf 3162467) (lf 8707745989688981749780) (lf 13624254603)) (node (lf 59926403915789) (lf 7084234350616960499728) (lf 59926403915789) (lf 59926403915789)) (node (lf 7986667591) (lf 113254932774956) (lf 7986667591) (lf 7986667591)) (node (lf 16712114405) (lf 1004423675128807474) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161191059) (lf 1116999919636250640) (lf 8560054953404329705510) (lf 14161191059)) (node (lf 135802102669479) (lf 9297861658262689251352) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241755165) (lf 1117005965339246668) (lf 6241755165) (lf 6241755165)) (node (lf 139105067245805) (lf 1099000918718709842) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111123) (lf 119857706909736) (lf 9003056044246666379320) (lf 14698111123)) (node (lf 1441222253865320504) (lf 9298140881439586730008) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16443547845) (lf 1004423672310235144) (lf 16443547845) (lf 16443547845)) (node (lf 3227907) (lf 8560117987306438590472) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 8560199054298754662412) (lf 11074084997)) (node (lf 55528357437477) (lf 1135014321366990912) (lf 55528357437477) (lf 55528357437477)) (node (lf 1974479) (lf 1008911876090232872) (lf 1974479) (lf 1974479)) (node (lf 16040943823) (lf 1062954526426628132) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720907) (lf 3408241) (lf 6272640672762163413028) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 864770297587630096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8120967255) (lf 1008926169741606956) (lf 8120967255) (lf 8120967255)) (node (lf 16577650871) (lf 1098979471933562936) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268876933) (lf 107212584878104) (lf 8707773021182350671910) (lf 10268876933)) (node (lf 66524279136281) (lf 83567984345112) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 9298140911126400680014) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 6051162634893771505672) (lf 1056879) (lf 1056879))) (node (node (lf 14832345243) (lf 113262784528428) (lf 9003056050843736145988) (lf 14832345243)) (node (lf 1613893) (lf 783712100156801052) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 1004403881369075724) (lf 16577781959) (lf 16577781959)) (node (lf 3375377) (lf 8560280116893024223240) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3293515) (lf 7305649324896429572116) (lf 11208302727)) (node (lf 1035927981061849222) (lf 963883583041880142) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033618214931) (lf 1080981565829988392) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194345) (lf 909818390569893926) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892722831) (lf 3539325) (lf 8707628904894762926116) (lf 13892722831)) (node (lf 11289920815357227327522) (lf 1134986279256424464) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 121510733439179) (lf 8265105215404137693238) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812360888) (lf 909835989198389318) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7896026202252887867526) (lf 837759151358033948) (lf 9002893906963499352106) (lf 7896026202252887867526)) (node (lf 1116998273120780440) (lf 9150404799263056248856) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925349) (lf 9298240000213807661152) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 7231790284410349322248) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 95668450983982) (lf 9003056054142271029322) (lf 221199)) (node (lf 1908935) (lf 7600923335263932383260) (lf 1908935) (lf 1908935)) (node (lf 16175145189) (lf 1098955282677751820) (lf 16175145189) (lf 16175145189)) (node (lf 3473695) (lf 6272631652368769122316) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 7231889365801174908940) (lf 1106053)) (node (lf 4362346525) (lf 1008906383028650038) (lf 4362346525) (lf 4362346525)) (node (lf 1053955576127045770) (lf 9298167905236374257692) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129722712141) (lf 1004423673115541524) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10268778631) (lf 3342681) (lf 7231952420594004721684) (lf 10268778631)) (node (lf 90068884532267569981440010) (lf 1135026965952036954) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 761925) (lf 1080963973643681836) (lf 761925) (lf 761925)) (node (lf 16577880243) (lf 1004418177033715754) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715085) (lf 878307490117713936) (lf 9002920925262728740900) (lf 10805715085)) (node (lf 16443187349) (lf 9298167898639304491024) (lf 16443187349) (lf 16443187349)) (node (lf 8389369947) (lf 8855401031261475225664) (lf 8389369947) (lf 8389369947)) (node (lf 16846250171) (lf 1062960569982378058) (lf 16846250171) (lf 16846250171))) (node (node (lf 828746454143238280) (lf 10939105320) (lf 8560172056890246201400) (lf 828746454143238280)) (node (lf 2072733) (lf 1134990677303197720) (lf 2072733) (lf 2072733)) (node (lf 7315693637) (lf 1004410478170505224) (lf 7315693637) (lf 7315693637)) (node (lf 17249050817) (lf 8117315064743311228936) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 872488965) (lf 3277113) (lf 7305793435686459179020) (lf 872488965)) (node (lf 15101075617) (lf 927847087293972544) (lf 15101075617) (lf 15101075617)) (node (lf 12249124504285601153036) (lf 864791188308672552) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 891802892548751396) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3309923) (lf 8560199058696801173524) (lf 13624369291)) (node (lf 1351139264859291660) (lf 8855121781696298680336) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 135804116164807) (lf 131948912148524) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 1099000916571226162) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 878287699444989976) (lf 7305739406784581795878) (lf 14161240211)) (node (lf 135801968320663) (lf 864774695634141208) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709890977949) (lf 1008926169741606988) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599021) (lf 1062970465587028060) (lf 16980599021) (lf 16980599021))) (node (node (lf 8043618171440365453450) (lf 136350381572136) (lf 7748542345840383574084) (lf 8043618171440365453450)) (node (lf 17248559289) (lf 9150666008041444212760) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 1062924286098661384) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 7748515291257270468616) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 8560235083095773691916) (lf 13221601413)) (node (lf 125355399856260) (lf 117658683621452) (lf 125355399856260) (lf 125355399856260)) (node (lf 16174932113) (lf 113254932774952) (lf 16174932113) (lf 16174932113)) (node (lf 16040714415) (lf 1099000915631702052) (lf 16040714415) (lf 16040714415))) (node (node (lf 79174300680324) (lf 3506545) (lf 7305658340891777351716) (lf 79174300680324)) (node (lf 16174817425) (lf 1080943082922639376) (lf 16174817425) (lf 16174817425)) (node (lf 794649) (lf 1135030259721961516) (lf 794649) (lf 794649)) (node (lf 66528306077753) (lf 909834883244310596) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691192343) (lf 981891931351760920) (lf 8707908129171172032550) (lf 3691192343)) (node (lf 66524279021593) (lf 1080947480969183256) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827031) (lf 9298276019115222040654) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 7231754255613330292744) (lf 974959) (lf 974959))) (node (node (lf 10805813389) (lf 123156241842220) (lf 8117513257211776352326) (lf 10805813389)) (node (lf 56630687948871) (lf 927827290380140572) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 891789698409218060) (lf 1908841) (lf 1908841)) (node (lf 3490065) (lf 9003056017858387312648) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3457357) (lf 8560027921910960783380) (lf 11208417415)) (node (lf 57727112241189) (lf 1080977171206242382) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361344659) (lf 1080983764853276712) (lf 133605361344659) (lf 133605361344659)) (node (lf 17248952557) (lf 990896932522786854) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892706439) (lf 3473791) (lf 7305739405685070168100) (lf 13892706439)) (node (lf 12282388627) (lf 864770298393133072) (lf 12282388627) (lf 12282388627)) (node (lf 121510733373595) (lf 9150666024534118629430) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410180968632) (lf 1004418178912763974) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1677893641) (lf 85767007526940) (lf 8117513241818613563434) (lf 1677893641)) (node (lf 12550824107) (lf 8264979098121896673304) (lf 12550824107) (lf 12550824107)) (node (lf 1925351) (lf 630578720997998600) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 9002677715489687502856) (lf 1958079) (lf 1958079))) (node (node (lf 86441664369572614215221262) (lf 963865988708352046) (lf 9003074072938827055186) (lf 86441664369572614215221262)) (node (lf 1613961) (lf 927827290380402716) (lf 1613961) (lf 1613961)) (node (lf 1925227) (lf 860278798225293332) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 7305649320498383061004) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 8560054939110678544396) (lf 1597573)) (node (lf 6509830169) (lf 864793393975787578) (lf 6509830169) (lf 6509830169)) (node (lf 59928551710789) (lf 100059182366760) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 1062972117538930708) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1138699) (lf 3318163) (lf 8117396136133673811988) (lf 1138699)) (node (lf 837765199679471754) (lf 1135030262339436640) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 565269) (lf 1080966172666970156) (lf 565269) (lf 565269)) (node (lf 2007157) (lf 1062972119015325738) (lf 2007157) (lf 2007157))) (node (node (lf 1319057) (lf 927848735286345744) (lf 8560280132286187012132) (lf 1319057)) (node (lf 16443023509) (lf 6420169582758764707864) (lf 16443023509) (lf 16443023509)) (node (lf 68725718605853) (lf 9150593972437638709312) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 990907373118521426) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107144219) (lf 100066497314856) (lf 8560199078488010473528) (lf 6107144219)) (node (lf 516151) (lf 9298086838244058185752) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 909832137216704520) (lf 6778560549) (lf 6778560549)) (node (lf 17248952545) (lf 7231889363602151653384) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 8560172032700990390284) (lf 1409392645)) (node (lf 352291) (lf 981891934036115520) (lf 352291) (lf 352291)) (node (lf 12322920488879339945998) (lf 1116992771199516712) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584210991) (lf 1004413778584485924) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944059559947) (lf 3228009) (lf 8560235087493820203028) (lf 15944059559947)) (node (lf 11142328850567594852366) (lf 702640709660016656) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108007568553951430) (lf 981897974504865836) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130803) (lf 891813887665029176) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944596496403) (lf 107212584615960) (lf 8707691956389057855526) (lf 15944596496403)) (node (lf 9076653869361651826838) (lf 1008889885857480728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160135155868) (lf 1135030259721961548) (lf 123160135155868) (lf 123160135155868)) (node (lf 17249050861) (lf 1062977068226936936) (lf 17249050861) (lf 17249050861))) (node (node (lf 10478164982626875818004) (lf 102265520603180) (lf 9002920942854914785348) (lf 10478164982626875818004)) (node (lf 565315) (lf 819740897712603164) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 666609717040283660) (lf 7986798663) (lf 7986798663)) (node (lf 3211529) (lf 9002893888271801679880) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 8707854071681992327180) (lf 7231862348606289805445)) (node (lf 56628540153895) (lf 123156241842252) (lf 56628540153895) (lf 56628540153895)) (node (lf 16175079569) (lf 131948912148520) (lf 16175079569) (lf 16175079569)) (node (lf 70926084186217) (lf 860288695038050342) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1171471) (lf 3473785) (lf 8707610890496253411364) (lf 1171471)) (node (lf 131954281660560) (lf 864770297587662864) (lf 131954281660560) (lf 131954281660560)) (node (lf 1794139) (lf 837769591349788726) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 990899676537126980) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10268893319) (lf 1116999920173121560) (lf 7453313361573549899818) (lf 10268893319)) (node (lf 16711622839) (lf 8264925054926368129048) (lf 16711622839) (lf 16711622839)) (node (lf 17248821469) (lf 9298167937122211463254) (lf 17248821469) (lf 17248821469)) (node (lf 2105591) (lf 8117197971152999383048) (lf 2105591) (lf 2105591))) (node (node (lf 121506572181645) (lf 136350381572140) (lf 9003056051943247773766) (lf 121506572181645)) (node (lf 12027736546106338197510) (lf 1080949679992438812) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454227497) (lf 1004423672578670604) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408153) (lf 6272559594774731063308) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3457359) (lf 6789149498030877360148) (lf 1122313)) (node (lf 31338833158153) (lf 1135020368882270286) (lf 31338833158153) (lf 31338833158153)) (node (lf 1089990970752647314) (lf 1135030259721961512) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1990771) (lf 1044926379995160614) (lf 1990771) (lf 1990771))) (node (node (lf 10035172900632860393480) (lf 734170311808974864) (lf 8707691955289546227748) (lf 10035172900632860393480)) (node (lf 12416606373) (lf 1008885487811264528) (lf 12416606373) (lf 12416606373)) (node (lf 138003407855771) (lf 8265105217603160948794) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615707) (lf 1062958376529264710) (lf 8389615707) (lf 8389615707))) (node (node (lf 3825410057) (lf 927848736091652124) (lf 9003056036550084984874) (lf 3825410057)) (node (lf 16845856939) (lf 7600923333064909127704) (lf 16845856939) (lf 16845856939)) (node (lf 1990891) (lf 860277697908342792) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 6789140484234552836104) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564833) (lf 1008913530592428078) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 1080949679992700956) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 1004400583371014164) (lf 7181262891) (lf 7181262891)) (node (lf 3326245) (lf 8560027917512914272268) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3326247) (lf 7231871351402665394188) (lf 286725)) (node (lf 1826971) (lf 864791194952532022) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385855918146) (lf 8265069172313467502620) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943819) (lf 891794096455729172) (lf 16040943819) (lf 16040943819))) (node (node (lf 9739988966106397196292) (lf 3227987) (lf 6789167512429386874900) (lf 9739988966106397196292)) (node (lf 10920940896786378424328) (lf 1135024766928781398) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 679957) (lf 927837185984806956) (lf 679957) (lf 679957)) (node (lf 8255332435) (lf 1099000915765919782) (lf 8255332435) (lf 8255332435))) (node (node (lf 1224996691971768328) (lf 89619861700624) (lf 8560172045895129923620) (lf 1224996691971768328)) (node (lf 16443138213) (lf 8265069165716397735952) (lf 16443138213) (lf 16443138213)) (node (lf 9224371956382669815962) (lf 981890277923455040) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 945866978798223434) (lf 16980599027) (lf 16980599027))) (node (node (lf 88520954912905) (lf 1008913529384468508) (lf 8560199075189475590194) (lf 88520954912905)) (node (lf 16980123835) (lf 9298023787849274884120) (lf 16980123835) (lf 16980123835)) (node (lf 8929278100447367282850) (lf 860280996443275272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 8560027915313891016712) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1204363) (lf 3162419) (lf 8707664920497642422284) (lf 1204363)) (node (lf 10805813393) (lf 1008908582051905594) (lf 10805813393) (lf 10805813393)) (node (lf 59929625468997) (lf 117653515894824) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016824868412175078228012) (lf 860280998322323492) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 9597722763) (lf 3490145) (lf 7748515297854340235284) (lf 9597722763)) (node (lf 24741897609229) (lf 5756068777307456864272) (lf 24741897609229) (lf 24741897609229)) (node (lf 7852302357) (lf 1080969471201902636) (lf 7852302357) (lf 7852302357)) (node (lf 16980549875) (lf 1004410480989077554) (lf 16980549875) (lf 16980549875))) (node (node (lf 10134659219) (lf 1008913528579162128) (lf 9003074047650059616292) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 8264843990133075312664) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555702301) (lf 963883575726948428) (lf 53332555702301) (lf 53332555702301)) (node (lf 14020102025499227553884) (lf 1062964968028889170) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12550643867) (lf 13086851112) (lf 8707854095871248138296) (lf 12550643867)) (node (lf 1564847) (lf 8265123213309972791320) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 1004418174752014344) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 8707664918298619166728) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 8707754992490189996044) (lf 4630814725)) (node (lf 1466531) (lf 1116998271643877440) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 105558217064488) (lf 16040714439) (lf 16040714439)) (node (lf 16175194343) (lf 990882084351082532) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000833945388945089052676) (lf 3342701) (lf 8707908119275567382548) (lf 81000833945388945089052676)) (node (lf 11745419407) (lf 9150287701274697891856) (lf 11745419407) (lf 11745419407)) (node (lf 794711) (lf 1008923970718318636) (lf 794711) (lf 794711)) (node (lf 16577880247) (lf 990893079467360312) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268876947) (lf 864774695835664408) (lf 9002893904764476096550) (lf 10268876947)) (node (lf 66524816023607) (lf 819738698689380376) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 8265105228598277226574) (lf 1826911) (lf 1826911)) (node (lf 16980484317) (lf 1099008059235991647) (lf 16980484317) (lf 16980484317))) (node (node (lf 10537361557) (lf 5100822572) (lf 8707854102468317904964) (lf 10537361557)) (node (lf 1630403) (lf 1080949679992406044) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 860278797688422412) (lf 15638257831) (lf 15638257831)) (node (lf 3244301) (lf 9002920909869565952008) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3195211) (lf 6272631656766815633428) (lf 4765048839)) (node (lf 819750800901554310) (lf 136352529055820) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6107586579) (lf 1117005965339246632) (lf 6107586579) (lf 6107586579)) (node (lf 1657395039200723048) (lf 891817740720455718) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301985295) (lf 3416479) (lf 7748398213060121411620) (lf 5301985295)) (node (lf 63225878470707) (lf 1008885487811002384) (lf 63225878470707) (lf 63225878470707)) (node (lf 104575551798932480008470554) (lf 963870381587398710) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905641238713) (lf 1062972120760156228) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159239) (lf 107212853051420) (lf 7453367404769078444074) (lf 12282159239)) (node (lf 16711688377) (lf 7896026202248525037592) (lf 16711688377) (lf 16711688377)) (node (lf 942187) (lf 9298239996915272777818) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 6124985639985762959368) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 837765199141748782) (lf 8560280153176907939914) (lf 270359)) (node (lf 8486466157489704943750) (lf 9297978754052024352796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860028456) (lf 1062926485121654796) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3522845) (lf 8707529812508821061644) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3195179) (lf 8707610877302113878028) (lf 155659)) (node (lf 8191210140627507527822) (lf 927841589735833654) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233317385788735498) (lf 9298140883638609985564) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 945837291984273428) (lf 15772246187) (lf 15772246187))) (node (node (lf 9740061028098951421956) (lf 3424599) (lf 7231925398996240449556) (lf 9740061028098951421956)) (node (lf 58827831877675) (lf 1080983770423492698) (lf 58827831877675) (lf 58827831877675)) (node (lf 7852417093) (lf 100060658843692) (lf 7852417093) (lf 7852417093)) (node (lf 16846332147) (lf 1004410480452206634) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520417976457) (lf 837759150552727568) (lf 8117477209723059650596) (lf 88520417976457)) (node (lf 2007225) (lf 8265123208911926280208) (lf 2007225) (lf 2007225)) (node (lf 68725987057755) (lf 1135012667535753280) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 1044946177043005514) (lf 16846315739) (lf 16846315739))) (node (node (lf 6789122479188201341064) (lf 1134996726765027356) (lf 7453367412465659838520) (lf 6789122479188201341064)) (node (lf 1581213) (lf 1008889885857775640) (lf 1581213) (lf 1581213)) (node (lf 7047258181) (lf 1004403881100640264) (lf 7047258181) (lf 7047258181)) (node (lf 17249050873) (lf 6789149491433807593480) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597587) (lf 3424567) (lf 8560117989505461846028) (lf 1597587)) (node (lf 12953329817) (lf 1135014320964337722) (lf 12953329817) (lf 12953329817)) (node (lf 12249124504285601153092) (lf 138546786959400) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 138554573168874) (lf 882795693293994020) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11476787339) (lf 3195235) (lf 9002893894868871446548) (lf 11476787339)) (node (lf 1351104630041640972) (lf 684626313297985552) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5839052823) (lf 117653516156972) (lf 5839052823) (lf 5839052823)) (node (lf 16980549861) (lf 1044940128856637490) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013723795) (lf 1134996725959720976) (lf 8707628905994274553894) (lf 12013723795)) (node (lf 135802102669463) (lf 83565836828696) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369885) (lf 1008923970718318668) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245789) (lf 1044956066809110620) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550627467) (lf 123156241842216) (lf 9003074058645175894072) (lf 12550627467)) (node (lf 11806492703664705568800) (lf 8855446045267516456984) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547813) (lf 1044940126038065160) (lf 16443547813) (lf 16443547813)) (node (lf 3260675) (lf 8707691939896383438856) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 8707773006888699510796) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 113254932774947) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695889) (lf 1080969471201902632) (lf 1695889) (lf 1695889)) (node (lf 16040943791) (lf 1062939679261450276) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720901) (lf 3441009) (lf 6567788577942053109796) (lf 86321394720901)) (node (lf 12953444497) (lf 79169937801232) (lf 12953444497) (lf 12953444497)) (node (lf 6510272537) (lf 1080983764853276716) (lf 6510272537) (lf 6510272537)) (node (lf 9150697582724241866934) (lf 891820491177246788) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 702645114753925252) (lf 927848735823216664) (lf 8560235097389424853030) (lf 702645114753925252)) (node (lf 35737953443865) (lf 927825091356885016) (lf 35737953443865) (lf 35737953443865)) (node (lf 778319) (lf 8855446074954330406990) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 6124949611188743929864) (lf 1056863) (lf 1056863))) (node (node (lf 88521223348365) (lf 117658683621420) (lf 9003074065242245660740) (lf 88521223348365)) (node (lf 11953940561512599404548) (lf 837755296490553372) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781927) (lf 882782499154460684) (lf 16577781927) (lf 16577781927)) (node (lf 3408145) (lf 8707854069482969071624) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355786375) (lf 3342667) (lf 7453223277486374420500) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 981897979403911246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222074355730) (lf 1117010363385823272) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1974511) (lf 945860936248999974) (lf 1974511) (lf 1974511))) (node (node (lf 11745222795) (lf 3359103) (lf 9002776810074652622884) (lf 11745222795)) (node (lf 11289920813158002606098) (lf 7084369458605781860368) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003542139091) (lf 8855446061760190873654) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315284664) (lf 909835982755938374) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1253401) (lf 878304192388087836) (lf 8707755008982864412714) (lf 1253401)) (node (lf 1531963) (lf 9297978751853001097240) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 9298276029010826690656) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 7748299118475156291592) (lf 2023647) (lf 2023647))) (node (node (lf 778267) (lf 107214061273134) (lf 9003074068540780544074) (lf 778267)) (node (lf 1630345) (lf 8265006121918684200988) (lf 1630345) (lf 1630345)) (node (lf 16712016101) (lf 1099000914021089292) (lf 16712016101) (lf 16712016101)) (node (lf 3490079) (lf 6567779557548658819084) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 7305676342096147333132) (lf 1138821)) (node (lf 6509830173) (lf 1080963977066709046) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173196812426) (lf 9298239962830412316700) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 59930564993069) (lf 1044916484390510612) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10268778629) (lf 3391835) (lf 7305739396888977145876) (lf 10268778629)) (node (lf 102816082649227) (lf 1080987066810892384) (lf 102816082649227) (lf 102816082649227)) (node (lf 958557) (lf 1116992771199516716) (lf 958557) (lf 958557)) (node (lf 16846315731) (lf 990885382885965866) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715085) (lf 89619861962768) (lf 8117513238520078680100) (lf 10805715085)) (node (lf 1351829) (lf 9298275985030361579536) (lf 1351829) (lf 1351829)) (node (lf 6241869853) (lf 9298122889031309770816) (lf 6241869853) (lf 6241869853)) (node (lf 16846119099) (lf 1062972121162809418) (lf 16846119099) (lf 16846119099))) (node (node (lf 828750302635278472) (lf 4496654376) (lf 8707746009480191049784) (lf 828750302635278472)) (node (lf 138551351525532) (lf 8265069170114444247064) (lf 138551351525532) (lf 138551351525532)) (node (lf 7315693605) (lf 891817738707189768) (lf 7315693605) (lf 7315693605)) (node (lf 17249018097) (lf 8560036922513145774088) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 7453367388276404027404) (lf 1409359877)) (node (lf 8265006124671490523280) (lf 927848738507571264) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12249124504285601103884) (lf 100060658843688) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584211051) (lf 1004411579561197604) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624500363) (lf 3342691) (lf 8707773011286746021908) (lf 13624500363)) (node (lf 1433647) (lf 9150269686876188377104) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 136347495530540) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 882806686598291512) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 89620398538776) (lf 7453313359374526644262) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 83567984312344) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766813) (lf 1135026961187029068) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599005) (lf 1062972122370768988) (lf 16980599005) (lf 16980599005))) (node (node (lf 1286173) (lf 138549404860456) (lf 8117477227315245695044) (lf 1286173)) (node (lf 1581217) (lf 9298239960631389061144) (lf 1581217) (lf 1581217)) (node (lf 7986815079) (lf 1062972116733624328) (lf 7986815079) (lf 7986815079)) (node (lf 3326211) (lf 8117450172732132589576) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 8707809035685718540300) (lf 11074183301)) (node (lf 1368103) (lf 117660831105100) (lf 1368103) (lf 1368103)) (node (lf 1974497) (lf 117653516156968) (lf 1974497) (lf 1974497)) (node (lf 8855513644349823500462) (lf 860280998456541222) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85771571798154) (lf 3539313) (lf 7453232293481722200100) (lf 85771571798154)) (node (lf 12886327440) (lf 1116971880478474256) (lf 12886327440) (lf 12886327440)) (node (lf 991257) (lf 1117024657037197356) (lf 991257) (lf 991257)) (node (lf 8121131065) (lf 1004413780731969604) (lf 8121131065) (lf 8121131065))) (node (node (lf 5838675991) (lf 1008895936929988632) (lf 9003056034351061729318) (lf 5838675991)) (node (lf 11511308769138242289688) (lf 1116976278525018136) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1827023) (lf 8265123247394833252438) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 7305541231908302716936) (lf 909407) (lf 909407))) (node (node (lf 121506840682637) (lf 131952334995500) (lf 8560280150977884684358) (lf 121506840682637)) (node (lf 47834057990151) (lf 963856087935975452) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642343) (lf 1004411577950584844) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522833) (lf 9003074032256896827400) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355901063) (lf 3490125) (lf 8707601874500905631764) (lf 13355901063)) (node (lf 31338833174537) (lf 1080977173353726030) (lf 31338833174537) (lf 31338833174537)) (node (lf 1089990970954113218) (lf 1117012562409111592) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1974509) (lf 990883183862710310) (lf 1974509) (lf 1974509))) (node (node (lf 13892968591) (lf 3506559) (lf 7453313358275015016484) (lf 13892968591)) (node (lf 16308953267) (lf 8265006115321614434320) (lf 16308953267) (lf 16308953267)) (node (lf 138003542139035) (lf 9298276005921082507318) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056315) (lf 990900776048754758) (lf 2056315) (lf 2056315))) (node (node (lf 3825410069) (lf 89620667269148) (lf 8707854088174666743850) (lf 3825410069)) (node (lf 12550824091) (lf 8855274908481676066840) (lf 12550824091) (lf 12550824091)) (node (lf 1990887) (lf 1004379691844468744) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 6125057697579801018376) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 963877534318641198) (lf 8707908158857985982556) (lf 1319067)) (node (lf 15637979273) (lf 963856087936237596) (lf 15637979273) (lf 15637979273)) (node (lf 7315742795) (lf 1004393986301149204) (lf 7315742795) (lf 7315742795)) (node (lf 3227941) (lf 7453223273088327909388) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 8707628891700623392780) (lf 1138823)) (node (lf 4362346513) (lf 878307492936286266) (lf 4362346513) (lf 4362346513)) (node (lf 42336231399437) (lf 102258474057768) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 1098983322371915796) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2885787659) (lf 3375457) (lf 8560117993903508357140) (lf 2885787659)) (node (lf 1053944579064422562) (lf 1135030264486920288) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 958485) (lf 1116994970222805036) (lf 958485) (lf 958485)) (node (lf 8121131123) (lf 1098971775352168490) (lf 8121131123) (lf 8121131123))) (node (node (lf 1204243) (lf 963877532305375248) (lf 8707854084876131860516) (lf 1204243)) (node (lf 1098979476094877844) (lf 7084252369413516525592) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 6510321741) (lf 9298167925027583557696) (lf 6510321741) (lf 6510321741)) (node (lf 68727329366109) (lf 1004423677276291154) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959644179) (lf 102265520603176) (lf 8707773031077955321912) (lf 3959644179)) (node (lf 516143) (lf 8265105198911463276568) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 909801897895477256) (lf 15906709733) (lf 15906709733)) (node (lf 17248952513) (lf 7453250292487068925960) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 8707745985290935238668) (lf 2483134469)) (node (lf 417827) (lf 1008911880586788928) (lf 417827) (lf 417827)) (node (lf 12322920488879339913230) (lf 1135007169977434152) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449960527) (lf 945860936114782244) (lf 7449960527) (lf 7449960527))) (node (node (lf 24740957921293) (lf 3309929) (lf 8707809040083765051412) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 7084252365015470014480) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 999917328870719638) (lf 1008919572671741996) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130791) (lf 1004411580903374904) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944596496389) (lf 783715955561054232) (lf 7453367402570055188518) (lf 15944596496389)) (node (lf 9076653868811560468630) (lf 1080947480969150488) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520860) (lf 1117024657037197388) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050845) (lf 1062977062656868447) (lf 17249050845) (lf 17249050845))) (node (node (lf 10478164982626875817996) (lf 105564055535660) (lf 8117513256112264724548) (lf 10478164982626875817996)) (node (lf 581699) (lf 864776894657396764) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1004384090159480844) (lf 6912794663) (lf 6912794663)) (node (lf 3260681) (lf 8707754990291166740488) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3260743) (lf 9003001976861882023948) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 123158389325900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131956429406352) (lf 136347495530536) (lf 131956429406352) (lf 131956429406352)) (node (lf 13577380161132323242088) (lf 1004403883113906214) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973579) (lf 3187075) (lf 9002758795676143108132) (lf 1140973579)) (node (lf 131954281660560) (lf 79169937834000) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133398278219) (lf 864791189114060854) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554745) (lf 1004423676336767044) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282175639) (lf 1135014318682636312) (lf 8117396148228301717546) (lf 12282175639)) (node (lf 106115288719513) (lf 8855220865286147522584) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101304993) (lf 9150666042126304673878) (lf 15101304993) (lf 15101304993)) (node (lf 2105583) (lf 8559919828922833928200) (lf 2105583) (lf 2105583))) (node (node (lf 14832345237) (lf 136347495456812) (lf 8117513259410799607882) (lf 14832345237)) (node (lf 12027736550504384708614) (lf 1116978477548273692) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642281) (lf 1044912086343737356) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424537) (lf 6789068428839538032652) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13745036271623) (lf 3490127) (lf 7231871355800711905300) (lf 13745036271623)) (node (lf 57728185999397) (lf 981902379597906006) (lf 57728185999397) (lf 57728185999397)) (node (lf 8929206034056095482002) (lf 1117024657037197352) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 1062954526560845862) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035172900632860393480) (lf 878285499884830736) (lf 9002839860469435924516) (lf 10035172900632860393480)) (node (lf 1466533) (lf 1080943082922934288) (lf 1466533) (lf 1466533)) (node (lf 9224371956933029675210) (lf 9150566947541339553850) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 1062958370959122502) (lf 8389615675) (lf 8389615675))) (node (node (lf 84626873552489231146975240) (lf 963877533110681628) (lf 9003074050948594499626) (lf 84626873552489231146975240)) (node (lf 16845856923) (lf 7896071238244798824472) (lf 16845856923) (lf 16845856923)) (node (lf 1925315) (lf 738665112055087112) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 7231862342004387381256) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826977) (lf 1080959579020197934) (lf 1826977) (lf 1826977)) (node (lf 50033081294923) (lf 1116978477548535836) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960235) (lf 828743701672427540) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 8707601870102859120652) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3375401) (lf 7305658327697637818380) (lf 548869)) (node (lf 1237135) (lf 878307492667850806) (lf 1237135) (lf 1237135)) (node (lf 99739700883462732043010058) (lf 9150512887853136592924) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943787) (lf 1004411578487455764) (lf 16040943787) (lf 16040943787))) (node (node (lf 9740061023700435124228) (lf 3342675) (lf 7231889370199221420052) (lf 9740061023700435124228)) (node (lf 1400875) (lf 1008926174237950042) (lf 1400875) (lf 1400875)) (node (lf 6241804357) (lf 1008901980485435436) (lf 6241804357) (lf 6241804357)) (node (lf 8255332403) (lf 860285396771553322) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956877) (lf 107212047745040) (lf 8707745998485074772004) (lf 9731956877)) (node (lf 16443138197) (lf 8265105194513416765456) (lf 16443138197) (lf 16443138197)) (node (lf 1810525) (lf 1008911876090331200) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 1004418179181199434) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715631349909) (lf 1080953531236483100) (lf 9002956961756329164850) (lf 101715631349909)) (node (lf 1532061) (lf 927825091357147160) (lf 1532061) (lf 1532061)) (node (lf 1876069) (lf 1004396184519131144) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 8707601867903835865096) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335435) (lf 3277107) (lf 7231952416195958210572) (lf 1335435)) (node (lf 12953329821) (lf 1080966176089964602) (lf 12953329821) (lf 12953329821)) (node (lf 51132458639373) (lf 123151745122344) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135039063399416036) (lf 1004396186398179364) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10403029131) (lf 3514795) (lf 8117450179329202356244) (lf 10403029131)) (node (lf 59926403964965) (lf 684626310882066448) (lf 59926403964965) (lf 59926403964965)) (node (lf 1761367) (lf 1116998268757737516) (lf 1761367) (lf 1761367)) (node (lf 139104933028069) (lf 891817741525762098) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10403094675) (lf 1080953530431176720) (lf 6789167522324991524902) (lf 10403094675)) (node (lf 101717107957927) (lf 8855139800492854706200) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057693) (lf 981897974504865868) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020088513050675347548) (lf 1062972121699680338) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14698127515) (lf 113260637044776) (lf 9003002001051137835064) (lf 14698127515)) (node (lf 1581121) (lf 8855419023669752184856) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 990896930509520904) (lf 15906676933) (lf 15906676933)) (node (lf 3195139) (lf 7231952413996934955016) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3506497) (lf 7748542315054057996300) (lf 9463472261)) (node (lf 1351717) (lf 1116999922857476160) (lf 1351717) (lf 1351717)) (node (lf 8781650092016033906830) (lf 927847081589604392) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 1004423674189283364) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 9003056024455457079316) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 79167790317584) (lf 16040452263) (lf 16040452263)) (node (lf 991319) (lf 1080981565829988396) (lf 991319) (lf 991319)) (node (lf 16577781975) (lf 1004423675531460664) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321931657349) (lf 878307490654584856) (lf 8707755006783841157158) (lf 86321931657349)) (node (lf 31339772715033) (lf 837753097467297816) (lf 31339772715033) (lf 31339772715033)) (node (lf 794719) (lf 8265123242996786741326) (lf 794719) (lf 794719)) (node (lf 9445872513900345131228) (lf 1099008066416705644) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572230805) (lf 13086851116) (lf 9003002007648207601732) (lf 121506572230805)) (node (lf 1663171) (lf 1116978477548240924) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 1004393985764278284) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 8117513223126915891208) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3244363) (lf 6789140490831622602772) (lf 9597689991)) (node (lf 1035927981531652258) (lf 138549404860492) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7718199315) (lf 1135020364117164072) (lf 7718199315) (lf 7718199315)) (node (lf 1657395039200706664) (lf 1004411579695415334) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731956875) (lf 3473789) (lf 8117333094534983532580) (lf 9731956875)) (node (lf 63225610002451) (lf 1080943082922672144) (lf 63225610002451) (lf 63225610002451)) (node (lf 104576584825608357357961242) (lf 1116992771199696950) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 1098986069003329604) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429642887) (lf 783715955829489692) (lf 8560172049193664806954) (lf 14429642887)) (node (lf 16711622809) (lf 8264961083723387158552) (lf 16711622809) (lf 16711622809)) (node (lf 106994141370981130044981282) (lf 9298276025712291807322) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056415) (lf 6272559592575707807752) (lf 2056415) (lf 2056415))) (node (node (lf 270351) (lf 864786796906020910) (lf 8707854105766852788298) (lf 270351)) (node (lf 1630405) (lf 837755297698627612) (lf 1630405) (lf 1630405)) (node (lf 136905372803303) (lf 1062926485121916940) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359007) (lf 9002677717688710758412) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 548883) (lf 3309867) (lf 6567806579146423091212) (lf 548883)) (node (lf 2214830105) (lf 963877534855512118) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173398212802) (lf 8855446047466539712540) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9224444023324234301610) (lf 1004418175557320724) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84122371432583) (lf 3473751) (lf 7748434233061047418900) (lf 84122371432583)) (node (lf 90068884478223274941366282) (lf 1117012567442522202) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5570600981) (lf 963870381587218476) (lf 5570600981) (lf 5570600981)) (node (lf 16443662547) (lf 891817740988891178) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940489) (lf 878304191582781456) (lf 8560199067492894195748) (lf 9731940489)) (node (lf 12416491669) (lf 8855446040869469945872) (lf 12416491669) (lf 12416491669)) (node (lf 53332555816989) (lf 9298086860234290741312) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 1044946171204460618) (lf 16846315707) (lf 16846315707))) (node (node (lf 720660063086346376) (lf 1135014318951071772) (lf 7748515317645549535288) (lf 720660063086346376)) (node (lf 2072769) (lf 1080947480969445400) (lf 2072769) (lf 2072769)) (node (lf 7047258149) (lf 882810539452432392) (lf 7047258149) (lf 7047258149)) (node (lf 17249050865) (lf 7231871349203642138632) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 8707691942095406694412) (lf 7158066364012550996100)) (node (lf 15100813465) (lf 105564055633984) (lf 15100813465) (lf 15100813465)) (node (lf 12249052438445024641036) (lf 1008901980485435432) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 138554371817700) (lf 1004410480049553444) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624270987) (lf 3228003) (lf 9002902902068126203924) (lf 13624270987)) (node (lf 1351139264859291684) (lf 7895891089861657165840) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 65426780905495) (lf 119852807847980) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135043461982863588) (lf 1062954527366152242) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161207443) (lf 1135014318145765392) (lf 9002776811174164250662) (lf 14161207443)) (node (lf 100617327796375) (lf 819738698689347608) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718491165) (lf 1080981565829988428) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599029) (lf 1044957723861254236) (lf 16980599029) (lf 16980599029))) (node (node (lf 14698111115) (lf 131952334995496) (lf 7453376426261984362564) (lf 14698111115)) (node (lf 1441222253865320480) (lf 9150593950447406153752) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15369543845) (lf 1044909887320743944) (lf 15369543845) (lf 15369543845)) (node (lf 3285391) (lf 9002839845076273135624) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 9002920912068589207564) (lf 10000375941)) (node (lf 10773348921001831055364) (lf 113260637044812) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16175079631) (lf 1116998268757737512) (lf 16175079631) (lf 16175079631)) (node (lf 16040911055) (lf 1062972118612672548) (lf 16040911055) (lf 16040911055))) (node (node (lf 702640716170477700) (lf 3457393) (lf 6789149506826970382372) (lf 702640716170477700)) (node (lf 16174817455) (lf 963849490866176016) (lf 16174817455) (lf 16174817455)) (node (lf 8120885273) (lf 1080987063388209196) (lf 8120885273) (lf 8120885273)) (node (lf 2039929) (lf 891820484734795844) (lf 2039929) (lf 2039929))) (node (node (lf 1677910035) (lf 963859940656201752) (lf 9002956955159259398182) (lf 1677910035)) (node (lf 66524816023593) (lf 963853888912719896) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843423) (lf 9150593980134220103758) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 6272523563778688778248) (lf 1007727) (lf 1007727))) (node (node (lf 10805813397) (lf 119857706909740) (lf 8560199086184591867974) (lf 10805813397)) (node (lf 125357547602052) (lf 864776894657429532) (lf 125357547602052) (lf 125357547602052)) (node (lf 15503777959) (lf 1004410478438940684) (lf 15503777959) (lf 15503777959)) (node (lf 3440913) (lf 9003001974662858768392) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208351879) (lf 3375437) (lf 7748371182666264117268) (lf 11208351879)) (node (lf 31338833174565) (lf 1008919577168183374) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605361377491) (lf 1135024762163740712) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175177961) (lf 945847187588923430) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892706443) (lf 3383707) (lf 8560090981101837107236) (lf 13892706443)) (node (lf 11289920815357025861650) (lf 819734302119346192) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733439131) (lf 9150593966940080570422) (lf 121510733439131) (lf 121510733439131)) (node (lf 1121531563521933496) (lf 1004413780866187334) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 31337759301641) (lf 864780749122306076) (lf 8560199070791429079082) (lf 31337759301641)) (node (lf 11585104751532957909018) (lf 7084387477402337886232) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876163) (lf 9298276037806919712880) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 8559955857719852957704) (lf 2023615) (lf 2023615))) (node (node (lf 188431) (lf 927837191689322542) (lf 9003002015344788996178) (lf 188431)) (node (lf 15637995657) (lf 8855301932278463594524) (lf 15637995657) (lf 15637995657)) (node (lf 16712081641) (lf 738671709124853780) (lf 16712081641) (lf 16712081641)) (node (lf 3522847) (lf 6789140486433576091660) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3506477) (lf 7453250294686092181516) (lf 1204357)) (node (lf 2214797329) (lf 1116992774085738550) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478159274122) (lf 9298275991627431346204) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930637) (lf 1044957719029415956) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268844169) (lf 3490139) (lf 7453313349478921994260) (lf 10268844169)) (node (lf 129205167055019) (lf 1080987068958376032) (lf 129205167055019) (lf 129205167055019)) (node (lf 761877) (lf 1135007169977434156) (lf 761877) (lf 761877)) (node (lf 16846315699) (lf 1004423674591936554) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187981) (lf 107212048007184) (lf 8707809048879858073636) (lf 1187981)) (node (lf 2007205) (lf 702645107438092312) (lf 2007205) (lf 2007205)) (node (lf 68725718605901) (lf 8265123235300205346880) (lf 68725718605901) (lf 68725718605901)) (node (lf 9298289549712696230074) (lf 1098989367538212938) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 828750302635262088) (lf 13086588968) (lf 9002893914660080746552) (lf 828750302635262088)) (node (lf 532543) (lf 8855364980474223640600) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 891787499385962504) (lf 7852564549) (lf 7852564549)) (node (lf 17249018081) (lf 8707610875103090622472) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 7748515293456293724172) (lf 2483101701)) (node (lf 303139) (lf 963877535526600768) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 1008906378532012072) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 909832139095752740) (lf 7584211047) (lf 7584211047))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 9002920916466635718676) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 9297843639466133225488) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116164759) (lf 138546787221548) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986798647) (lf 882806688410271800) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 83565836787736) (lf 8117396146029278461990) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 927825091356852248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218653) (lf 1080987063388209228) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719069) (lf 1098999263142862940) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51129237020685) (lf 95668450738220) (lf 8560199085085080240196) (lf 51129237020685)) (node (lf 2105537) (lf 9298275989428408090648) (lf 2105537) (lf 2105537)) (node (lf 7047274567) (lf 1098953083654496264) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 8560172030501967134728) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 9002956940865608237068) (lf 13221666949)) (node (lf 30239724216359) (lf 119857706909772) (lf 30239724216359) (lf 30239724216359)) (node (lf 1843345) (lf 119852807847976) (lf 1843345) (lf 1843345)) (node (lf 1974385) (lf 1004396186532397094) (lf 1974385) (lf 1974385))) (node (node (lf 85771370446980) (lf 3252619) (lf 8117315080136474017828) (lf 85771370446980)) (node (lf 16107700398) (lf 1134986279256391696) (lf 16107700398) (lf 16107700398)) (node (lf 8120967193) (lf 1135039055815114796) (lf 8120967193) (lf 8120967193)) (node (lf 8121032761) (lf 945863680263340100) (lf 8121032761) (lf 8121032761))) (node (node (lf 5838921751) (lf 1008913529116033048) (lf 9003074048749571244070) (lf 5838921751)) (node (lf 12953526455) (lf 1134990677302935576) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 8855446079352376918102) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 7453115184498247565320) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14832378013) (lf 131954482479148) (lf 8707854103567829532742) (lf 14832378013)) (node (lf 12027736550504854511682) (lf 981870486713892892) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129454243881) (lf 1004413776973873164) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277077) (lf 6051198665889813790732) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 9002749779680795328532) (lf 13356032135)) (node (lf 57728185999399) (lf 1117005970372755534) (lf 57728185999399) (lf 57728185999399)) (node (lf 981902380672499858) (lf 1080987063388209192) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974505) (lf 1004423674323501094) (lf 1974505) (lf 1974505))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 8117396144929766834212) (lf 7600842263877932630150)) (node (lf 8929061901273685835922) (lf 9150449830861283524624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855819) (lf 864793388137316410) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615731) (lf 1004423676470984774) (lf 8389615731) (lf 8389615731))) (node (node (lf 31338296188937) (lf 85767007789084) (lf 9003001993354556440618) (lf 31338296188937)) (node (lf 16845856947) (lf 9150422813661565763608) (lf 16845856947) (lf 16845856947)) (node (lf 1892547) (lf 666607518017028104) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 6272631650169745866760) (lf 2105473) (lf 2105473))) (node (node (lf 1319063) (lf 981891932828155950) (lf 9003056064037875679324) (lf 1319063)) (node (lf 1908873) (lf 981870486714155036) (lf 1908873) (lf 1908873)) (node (lf 7315742763) (lf 765693306889125908) (lf 7315742763) (lf 7315742763)) (node (lf 3260709) (lf 7748371178268217606156) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 9002776796880513089548) (lf 1204359)) (node (lf 6509830161) (lf 102265520750650) (lf 6509830161) (lf 6509830161)) (node (lf 59929625469003) (lf 105557411594280) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824881924623630630988) (lf 1099000914557960212) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5033271307) (lf 3408225) (lf 8707691946493453205524) (lf 5033271307)) (node (lf 1053937981793255562) (lf 1117024662070427760) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7852499013) (lf 105558217064492) (lf 7852499013) (lf 7852499013)) (node (lf 8389599349) (lf 1099000916034355242) (lf 8389599349) (lf 8389599349))) (node (node (lf 3422724115) (lf 981874338628845584) (lf 9003001990056021557284) (lf 3422724115)) (node (lf 1499191) (lf 702645109854011416) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 9150666030031676768320) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672658419804) (lf 1044950569250971730) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107389979) (lf 105564055535656) (lf 9002920936257845018680) (lf 6107389979)) (node (lf 1581247) (lf 8855401009271242670104) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 1004413776705437704) (lf 16443580645) (lf 16443580645)) (node (lf 17248821441) (lf 8117333079141820743688) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 9002893890470824935436) (lf 4630618117)) (node (lf 1351843) (lf 1008913531800387648) (lf 1351843) (lf 1351843)) (node (lf 13893198023) (lf 1008908577555300392) (lf 13893198023) (lf 13893198023)) (node (lf 7449927727) (lf 945846088077295652) (lf 7449927727) (lf 7449927727))) (node (node (lf 42333143965709) (lf 3342697) (lf 9002956945263654748180) (lf 42333143965709)) (node (lf 11745452199) (lf 702640711807500304) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568553951382) (lf 1080977167783411756) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130775) (lf 909828286174543928) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946361877) (lf 837759151089598488) (lf 7748515307749944885286) (lf 1946361877)) (node (lf 1515577) (lf 1116976278524985368) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520860) (lf 1135039055815114828) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104664527069) (lf 1099005865245966440) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10478164980977407000588) (lf 107215269134380) (lf 8707809066472044118084) (lf 10478164980977407000588)) (node (lf 614467) (lf 85767007567900) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 860277698176778252) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 8117477194329896861704) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 8707908114877520871436) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 131952334995532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 138546787221544) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242088) (lf 882810541465698342) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973575) (lf 3219847) (lf 6789167521225479897124) (lf 1140973575)) (node (lf 16107700368) (lf 927820693310373904) (lf 16107700368) (lf 16107700368)) (node (lf 67626206978123) (lf 8265006136212335362102) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775456441) (lf 1044942878508122180) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429659287) (lf 89620666974236) (lf 8560118005998136262698) (lf 14429659287)) (node (lf 136902151184567) (lf 9150368770466037219352) (lf 136902151184567) (lf 136902151184567)) (node (lf 1153045214564941984) (lf 9298276023513268551766) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105567) (lf 8707493781512778776584) (lf 2105567) (lf 2105567))) (node (node (lf 14832345229) (lf 138549404860460) (lf 8560235117180634153034) (lf 14832345229)) (node (lf 98531217821735768159698950) (lf 1134992876326191132) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860044900) (lf 1044940126306500620) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391773) (lf 7231790286609372577804) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13745036271621) (lf 3539279) (lf 7748380189865518874644) (lf 13745036271621)) (node (lf 57727112224777) (lf 1008923977362178134) (lf 57727112224777) (lf 57727112224777)) (node (lf 761939) (lf 1135039055815114792) (lf 761939) (lf 761939)) (node (lf 7852679219) (lf 1062972118746890278) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224988445433233416) (lf 734172510832263184) (lf 7453367401470543560740) (lf 1224988445433233416)) (node (lf 1466517) (lf 1116971880478769168) (lf 1466517) (lf 1466517)) (node (lf 8191345281055680184474) (lf 9150593969139103825978) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332443) (lf 1062972120894373958) (lf 8255332443) (lf 8255332443))) (node (node (lf 84122774184073) (lf 981874339434151964) (lf 7231952437086679138354) (lf 84122774184073)) (node (lf 9224227823600260169882) (lf 8265006119719660945432) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 1004392885984198664) (lf 1925283) (lf 1925283)) (node (lf 8658067521) (lf 7305649318299359805448) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269911) (lf 1116988376039227438) (lf 1269911) (lf 1269911)) (node (lf 58829174317131) (lf 1134992876326453276) (lf 58829174317131) (lf 58829174317131)) (node (lf 16846266603) (lf 1004403881905946644) (lf 16846266603) (lf 16846266603)) (node (lf 3211559) (lf 9002749775282748817420) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p35179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ac23c526d8f1e49b2971c3c908f14b862db80610bc6022496fc8bd0f7f226c3df527f84560652926c2410b8a099a40dc0e1073618ec3c3927f0cca493440d52dd81c20af296dc60d016a0a8296cc58d0bc54b5e328864d0b094b5611d809d052111161fc844507c94b4e58880bd18214b465948ab5017a2d52824c17b02e63f7281cd049259e40e420d905aa59f4124967841920794b3e20f9049a09a41242129034a59b3e640b99084a5971d8c3ac86f0a5931dec39152c782be12fa962c421083a47127e7c1f503fe063a429c89b10a53f1e0fa81ff03291f6644d87d880b301649104fb59f8e3f3c2468fb4a58715cc2ba8716a58315ac2b68716a41b173c90652bf8b3a171494652bd8ef61bec30b85170e4a4aee33192b991c6239446543af8efa0e5c11083aea56f18ec30c8662a56b1dfc1d652b38a8e1e1c2ac52b18b2a17dc11d809d24360a3c40587f0a55f4a343c687748dcf0f142aa855307c91b7e36f86e70ee94ab616580af01ea104a955c0a3051d209646e8824a5534aa430c861b1a754aa6658861719a54a9e953827b04ea4342953d13104e243c20cbc1970b3216548e64197a20e16448844193832607dc0cb52a5826a11f2191c39b06454a8e01c83cd010a4a863dd884ea3f70e5c8fd529f80720f3294ec3c500e203d41f24269848201dc1638268a53702ac2085299834e068c208529791de206a94ac89f0fbf23943ef5293845a4a460af8194a4e71ad4939528fa49a21da946c7070e0a161206cc6050ca9035606a801501b14a2e1208268a51302ac209520d84824832943c6090826103c013870d0b094a162cf86e50be14a0e0f58100a503066c274527f8c76095c15e527d8156105293dc59d0c0218aa93cc547044247ec2ac8847114b229c45252778b4649d60289220a4e70e6c12b863b057a07bc1925271809e00c4017526f82ba08b41ae8194a4db190c3ba52518ace4944312526b869a0d1c66e424f8b1e093a934c5bd00ca0f72933c08724cb1fcc3ddc8df0f75498e11b87f1049d498615a925f81f20b62379c07707f11bbe379875b0ddd49763c78746a4b708dc127525991861fd292bc27f0499495638e842b0c49494e924884ca4a3230446e88aaa43708dc01e921aa48b17d43115231808e48c2128c23704a148f62fb82a90c4548e61118190a467033c0e181cd041948c608880d2a4570f34312922590a2230e46b88c2a447195c16c410d83a60434067521b85560942848c6cb02d20ce2431c86311ba2132843c86311ba1fc2836c18502fe0832835c59904a11fde3658169097d1f5e3fb88c70fad1f0e43188dd0f85216636d86e10ee9215e301858500520a82413c7090a01203605480ce900b08fc1218f768ffb0f1c3fe47ff8b8a0ca4039826a8ffb183405a84128f670c5c3d4c3092141094e18b82fd212102062c286550d1a1dd203fc0a9057e0a7a018c127024a0832003c0f901c6020400382530f5201fc1e1803101b20f3c01b80350b4e076483a47a984a6201403fc031047e48cc0188039047e00d490d807f21551e9692287fc84a700e401b80330062094c9158ff1244e0f9c7ff8ff30b161b442db87b32479094e91c823f007200cc018903d00ff16a4129400781c2020403f80e301f2209c3ff9087100a486c2c48037006a00c406980a90156419483683e720d616dc91e885710b21e943d488b7101a21942f092410c36001a8b2c5550ca6111a843c7ff006e00d4843921b07e241ca843c7ff100b00e401b8035243641a23ffd22324721ffa003c007000648c23ffd21b047e00e401a807b00620364069801d015202ac84390a322ca1ffc83e880504a615a4135480583be429c20f8b35044605741ac818c8fff162400380030b7200143fe87ff0f4a1ea445b880d10ca1784920861b08111ede3db880490bf226c42f521b8062076406c48278102038c01c8037006600c44138ff10786486c9128ffea43748ac2c48037006600e490d8ff0a49f1d5c33288ed249b23bc464524b91ba218a924c7a510ad001600280010b720972923c857248b237445b487391a221ca405c8dd10151ece42f85e30f6622f2921d23510c9486e90d87a50da2490a90dc037006600e47f88857247a486a921c8b70bc616dc90d5241800a000c2fb828ea47f057c10651658bee17d48b2523d800e000491dc5b707b5209e4139239806248de2d7922091731ea445c4827806a00cc01c83151fbd1ebe3d78826a46b1ea442c52338b5e094a918c5f50811221643388d7110948be2d19220a45b0f0c1e7522b807200dc0198ff107e23fea914c8df0ffd489e1e192258b560f3a911c039006a00c4911486b8f6621aa911d2210b4616bc18a90a8a44308fc129521f91ba1ff290ecfd706163fba90dc3e71fe548662dc85e2a42f041490ac8a30fa323443e84631844a03340f0416782c6059c017462d8c6215ac316521382ca0584017521182b60564017520f81c2040a906c07704d5482e1cb83aea41302f407d42c984820b2414d4ba189a613442628ba0a33348248c8841d2331482621084272319481e5c88d39099a34c2902c22302ba0652901c1a3034e10528ced203233a10a48c65203884610748ca424d846e0932900c481092642e28ffd1fd23fe00cc01b8fd6a3ff47f47b1803d1e9147f601a803b00823d2a8fdc2210759) (ReplayFast.packedGroup 6 0x4d3e0de8105269b1f443f0534ba5721c929a4c8c711654d1e1038194a68b1c949a1c8c7113d4d0699c921502054cfe9058847267b22942ac533390a61fb2996c083017a041290bc21f0182485c2ac530980ce01a410653058f621fb297ec59d0be14a0e94181bca5e3485c99c48b183e622c296ec0e30c7202fc30b877b04224b3e0808663258b1f5446a52bf83d606f295bc047019e4ad600e8098a563167498752ad87c21302955c6fb11a14a8e0718102a53f233c331483b907622a2943c7230b221c92931c59724c548ce0279232916b08ec45a522b877648aa940c241266549e612092f0a4e70eec951526d878e4ab292ac34924e548ee120932ca41f141c967520984824c12835d13f26112dae2a492fc965f1dec95b48578486215a47bc59124a923d61cb927891e7084490440e78aa2039a478c42325891c1e383926c91df0e7496e48e5965e2daa471c241257d237e1cb92b491bb0aac95848d987764a7a46bc5fb255523462a49280914f0ef491d489b808241aa127c237049d0436023810c912f0f1c9434253862a094a03fc24300fd0aee1ce82ba852308ec148429384760a4a147c23b051d10361df840c9097087490745598a8e15621ebc3bd07ad0f761de83dc864b0e6c192425f8472097a12ec23904b90af61ce82bc88130efc20442ef847a0bba175c23d05d50eb61cb83ac87570e5c1d543a9872e0ea21e6c3bb07990f661de83d887b70ef41ed43df877a0f7a236c3c108d913962a484e489d31524274443b8a9a10ea271c54909c51f9e42587e69093212c424483b909620ea411c84b1045206642588188fab212c3ea41f3914e07ca3f1c8a70fc521d6453887490fb229c43e483d914e225a3e9c8a70fa5004641e80108ff720f43fd47c9907a1f223e0c83d0f8120a641e88288f63226c3d847c791361f1a467c8d1119d21ee468887a903f234440f481591a22052446c8d91119231e47288e2912b239444a487191ca21c241bc8e5106d204e4728812915f23bc45747b591de1ed2444c8ef111121de4778876906b23bc41a482b91de20aa448c8c7112120ce463883290cf235c43347c591ae1f12418c8df10611fbe46e87ee8f4723743d1488191ba22023abc8f30ead23b647b8756916723c43ab48b191ea1d5a457c8ed0ead159e4588566915b22bc2b348ab915a159a3f7c8ab0acd1fb6459856683e71fb40f947eb8fd607ca3f3c7ef03e51ed63f381f280231ed400847b18f6200423d6c7ad00211eae3d580108f4f1e9c00847a38f46004299dc05724590dbe1cc836e86e30e641b844e78a92139a258c54b096110e62a68438887b153421e4407877e101a205c3bf081510161df8404a403126c900532f84864cba413c551104d33862a78ce0a5d7090497543cf87860f3a963c553258d4bee12192faa5eb0f2497a5339843e4aca8fdc78b23f54a661e39298a5370f1c94d52a58d324a9293ec3c724f9486e2ca921aa5130f1c9445269877a49a2165c3a50595111e2aa84468537090c14d429f84860a7a14ec243053913f62a884fc882f0f1c20b4411878e1042207c3c7081d0cde1d1833686770e8c19d433d87460cf223ac3c908e90dfe1d0837e84d7090413542678482099a136c24104d90a8612182a0859302b4164447d879211f223bc3c908ed099612082648987154c26144c18aa6130225fc553097d0cd61d1833486730e8c19c42f7848a0bda151c24305450f961e283e488270f1c2094415878e105223dc3c908f512ee2a984ba897b154c25e455f8a9e157a282c5510a0914062a8850089ff154427f45038aa2140a901c3c724054c9e1e29326a6430d8499053378b5249d2974c3c925d14b6e12192da8fef154c3fb5091874642423ffc2410ffd4cd602b92268fbb23643ee5333a41a09ac2e283f8a6630b5422c82d684d3173c13447e98fd207ca8a7d07d2106126c8a2480991b22022416c8d9105941fe83f914ea65f0b04056829ea65b01bc992928aa65717342e286eaa65308bc0ca46f380d61bca993c0770b9e0f92992c0f101da00ba991c01b0ade4882990c3a30d82057419c513f8906127424c90a488f30f2423c507d893a126483e507fa64241fc252913ea6431244246907ca63f057c983531d847e012c975856924414c6e11f85c5245e004c135531984264c5e0cc81ba81cf06bc073820ca62b085445481bb0fcb212c3f2531389a2131c688531189a2131c6344b9d89aa13442638b9c98671914321858496c30e8c0ae8334965f2d846198b33068a2cba619c351069630ca5b0c35306920d3c5b0530f8b8a17c2986c06b00920262985c5a9244119ae163866b05ad413e20d8429209d01662d78058a61342b424291c098771d6c3b1874688f31a6423c4b6b98762daa983c5530d8e0f8c26053058aa6483497586c70981453e841914f091e4512981ce1f1e56123c7744479826a11e2980d2ff182214745fe52ff8a4214ac69c52fd8336118427252fb878e18342c252f98a9e08bc3c8855e879f014c1e752f7809601ac04c4ce1845e157a45ac5f7013a159c14788b5102320f44084c3b99c20d341a18c3a99c3313c1a38ce096d72dac59f834117054bd6095847aa5e7006c0118098a5e34b9c97552ef80920534976c01f01314bae035826aa5d315442a98474a5cf17342e4877485db08f417652e58792)) (q (ReplayFast.packedGroup 6 0xf9c2604e5589d649f21fad4c707ea53226c0c0a30bf6102a1fad3d1296638840208e550ff21efc3b0876f0936121472f8e6d0b561a3c18687431cb61abc37883f51b0209ec73253d1861a4f42a66c09f01914f460ba8e5a9cab3714a598e21008209442cd858f1cbe0fc473c4dc5a96638841d0839f27a2395415382a51cfa37143a281df0729532e338862ca993125c73954c7893a3a02a5dc4290799529e2d583cea7a352cc71094bb27a2529aa62c68f0d5d530e09a869905ed53063008626a97f044406854afa95e031aa5ec5ad244152ee1d083a5295952e614e829b296f15ac00a9220a9670c546f983171d021294a5954b5994e0d0c64a54b380b2397a9e8c3a1074a4f42a58c09d019152be3e287f49ccb022403083e71cc952b6054829aa95716dc03083dca95316dc96c54a79cfa0aac6e254a582320b52a51c67705ad500e07c9402a9431a3c97a549f87460e94a4ec06b04c9526e31d8662a9330e6437e88aea92f1e249d6c21d2759525642488eca3bb4efc1264697879228c451a8a37147611841fe851123b91a4e34b8692a9271bf43925491817e08440de548f845e057c2af948d8eb61302a13c5d3284e0fe2a45c0e527d552260af818ea90f00dc13d8599290b0224932925aa9071e5c37654818f2e51ea479c8f326ef4ddc1d6436f83321bf41b7547f8d920cf2a3ec77d0a1a1562a3dc2290abd51e610f9404a8ef1ae40ab8324a8eb149c0de54738a5e4e9a5bbcbb7274e2dda5f2cc1706922f926afc4d7099a357aa38d213005e0bcc19c546f8c72198a938c0a9048649c2a36cfad02e6427aa34d4692552333aa32c6fd042a149ca32546b8696054c35a8324a8d34aa46b5861d1a6d519ea3391a90daa47e2a33c6d10dae46b29afc5dd26bd519630c9344a8c71864394546182d2130aa2fc50d1655517637d9344a36b40e447891b50852479aa2dc4d7240d04ce099812f0419516630d861719b1515e5ab861716a5515630d8bb4a8a7514c2918527163d514e5c98525165551469d9815d05fe0642672c15302aa3392a27c77f0df6145c9e653a38f0e186437d850d0e494dce14493a286e308841448703033e4dcc1b8883710815056a0a83cca7ab08849b9529f8a5e185c3bd821527aa4a7c9a2544d84221dec05f8150a50708443e987e32505512e05f821128934f54a23d21502011eb63c3821f0f594fee9fd8100a88b011c06754438c160a82a20c21527a950fe37d8724a87b50840dd543b8c2e4e9aa1cd439182214bc69c54398a4e148c5fe53438a3e4d0aa1bc87b114550d60b484c0a6874b249a19338a867057c26054318a3e4dfa9a2c77d268950be1e483c709fd50b63bd82110c3202f4967542b8fce21faa14c1570d7222c2a13c07b020550969ab810299fb1bf437d8cfca8474e940de54218fc620e29d3c1990dfa4e9c0de537f8c324dfa94fc8a30e9e4a7aa0fd3a50e4550760cd84e6a83706741b75419818e1f2442a54178f62203aa0ac5e3282722e44275411a6120262a07c15d03214f769ee843aa81b20f4274540ba6ee47eaa04c2170106040aa03d20b037a1f8c423540581c60402a01c65705b91eb631c80e3259d054630b93de829f05440a782ed0f5e1eb2a00c1a1034600ba9ffc68f25c94ff6106832f05954fee3e887eaa7f3225443c53f787a210f29fac6250f9223129f9c77f27914fc63bf93aca7df1b0c3ba53ed87fa4fae320843a8d271a4c3ba53e98c820aea9f3c5e327cb22e43f953e38f464f863f88250a7bf038431d92cea7bb4d5c08053db842218fc9ea53d981c204029ebc76b05954f56293877d0ab14f4e0cc86fd06e14f46301829ca47f154c91f53cf8efe4f3690587252797231c42053c9843a03049d653c7828e050c01753c585120dc29e1c221267d4eae3c493aaa78307ac9d653bf8ff621529ded2970f954eee38183fd09d14ee6909833aa76f039421e53b58a4e4a1a9b8c7150a094a1e10a80bd26724dc445181eb0fa2040235bc5430a0518fe37e81990732149c3be82150a8e227444f88350fbe231c1b8836f037606f43928723250e02742fb867f023e02fc31188c1101620943f7828f05da1adc31f88aea767057419c536f8c724dba9d8c0e127594ebe02780d0a75b482c9bb8100a7574e049d4d3670cc54e2630b877b0a5e066c37d83fd0e4a4e2427453a78e4a4e963f288eaa747067c3818370a74306f49cfd34d02014e760fc8207031d4e6e0ae833aa73317149cbc06b25154d169a28558a72b4ddc90553938efe482a95fc7d30fc64afa07dd34d01f54afe95f80faa723069c281538f8c7210ea9c6c19b0a364e2e37d84e8a71320f44745371842a4dc29bfc77b26fe4ce2597c6fd165e18ec144936391924a5c41a936305754e1e0d887150a054e160cd9383827e06ea333c76b09811986333874b0cc14e06109937aa6ff227c45188c7119e4de29bec45705bd4dee3c4920aa6f31c943a78662a6ef1f4c423537584421e2c905884110260ab4157842b267d4dce3c5920aa6e34ce494a81bca67f1e2c99f536f81c610ea9b6c8cf0cc94dae0cc81bca6d306f494a8558a6cf212446a53658f4621323edc7df0fb54d8e0f58370a6c3066c37d846109cd4d7e31c8664a6bb15649adc8a511a54d663ea8898a6af21dc3e553558c820af29a9c5c525d54d4608192c50cc9) (q (ReplayFast.packedGroup 6 0x504ea0985e0a9b7163436b82770bc5536609992e2a9af019412e54d5854a3e8aa69c37325b5500e3a29402a8c31c2427e54038c0618ba9f8c60325bf0e2415052638c0618aa92cc60108253cfe2b9928a9e77183420a4f31857e4a2a791c09f0846031a788c5390a863bee0d385048813027c2fa84089dd716dc76fc06107b53b362fb82a925a93abe2db85e28813108c2044ead8d965182753c4eb25e93a8601280d284b308e412c825b26093a3e10994069d0f045c06a4e818b3601141284e7382e60222736c5a50c0218ba72fc7850759392e21f80ab09d61042724c56b1c8715ec3574e3d843a4fc271bd21f04b938c62fb86229c5700740694e29802e00940684e258c2e4b3a6f9c017004a377e08b80d09b8b0aac1264dbfa4b2188a6d6c08725be17826d0c5af24e9366e2db85e09b2b1a3c9714d8582f6521a1face4324b509b61fa8e5f07ea36141364d8f90be1fb26c4c34b06a2322a6c2c3a3074a534c1d183a504ca004c9104d7b853a371414d426d9d0209b46bd858f0b1a38aa6bdcedf0b363922136ce8107ea09b41d2839f114f19d416b47698cae178234ec6012511184e2d2873f0d5d1796022861324b50b9e0308088854701040b8827b290909b673983a5073e09b47668edf1c5616dca4f8d8f00c209fc01b925b0ff21fcc3df940284db229c739869d0cfe36b41518e311df609b413f85e484db39cc77d876904da36542fb94d91d1d0a8e6d682a31c960b9c6cd46138fe622e4a5442e7808a16dc33f823d0776018413f94db29c249243f783cd07b6127c246843707fe3cc47918f1109d637ca151cdad0b6e19fc11e83bb07420e8c1d28613293e35ec030803904ca099c00e8573054638942fb82e70fda38dc42f8da10825184e33f83a107460e94309827f04ca099ca4f826d003a15cc2fb82a31b091a766c4869d1d5936266c4869d87420e8c1d28e2904c9184e02282370b6e0eec92d92630ff21fcc42988b9079a52a42f0869d0c261fba453c3a107460e944538dbf1b12377c714c01f05ee15d41334ddf87460e941324dd180c205c40444d899ce60e8c1d28ea11d4e38a475782651ba215cc02283a1074a007403582a31b123a1c13f94df054e09326e8c3a3074a099a6dfcf3f06023ab2453c8a71dbe36b67248f3b293e36b46d38ddf085223646d8c8550ff6486a6d3c3a5073e045c16a4da1886e0f6a66dc09d018d229e66d8dbf114e527c6c748a7914e366ea4f8db0914f1da46ca94d9114e17dc6e848a78ed236541368689114d3656a4f8d9a914f01141d183a504ca099ca4f88a7003a15cc6d09249082a213427583cd084a369a136c769077609b411e88ab246a229e73983a3074a0994133949f00ba00742b98d951b36104c21b88a68ed30fec3b48e6c84db39cc1d183a50b6616dc136806b1b291da63b483a10ee60e8c1d28e3d0ae6183c136801d053539b620d804504a2390e3fc8853079938f61d083a5054e0a746e8d49f1b0936fe66d949f1af5336e11e8e7307420e8c1d28dd104fe09941338e2b1c62392c02e801d0ae615d42d983bb00720a8c71285f705ce38dc2098437114e492491a884d115623643448dbf1c790b9e2fb83bb047a0e841d1841b01460f3442687ef0f460ba41738cda9ba339cc7218ecd1c623bec2f2c0450bca3bac20d94d7079917960228e73074a0e7ca6c8e8f054e09343fc87f30f7e214c45c88d9085237442f286571cd917961d183a50bc217942d9826d00ba13540444e43a9ba38ac72594d51c8638daa6ac0390b6e018420d83cd109a215442792490f825352721c0390b6e01841de823d29b238942fb94e3117a1fb42f1867b0d1238f46df83cd109a215492487c107ba133c0444dbf87460e9421284291c8636fc27580ab08f6105400f857304d9538e01c85b700c2217c3df83dd09920222a6fc0390ff2214c46c84290836537aa70c0370b6e01841d2839f10aa213c3e094039172021ca0185e0a9bf16dc03087f10ff21fcc92487bf1172229c04480870bc2085c071865927b9537601b85b700c2093c3fc87f30f7e22e404484d50bc5536e01b87f1049d53661d083a50c1a02d415154d790aa1fec12754d591720f7404484cf0bc53a061fa83a3074a3a04a69c56904cd534601b824ea99f4f942f054c78bee1fbaa2dd4c71a5a516c5c454c9802e48b2a63c4a7240e132c2678b8c9d033a041fa53e78b1e4f9c12754b3a4ca02229e8d26504994b862c586d125c13a061d183a5245a004c1324e7d8f621fe2739c3a3074a173c03b826c9cbf0e8c1d2924c9cb717bc3744df387460e9420784111b8b15cc00e826c87eb0fd46f98e5b1cbe4cd47408dc5092a39ca73cc01d01a139b608b82da9cb7371473983f51be6127c72d4dc587ea37cc6e28e791cd2397c73e83f51be608243b784c10902126473693ff1d0149f60bd80889cfb37141f58e789cd3168499d4e65813e1fe43e380c89cb70c647404e21887e1ff26e2cdc51cda0fd46f984811cbe4cd42418e809b8b52cc710858f0ba637141fa8df30ec21dbc72d933b1cbe011412887f910a60f3424c8e8106261a3c37892f50d5e13ac39f8e69083639f21ebc5b707ad396e1fa8df3296638842c7856d25ca396c72f8dc52966388402282510ff2214c1fa8df30ada4bd42758e69079a106c73e85a509323a0272dc2090ede) (ReplayFast.packedGroup 6 0x385c15b8063057254146fc858929fe380c01f842908d10ae603180c51c260ae470f849f07a90ae603180c51c260ae41ead4ff1c050ae690c84871c1d018e15b8063018a385c15c83d51c8e1514a7f8e2e8a8b37b42438e4087ab541471385f705521624a7f8e2f007e10a434242b99c2e0adc2c480c52a0a15442aa94ff07aa37b42b282b91d1a54b476c823b055217dc1e088ab116a48d415a8411081e00742b986e71da212a4934928b1cc50ae60628ded2a0a0ae42408e928573385c15b8589007e10a406294ff07aa0f3442888c310aa1f24426880b07761594283875f0a8a1db42a8823b013a0aa42fb831b05723b34063922b2962188c3f786e907320db467e81990422196432d85b503761f9447645659bda1594340887b0cfa1a2418d87c490f7162401f84292a0a3a4c1548685a4561c64a8046819bda3b6433e94f91dd111a61e685f705520274214803f2a050f56a7f95051cae53fc70b8ded08d254dc70b94ff1bda11a4342858907aa1a0418d8f2b0d121f161818eb28d0b385c2dc85b706363c0a340c429007e0eec2fb82a9047622b492887c50a5a52c2234c469093e5492234c5f7055208ec2c48ed92a5a3b741e0842b0e3a19f492843d586363ce215cc5f7047616241dd83cd109a21443f788c30baa188a15bce1b00c60c547274063818a385ca9d80631c360ae415b8ded1e4d0ae62a985550b7216dc73f42b78572163c11b85510aaa0adc2f9840e85735414a9e87f11e5d0ade1e087ef0d1219f475883071e8d018e6c380c52a0a54eca9e8e171d1232bc2aa855307f635c4a998e0f056e37d49938e070bee027401e858f046e1514031827f1af20f5421483f31c05018e1e085f70b1e08dc12687f10fe6202c92487ef11720a3c34286810bc2196432d8757103e21ec15e948b00c60f6a15bc3c10bee027401e858f046e154c2a285510aaa09cc12687f10fe6202c3f788b9051e1a1434085e1056e0ae432d875710f64fac65d8469197132bea8380c488d736c41e643d58782154c2a88555195e32ac656846b07aa11a49824e899b0e0314a82953b2a7a00f470b858f0aa21554a838411081e00742b9856b0dce3a2490d85f70a9e15543fc87f50f8e230c66d95290c453a26214933b007a163c11b8ed12a5a3b641de8e890fe2371492b827d04e63ae2744c5f70fde1a2433e8ea5060e3ba26c3c0c52a0a54ec6fc95051d36385ca9e858f046e15442aa95070822103c749801d0be615cc1e086e71d2216dc6c387f10fde19f418c8e9e9caf3a5c74684871bda3a4a6c3c03d0b1e371413e8e89007a163c6e2925704e6361ca748e56aa7f01ac6f1553d85560a9474d553ba9ca0312a81c54f0aa2540a75ccd931d7253a4731550390aa21443e488c3019218940da950284bb16e402f827904b9495e2c79256aa73163c12655178092378a73fceff264e39fa062c0c52a2e153c2a881dd0a7554de18d8ee8aa6b180c1504e239c464c9c71a5531883a0f32062d517018a382a903c38d05bd03169038e03007e385c2c6841d079a214446188550f92027c2a785510aaa14ec29c94e3036a1c6470d80c50bea54a430f5207aa2a481c21194e31c35481e10581fd07e6063c70b875f0a9e154c3b68e1f0dd21b449035527861a37faa8bd5172a4e54c470955338aa615542dc85b71bea4c9c7035531892a387aa93d5172a4e37b423f84951e5550aea15843a849f09fc127552f8b1a09fc2f1552d8aa615542dc85b71cc64c9c768432780d60c9c15f8264aa5737b476c4f038aa6155474293271e0537662a985511bb1549ea8b9526aa5303e432b845caa4f37b478e84831e7154962468f1caa4739dc9938ef6aa2f0c64a8b5521860e3aaaa8fd24b109a0f32a8ec54f0aa214542908d32aa3700fc06487c910aa0f32a8cc6030c51545e90c8e1308fe383a797c58f007a0942790c5510aaa4a6a70bd5171e5e385c90c847f1e41545e70b95158a9e1544a89c7430a71544603285bd07b53d0e02985a72459385e7a19511093a385a3d5c7ab10ce1022a88cf431bda120c790550f855252c2a86c06d0dcd542e2a7855103be14eaa84c5a72675541e2a985510aaa104420780250af611f2a82c5510aaa02d43068416aa071c6429e55018a9e154429c54ff8aa21554208840f002a15ac91654fd8e961562a7dc5530aa2372aa2fc30d0e8d2e96a2f94fb174a149c5d554fb8a1e146c5d853e981ca4fa2a7cc54f0aa207743a1853ca9e70854a798558a9ef1e2431c821d26db4db41d654f58f0e4ce4a79d35b0cc953c602f9272a9df0ec416f54ed8f120eaa9b6d36d108953a603580490312378e08c80989bb304ac23e4dc39b86378a6e4c5530aa20474090811f1bb2372434c847c9bdb154c2a88deca4331a3c9744ded825611da6e5c3c92549370e90c8dc31b960c2c1868dbd094a37b26e1c27d0502370c6ba94e180964c2a90cd4e129d216341e68855109e1fec45c921929de372c18494eca9df1b4c6f6831729db496c6e154eb9baa4c9c6e354e9808a010c6e194e7862a36f2a70d4e529c2538c6ed54e58aa21554300840ea9c7153c2a887450a7148662c685530aaa52a46ea93272432371aa70c419084e375aa6fc7910a6e51ea9e0c52f2781501e04b82dea78302fc108877b2782501a9e6c77f0df64f32a2fcb2328be2c92a6ec7950de1)))) (q (q (ReplayFast.packedGroup 6 0x52ea790c50d28b917962c685e49e331deca314f03842a51d2779c35928a13b6610e93b09da3527c93c4ba1874a49b25cecb9d174138be10f8e2e9b7b143c6de4dc5807a3712766c04124b537c62d28df09d7b16e4a6d4eb981ca4fb2759c19f27753ac610f933e9d5314549b04b6b8a2a2daa746c59b1d193a161548e849d4b00dc92b4e9f8a56547274dc21327253a4e117929091af08ec46b489b846e226a748c04b245d3a3602283cc9d13163446c4e85813a17dc1474e7f89d61052738c6cb2869399e2df85c10ee9398e2e28f3086471ad4191443d8ab250dc21e41d5804a005c08a81d501a139760d385009cb307fc0fb81e09caf01c41064951893e129486040eb8aaa03ac106494f929e25442c24d598426087410c8aa497432e845d78ba10992356271ac64b0b0938be0709447267123d63c588f49c4f18643bd86629c47038c31c843c9c3708cc3cf855e9c1f02cc27984149c1702a41504e078f1a1ba26fdc50b267137e628b86fb287e513c47481e32819374631c94f49b8f0d9c0c84567890a127424d85671dd136f60cd8dbc9b87087ca3e4dbd842a06f26d8c21326d5369610980bd1b07038c9cf936a9ae311dc2b694c89acf49243f783ff1dd533f633f82ec995f0c347634b3986ba06422b3d2191db1137634482b68917180c6f844178ba6031418c83268807011c03587e4863f100c731831f1b8e105c2498e76882f174c2a785510a76076c062832688070c7c6e38053245a15b42d592e91d0a120c738431f8ba6018c062c49b018a486424584851db1031626e80410b1e08dc24580c5077a36642a985510aaa2ce47318ee909223b641e492a508ee4ba4752811d004a007c2ba867b0af6105c76a84031b264bac18f928b05da1ebc2b382bf0bf63a3259cc4dd0b1e08dc2458139018a0ef46cc85530aa2155425284a126063ce474283c9254a11dc9748eb3023a009400f85750cf615ec20b8f1916720bb418f826a8807163c11b83bd00c236f43f892490f461fbc2018eea96731ebc2b385f529c63d1a26ec48b09ba126c24e8ee889bb1374245921909363b6226ec48b091e124471783171dd1122e0628b390b5e15b497485ab0916542c1f984dc96730fcc06285530aa201641e784dd299211da26ec4dd090a369226ec13923fe13742428e4089bb163c13f817305ce1eec3f98dbc8917122c79c84911e39122e251848b1e55122642f87f8890f00d46e840c58ba6121c2448b39018912262a985551c45121e26e85d300c632bc193854f0aa615442aa8ded1ae2359c99384891da2121c67e8ef68913174c0318caf064e37b46b885550aa6359c99393351e061224a858ef69acf174c1938ded1ae2359c2418f029acf174c1938ded1ae2018c657854f0aa2529c73184871cee33f60ed853a967312742428db089bb13746b3817304fe04e40fe820b031e153c2a986859676131459c44dd87da0fcc768849b07da399c6fc8e351b06370c2b9875f0eda15442e98063064e37ec6578ded29f215943428d711dee33f43788eef09ba1b5c63a4df18e8218a26ecc1d9275d360e6e185771e06360c1f68dd89b07154c2a8867d0cfe35c49528d829bb337e471a82371cce3c0c2c58dc30aea15cc6cc85d31c0e37c40318327195e37643428d711dde0f043f785fb00fe3a42703c49d116e37ec2c58d990da2178a6fdc5d300c632bc1938e6704fa159467e4df99b8615a46fac04b2441370e6e18d830ba637d417f83268ed3153c2aa81110ed211726facdc31b0653ec2428d709b875434733806b04161db41708dc3067209aa6e1d50d1b8537c624e8f029b87370c1f9849b1da1370e73385d300c60c9c2b28cae9b07154c2aa8d829b7b09fc92d4db19e0648646b84d998b6e16e46d88f03243236646b884812a5936c62db85b90ba6120c24e8d871ae136662db85b90ba648646b8848500c6529c6574d879bda0c9a6c1cea9264e39626b8c5530aaa39c49938ef29acf154c2aa8d99264e360a67ec5530aaa3af49938e5c997309fca684caf8aa61554a7548b5a43e1ee2456c27304fe360a43dc0a9053d16d623485b48fcb043c04c47c58f822182373c32700c61b9c23493351b9d1b9e03184691b851a0602f94848b6b370c6e745658312043c986432780c636f41938e1b08d3153c2aa86750a890c9e0318dbd0aca03146f882370d020c9c70f84691c2e54cc2c783bf115622e40318dbd022e385c0628df10b1e54cc2a7855508ba1b4432b85de864f03146f880631b7a385c19385b50b1e15442aa80450dce1fe442983cd08364a6c70546e78b1e496c13e9526864f1a042c782372a6615a42b585ab0d0a380c90c8e0b07760114707841b079a213442a880b0fde1fec34486e724b60c9c6fd46e78b1e08dc15388d7049a495c15a82731af24e5c6fa46858aa2155405584168d0317d42fb8e0b2a0a37e22dac3cf1c0515967908e0a864f37e413e827304fe37fc6fa83271af1151608b845c88d3154c2a8867d0cfe383c6e58dfa818b11a4a8580c488d3018ca7343d5843e4bc215bc23b0b12531a062c3151c26031470d82b71c3e1c743b3875f0e8e0f5428483091c3e385c3af876d0aa237fc37586d31acd0f561848e1f1c2e1d7c2a7876d1bfe1bac3698d6c8573045c40642b780c636f402894bc818b018c18a93371b79018e06294e5018a) (ReplayFast.packedGroup 6 0x44e4867827921f144e613f8271227157fe2c785950b364722afec5c9251557ee2e482c7251557e61398f8cabdb16e4ad5c27327cd4a963b98771003e01d4ad54fc9ab9e454cae295ec9f7709e49524fb39f66129424791a09f67465c248918e9edb44ec15391269ed73ecc7b58f6d091a3dca7d9cfb3094a123c7e44fb39f7612447d955f7891e4462ae7c2712b9d57d60279592abe73e841398f8aabe3440483484912211573613895ccabdf0c4c0c755ed84fe499a61ccc3918f926ce4d684d1136557ae65288f5199d57a618495e7862a064aaf2c36b05f2551aaf1c6a91c0d578616395df871e0b5aaeed5dd04f209fc86555dda1d209c489555db9e9e0a9c7a555d9854e4002aebc58f22f30a948bc55d59ffa163c82f54d59ebe53547c355d3a1d6573c89655d19ffa4034ae7c05f24cd573602f95c8ab971d743b595b0ab931654933c03724ce496aae3d211032947ce8f991cd090646fa8f9c481093247ca803c06100be401aae2c06100be451aacfc6992b3d570e2ca925aab831d0c18e53f58bee0aa404e93f5018d065e2c98196ab7f3e641538f7aab6b456415390f0ab130d1447a4cffaab6531caa893c3108e21143f188cf19fd55fe35685b09b6336c4ac4545f8eca1d74abf4d899b122d2280ec7650eba517a127c0c30c363d7c80e8ffd20aa4134822905f1fca018411d824f078204840518e7ca76336249d88b54aa7b46a415590f8a8eb56fc69c4cffa8ea54f469c80c319fd51d6a3a95bf0c66186cad9558b996a135c5a554c7a98e1354ada5589ab165622adfc4d5171956f62698b1eab77342c68f861b194d55466d895510f0a482aadcc41d2b6f166c8ee55b589a22dfaa9ed53d165156ce3c48662a6b74d6c33055b18d521bb2ad7c7890cbe56b69b3937aab5706cc10655519b624f549bd8d68a6d30f141e183f89b63562c10c821316491c9637e81992aa21c9241dd44110764f4a67fcc111b6233fa8dac5230ab111063ae855f0a62110205bc1ff040e02dc90844418c0a11042075039843e4da2478d039236a23c4215842723714da605f852526d1097e032825ea70714b49c155a98c2e524aad3c533272156663c29598ab4b08641078abcab47231c38f40fd81fa1562ad0c1d30469567e09a847aab3b14c43a3443d8efa10f2acdc77b28754f469e88088ab331de468e5597a35240b42149192ab2b1e241d6559382560532a7ad4f52b2a564c5d6559589ae133c6ab559389962e7aac8c5c707c9563e20e90aaab1b185c9a2558b8442085410d8b1c846308c42af55878ad2561aac4cb7f041e2fb2222c4450b8e0fe2ac3c56b0ca955961099564ab0b029c052820cab07181c14f558181620832ab9d2112ae600baabfc3170e8d4a5610a9294aafb0bf41bf557b804a0532abcc243048a28e4a588a1aaaef181c14e557584260eb2ab9c145031955761ac955c990b03846425571a93220faab7c339066e0594945555baab62d542698cd0aadb17f43144ea98482091419b48b38a963aa437d8895116555ae2df85f0a87b14b41b7819928794c6642387e3263155a62fe862aaacf00dc9338ea49c6b193c71a50bda17a120485555658a561e0434f86170e524f2c1d65563809e0532a5ac3c9078a12ea6c4cd892969558612283c90d32161249dc93912761612aafc15d06c249faaaec2f52765139e381819f09cd556e26a84d116a155661c08c1caaaf1a7c3915555842a2af2a99c4c12a6612ea759ceb327f23ae2aa9c6fb03361c8caa8d3a50375549e3bc869f2a4d553e09f81beaa9b14d49c847db8fb605f2aa5c7d3107155261789090aa8f05a419e55458eba1dac3745315a62a1562aa1c35f0dd5550610d821715a154f62698c10aa770184a5587c5010d54de1c082f706395036a0694d681d70894075553382c611eaa98c21526d554b628184fd03564b8aa94c5b727cd549e2948728aa4b46748179027083640a238dc71b115d54767e88fc108463d72a86c1690675540e022925a9c6f38dc3f85215806e00f47af51dd808a477207ed21501f9535e2de94d6a86f50dca1a5423a3d2417c20e91c891bf084c46f51dda3ba3a320f1c19b284650fa0e0c373063906fe0df81e303814a562939441252a0702a80c001079953d66b48bb3099a357261ccc4d068a30e2a75c3531701539e039826aa82b029ca0a54e3a20e3ff420e9110a9b72cf42698c76a9a318646864d2f9a7a132c69754c9a8ea2ecc2698d68a98f2e0c2698d1aa96306c41bf549f80ee4a2a9f6c07327d9521630c861b18bd51f699f947b01a94a8602f92a08f4b16e412e87a50bc151d626a84d11759518e30d80c307fa4132a2ed0a912a2431aa28c5e10f4a097a73cc0131cf1513e5a884cb169d50de26b84cf198950d65aa8cd1099a3322a0ac1c9019d504e20d88d8a81b200c42f9268a7db0ca413553eb884610ea9ddc82d28ed4ec61a28b44a73f0de4150536186960d4c60d46ff8dfe102a99fc1df01a94cb6099847ca54300e404392a111b14c364298e88a6074c0c87f84231fe14c0e214841b1fe94bc605480d2a3db47348f6841d20c54a9601c805f04ba22d645a8086a4f330a462d861d18fd49b62209288a4af504c1e641a1803a0a7a09bc1a1026d37e63bf8df8a4a31634a0a48f3843a23ca915c21126593d1e2c9922a9e6300fca984f2f807e)) (q (ReplayFast.packedGroup 6 0x9f486b5109a26e468c13990f6a1c30d345c8507d898a134c5a75013a0260aac15490e0a027404c1538ff0a0f32a042308a8ca0d71814207501da24245e482f4fd9830608327dec3e11ce13ede835913f0936120485f4fab80d657f2042c11901090fd62cd804507e93e867d095f720ed3e8624684a520dd021633680848d4b1a9444d4f97869e2eba7c7c24f29b13e1610993669e8f4a941a0834f19dd1dce3b995cf04fe09c48a845c98b92099a689c4cd1a2539f65bc84cd1a0533fe2628b9e98d31e1c9ae866293671324634480f8bea17dc8ad46a5a1be0aa47f7424fabb6031cb0e95dc81cf163c0309266810b045c38c876b010a0e3c7c2824f00b20bf4af08f97066e039cae58fa30d4a203c4d289b30552336c2148fb704ee3e3a66dcc9f068232324d9cfa104ee3e2a4d2cf5d04ee3d32407c28104ea44ac80591410bee00cc1548f468d5b2cd462283431869039e042838f05ae0ad47cb95e101ce093ca2f850700b23e1408b871901f2115cae58e7d1f461ab47a88f991f4e17dc154803f1e8d1ab63568033134a3a14154880f0f8e336c214959704f244c24d2d12704f2457a356d00304f240b2127cf85010a0e3c07381170e3203e43b584572b96578416b8f97056a093c3528f9507e255ac2c386ad134a3f644d8cf8909323df24d2c27504f64a9c8658fe90072586a352cfab0d4a4e6c4b0861b132f307c61583451835258662e8c45068a30d2352d0070c365812127c2b52b96093c7ca83f107d655ac2c386ad0d4a05b47de92a72c1649cc21490032b9a3fba352c75d0eca1d1c2838389072633fa127c7650eba39f4283874707261ab435283192ad626cc8ff92d707920f1c1e289a5132e26c41278960a00f307c596835118553f661378f8b11ba3d327decf7b1ea223747cc4f8581ce3e14042838f05fa0b5c15a876b2bc20cdc02c80f92b963e8c7de95e911c93f26140827522a53ef67d6913b232a3eec8d44fa38b4655aa7c2c38f1f0a3e5e16182d69f0b02141c780e70c6657847c288b5183e30a41c993ab177122d67cb90fb116a3e1a7cbcfa3116a09bc7cb4fa39f5a09c489d4f85810a0e3c08b80e705ae194415a95e101f2535444d88b51f0a3ff486d803300be021c3dc921f2aa2535c1f5910a9f0b226c45a8f8507e20facae591290d5a17c27c2d12f07ce3f2245ac27b04ea436a44dd0fb205e0a948b04085abaa22d444d80e706120cfc08b871901f202142df928507e20fac0cb838f061647fc7c295e105ae0ad47d1921d2b0e4fd42148fa5a21212748344fa3a3fe09443f887f91016214c7d195b31d0a3cbc7cd4fa384e241e48038fd902e657927c2c1172bb65784b0b40c785565762042c11701ce0c2445a889b08ae4074283833f0ed6578c7d180852bc20e3caf582d7056a58847c285dd2b7623d46684085871e0c2444d88b51f461dacaf1811708ae03e4af095dd05ae0ad4063961f07ce583c86980331d0a203c3df808502da0dac73894369f47045c07c95db2bc2583245ac89b08ae22d273ece7d2c2922d6073833f203a141c45a838f1cfb582430d8c4d11ea31da45ac38f2c29226eaea88b501ce0c2408b96030b7e4a141f883eb05f20c2c8ff95e120fa3e8c7b88fd51f7a3e1c7d28f971ebe535411d809d1136047c1de80651cf941f6ae9827120fa455a45ac8b52bab0b0cb0c48b581ce0c2422b901d0a0e0cfc08b80f92bc222d42df928507e20fac1c7830b2c2a535489495d3a0ea574624e9124916b045c073833f203a141c18495e12bbe115c07c82b5059a5854a6a912f07ce57147e48ffd2aa200cc45a4fc99f92575caea512fa25e57fcae882a52ba55886b0888dd2be5031eaee960d2c3e583c019809d1d0a203c3e380c70852441413c90d0ac3f09c413f88dd20155836aee960d2c3b0aa4b074f4788523d1ab0dc42927e958661c49576ac07039caf094d8a25f448486d8fbb220d41e613888dd20f2127489755dbac06576ab0bd61705520aac832849d21d9585eaec921da43a12747ff55d984e25762b0acc1f11ea309ab04cc4511ea3162b01c2a905563ddaad9cf61093a3d22ac3d60921c15546890825d21b55366a6c9153224209c47e854d9a9b23e1c1398f96a9b309fcb0150b9a1724dea9b3d0b907514a9668d834919bd49666258c37068a31e27d5cc7d189a30e41a8939b1679039e22695692b0e578408d85a70b3a0fe43b586ad1c0e0b34074856f0ada115c30883890e8a0e4c0738fab252249fc03a84449f570e4c92c40e787f21dac7d5844529b2007403a80e72549496631994c9298e554485cd3672b653e4e242849723dd3e0e24e8495090642e23b9cf931f0609cc7e540e78ee61d9427e80e724b153663b9877129b145ae7fd8271201544a6894859b0b3245ac152903eac27169cab456119e9a09cc7ae560f9ff609e47f455cfa23609e486b5129a4ce573c8038061054a44a2b06d5dd0496573c13f82a52015582e02f80612265582687684a520c9581e62a84cd1669581659a8c5d06a2311286ad10f04f24352b01d0db04f24482869c05f00c2434ab00d0932142123484c55f9869e0d2464553bf9d024efc74655e5806e02149328250a273163c8fc4fab86165224af24f95a1b23e547c28f7504ee3dea7cacfab04fa09bc7ca4fababf23eaa86cd139050209d413d90d8a273) (q (ReplayFast.packedGroup 6 0x9c44618e770ce23cd471886231d2e17cc03f47a78aa2155494d8f0b0cde106c79a47698cfa195c2468dab0b360c7c70b80c51b32533c752467d823a153c2aa8544891b166c022811d063e0fdc70b80c51b3209343f988b90ed1047608e8dab02420fcc76e412182423ce490c84811e390486252848d2caa384a08ecddb007a0c7c11b85530aa232bc3d38f390b3219f40908f0b2a0a3a5c04e8e6d049a1fc47638edd07761e8c246811d08ee3c72763c31f007a09343f882370aa2155420795070be63c741e087ef07e2366470b4e6d818a39b4740c3f11db939b6a828e97013a166401e831f1cda3a0421494e51e693a06a0c88d89cdb1554062854f01f219dc22e41218f4e3ce42cc8ddb063e048406283f11dba107446c88550ff63a02090c09f077e32bc01e831f046e093476387f11dba1e8c0908e6c8f4f32bc3d34ec7863e56e2657c5530aaa017c03095228f4f376c01e8237195e3b1c78583bf013e107476e93351c2604841f883e70f4e05cc0628ef70f760b9a763d4e51e6a10a4a7f8edc9d5712a4a554caf9bb63aac78595051d2e02746578edd24323c741e08ec70242048ca908e129d57376c1df809f195e3b7476381211d553b1e01e831f046e1ec43fc8ea52ca53aae6ed8e6d87e2018a657c31f0b363b1c8ee431f846e53ec6578edd077601142cd965b1b560c7c7858eab2cba376cb2b8063013e107409088d91cda4d92b2ec31f1e1632bc76e84691e6a106c1fa965b1b5653ec763c27104f6105c73b8ec70b8a19dc9424e6d80ba017c20b8e631ced0c7ea7d95051d2e0a9c18f8e6d1e69596eb2d83ed1ded596e75594fb07ee105c70b82731b3232bc76e859b2cb63a34426884f243e22e4a6b85e1056a195c08c82d8acb75414785841d1bb659660549230acaf53ec2cf82ab054a3cd474b87410cde5462657d4fb07e2385c1f993350b1e0f9c7098ef71b5601841518caea9f753ec755ce97054e0a94755565387e2385aa7dcf39093a594c70b94fb0b3a180c338862aacab37b478e54fb9c263cd415594faaca7384c2e9806329f7376c05481d9022e4eba755cddb08d23cd22b2c59d0ce218a218fc2a70e823cd2090c121023e3aaa062ce1704fa09fc1398ec71b560c7c0628e1300c615946ed467d8cfe19f4755ceab29f63c72b01c77f0c32580c9d453e58b1e09fc75293e51d5d38de71b824ca83b1454a0e56518d7e12eab27c3a50ca21dd2b26c319061a06429c1c301212107b62a68547180a1a6c3a881ed03d21d34b2693830d523542b26c54d0a8e13546a741ab835e06aab25c15f0446063a475c8eb0e41397e39193cb1cbd5926346868f1cb923ae475884924153c96792848f1dc5507e35f92aca70714b4a0f9382ac8f167c3575645893a38520d5c1ab005d590e24c849509063b6c2758ed6ac830d9c0c9563f8f1a0d9c37655d9abb21612b1ec7090a094dc60d893708e1b1c343888584ac770e3c16a5639803200ac0a6557b802a55eab1bc6171dc558d615f9178800715342a48002ac671fec449551f893a35da2fdc03f2a3e5882051c54d0a92028c2fd840cac6315342a4854b0a8e35541f08d46ac5f15cc315562d8f2a58ae35f86e8ac53007c0a6440791ae0ad416c400390b64924433884d080e000c1e656218a9a1524b105627a4920f62b12c54d0a9217d420243d78a9a152c1eb562384fa3b32b10c09f080d587e095802eac3b4924a55429180c20f62050c80b01420a440ce87a2811f023c93f440b8bea102ab0dc6390a421972a27c79719c10396072944eac330e8c36087749e7702d479d4ea1802e3a82b0bc019004e034aa48c6c70981510e1bd9442a84315b436646c383324f4ca1094908d231a54348877489871b0c3ba8695098541c624f84a520e158562e2826a8d171a343458774ac27084405e81bcac1b1bec289871ea6ab03949aa48ef8c82095c477560b8fbe21041d456058d7a1aec2c256038e9e1c82affc53319c14dde10e9376abfb0d849cd55f78bde5372afacf230f861022af5c21d01064dde9bb8102abd317a4af4528d8e121c143b18e070d4e54cc1f1928cabd317b494647478f1a1d1aaf1c63901c64d42af0c6bf06d250cc1f68e92abb3009c20a55d78d42381a046c6bf0981022e0468001011557562e58774aba73f3c0f055cf8f2e157aae6c14702860e94992820d03464f1aaddc241059556ce96d82caab4b087485c5599a7ae0cf2ac3c21d2415513e320948b289e0af2aaed37702011f5e020925b0fae0502721c5a51c8618a2aa8c68f08e94e569ca8104aa9b18e49d4550d8ad215cc31441e3842202f40f154f38c12103aa4fc5ff0c51517e9f4948b289f21f44104417882e385a9d4c78927520eaaa1bc59d0ae617fc36f85f08cbb1e1ca7944e987fa18e43bd86170a2e1bec32e88d3107a21f4274943583d610eaa15c34d06822d9a9fec7870efa3482798c58d1e613cbe2c98f2e8cd319a4b0953f583b657d20cbc611032d4ede3c19598a6bb085cad252a58c824eda6e2c5951b8949ce362955ca4db1c24aa6521d8d9654328bcc5cf293d4586302926ca2b71534a154697878e1a5a8abc3a527f9053e0a9814e888b4da4222496192c2456c8ab8d0aa2b70d041a78ce6a2af0d2466e5137a86a50dca2750e1ac0a44dc8708d0aa26f0d3c1a98b78a25f0aac86f512984ee) (ReplayFast.packedGroup 6 0x405c308886f086603044df486f90de21cc43b88a329fa10ea80bd6af146a28c41fe8913005215f41e1801b078e26fc069932301824c0c82682a70c3a405c96f8a4aa91f28c434b80290036034c1e183c70cea23c2979c4bd146d1c7e5188a3514860f0c1e38a4b1cee1dec30b92f3206a1c7c51d83fd23714bce51889130052006c1e383c912e2034429780bf274e413450e83fd2d651c7e52186170ef6244c51a80e3206a28ec37d83fd0a2e4e3c43c88c709321c7a34bc697134140d629996a89d8f038c20e8429271e4a3ca374dc3878a0f24359c15f09791a5eb578a3512261acc34b8dc31486292c3bd83c3078e39dc51886171f723f0ca37841d1ba3234c3e980fe9b87290c34b8a4b0ef61accb578a350c720f0c1e283c707925ab450383f91462174c763861709d21994a278a3b1196141c9b888c729262872503d6af08b91a5eb5783c707921a5c51d870909fa14c422e46978d66290c48996af146a0f0c1e286972d5a281c51f83f90ba614246e84a07922600a41e1801b078e0f2497c8537146203444b887d587fa02fc3abd047090240d234bc4db14865abc51a80e3078a281c51f8757271e21fc3ea81030422085c4b889470a6e523c34b4757805a008c014801b07fa415a359ca4312265abc51a80e300f64bcc3598a4b0eae28ec5038a3f29be25c4518821107fa040c9ab938e940f1d5c51d821f02061f44451850926711d5e1e383c924da1c244b884fd0a0e14c45188a3f017e0f52359ca432d5e28d431c854d078a0f1c1e4877b1b8628ec9b88a1d07321bf4b588a070eae291c35886b3286628dab58c77b2d61370e52196af146a1dec31c86fb1b86281cb58c8cf1462185c3314dc3948600b401180290036291c2ee84e920ad281e3bd807b2d5e28d431c854d07925ac4b358dc3146e0d84503839b0d721d5ab57c6532d5d370e3bd83c92cd628dc2a5807b078e18e46e18a3f0a9e0fdc518968b25961bc430b96190d6251bc50388c9119e0e6ca4c87572d6b287437d96b3a6e228ea6e1c0e3043e040c3e888a32672370ca20850714765aa44b856b1878e0f243ac875d0f2e1e34b578a3f149628d410f80e302061f4445193391b86141c27e8a3aad5f0f141e380f5088d5ab6489894701062682b55c1890ddd5aa60d3942ead4f51e49de93e8a2cb03d48b255fb86be1b041d18339066e082c0b295fb0ee95a962f7962ca9c7185c6345303a606538ab51c52d17f15a861a9834f170955261ad95489b8f057c6e347398e1211ea27bc77509ee58fa398c7390e621dd2b4fc6ab0ddd0d761ae8b60ad3b0d7490e569b8a4e08549a256998bfa17fc3ba56978a3e317ab4acaff09a22beab49c78d0de15a4635585b0ab17562c6584d139702344c68c4135826a1fdab47c4d31aad5a36347847aad171dac3ae86f08d431a843538584a2d31e648b45689844657340c8568798b22cd426b8c5c98db13442628c6cad0b463c2419196ad0742b424a90a6ad03126c24c90c8acff120482a567d8b961afc1f2567b86361bba854d0a9093a472ab3cd679093259ec188849b213959ee24d90c6acf30c3c18d9670acef134468356759a0e132c681567380860f32b38c499235559be2c685b924ad59b687c86d121f92b265658345159159ae0af84bf8d7e12fab34c2150a1e1562b33c5c52cbd599630d852518d1494e9298e8cacc71c7cb30d2b90cbd597e0ae94e6aa8f1b2caa3565d89d6567aa2cd1ad28b240c2b2dc311060a4242b2bc17b05cd49f602f927c9c8f391c993527d84ea49f2b2ac2b51d09594e30484f1082958fe348847aac3f02bc2218410ac0313c4a7955fd8d1e56ee275847aab531b04afe55818a4223d29cac21d017a4e52235c03f0852164c23553ef8aa64fbaab3c69305ed38963bd8e24aa47030c7475521976e14bc5944f3f858a4a2a25cc4b907c90dd61ba82f683cf0124b0f4105857e3cfc03f40ff81fe079c082550783f608240c755058efe066c28d8e8ea9f7038ca4b542581c6509471152878a4a4a1aa75d50d25f9533e3bd95a88343099c132857303414d6e9ad9338a8b30aa48b154198cea18b299ec78726794ec614d80ad2b014d961a791faa3bb0d5c90e51738d521bba8b4c35f222b1b0437850bd89da11d27d9cfb32c01415e5188a2f005d252e4a58949005d41468289173054a4452141c5dd050536262bf85710c5d19f633e8d889e73166c2c791929e6b120424c90569e3b0d3ca754d1f97660d3468f4df987fa37e2785d45919aa18746b74ef79dee34c42648b909def131c26a8b889dbb15cc2b585f09d8f15dc2b785f09d2f15e42b885f09d0315fc2b886269cef15f42b786269cdb090cadd4e478fee4832718ce7122f24872709c6c10671376e17983349b57404c8b49107054a40f2657c3a5073e4cc23d3c5951b7e37123b4c5b90bc119f61d393b0891b42f424d8485237d0fa610c821d15610c7e354963e824302ac918411d80aa48ba062c0c502423b72062c0c500b2391a062c48d018a385c1f4811d1dba0c7c2a7855507e611746d580f9195e559a1f4c3e90b2a163c79a86711c2d0fa632b811d1dba19f4b29811d1dba0c7c6cc85e1116e22fc92487fb049a3a9400080411b56384c1f48ded1dee3c7425483dc8cfb0314246ce81023b047418f859b091a36ac33e86570ed21e9c46c91dd10a2))))) (q (q (q (ReplayFast.packedGroup 6 0x42361e183c9029244fa83cd03507860f2422a84491cee41e48468953151a185c0a4848ca11b0f0c1e483fd14ea118430b9055083a46fa83cc3c3078e0f2482b861720f2411c21491b2a0af0f141e383c923c212a48e8501787860f2475ccf35206e120c81f4eb38992256a717d3c30d2d36f68d984a9235d360e05f8e2e951f370c26a802d004600a400d894a93170ff4955492b878a0f2425e8207078e52d43b5844703fe1d8c2828dc3146e00b400d84d509a62a3c53b8a9929be115c0a6898b14ca24ac09f80bf07fa3f82525d0fd22c60a948184a478df61dfc3914a43817a3a3a51fc3c9147e120424d8a4306320c048474a43947e126424083c307923edc17f9186947f0f0c1e48a3f1f6e0bfc1e183c92302120c8c14a3f87860f2418c8301211a12148c04a3b840a1dd251ac111288928c633a82de945b166ca814a298d820cda511c1df297d28762a5854908d903ee0df821101f5281e008886d081927a611b803d013e4f8a4f0c0370b2a36fc12649d783b2033a4e8c5932825272e2cd824c938f18ec31c89bf93da5abc52849a18b260aa4311922511b125c63b187590dd925b63c695b09227150c47848d182ba0d84994425f8b7a097a44ac3a705bd21e606080fe8d2f244c01680230052006c226905710f228ec34b8a4b12da07fc4d08a3f078a0f2426292f290f3268451a8a3f0d2e292c0d289e90a160ff475c8eb310f221dc50e8895113a23441c5897091a323443a496689343115c489c1a505ba008c00d802d0052415c489844b146925b61e383c92c79244e22a8a3f1226087c0d289e9078e0f244df80c127b25a9c3e5828910ee287475c96b28d2f1a5c5238a30928f087c38fd4470ab11a5e38f8a3f1462148c4d093450e3e28fc34b8a43043e1164489469794621a5c28381a513d218ec38f8a3f29c61c6432b8e771462251c34bc6570e3e28fc34b89710e325aa451d850d138e39dc08b896c938f06944f4863b1202244a38fc9c70e32115422484570e3d271e22a89c714621c645218e770c2e251e34b897107860f1c1e4848d23e6076c18981492a4a05e44a349c794621c6422a8a431cee185c34b8971206a28ec28b83c723ce0ff42248a3493430f1c1e486fd2d691a5e38c86970cea39da34bc697138e272c4d084531485272e51f82150efa28c429781a513d20f1c1e48a350ab2227444f88770fbe231c75c948b14764dc450e936b0846524a4e3c697147e08543be8a310a5e06d438c80290786006c1e383c91226034447885590a7e227c9b887df202e28724d0ca31034a27a4a26844d12251a5e518869708aa290a34bc1a513d2513422b8912834b1a5c166869708ae0692274c53128c106960d289712d5e28d434b8a3f042a26fc518852508b2290c31c861b18d1069634b82d10d2e0b344df89cb1496290cb578a350ade15f43148225078e0f244d0932313a24dc40d28a3b1462271c30c8577078e0ff42748f15222209f415f96ad022e226a4e8c9bf1496290c3bd8639143a28c471392bd119628ec46396a90a0e523a4e5c697059a0f1c9368a3b137e5abc51a82d11486268499189d1139628c415f861b07fa44448b88117054a41324e8c56f0afa18aa4e5c3c724da28ec08c8a310c360ff48a5911104e23f0a4e3d3231342290c4df856f0afa0f0c2bb83c9149618a430c811929b222d494291f292db0f0c1e388f1146124963c080e30c7217749a847578c7231a234bc697071e1a5c3ab94650a0e5abc492897b131e0b3c4c4863912ca1dec71388cb118e0e04a47896c924b0e3434b490f865609aa480c21f18d11d5e34b94650eae24044878925017e271a492d6af1396038c4f08211059e275c31c8e25138d243e1678901017a084428396af078e0f244878a7501c604043e687df2c264dac0cd8a2926e22a32487c901017a084428396af0702243c53d8d831459243e05e82110ef618649d393f914451d5e34b875728c9241eb07827f22d51d5e1678757140d1f569a68dbc8eaf06d448096af0052006c16780d10a6215bc2be83c3078e0f243158757139627443ea89c68eaf14c41e183c7079202f44838a8d14ea29841fe8756920f02f429882110a0e241c30d8a5914a2066c07193a0920f0f0c1e4953092035abc2b780290afa006c1e3891b121e24941678929120e4e8c48080cf2cfe14c448b862b28c62482b3fc907125215bc2be892f0c52186448b83c30792030ca98d67f20794e8e31c85370a66245c49792bd1241243e48782cf1251243e1c68901042a141c3c38559113e1f7c46389072a62243c1e483c726e224849d18385125d54c628395310186245aa47c6192925519634b948f059e5192a35c82d28d551964948e1b124a241c1c6838f070224044979465121d523e34b838d291d5ab61d282c527da0832a47c6970052006c06782cf071e39dca475461878e0f24a30548fad5e0f0c1e388f114a225e407182cf14c218e44e3942d071e29a29fcc0e30c7250b2437c52d0a3e261234bc86f0c921a5a96fd38f27f22342437c86f147e115434b5017817e4daa51bc6bf296921bea478507122628c410f8a3714961df42ac889f118e0f241e3886f14764dc450e9493148f18744df4a3790de28ec2a88697074a1e3c3848775146e13445234a378d7e131451b486fa91e141c489821f2d5e28d451880e307fa) (ReplayFast.packedGroup 6 0x11fe24a849308fe470244cc5150a5a14846b1486f842a084c1088af490630914121871506fd03f610a8525017e03f227fc50509fe1c242a148198f124db237cc21f27bd1bde08c8f948d2f147447a45818f2a396a2bed5bf1f5915de36095f68adf1b04b4944fd903222a2274d5db29a9138e41887f288c30e1416d43c98df21bdc45543c7a33240aa1e2c19b0a32548a1e1d1ed209e46ec211903e857b0864aca41a59092561a016c207088d00a643e883d07fa50d49c54023ab46227a00dc0230036370c51b84e280470f141e4801b097a07dc15e94b50eb6157c6e18a3712ae135454c401b857a008c00d944f0aee00b41e18a9d10de0f1c54b8917034a1dec0fa8029285e2a221e3c02d0aee0af4011801b289e0f0c54e886f09d217bc18c88fc878715dc15e80230036513c01689850ade0f0c1e494611512118428a91bd09321aa48f741a5857a008c00d944f0aee245c01683c7079221bc3bd836700522a24a1784fd03fe59344b840298aee0af4011801b289e069401689850ade0f141e48461116612ac8e9401b8ade00b401182bd0052006c1e383c90afa08bc2af92f908ae1154224875901a239dc27e8929098e29922bec577123615ba2bbc4c50adf00b44be8023057a16042b783c7079215dc53f8e1b045e157c34b95cf0eee1d643c88213150613f454286af14fa14b434f8f932aa515de016897d057a0f0c1e4852109d215dc8de8499063247ba2bbc02d12fa148427482bd078612042418319238d13a615e83c3079215f2016c023057a0f0c1e496a9005a52042748a7d14fe14242bb857da402429c24291bc8aef052401144e982920af4a4096a907860f242629201151211848528497237900b6011802d0292131415e85810ade0f0c1e484c71f6e2a6497c86ae805b008c15e85810ade0f0c1e4889914fe4be422a8a850d5e458a011c2bd0b0215bc2be857709d2008c4a78a7f005a5204499402d804625f42be85770ade16044a782bd005a0f0c00d83c9029a04fc90090a708fe4292011c2bd005a006c4ae891d211e05343cb84490abe07d4a1784c9005a008c014801b12a62534497894a92bb247415e9481211d256699e88d2925f0f1c1e4846107fa257424d90b0857b0af40ef892f057924ce26a8a82925f00a400d8dde92575a1424c8481234124860ff819089c7134c271489989a22a0a274c5570b0215bc2be8577211e134c4a742bd857a13a444c856f0afa262415e84e90cea226248dc4c7153106961cb839d034a27ea48bc6390c7629c4b5789fa89d313a415e84c514b923f61e183c52d560fe2274c2bd08aa13a473b8899125e13a415e88fd08aa39dc44c8a69147e0b8422b891714c2271c3bd891b14b21bec2a58507098e1504495908d2642282c35c93492591246e48d854b078e0f249b89035144225e41cc81990dfa131c1088a65264250a4505491b81c603844df489987860f141e4889912b22574211897b206d22661e283c91266415c20e905509524112274c2bd11fa115c22a8a3f05c2537c2748449113227b44b2892112360ff44ae898108521cfc82b4965a9be02fc060896493db1d0c80b48998a96298448b8a5912f229444e382110336118426380e314ca4c84505839b02ae1fac3f387d1119e2264a0e874907860f144c7d4270cc926263a28626930325741e383c908c212648f1497b895240ca4aec3c3078a0f1c1e48dbc92b310a420d895892670f0c1e283c9237e12a48d848fd88aa132447e492f872e0e740d289ec925324a44bd8a7513e229ea494c933124224a449783fd0c2e415a499c93307fa415c4ac80bf1312185c4c74959878a0f1c1e490410952411a499c981152627dc54648fd88ae112401680230052006c1e383c911fa252c4a6895929be13a44998953017e11844adc3fd208d2566011801b005a00a44a58959094e0f0c1e4895d1cee41e430b814d091924ae5328aa31cee2a7c30b844920ae0ff453b491d898e3aca15ec2bd146e24745478a64923b0af449583c5079212f40ff83c7296a1d8c2828dc3146e2472495c95b057a370c51b85810ade0f0c1e489f5125639dc507895912ba185c35791f2941f28dc73b85810ade0f0c1e484d50d5e2a8c89f8a9e9257370ca6f892b126527d615e895b036a24ac4fa49f7a89a4f040d289f693e3246ca2693c1034a27c2495c3c5079212f40ff83c7296a1d8c282892b0a8127d60da83c5296a1dac1e383c9097a081c22381ff0ec614146e1802d0786006c4a9894d12b24e244ae8743135305347db495b857a0f141e484bd03fe0f1ca5a87630a0a370c51b8455123b14e4495895709c713444ad42bd857a29fc48e897d08aa537c542903514fa1bec52a85070b0215bc2be83c30aee0f1c1e48a811cee185c3bd848d23e61a6cb06814911d2253c41e911109c612048dc491d857a29fc22a8a8108ae247452a89a9089229aa4d4c211017e18e40718e2502022a143e584e910ee29f41fe938e857b28fc17085070b0215bc2be857709a613444a78a832642283c717897d042a4f0c0d28697057a113404b82d314d64da454085d32c350af64fa8507123a0af49b485ef05b10af6070807b020626a43e587d104ae4a5c45194fd057938be283838d1c5d458e5408e7714aa44fe30b91f2a223134c53f9035089229f452a83fd14d5423e26284c912ad)) (q (ReplayFast.packedGroup 6 0x4a8c3e88413145e585c45180c1241e15643c18367148903ee120824304921924165820703f226f433a8677033e28cc071899f004208fc013857f00323e5486c809907e606442098a2f2c2e04e406088f1241e077407d896e927b0924167819f02aa1172499c249120e24441678927120a240c11f85710afe09041218933127a24b43148619076222d444d83f7203a09dc13e90da927b241c1c789109267241c488802700320e3406749158ba61992483c89527aa211c3e993c30f16088412482410486192433a86770596036cb0b89150206241c49949158492141c0cf80270afe240c482890710be0fcc20988f1122924ce4c993c91345241e03d823f0482090c48394d90856093c4e1490981c64dda47dc51f278523e689d91a904e643ea470c8e1150e14544c148e18a4214244bf48b1a0360a9c7fd485f847e090c2744831843a56520f9c34f0bba20620aac24902aa11540f948018e9610ea3f4c23f04821ebe48396111e951dde31c8f848a6f400c7f782711ea107ce22b857f033e009c20985712c2e18ac0f985370fd2537c3d7880112c603043bb4801833e02fc10887771392273c31c80e307fa4f723d7c90511fe030c3bbc61b033e08fc1208243209a40347fe877707fa24643d78a3307621ca44d347af843a1ebca4b4777833e29b448f94fb0eed1fa62b880190a6248b44784777847e3ff41218241201a28e41d889ab0e5309bc44d45378afe15c43159617004e104c4938a7313aa03042c1802b047e15c41218019245a23c46d584810a622a2c23d895a83e7067c11f824103e6249c4ea8aa10a6e030430e900d1ffa26bc1378727876240ba0f9c19f095e07cc3938777018241343948a7929f62922394c0c1033e1dec3f48a330c72038c394942d12dd1fa69f9821d0f5f036c85c86331cd91ca631c80e307fa53ec9678a39042e569c299872912851dde48c8911125a18e49d592bd217223fc48f82192b4e14cc47d87298eb23382393c19f0e4e246449686390ef6389c46988cb107a231c39488ff07062434294948e8e531dec297898b291e247c32f890c8e4f08fc1208243018240347fe83b1113609bc4d389b5071a18e4071942d12bd07ce257819f0b0615c42bf8579120a27244ef80e30a9a18e43bd946f11a6232446a87d310fa2124711938f07a20ff44e7865f137652643589587137a1e7c4c9940912763384aff94330a0e258c0f989cc8a6f249c5398a4113aa2a8407193f2895f186c30b89de82ab115c48a824902aa12bc4ba853714ce09240cf8a4f01c6270c05e9497071e28ba29bc249033e293c31c80e3285a270a0aac19f149e15c400c81550a6614dc52b8a67245a115452f8e810c721dec11f82432c2e270c30c8e271b56232c24c88c72c191c861a695ea8e0707747db415582aa12be22a8a5e833f03d43298e6c82ab2454013857f0826293c2a6863901c61c840aa84af1cd9055612282412a8e294c0158021004e090c00c8201040e0cf4358875b0ec61b0467095a706fe298c4a58a57143e1e040aa821707321c0c0cf88b08e43293c31c854d0452245412282410486282425782cb0402157ca6f94811c361ddc3ac8a6714c628bc1bf86b5043a0d141d69571143d12be3ae947a83e706641cc82110a9a1bf43bd949311d2238443e81f3115e12bc71142e587fa4b7a146d2e31cb9092612482d713d609244f3845513f214749e1428b8c72088485c42598a4a4f0a124c9b71332092449e825913c61ebc015823f04860d1c1d8838d05162004ab18a4a851709644f18249127a0d1c145838d12ce0e3c5008153070227941208319027e14b483d82710e510a2e1c68967049224f43d7823f21fa0c6409f906684b30ec412282412a8e27cc5148249127a133c4ff4249848a0904124835d13c5092611687af0702279411f80270482006412c8369071e0e345008967136e1bf40cc82e506de4f4c3908909019e02f414587e311d20a344fe899904920c847f482a70a5a1c9a390c38f140209641b489b7047e15c42bf824105a626644fe86290c32025c45a42e58702279412c838d12ce06641c78a010dfa26dc11687af107220d43f188e10516242416989fd051b1dec30c8720851702f4b098f030a0e573c4fc4259876226644ff87af047e15fc1218349049227f474b85dd21f2457c8d58df123520a9c4db42498702279447c8245047e009c120824300320b4c4db8909071a259c06780bd200640448108fef051a0a2c17282e30496092412c47db842e020c0be47af8f5e0e344b347af8f5e0e3c50047af836a1ebc3ed87e89003091411f831c8fd31a6c122823f2c720d9418e47db8f5e0e044f2869b048a08fc1b4852d063a26dc09c87db0fbe1f8c474880113fa0b4c48487e92d4a27ca3f4c211048256a44f181990732152c0ab87e901c627bc22789f913d61df481c48018ef6523a3edc1bf018627aa3d7c69f13fd1ca610787db262d197e0d888308c7b193416543ff8f0a4dda175c5dd125d067639487490e4d05de144863b26c6197a0b7c67f0b7a165c01c83bb00be08e4190825f10062004914885f0f7e214c3d788ab2a220b9c04383cd19fa0bac31e83ff01c605dc0b7819d22b524be11089298c72206248ec2bf05ad246e0ed80ab275d178e2dc858f04e6178a48bc6bd0ba123f606893af008e5222459c52711e9) (q (ReplayFast.packedGroup 6 0xd7435280c701f60e742c185710afe15e407c81bb1376116c19f834706920d0449d89db137a08ac1c6838f076e0b4c4b189df13aa1bf431d877b095e27342a586b9115e23b444e882326aa27242288729a882274a257c6bf1b8e0c64376445b88b60b4c063838f13aa1a943948241076244ec25789c288b7031c35280fb056a0b5c4de845b12c6084c1d4883f252e20020ddc0fb070e0e2432f838112c6277c4e789bd04263a6c28d9505279a066c423883f0fc620f494b81bb271a4d5401d95f48def020c7c646a581f6095c1aec0c7048a09044dc954704920d744e68939099e276a1aec24504820d6c51442d1a13a09cc8334249848a09041ac8b60818f0b4408b80fb056a09241d882d705a2031c11f824104860d743528257049e0904121893f13951a961ac8367067e03ec3528a17140a1e141d5883f252e4fa42298a0c86bb03ec15a88a704930b4407d823f0482092412b835d13ca275c37b47298ae215fc1c782d30c510d7608b82d08493031c122824116c20b4411f824306ba1a94865811904911a9607d8289140620141c3865f070225a450889c714090d76063824504822d8407d835d05120a945018805070e197c1c086a486bb0b44120824306ba449c13d827d13c644ac08789d713c90d76168824304e609c4137915f1f32275c087872905564042168c0c701f60ad411f80270486006416a838107620e341ae80cf05a2095c4858a0312d20a2405e8feb04de4042168c027003203ec15a82d5071a033c1d88381047e090412189e513ae262c8658fe905120b424f2c23f0482090c127824104861ca449fc2a705564002127cfe9049e436a453c3b1114d217e7f4824f8552432a063c24f01f60ad406394a2900b280c1c48a188d4b28144b495051421092611f824321be09d440240c7804200646f1838d07620e3c1c080c7049e275c07d8245047e15c41208579116a092416985f114521a9412b8a150c322862352c0fb047e090412190cf21960a2449f424981f608fc013824104860064067824910be1a9414482752195031e12789d701f60ad40108019018e0b5404c83b113c9031e12789d701f60ad40138019018e043c4f283b105ae116c06b49e5847e090412188b5054e278c138827b1ed9278e12082431f3209bc7c540c7849e275c063811910bd275e07d82b50afe19c4aef85648e5308fc12187291397090412189ca818f09041218271018e272e89682a5201926feaee95f31eed093e07d82b5137e0ec416a8117137e03ec15a83b105ae08fc12082431396093c33a94d8939703ec15a83b12949271e109851b2a0a0aa49e6493f94060d1c49f49bf8482008411f80191bc63e52352c23f04861a924dbd54706d526662f786bf29b9262e1208243131609f4137900b054a44aa4c5c24104862624152912704e6457a4c4d00304e640b2101c203147505463bd815085d70d3c1754985808e288a4c0c7992bf517ee20e85fa8b9701144e544b98b9612e24bec69521790dd6098837492f7163cb11408f82b6023a1f4c22107d125e60b08dda92cf1aecaeb49658f164ff24aec0a92885256e00d82b501f64c924abc2152629254e28d9552829f08f40a740e784fe039a4a6c49d1f25116e08b845b129a08fc12082431b1219dc08c8f8e88b725344ef845b05a623ec4de445b88b6274a4a7c5930c3d25361c880fb056a116416a494ba78624424a1c3fd28bd24f6060861b259d1be63c386f89267085495949159266149c48a493392fe14344c149158a362a1a44ac847075120069aa845313911fa63bd9661287d0d76122824106b90b464b580bd1219092648689bb127e020c42f419f81f6055615a922281f7055407d82d1147a0e3c07d815505a228f4124819f14de0b3449180e313a60b3c54a8639153650b41c6898285a3092444a82d12c2e24540aa80fb0482092444a82d1124608740cf8a6f01c626b433b87e9047e090c127807b07e64a8c80987cb14b6106c43b8801279124560aa80fb0482092444a82d1124608744d686770cea1fa40cf8a6f047e009c2bf824329b201ec1f992a30fa2104c52d9617108a4c0c80e827d075122563f481550492067c07d8a6f048a090454a8639112a046408b89ad122a08644aa893327520cfc1a08b61142524ce07d8155152a186c52d49158f120554124819f01f629bc31c87e9047e0904121937b2172211412788cf12291fa60aa89d301f724cc12480fb01d239b431982cd022e0464168893d13aa26f43c3822127aa4f0c85c8845119e19942e987e90856270a49ec93301f609241208243059a045c08c82d1033e08fc2b880270afe15e449e8a41082628bc315861b29b222d41f892851b5612641e1493d849203ec0748e6d022e04641688571127a55a442f493d849203ec9ea8845119e4f0c3c5893301d239b4319811702320b440cf893d0cca009c2bf841314be142c29285231516261c9368aa0927b08fc2b882410486174c13c827f049e55a486d4933849203ec0748e6d0c660b3416889af1326267c11090b90c36268a483c15f011903ee49e82df120e24f44cf8933004208fc1208243003219dc33a89bd01f60264a6c9617049d03ee07d82410486092432482cb040e07e44de86750cee267c11f80270032250ca6c818f13ae093a4a1c249137a19d40cf8a33043e009c2bf807b07e6) (ReplayFast.packedGroup 6 0x3bac20087a308d237223b3c5450ece54241934767827201ec105875f0a9e154c0fe876d0dd2063c5ce45458a8a19eea72883680c7018c102c8e11daa3c5421384691bad018e2a285070416153c0fe82050aa20fcc6cf84691bae018c0db813902e6063c0f08b250a162c8a2a2c5e10a9e15542a2884a8bc315442aa86570ece103c33d86771c2e19d44258f1511c216241f383f31dde367c2f0827f1b4238ea2f0c0611c2e36642f088b7117a49243df8eab1372361c783467b8cea15542a88767081e19dc70b8419083e212c77283f31b6a19ec13f8da11c9d19ee20f84191dca0f9c77f83f31b6a19dc32b8e170cf60164727467b9b32163c43285e10cf622dc9248eab25d23c9a432c3bf046e163c2f08d67116d1d9e33a87668ee3004c71547678ee21d9c41b860f109621944708f1508323b92470c425083e3b52432c05308b24bc2425c84b1bd2108478a484b8856107c6eb48378aa2155494d94ff106e3b942158dce906f10942138de88c9f153c2a88e9f17f21444605464b8ed61d74327864b0a361bb240ec30d27051f5683182a522f91ede00a801d016202640c58fd885af0e3416b470b808e504232fc52311e9146e35586a3089d143e26884d316bd0aee15d84d105ab134c59f42bb9676135463c419f8042067a124c2bb0e9e4f120dec0bd2891067e4818249126a085c28d89b5033e03ec2258449135e268c0de863b1385092607d82b505aa09244cd851b136a264c48180fb048a009c1208243003206d405e80cf0a1e0e041b1899d0512403c80083212021146e07d82b52c750b564af838d05a9143e0da8719133e0e54a82865f1355137e29193c2837b06f452d44ab8ef6185ca4d44618d7e1bb2146c2a9224900ae0c985830056088c0ee929105190e0e3c38664837b03ec31d8a9b0c2e5134ad281bd14790dc630b936685b700844d1425f8a4a360a0dec0fb1536260c1c189f513a5067e0cf80fb08c203841b8825f05b6137c0de84ab12c625bc3c593c912e912ae10f80fb0956146c05e93d90fa2228c422944127aa292450d870b2af112ae28784ab278626f20dec0fb13a628944c180bd0cbe08449ec8a870f9a066c3ef88e10379137e230837104be0b6c07d84df13a628944c180bd0cbe0e1410893d9150e2a6c3e6819b122a19063ef961289bf097c2308371043e137c4b1896b0cbe0e144bf898d1e4218744ba44df843e03ec26f851b017a4f643e888a3288219041c78a2a8c83197c1c28a908a3726ec32f89ce89bf12ac1c089ba8957087c07d80bd0faa4f62230c37104be0b6c47f8923121a197c48f850f0702252a1b8c37104be0b6c07d88ff1232248c482821503320a249f48821103a229441b93c50e9214842ac437184be0b6c07d837114de274c4c18289042202f49f493bd27b10dc612f89a706e20e2e010899286e303ec14496a7017a03044ba425f871a0b6c07d825f1232248c48893d52786211c43e948b07f60dc428f892c86e303ec1c5926d121a24141b8891e84bf03ec28d87b704be2a6c537838b144a274c144945f27d20fec40e926d106e4dcc543425f84be0e4c53c425f81f61e2c76c93d5108e1f4c4258033107e4a5c43e93c30c82522c95293e926aa108425584df08c2097a255d3d510921e2c2a380fb073a23b4255926910b6219c2848d808f6f03ec5198a490716286c4de828928be4fa41fd881d24da20dc9b98a388a37146c432425f81f6522c95293e926aa360443687b70042097a432c0211359146e47d89f688c3522c95293e926aa23bc6c0886d10ca1f0491a82e7099a49a216dc2db08aa11845508927130e084407d851b1516197c51386fd0332275405e93c52a964f6228dc927130e03ec15a819b0df6146c16e80fb0702275451380bd278a4a0c41c446188aa249c16d8987042229cc07d82b513aa02f49ec87cb252e4fa41448461144d27de010899e934f00844d342db81f60ad41c6845505b527d65978a2493e711440c749f1a0fa2d442648cc493df01d472b49ed8bda17a422741e38a36078a4f5c0bf2505279e29192b293cb02f49d649e3927e07824efc0b50c1a0a7a4edc6390c3642e2079c0f3005d275e1ac940e939b087c9a044538156014c06985a70c02114c31549cb808a09eca598a2c87b7363c1ed40298a2e18e401449c9842a59924e3c76b0eba1baa4e1c52329c526e601a8e729317171caea401b80365a22350c01b0d41079e00d81e692d3006caec470d80361c320d5c01b035524fe00d94009277006caf4493980364a32485c01b2c09238e00d95cc914f006c9dc48238036571a05bc01b016d207e00d9572900b006c71a4801803651c2394c01b278d1bde00d92708d4b006c96b4695803648ea2c2c01b186515e600d88e288fb006c95740818036020222dc01b2425114600d921082cf006c0b3402f803600ba227c01b0b090eae9e5819c86bb14cc70d42d38d2a13b423e41bba6320eaa063c423085244f2010c6a5018e03ec15a8021048200641ae81bb05aa24141d8844f13b60b4c49c8099068e1bda227c0c70376241407d82b505aa0e344b180270032033c1d8835d0d4a09041a49003017e270a169c0c70376241407d82b505aa0e344b18211070226ec0cc838f13be03841da83b1076e0b641ae839d095e27342a581570f6a1fac44e881f11de272422787288377)))) (q (q (ReplayFast.packedGroup 6 0x242c3744a9785f20dfa54ac9190c512a263058a889527183c36247158e2a52c2548c5b90b6e44ca547c7991269035e48180d6945700745154a8d841a0cb43af4a8b80c60f92544c37b05392a1e34892e2950b0dfc1ca4a838f3223ea4b5c79912d51ee698887b89503212c1324a7f844a078253ec7350e1253cc4784a598e6a296253dd52d08e90dde3b183770671286e15a80fb0392033450d4a79839623c253bc78d11f529d63f2826a94e70cac3af4a71a41a20749934a6d94da3472363d3ef0d8e113a537c1eb01f929b65c284cd1a29154e2a984d309923442535c05125e129a6225932694cf086c5554a65874a247c94e46e3854215cc3714a638dae4162530c17b02ea3dc252fd04902ea3d2252ec69114b704cc9714a598e7a1d7a52bd0491ea12956368902c94a7563c85a4a519fbe3f9420d8fe0949f077c4064a498c3a5152520ca41148b291425084a3232d29168c884a5234d29063d98a3fa12628f624f909a9477126c24e8497238d1b1636486c5089d28e615a80fb074a0a541bc8451041928de0d58502946718243af4a2f8a360c72371c57b0d991b7636e86e30ebd28b6366875e945700940b54a2782ea3f5a512d0f121ee12848334a2386f202c4a9a4a2186f2083250fc7330e761d7a43dc87b0ad649d250dc3a508a2267a50cc9190e6218ba487c5cd121d285e23e8628942b427c24b91a494273e747cf84191f352846365816912062002507c4ff0a75114e229869c927f09ac49f845b0419283634792fa9417014c9784a09844648fa23ec90b08f928162d3862a9407163492b4a018316060c48149ff8316060c10649fd80be16e46d649fb927e08324fcc113020e08324fbc9f71ffa16247fd49f78b1e165482f49f588a248e24f7cadb15b20d1457449d587420e241bd87a111c114060d5850093a71ccc47049bd937a530a0b3c1670979273e05980af11d926ce4d989cf208a0a948b649cf854e0aac80a420389f6080a0fec09f03f926f69c38dca93771e6437649b5835208321bec37d041926ce7f9910b0552438a4d5d0e71ff20aa488e41a9835a06a4017499d809e05fc0c28903133a03440e18858934f0e8c0ae820c934705140a5895a933f08ac074820c933b067c481804f0e5203424cdc7910a62157a4c9c52d0dc9263634f852d0339262e117815f0321261e4ad82ca93070afc4ef484b80e601bc106409180d20244033884a92ff070c106496f816208324b5c6c12a85252e11686c11de515e62ce8579293d15962d287410ce21594a4f956d0eda3b7249ac6bf0de124b61f684c0924f249c0bd817320cd249e7bd81751ec5018e03189ee9247018ca08470b80c61c2a48fc06313151ede03187b69233018cb4c44f780c613da48ac0632c7d1cc603187308037018c00d491180c64ec2486c0632acd2416031964e8987018c26148e380c6238a481c0632b091a4603186908d17018c34548ff80c650da47dc0632c3123b6031906c91c3018c733469380c61a4a37bc0630ded04ce031813290cb018c8ab485980c64c22425c06324651c1e03187068fcb018c973477580c63b4236fc0630dbd11f6031847c8edb018c42c408180c60202018c06300611d7e0318774841b018c10646e58ef2555a342c2231cb206422f1cfbf1f62109c7ab45b580c61a44996455396fe13145be45518d0a134c4d9454f8e8a18b2286c0470fc9105e3cb962a84170e24357418d84ae0392031c18d07e6018a0fed21b007a52ba0c6c84b11f503161fb86f080c7063419f820b03fa065403180c50a9e154c3b68551173a25b429c43278fe622e46cd418d831a0c9c4328db911da23846bf86cf0dca385c20b85b51b32178c9f3850d117e01146bc87fb0ebe364a476c20b0a9e154c0fe95ef17392196185849d1af11d7e4708d7f00c60314a8595091aea486c6da42ef8d120bba193c18d064e082c2a7855303fa2e74185818e8acf15b42f8432791da23842b38e5324321b941898e41090a0c9a2b3c75f0eda159c18986e907e223ea2b3c75f0eda23fc0b9856707e2219437448ff864e1b9470f48ed8ebe1db434d86e907e223b247dc56711da3ba470f84811bda3caa476c5670932120ca958e02847300dc9f3418d83fa082c4768139031a08e42428ec284731d7c2a785530eda486411c48ed91da37fa340c03704e21a02432ce17082e219465c48ed80c60314105875f0a9e154c0fe876d032a2e74a7c86ec91c30c5c184820b0ebe153c2a981fd0eda1bb40ca8b9c915b0aac21495b690cb499441b484b80c654540624837806e017c13880888f7331b463c47a38de609aa3b3c39105bd1b9e33892fc8cf715cc9cb464f895249a22f0c11705b116d670b841704ee09e42da83111b1916d612a88ad04f235fa2aac0e30c721864967450d808256aa234c093005d08e63768b9c80c7018c1c982388803317c2868c5680c7018c2a78551080211a46994545898a134c5c444698a2634ea200c51f0a1234d211cc0630aa2193c102c5210a122fda043c57b0ada18aa031c0870cf6018c10240878832107c21080631dca11a46e7406387e219ec03184210a8a16d42a2867b00c6108404383e708d23752043c5450cf6018c210808707e611a46ba40878a8a19ec03184211c2e17843b384170dce00d413c823900c20efc2a7855508ba03e404387b92492) (ReplayFast.packedGroup 6 0x2143c689390ebd399e0d58e66a09330242648b24a08f15cc975863ca08316742f48a1695f32ab457d84cd15f140fe2a28d2d09922e3222dc29508b540de32995908567030c15944e58336139281ac1d703960832819c1ab0a0918a676e859d13a61cec314502983a607241064a218ed62882810d361068e3252098c12d026133d61a38cf4a02f2454386875ea02b19142e847618ede1d843784ff58f2e4452529c6c10dd10f1e8cc83c71fea10648144a5194a2294c211842921451cae2d289190e5618a2809c4d316814046519840ea01f15ec2074e7f9cfe15ecadd420384063aca20aca330829401e962946e8c0b181430486df1db9254642a8f2e894751744a884a294671814519472f8e5e3e7a800c8fb14e9199eb038c588987199c2614bbd8ed61d745de4ff5a332409a7dfc0451f7d2a66b488a9892a351744a884a123ed3fce3a793ce9fc3242c4b64fdf938e23ec738879713e1322e9718fb690031b0440049c79916271a7ccc6c9272d3c76848965d1d59347e68f8b3d1f32313268fcf1d1a3d3f6628d8a9a9f87473424e90aa9ca7159cb234b658aa61544a15834d068213145b24c8b9ca6322c1a38b48953b2a7418e4cff9f8633fc5d64fc389925a3a6e3c03f1b8d3efe01e80411fbd2a5e3b28085152d3ea65a984c9198d3e7e3b187590dd132b665a8b4b099e32b22b3c5750acd1ab669186ac9f3b459422e4f9b8ada18a27ccc35118f9128e8e584a323853e5e5fd85dd17f93e4e10889249f1b15a4b174f8b802e4bb27c2c5dd15fd3e060428a1e9eef32cc61085dd19693db67b68f77220610847f84f77883210747fc4f6d9fea43fc213910c81230074048423984fe08e2257c367095d1ce63828738934310a44d048e38446238a50dc0cb143524e649d89388d8714bc3614aa18f022a824cfc3a5133d12e603a84b89ec713ac2b58415004a15b423d426d84aa09b2503c3bf140d3d5e3bd966293d30efc4f449a18bee2682050c23b01413d263c0935e9d53149432e47a785561e9a47fc2232ba517f62fe88fe8f4b09e43d248019d522002795c52b0a52304a5f8d45317e21494291834d17913c9e1a98af69e43424413195609e2b005495a4c1b9836401a54fc493153d3c1e51d96829ddf3bbc8498485231d3c0eb3a8d0a8f6f02b43db4eff86b24e6a54fc499153d3bceb3b8d0a9ddf120424d909886eb0dd418e4ed58e1a1502691d26b1da9338e691834919c53b969db877d1a4535e66bc8ee494bf297c12083349dd315cc00e928a97330d3c1a68b989af335e41a683531a353b966258c7906a22cea72fc7791cbd3b669728504914f3aa445341318262083276acb7906822d8a375c7950dd53b467d384291f5905160a281909bdb37b45c24b6f970a2dbc3be949283fb108c0fe4ec39d863d5c20d8f5e9d8710a420e8fc29d3f147474f4eb38266245274fc51f0a422ffa5f8c5230a4a2fc2011c77d004615621f7c90702be0fbc0ca4e8196a233441a88ca28d8f1b1c3af4e4f9692393c5a84e77acbe08ac425899f251539ce18e838905ed399e05984109cbb212c94540cd819603340174e5b9952148c64f4e5789da14e2643cc9104ae321a729c34d06822d12727c8f51c832d5c2918b4a9c77309c2698b2c999339c4662ccc919a2131c6624cc989a213146644e35829605140174e2fabf2329c1a08c949c574a9c7d34c1b9836329c1a68b5498370d3c1a98b48938f307c596834318351f9632186450a36271a133c25504ce09b613687e49c3f1a9c2c24a79a53229e270bcb4b195a13346584e03a26209e47d34dff88f23eda0d6c1af035a1c5a515ca2b041937b6628834719c537a67d491a304fe43da6efd2971bbd30de59d8c4b068630da389c713189531be6378b41099a31ea6efc25726a9376e290851f1791375e1028d330a2a2fe2102c51d04090dde6ea837718b13756290851d177d0dde638851917850bc61ca837705e1373e34586ae8987130ca48844e9b9701147f74dc9a2be40b415290f89b8f010c7eb4dc3a26243c413991929b7b09dc13e90d0931326247f74c0da2b2409c15290f0977b1ba4186968a97772f1c5dd8345177914262848c0c9b7301d40af83e49b6b0e54178c2f106fd36b615382ab2035367e018956293fb09e44fe4d99a1aa3e026c9c5690aea1aba6c6c59b04e24a826c4c39505f21c526c3c72f0d5d360e228802f006206426bfd195204e0aa48ac485f913613a413d827510be22d211ec23d0cfe16f49994d799f2e2dfa6bacd75116a09c415590029aeb3d447bd82ab1f59359e15591949ac70a0413d901d1a6b3fec15490e89a2b0c3437443a187420dcc3b686df06390bee365816906760becaa34c6d85fa1c52624c40f296e1042619cc3d18a20d14640489b913630cc154912e98673fbc153901086730bf41848338971317043664b7d8e6617fc3174b5faaf6376252fc6c50671295e52f8a56965f55f41ca4ad986122b62591c7ff031d02c6058939e95b33a44af3433d852e0dcc362833c952f2a5c1ca49d393a653aa389cb33099a3122387c7130e1e27b2551c59d0c55274e4e992fc927f1714425893e95431e0c3bc8d6a953f28ec861481f8296207a245c6032a32122c485873b0dd92a76178839495371dac3ae86ec826b04d48484a938b865242510c7631525244651089109533)) (q (ReplayFast.packedGroup 6 0x1b2c16f844d264d0bee02b8b9d21d20e4cac9420b82ee05e476e89c9041648bc93b85a3002a01542f8930f0b820bec34d8305066e1b647348baf06922d9a36cc5d31ca62eb45d78b670f021ad436c88db119e367c33042fb82ee082c2d185f10b824c3c0bc8dd11cd22ebc1a48b6705f62e72734c353068e33bc17e83369ba305dc10580590b4617c49178055002a49dc4e48edd1ba2394e52b864b05524b3466fc2a107022752105c17719be082c7294df3975a18645d8420b82ee337c2cf85f10b861704987956b0ace32bc5ce9533260e1c240ff820711c21cdc3c9850326620b2c10592da99bf27240bb817919be2eb45d78df307e22ec430c83af0daa3f5413d91249be705dc66f89c907e237441c78d789ba32eb41d78d9f8c362e3266fc9c902ee337c1f894c919e218641d7817b1faa12647dc4cf189aa35b2676cd6d099e356a66fc17713923b741c98389071e35e466f957b0542226c675c11705bd337e325892705560a9c52b8e0b25992d6e08981071b3d27260bb913c92ab1bbc7ca881d221905de0bb86ef062e05e40bb86ef03761aa45ad969f12aa2ec45d68619186e3e544e4838d05be247408b8d6293932ec430c89c8986f46a47d6827f21f525564aa83f896b705dc37786a928d205dc37781bb0632192a538c27d1edd25563778f950fd2113453847e99f2a0b7c8b4920c8c972984a3643ab86321bba0ddc6ef0d5218b20bbc7e90756192c0dd8bb1175a174c0bc83f102ee0e1c5b98955175905de30c8177093612747dc91cd062e09ec88349c997622c942968b8d245a150c061805320b525565c68529299e440c47341778c32174c0bb4801aaf6053400f880104d51fa60dd862c82ef2c9429687e902ee0e045b941778ef6186437e81770e4a2d6c10882cd15611fa65bf8db11fe656ba325c1bb07562ec45d686190c5a192c18c909f09360fc48ca464b875e46b424e8e69213d133631c87e8875706ec0bc85e9099a0d341a3862d0c960eac4aa8a61103a33c430c8cec92ab0c6c1839091221a33c48888cec87571afc4b88a9b0dda0eac3cc8d1919be186484882ff14c1192e1a3834d0c96298418c89711536154c3cc88fb139113360dd8c37099a51a4a3644cd86321332325ccff0c3213246ad44cd986e06ec1f89469075f46b424c9194837706ec4b686c102f20ebca15838f16fd0ebe4b681bb175a1d8c35483af0e8e141c1c98389071e2c945b98b7f03321e2474780c317190ebe0dd895512da1aec4f685ed0d821afc3548601171a0ebc2668fb30c964b8c00b9220986f06ec3164acf89323032541d2e5125506ee0bc896d0d7e1b040dd83471393132467541bb92da1afc67f87630d5227243a3850707260e241c785530f1206ec0b9849d1f5d06ee2649049037633ea4e4c96d0d821afc35d86a90bda05e41d7802113da180481f84cd0c9649d42a783c68c971d141e383931be639ca266c059245a005c73943af8d524b94a84892a875734745418cf082f305e415d42bda8de4a3c711417982f2536c15e86ef0d361aa42a890130d7e1864378879909a62ccc28f83ab075d0af6a6d82bd21b225b215ec5d302f2521433088d311aa229442484d3168251041d7903082f30af40bc86ef0aa21afc3788799103a30da0bcc5d3057a2cec0bd817918ee26b462c861b0c96198446a88491392572c1c7893b0999272663b8c590c3631ec316877b2416045c6258f5f071a030c5e1464b98ee186c56880c11ba21982266ca77186d0af615e86ef0d361aa42a894db0d7e1bc43cc84cd2026439c2698b32899b536c59d8c7b189608648719594857b174c1f582bd01f2067c22e864b099a134c59e8b350c3614749ad44cd81f2174c59d8c7718b25504060861b0cc2234c46a87d31092040441880db1896111c1c6927b01aa40ba15ec2bd099a11342698b3d166a2cdc31c892f139240c2266cad3154e2b3430d821b099a198456788d30d7e22944b689e715ad0af659d8c7715a2316430d866111aa212415e8c4b071a0e3c5e1862d022e030c817503196660e3458b4a5594aa40c28b1c8b507e2045c71584290a6d456e166844d1c620f928abc44d07c944f676e8aa293a70e7c4e951338586560a4acc9590cc144be5dc961b184543de66790f7255246a413f8faca25b1a9416c4ea98c763aa2895c0e90c79449e37691158d7e27c26b1cd6309d1444630c88b48e1f1c3c3b6510da41a539c0465103919e434287fc3f1093243c287bd4690c5a43ea874c7f7241a12ec25e85cd29cd439e8fd90e3a796580a2bec57d05560a9c138853712ba449a2bec6111ef615f4155895d1ea1436635f855084cf1e547ca92cb22d20b3c13350d59f2a4b2c3cc9169059a099a868c6190cc142f63cc90bca1972da430c8b6ca17b1e5416f50bb8cee0b7a85ad48524f142c633b86eea157115c22a82dea14f23d473e45099132147c28450a3861a428c1d1836b02321dbc1d2858105b9428e186811907da428c1b58e7105be19e433683f31f160c2c852ca871f6d428e186811905be0fdcb1685810d760c2c08c83f31f16322a77bcef7211f0f0c846c49d14a12a7e54f8f06a0fb1aec6454f9b8af63e6a7d0cfa12be141e6241849d20dd41b683691f1090a431a836c483093a42ea82bc4c509a62e8a82acd5b09922ec2827c04903a2071c491504d8d7e) (q (ReplayFast.packedGroup 6 0x4a9c24c90dc93ab09bc13d82ab1e991c462f484e904f600844e486db0dc21a8c3b6851b14661c441f593032a6640fa4e4cdab0bc71264146cfff051a43b2122ce5304890cce13d827521ad09162ce8caf0c5239a4182897115360fc42f18245047e41047478333071e082a122ccaf0c520c1454d85e90b3a39a418e824520820fac6ff86bf1b9226ec10545e3823a05e40e083f1195e18a41828a9b12e21674734854f0bc520065908aaf173e4ed45d145e38c5a49ec1c78a771a463db413d8a130bc60a947a984191eb517262c6859323510c162cf86db0dc21aa454a420ba66244ac16f41c1875e20040e0820b02f20c5c02c85c9060a32bc2be82c91c061a6624c849b2141172684e9193094a46aa182c059062e153c520420b838205e41058305075f045c90380d4860b32bc7ca82c91392226a105c179195e07047ca82c90042200418e86ef075e082c5ce830507f243a42d881170b9e09a425986992b3e0b7c227870d076e28cc307420b875e07043778179041605dc7a18c3729921864675838f09a22eda1d7c1c10dde05e46578f950592082c0bb8b83113507064008df30382016491792770b460c5c00a857d075e3b7466f85f0875f05dc0e08059041620046f99277062e48bc2be8015288635a41d785c9070e4b6ca92893f971e18645c945c98a8629022becd7f28b212941d0d09f210a0aa47ee41c190023dbc2be83a11dba382c1c081c113aa167c2f843a1815244cc657895d07421db470594ad063a15ec1608cf119d515f67b7857d0ace172449f859f2ad618c47d6c38f2c8d24fe6f985c90afa0fc47b7820b02ee3eb416f8631010a24fa7d6c38f127d2e9616385e08b9315f4987859f07e237cc7b7820b02ee172449fd4c909a20ebc30c8bb68b930e3c675457d87e205e46f980211ede20042e488b51c5624fc2cf86a30afa285635285e08afb32bc3b6857d0936419a49fc31d12e22a6c318879907023edc47d94c28c634cc416f8107059517261f881791be600847b78801041632bc2e28fad0b3e1aa418080cb142a1c5438683950eda260416385c881970e3416b81df03a6072416f82c50c62032c49f4a158a7a2e9450a8a25054e45727d6c17900423dbc4008caf063a3a1c1c682d703a6072416f82c50262212c0664f6f9be620040bc8caf11360b2445a85370556419c1f8849b1c553d964f68e438c0e182c3b64df3900232bc6f980591eca0cce314859d1cd20c5c4b88a9b047e41042bd8e8f245e005c02c8e4306661e647db86ed0d7e4b8a7b2c3170e8a2902747d31b14ee18b26f9c59d195e18a47348e531be539a6121848a9ca7390c7434df3995e159452583f1159d3726738910c90030c544004b67a05a3d4413c9002900320040bc8f95195e0b245b38caf16be3722182c3f9060a18b26e4c179195e20047ca82c9063237cc10581771707372452586d11706390e1c9862c97072ca43168b91071e09645c14df387562006400885783b232bc089480186320474400913d10ad2d6e87f90fc900337cc40081d9009e20346578b5a900304744008caf16cd37ce08e88010632215e0bc8caf11360b2445a8537055643f41f884991c552006316838906322a6c2f4859d12da1aec42b897114ee0e4c1c7933105be03a41659615002620026bdd4d11a1135a61c783890e8e25b496d85070d7e54948534333965e4cc410082ca8593247415f8381076e0ed45448d7b2aee0b243af8333122133c63cc83b511f633be09882f6975f55ec1504b6791362d7e0ec8113809e2d7c0a68107022600c2493c38f05f70b7c72993308417134c0bbc17902ee082c17d89271af22d9c6778cf1175e0e3c6f9831728cd33c61a9864b1ad218641c78d6c99df33c45d68baf0bba0e3c6f98fd104f644825b3cd791c860c0c6778baf0692367c5b34cef86a60d1c6cf8cee9c873ebc678c35302f635a41c78d6d0c323f4413e8f86924f082c0bb8179124e01646788bad175e17747344cf199e20bec32581772992186c26a8d3899e30c54493c2fb041605dc0bc8f95186e249c5d68baf1be6177487c82a722be0e3c48e492782f2082c17d8c371f2a33c449382ab054e295c96680a9123a0afc1c0829a99e3390c0bc820b05f630dc0bb94c90c3233c2721c20b02f23e5417d8caf071e0e4c48e82df16b6226a17dc20b02ee05e417d8d791c86016498580551d1e2ebc1a48b671eca596c5ce4f65975a177436a90c70936472a747d30b00aa004c99b805906a605ec0ba834714ae3dbc67782771eca0fe42e7915b071a4b4a721ce8f14e22eb45d786d50bba390c7d64a7182f605d453889269d1f3a3c7d7cbad175e0d2436a85dd16ce3eb41838d9e9f5b448c13d8fd29d1f0d4c1a38cef1ce70bfc6cf4e69acf2464a17dc17705f6390e3a08e4285f7082c0bc82fb175a05dc5d785dd1cd2427424e91aa9cd30c64105817905f62eb40bb8baf0bba5424b38919285f70bec3164dd18106085c49242fb85f64c2c00a801302ee32bc6e893f1071e0b7c99880851ca7042c1654dd185fa1cec3998a751b3f42445ce42fb85f627263a0862c91b72e7436cc3f92122483217dc20b02f23e5465782fb0c5a0c74493873b0e660e3c136891d05be4b340428f81054a1a4c1988a5729ce0dd44fc42fb8c5a082c0bc8f9502ee32bc17d83f9060b09a49068a1f071e) (ReplayFast.packedGroup 6 0xf347bd90cf21e6213486985bd24920f7425389f085eb01fcaad42f380fe17bcaad42c983be3a1a157d2632ad20b2a14dc0c301822ae212ec25d1f76200c060930c819b194c06641a18db205da0b2c34b1869033607a82ca81972a9c56a8351159501fe066816500b2032c03f83f902ee483417e9090819b03340d08b9c84eb2d9c4d2828104ea402a0d0c07f0196059402c86750342033490e829b05760abc472838d062e0c541c7854314763c1c251849904ee420a157cd7f062e0c5434c429b819a0aec03f80cb02ca01641fc8e21243a068465780cd05360e3499888e505820c5c49584b5062a40d4520429b8cea016422c829b11ca54945b39695017a2ff45fc829d89ae2c7a14dc2cf04cf0e04a5c4245868e339a0d0c07f02ca014422c866d14d60354069838d014a06820b2c0cd02ca2e720e0c2bf26620e0414e8ee9053505de53483f882cb032c066807f02ca05dc12286750381091615f8e31020d070615d81799ac6226a0b2ccaf16be01fc06680cb02f205948748053195e11640cf81c11c62098450882cf2b410706029807f08b2489c18e94c3070e03520d0c2cb266105e603f867502ee32bc03f8459033e068402781791c62098450882cf039a08d20d0c17721d232bc065807f02f238c43658169059e0b1440e85b120523c843838a9c82f305dc065920d07f105de06580cd02cb3e5415d412d81062bea066c0cd062e04b403f80cb29ba1afc360855104ce2d92096c07f025a058618b90b0825b32bc03f879508b2032ca6e92cb0d7e1b042a88f95020e29d4009801d0cea034c44d40cd8dde032e33b807f81960c5c0668b9d019601fc0e081791f2a43a440e88e5241a0fe42d5838f298903360658317019601fc965812d02f207047ca816522d20b7c48e933104c21aa401083011c2607fc0b08db5019a358c2a78a7e82cb05e403f81c1025a29c47ca80cb0d524b2c0108177020e48340b286bf221a43a404686f12a1a07fc039812f0f32358c16f80cd06022a120b2cb65071a4354303412d8632032a083c2bf0341032e03f86ef0196041c0bc8177038201fc37782af01963e5418a82fd00b205941db838f195e0fe45ce824509a604b47e496811f7109162d48a9509663eda0b5c75f123e1b320b2c8e505be487419b83350d920594089d15707f1032e03f86ef0196016417e88da81af00740d9884a819701fc3778caf0592032c1c78381071a0edc1da8113063a05ac197824501ae3edc19883f922f209a4162820310c9035e02980d6848b0c7417982f5066207040bc807f04821bbc6578d632a1a2a5448c85a7173a016c7388e310d2a01dc1348865005e06b43af416ba98643a45ce411382f232bc0e0807f05fe367c1c6838f059205ac0898d6282d7543413580cf802658a2065c2df022e070403f86ef11ca05e499882c7195e0b24065831d0662358c50f862c819739cc472407f8382032c067807e825b186426140cf8b3e17c42e0930f0ace0c0419b8fad11c901fe03f824524ee032c2b38caf02d60e041c684fb020e0c741ba82f7002e009409689f9019d13ee1228caf02d60e3408944c3a1960d245db42af855e135c1a38cf2855f2ecc1a48b68848b01fc0658e971dba09142e98177195e05ac1c78381071a0edc1578059245e168c7d18015002e17c415085c10b8623849618b9d098612eca64820709ee13b416588f10a1e3a7c31d84d10cba2ff2157c179048a032c76e807f02d60e041c682af076a159c657885f063a4cbc098810705ed0abe08e8baf10bd05ae03f80cb03822394083d21d173901fe0bc8177038209140658107261e2e9476e807f0b46215c18e816b071a074c0e482d711ca0b14432416ba61e168c42b831d1dba01fc2e98caf02d60e3c1c083b7076a045c2f182d906620b14432875f173a4b0427d90e882d7347c4728b9d298e3ef41a7834d1732586c5944107995e4c3c2d085a305920aba065c16b02ee05e46578021020e167c36d86a90d46032c27e838d0c6200842f4870d07d6045ca99860a8c6332bc01086a30b3e28543b644fd8b3e4cc4352876d12ba18c2065c6a90db60c0418c85c5019613f42f1956f103a0b34305c4d30c0f131440045e3ac2a49341668e7889fb19ac3878394820f49dc65789711536215c18e8ceb0f320e341c088fb0672243408380a5002e033a19cccf10f321a4a157cdab09d209ec2f1416b8c0e0bf40bc8caf06720b245148287245e00542d18247047e07040bb816b05423f841c0838712ca348c6d8937517e237b430e855909fa0aba0b5c60705fa05e4657824506720b245148287062e25c49178017002a004c18a8059048e07040bb857b0c1a182c3888799071a0e3c1c083b50dda52e435f82c102d608342a1952d03651c4669193750c3629440ba8b808c17181c1228317062a01641bf43398672181c18b8a9b0b460c5402c823f048a0dfc305890b0dda1e6417d460b84161e6437686bf207e186c67f437fad023f0a19cc607062e2a6c4b882fd062a09142e9817726361b0453b8339130242440ff8b2f06fe396428393c31cfa344c536861b21a2192c95c8b6e8c0f09140bc860b153616fc2cf83010d461c441218607089d1c462df876b10be0b1cab7924c8c1705e40e0824507e232bc2f48711048626c43b6860b0a3526c665782c9116a27544d88a1384ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x257a29bc7430a8511f608b83e3810219dc157807f02ee067c16f82d9045a49bc0ca815b2c2a0b2c3b585bf09450cce29b8c58810301fc0c98149055e01fc0fd85e90bda3f1c0c9802102ee19dc19983e30456023c22683f101024cc4161955f020e090c0fd81770326052c40f8a39053211f41ca44cd8486390c28d40818ffa023c11586f7050e090c2e98799059a2a2404086ed0d763b642f58551072207744788c2118b6314c62b840118be42d426645eb985e3164630894318e115463fe853b11e214de2628c5487c701fc33b82df045a06540ad82af05b20b0c15f8799048605dc0c985ed063218ea199c67700fe057c949927f05bd07ee0fd820903290c0e6138c2b09963092157c07f0cee0684094c2df24fe057c09441a180fe4a4c094417783f24d1a094c0210f7103c65648ad4804301fc0c98333004203c4377831b1f2a04a416f955f011e4cd494041298dde266499a817681e303c4657807f03263f1c094808f24fe39dc0ae856926764a02094c33301e2008403f819305be19d4094805906060682094c333266203c4094826300420b7c16382bf195e01fc15781790cf204d41f38cc8826b09040c98177034204d436587f7202e0c1c2d842afa40a0352094c0f1004201fc0c9920d07f2015c0948223032a48b42b494e682530ccc16f802101e2483433a844b07f2195c03f819301aa04a42b4933a8253008419980f126620afc0bc8e2f06ea30dc03f8193241a0fe402b82b504823f1cb2f826b003a007c09485870ad615b42098cc5101e059c260847b0ec61adc38c86211182231440587fb055d0dd63038f50855f3a1490d90de82534cec0c940f180fe064c010855081d343947fb82a9222d0086010807f0b8a3f1c6578e77066642ea010c07f06664cc4010815b01e20fac03c402187e201fc1998193023a008409483750bde0b7c99880e90bda174c15788b507c6045c226853719b616843fe820b05f627b43518a9a8b434c0c137827b018e3d3229bce2b089a14dc2148cb31956327c4978cb087c7064c08e85ef266217b416f80e900420abc115812902da0f8c314819282534cc40c9815d27362d8493f81950ed604a416f81f90bd61b1414c814b005d0dd61f8833300fe0dd40af85e30cee33140c9811d05be44f40b685a107c7045c1f145e380fe178618c819287c722d407c8e2b22c614dc2c982ab219e53c47bd4375866601fc93f90ba866701fc116819502b632bc0c983e30f320ccc377968b25960c6c8008f9486670fc41f185ed00fe08b40ca85ef0326008465785e1066615942458a9b2082180432e433380fe32bc1f1822d032a056c9379615032604743cc815925260dd418c8a9b150e05241c7854306650dd603f822d032a056c93796150326047445a83e30bde178c0108caf1c56164c3058537085200fc1e688550f920dd416c80f9089a3c8c6468cab031a320a1bac5ed0f3208b40ca815b040e064c1ba8a9b0c771bb4318c90b0532207a1bac22d032a17a410383748c1701fc2f0c22d032a056c93796150bde081c0c986f70bc2081c16583191535178e1f1807f0326182cb3d85e28c170fc41f185ed00fe08b40ca85ef03260084657860b0c620b6431d856509162a6c8208601022e19760a580b68cab09ec509463b87c617bc03f85ed0c1618c416c822d032a056c93796150326047431d40818db6390c040463b86321682318c22d032a056c93796150042081c65781930c5215942458a9b059518a6b0a811d195e0c6423f8a9b0dee0b2a305c3e300fe08b40ca81930f3205649498caf06322a6c543892a85330a6416543e380fe4a4c1f18cc48c0f40b413f8fee87c701fc0c983e3062a178e03f8193045a49bc0ca815b0bc600846578fc71f2a041c940920d29ce2a0402b8573059a208c502817901563e722f1c2cf04ca154618a8f9487c701fc116819502b64a4c937819307c611642b38b892c2a047465784590c523b742a845a1822e11fa2a8c2cd08b2113408b885f15120edc3af88e10ca90f8e1f883e3195e01fc1168193023a06540ad926f2c2a19dc314856702920e3cb2380d508ff26c442f433388fe0ccc7da43e380fe064c33b856725260e3cb238a8285eb194c8b280f52b650bce554835315d106ee5a9835319a901fe17982f50dde0c5c03f82f505e638ec4f892cb2d1616840dd8fdf07c625520ddc55100fe0bcc2d082f50dde38ec0dd86a921ee134c72745c3909629d22d0c2f300fe0bd43cc91150de11546179807f05ea4454a6e4305ab2e09d47018ed1085209e489d42f385e619c403f838b060a32bcaad862d209a27c2182c2f30ce201fc65782df0aa20c143cc91268aa353ac3c989d28a1f309c8978c2889fb17a435f808d1b92081c25144fb996a0d4c5a544c3876a0edc101c20304190bce1f882f2894732bc16c82df06ea26ea179c2f3023a01fc1c58caf05ea17a44f886bf07d637240468e71040e0cdc99889c706ea1a6484983af893a465a1bac51b1c8618f219bc799062e1bb217bd3c3193d0bce17a807f0bd20bcc1f5833707d617b42f4807f071632bc4f886bf243a023417b896d138e07fc35186e10a360e34a998a330e1a1ada17bc6bf243a1bb43cc89c685e70bd4179807f07d60dd417b8e3a86eb0fac2f4807f066f37244f842f780fe22d47158593075e14dc214803f277e) (ReplayFast.packedGroup 6 0x17bc0108457033e0b7c1f883eb02de0c5c18a922f066e13f400b907c82df008402b85ef08ae0b7c1f583f105b2023c1d38caf0d9e11140cb816f09d236ac4d9817b007216fcb2b416f832e008402b8caf0bde115c16f82d9088a0fac1f8808f1c360ed42f485ed033e0afc16182c1099a520c4b886bb0d7e242c14b8339071e05bc0ee847f94b63eda0b7c48b216a3d7c6f2904520c640f4806816f2049065e0108057195e17bc22b82df05b211141f8808f1c36067c0cb84e910be09ec16389c9071a08f62f485ed0e863b543b6419787d60fc4224808f0bd217b422b819f0ffa0afc16182c1116a1684266819713aa520c4b8890b0be60a5c19c86551efa3d2c7c48f751efe3de41dd803f047a0f32222c3f10892023c2f4889b0ffa0afca9284cd29061afc5ad8d75166a132462a41a188aa0354a6f862c80af008413a805703260c540d0847f09d200840bb822f032a056c7e389a71d26115422b90ab05b2386c0ee844507e20f9c99a817913660e3c85a848b28ce40747fe84b38b6e08e2222c89b09d24a046d582cb10be00e481b84452ad626cc2b3859f2cae4b943e091f312a23cd223fc0212156015c0bb8fc7004208bc4d3810703260c542598f951c3607740d0845508fe4cd41c790b50916519c7fe905f201a4854af6447f80ae008422a817708ae0b64161822f195e064c0188e930f3e386c5438449096a3f1c4d38107096606541fc8db9097215a42ba8a590d5e11fa25ac4b300ae06840bb8fc7004208bc4d3810703260c547ca8e1b03ba11541c790b5091640ba259c0570326008470d81771f8e08bc4d381071d2632bc33b856717124b9422b83f105b20b0c52c9647125611fe0d0805703260c5423f90b523e5015e010805704eb082c33a854f05be08c43c8862c8417386c058c6750a9d015e01090ab0342082c02c8317062a12dc2be80b1195e008422a845708920fe416c85031f6e12cc13a805689670b141639327096612d42614503862a0e3428192d10daa519c36b82a922f5140e325817502f60aa47b344c186922d8a25bc02108fa4df401080b10416016418b831503420ed43cf8e1b04ce0b041618caf08920fe43fe8ef71f6e3acc25984ed0ebd082e05881a10042082c0bc84e9113605ec59f86d7203a2cd430d861d167a2d0422c94df053622c2245c45708920a6c16d420b81620684010847d09164df425b845705b2130415a82bf018227dc02b820b0c3640ba02bc057071e42d2260cad509aa2a9a02bd05f00ae3d7a25bcb3509aa3172245c47d01620684010802b08ae0b6223ec45500410f8e1368e5c86ef54f481642db98a62efc5668c5f27f2316a105d02d1ea21e9480140b1995e008433b8edd08ae0fc41f582df05b21e7c70d80b1245e04742d183171f460e0400a930f0be20a8416585c111c2081c260897d1f6d02c6010867708ae0b7c1f881a1016236ac1c7889b09d205ec2b3964709320a3413d8b35154e42d40609062816319dc010845705be0e3c010867708921ff422b82d905820b0c76e80b105be386c3cf83b507e2159c657964704161d7ca21837b0e2e098e1ae84ed2af63eda105c20d0ec6082c28287030a81082e25b8a5a8343008409ac08f022e0b7c3cd947c811f0b2470d407f83b6035202bc6d702f62cfa015cf95057e05e2010c07f032600ac1d5807f03f6015c047927f02ba00840d087330e76057c22c802b0326021ca8481348343008402b812988b218b202bc12900ae0b7a09ac445026904a602b8021071e18b202bc675004301fc0158057034201fc010812882d74c5caac413582d60fe203cc05900aa48841fc85691b71008622580210056178c37740578bc21bba010c07f0326052403f8193062a06849988057004219e403c864900fe05dc165820b005607ec010889b05b6098c09a83e71ce21ee202bc67903424cc415f802100fe064c17f8b6100ae01e66138c1f1772096461040578c9201fc0fd80210326015c3af837b072a1c2438292f5258e1ee202bc7fd0416008403f819300f20ddc02b922d0ad250821bbc37705b72eec92c89610a4a0b6a1bbd525055f315462e84cb18b101e63b187fd0c92082c22c819f005601fc0fd81770042064c7e3815f055e01e41fc84bd00ae04ac0178915052a140c28382db1786312c5688c611b4a30fa16dd3c309a2313a157c4b309fe0abc1bb89612c110abe1f384b3141e23c2105c07f0326076406c4147984e1a5c60f40d988b20352040c15f1ce25244135402b8056167433b82af00fe07ec040955f011e585473485651536249c31640818b3a07ec0bb819f05be0b64116926f032a1594245815b15365854165402b810219dc03f802b089a05dc16f82d9045a194c0ca9667059500ae03f819304160f8c23e927f02be020415780210bd217b41f88147112e0b6c06c857f0b0600ac4b442db984e131461240d984160f8c03f82af0bda17a40c9808124fe11f41f88147112e05640af955f011e585433b81fb0042077416d8799059a0e4406c90b5150e1db48f942dba6620bec54d86a52c9241aa0a3c147016e0b6c0ee88f084170f8c03f847d055e557c0479615010219dc2e980210bd2154428782fb04163f62287c07f055e03e404086770d9e064c08e85d3004205b41d3850f113613a404585bf8f7a20cc1aa455181f626bc16d89ad1d52)) (q (ReplayFast.packedGroup 6 0x5552314c34f06922bb22bed0790af9188e10880bf259d188694e93270595183e83c9119090a41da305c4d1098e34b2303c9eb108d17b6117818e8bd70f9c73840ef833e0f9c077845c839f073c0e2885887670ecc3d045e99a5e34da2f1c74f18d117866408c790a4e2f1a2c1c2050b05170e1e88e2281df03bc22340f395421df43c38d6e81df03bc07945c1826224320e3c1c7031d074687790cd04f23de20e3c1d1038e08322dfc5b91c6d168e2d1852d0a56317a2d1cbc90a522efa2bfc75b0afd16861b587f71739160e6eb85110a56302a289cc130a26302a2bfc7630ed61b1a2becf89224609e486e4565817e03fa2a8c36506ce428a287c0cd241a4592282c41d085247a2101c1690d96080c756435d86ba188a281c70d0a0913f64ad933089f75a5c62c44f3993e23d465844e38a5a2f0a266cae5017e2f62261cafb017a2fe225bc6d50dae41820dec21f037912d674f96a31a75128e998866d059502b6056896e82cb240c9d740cb98ba059459a407980f2032a245c77f11d511f69518c8502050a6e14d8bbf017a2b3209ac5f7026911160ed93ae871729148498a3d21410d7691283cc82df05bc1ae8427085246921aed02f084a40aa1aac44b0ff90cee5e780bf15b50ce65358051130d0c1627d8c2085e756d48ca42db97462ec42658bb684c751d426984d1172106ee05580d282ef464c7d3827f21e1034648180d082df46548c8842b204d04d62ca8dbf04a10476345964680f301e41a68f2680f32aac1a78ab4805700ac58384c71621015e03b88a6805713442628b088043015c03c811d026a1bbc0108797195e4b2c7fa80590056115422b94a705be4cd4913819300260e3453a8f9505b504d601090ab0042047422a807900b200ac1da8e1b08ae11241f381351f8e064c0bb9329134e4cec0ee8569071e539c7ca8c29158e30846118bb925ba30b209ac02b02de04d46148ac7165a308c10b863901c60e341c78bb9185a02fc7124135805605bc16c80211c36141c09a8263071a0e3c1c081ba84c7047403c80591f2a0b141638021076a00ac6578c3704c639c47d48617071e0bca131ce1b0f3e098c8748fa90c2e0bcca6f899b0e6a0e1453a80d7803e035a179cf0b09aa2d5a131c133122a13bc27685c283f738bc4cb407980420474224845707f211f40158caf05b20b7c1da879f026a098c7498fc7032605dc994932700c601e425c95911f2a1bc41658c21063207ea131c021023a11f422b82df026a386c3cf82d9195e11241fc802b04c61bbc96586f1126a0c5c18c8a6509721fa481a82db958e2cb461082db1771098e010847d08ae0b7c70d8507026a1124015816f04c60e341c78381037630a45638b2d18562ee46168c1d042e1de405f943a837706ec179830506a6020c5ee8f0b017e3d7a182cb1916ae2d1c10880bf2b35098e0158021023a115c23e844902de0b7c09a8e1b0f3e0ed416c8caf07f254941318305165a1354615426384d20b1472381330d2256ea11ecc29185a185c610411d87e200ac010838b023a115c2f785e90bda0b7c16c83b5047a064c0bb932902b6597c18c9483153618c211ec021023a115c2f782df071e04742f6802b0716008411e948312161b0435f86bb08ae17bc16f8449026a174c131833b071a0e0419c92e523e60d5430b8b5318520d1c649435596ae30b41a38c9686732a6c4b88457067229443078175050e2aa45ab8b190d862d1a19dc02b0ba6008408e84570bde0b7c2248263047a520c36086bf026a386c1da8caf2a4a0cec29981cb2c3e28ac208433b8042520c35f86bb15060ce670d8541066f13ac7db42db817e295a11ec4570bde0b7c70d82d90bd20e2c657838d0a36193411e426395ba2d2c6108cb3195632dc04182170c72038c3bd9350823b32bc010845708921154855856705b20ed409a811d1d263f1c0c981772652269c56c92e502b6585418c838f005624ac1188263185a44fc6144263916a3c2c1a48c930c2e325a118ccb518420d24646411d8042386c2838edd005604742cf816f04c60e341c08231071e0b6a118ce1b0826103c00a802504610b6e1e186d516aa33545748cd91e162f7464e821702ea1dec39242639c365494209840f002a00941ae823189d626a20fdc02b057e1ff41e195250daa30ac2d088b482df2b745a58cb5184232cc6e88caa823b008470d879f0ace3b7401585f1261e55ac2e088e114b205bc0fd82cb1742081c549833b04620e0496184ed1f6e098c1e186d518563c2c08e88b484c72d2c8108c20846300aca928cac83f7386c1bd944304c64b0a0b7c5c114b2591a02bc02108ae082c23e82de805700ac01080570f2e05bc377820b0cea0b7c11881978e7e18b20b7c021005619c4105937c80630d54271925a8057015c01080310dde115c85583b51c36023c18b84550e860b6401590b506321bbc70d874308aa1e5c96587611fea1b3c8ff816f244e004c53a838d09163ff482f95ed201905be377874308aa11243cb86f10d7a24d4b4587611fea115c1fc84b9253a59f49069035041a0b2c00e801f05b6122c1bc81b309e6294424d903c806305bc02b85e900424ca4b2f81770bda17bc22b819f05be0b64018863d1216128a018c7970bd23a4c0fd8449045e05dc0c98031289e07747e387fd0586133454389710a0a0e3c2a0416f80ae) (q (ReplayFast.packedGroup 6 0x3545e8841b0e49171e2e980971576171c2248bd307ee008419f836929ee2f3a2e3c76b17b213145ea83eb286516d62698bd88b63191c329844917b2497c55d809709a62c622d0c5dd1771160ea49857d87022f322b3c6011be114ee2fe8a168a3743c46b390268a27025c2a9447fa886195222dc3b12145105644d955a823b1db408e418d969a2d140c68b42876743a49eb84ba86fb3f6c7f282a71fad0dee7df8dc686f30ec4850433d826657f2195c53328f504be97192e5025e0642188c03d04990c3e01b93d081ef019c07b4261a9be1c4211ecd7b0c3a0c3a0ffc84b121d068e9068a8103fe02320add0b50479039e0738097071a0dac085845702b640d40b4847e82b7039c1c98459071a115c3d0810b10460894184809706d6045c17c8a7f034e09840ad81c10586551c2da85a082b729fc0d381a31cb211643d0809706d65664195841502b623c2130c10b012e09840e0954728b5098672c82b501f6089404b959904c2278c0ad805a860710748a140e7812e0c2417c80e7062202141c7836b08ae045c085811b089a0c0c02d88231cda025c1b5845906520cac48e8261041a296473388f12b165a1c6d586cd09d209fc838828c86230c2407385b1012e116422b83b30762208c08b810b02360dac1ca82b500b603ec1bc831108b60cf2188c82307620be4188437986520df442b4303aa8e11fa073c45701ce025c1c7836b02b717ac5ce40e78612025c22c83b11046042c08d836b072a115c1d980e705860de41bd8a8c81cf11641d8833f012e03e46c48707030e0f9c2f580e728d2056c89b896506050c4618881ff2b3113fe3b0827f260511fe04b8b9c88d33f8c19ac49d20c10c3e30d8d208607187430d8d21182a0f146b242eb9e16350430c8d3c8457025c22c8a49012e116449f41c78a562f6a0e2c6bf1c0d056ea3488f50eb103a63b0817314a1025e65780e9032a025c0ad81d90325056e0ca815b01d3025c0748181861a0082074c0e9012e00841f881950216208c0e388ff038a06044cf41c7812e008422c80e9032a08ac0ee81c72c9605641b38567191503a608c80e882b7286c41140e9832a0524b2081950292064c0ca80e9030208ac08581c5041903a608b81952c96115c22c830905d63f3c47f873d07620c341c9854f02b60c3c48e8e770ad20c0c66284e90d9a09fc146848301d10c3e1868cc50f7253643d782ab0af9056e0ca822b031e23fc22c854f266205740ad81590216592c22b8a5b1cae2a1c2b68a75058633147c7830285d70654b258457045611641b19331031e0fe447f815902b640dc39e830d214905160ac814484130ad407d89170532146a0fec3351f324eca0cac119045607f410481950616541a0fec11900420c3c1f8811907620c2c1b3810b061e113422b80590456116407c94891f9e045c175891d1cee15a42b985751f1a48b452d8015082613fc2c1853b198a26ac0fe84e904fe1ee2175c30f04563f3c1b383592912045c2268457067e116418887fd198a0bac2d3851285d7113422b805908b21ee43d794d90556366421185e91e0653b442288cf101e0bac98088f48623116454b82fa861f0464187810b061611641b385670456522452d830d1f6d0c3e2268457045611641fc835906c6483408b810b061e0c2c99882b501f60fe4a44818f1f9e11a402d815902b615d47c685c7005e296c3b9430f86220c3ca4484690aea11fa1f2d54728fe0f923b9c2fb016a13fc29d858311e21dcc19947619d861d8239ec73d076513d627a853a8817027c20548b188f20c72453d081229a123c8a0424f91361b3413b827d049d226644c85210a3e2f7a03bc24100ee00ba44cccd30a5a2f6244bcf7104fe41d2073cfcd223a475c07391f484cf099c99840b38166104a439c0e701d1217e24f8daa90af0b1c539485584de4502282c505084646da3accd7b193d1cae3b187590e5519ee5b0867b14bd1c6e38d91089067459479d80cc90470ec4998481fab8a499a175c4cb05d63492407cd391e9234a20fed059223647d40fe91e48d9b40743668d349007169c93142b38c3a0aca366cdad20390c0e9ce822b1f9e269ca44950702da116407c91ff07ce42ac181851309d226cc366901d00c25724891849d20e51b364d980e71005144e3668512900726cc970828c8e37446c13791508a2755b4a8685128e2f196438d43e987d21c5a3cdc3e90f36085c57a4801854e407a3f4c2c114711f266438c268f370fa438b8b7e8f2743142148fe28ec33ee47d8872588463d4a366cf8d010e55a43668a1e8e2f087c533471188aa18b2387cd9904fe09cc7c8470d8292150a383cd890a7d1b2636489048e0b19d4a7747039ab22c7237bc5470a9615346a246ed94de40e2271cddb09c631ea363d4390d8e3502370c09313e51b6e240906e8db333ec2648b728a13364ca628502830f226428440d1830e013c0c0814901a11b1ea1c8c170a4a35b2362c87311cd1b0e0fc8207134606422aac77b0aa907f615581fc81e7155c07946b78f2e24d214cc0ed05311a8e0cf8459135d1a5610893a08d270ef41ed4691839229e2335c73314f90cf6121833c8cbb3d1c92c45139f36527c3d08a2c8a1314242894655a2661d7a325c0bf184111a67e783f929122a2a0bbc1771bd10dd604a846882ef05dc21383748c770fac2234631843e) (ReplayFast.packedGroup 6 0xb3c85180930316060c4da40018f661b6c000804b261643241fb90c70b12195c1f990ad06ba0cfc025930b21920fdc86385890cae094c3b9801b210609dc19094508ee70fdc3b990c68db70fdc86387b30db61dce2db876187da42ba36dc3f3215a0fdc863804b261643242c483cd109e22e432b86d70bbd0d762fb8fe70c8a0aa41ae4603808e06ea2f2c2bf056a3a14845425da15a04648508047037642dc12e907704de0fdc1f690c7215e1b5c2f2425da15a4284917930b24ea5a7c86390c904ee1b5c20d8c5c803749d42b48117047e100c03593972cbe006c06a405fa106097402f860307ce42b2301c03704f254e43f988b90b1e16e4a9784d50c41017e13c85b900be00dca9c87f1249201ec85786db27ca133c1ee425da1061d843b98fe705560a94864908b0cea180c50290ad04ba49846c647738ec2420c3b987a121911dce08b8279054e422c50583f521591d8684187610ee63f9c08b87a121920a9c8458a0b267e42b421290c28f4319d472947738b1e00dc06089fc8ec3195c30d90c91ca63f9c152908b0a9e200c861842721591a7621f869c8ebb1c148504701a56e00821a5c701168230f41a58c808e031c0467a8bb68e030d4c1a48b6c85bb025c16e44a389460b7a174c70105d2506a36dcf730db642ba3acc223012e067c04a8093030640d44f1471b812e481a28bc26f04fa229a285c0970e3510062008c7b0a2e3162200c50b08011cf66de8dc2857b0af42ef472d921e0bea35ac1ab08f51a96135857519dd15fe22786a5053112ee9478f48868b1e241cb83450d6a52544184105a5965a2c8004073857e0414998806f00e60ed448841f98afe12ea03ec1f9040e0642005c00b00fa1f5a14ac025002a0a544c3408b84fe25ec0b8808a8e4b166401b827b24b5022e932808a88a709bc76640ef8cea3a1c316805308a63a8433494df01dd1c6e02392f08dcf045ca77453b8ce2167429d86e68e0f01ec01043278b1e09fc1938ea48db7163c13f8061061d19ee0ae867a8d430d6c7094665a67e1d14094464794023c52322c043007e3f9a0a1c43f07f104de0a181368be31cdc39686a911c217c2321d6090c673dac7d0827120fd188602f8271061d049609289f88bd300f473283108b8f01240c844b9a8320e3c25c8a308b874424894871a8ae359b436b86d5224512e608c80210cea18b46578f810cea18b46578583012e15c425c904d0d960daa25cc6750c5a046c0858caf089a04642d3859d07f212e41068583266202142b48a230c4116d66518d0701862fb22d8c30b03c1168608c80208b0704642bec3b100410266024809902fe238a255c4ab09361b6a255d101090a41a221ec66f154500a621e8bd90052171a21dc69b0ddd00a60148b190876195c220c09705bd10ee21e8bd9087618e4323443b88760e3c5ef443b80522c6421e8bd908762f741b484410ba6513c2838bd10c2e198446588c7299e15f2220c43d17b200a458c944f0a0e2f4437784ab0d362f7c30b877b2576067221dc5a10f0200a458c843d17b21e7c5e8822f0876025c55d866511a6232c3e9887d118e03fc2248ce117a6141c9b783fd08462f5c4cd858317bd10ee03d8441087600845ef833f17b61dec21e8bd900522c6404b8abb08922f445e9861728de2354424883106c62f3a21dc44117b610f45ec807b00522c6404b8abb0f222ee467084490a6200845e88bd317ae0cfc071863907fa10ec43f8877109223244188f49179e0da45ee44aba89e1d0c3774441887a11545ec443d80522c6404b8abb043e155c26884c517ba2f54483815f283e0f445e980e308822f7c44c877d087a15643a78639113e2f6c46396a50d361c8a220c02916320e9635f831e805316d401484c917a90af632b82de805311044b185b117ba1e5c35f845517b6115c2248abb17a6038c01483a50ebe24e45ef877b17a22ee430b9007281100a622a8bdb0b622f7422b8abb08922f4c0718bcb00522f3c3c485c2805311042248bd308ae2aec35f879712c60e7c70d875f17a224e45ef86170ef612ac15e88d307a200a425d84ed17ad16c62d885c788aa2f6a2e1c72117710dc631c83708b63115c55d84490e0e2f4a220c75d0ed6258c2f4844117b6190c322845517b216c45ee95f70b020cfc1b486a10c6623d45e745b188822f6c22a84d117b111062f480970eba1d645ec8bd1045e338432b85c70f0216c45e98abb0ed61cf43928531088250cc0af92c717ae0f441f583e707fa0af42e1892d2912184476394a10a0a1b448dd45c38bd21cf404b8abb0b8608741c78bce8e7b17a45e886570b8e1e042d88bd3012e2aec3b58bdf0e7a185ca1983d10579170e2f485b117a6025c55d865701c61dac08087cb0e4a21dc2e194328eb3195c26885c68e7b195c392c5c7098e2f52319c50719c222622f4cb190b6a17a422b8aba8bd32c642da844917a617a43198bdb0e0f37445dc4655a6ce211c3e9887d27d60402319cb1908aa16d22f4cb190b6a11542e3cbdd17b6171c5ee875d0ed617a41b386f08bd32f6c5ee8963163216d422b9545157611245e980e30c662f7c2f48bd08c67259c353912c8bd318cc3bd86170cc6234c3e994091771171e2e38b190b6a17a4323c44917a517a658c8bb90b6a115c55d8083042e174c31980e325461f2c3e9887711a610ec33083f707e2)))) (q (q (ReplayFast.packedGroup 6 0xc2c093904b0c22141402c8611024e412c282910f0b2a0aac859910f090a477c1f98fc102e600ec1f38621239e45241de8061080e45bc15f849d23d6489c3478013002e4b8c2f58264880f027417c910f046e42cc8c2811f27c506560af890303290ee62ad87370a85049e08b80d5077246dc21281df23c9049609381251c51100608b92f08773014c02c922d07e6443c1f385690b0e15b42d58fc1239e47ac0308117080205cc1518681233645242038e291cf20ee2203cf0d27da01bc8144401a1660fa60ec80d4877312448ef92e31ce209aa115c22b012e1164a2b43839a1e18746804027804e15fa01cc03924f907fe3b781fe86f7369c4ce40919b4e024214fc791053d04de0ac813680df01bc79f437987960dea1aec79b0aae0fa219cc32725e10a663268298864f11640e942dd839a369c4bf42218442155c6d880970c6106560ca88fc82cb369c0b2429f8e125672140cc950996323a11fc29b0052192c56341d5841e08441098aaa83a712e493141838446278a077c103258a0e0a039c8552209017e02f87890efe34fa02fcd090ef63432002ce5509d615ecb0f847b03aa04ca000c183219203bc856800120ee017c7f388ad000a431c1fb82811ee500160c190c9000241dc07790ad00be3f9c456800504fe09f41398f732142420c039845b07620b72039c0ef215a0a7c0c190c90b26017c7f38429079a213440585e480bf000483b8183219203bc856800500be0fdc7b9828103a656dc0398021210653bc07c8d8c83a703bc85681832192109411f405f8306432407790ad218e045c02f8425267e430a02fc05f21421b5c000907704fa03bc856829f0306432492895b70b7201cc841405f800a017c7b9810f29dd017e00090770306432407790ad04fe017c0e98073215e1204adb90bf08362a7c72590b680030004150c30900410a7e07790ad008a00e483b80011ee50a06138827b21060d74850423f8592430a0ddc051022e06ea0c1c183000200841848183830604640028e1d047e2a8c2fe8020847f060c08b8fe702323dcc83b90c7047e0c9c25c828083071d740c1833f004103be1f880ee850300141529263211503be15080ef00c20ee2077d0c700b241dc2c780ef1fce0a04864829f1fce0014401908b054a0972193c33f00f6431c0c986ef0dae05ec5aa429f8a7608fe2c7805f000a08fc8578269054a422c1bc891c8503431c02c90770772074e2c4829e81df431c6d0907700a6001408b81bb141603bc85b908b21920a9c75287f11016101a002c3272116074c0028fe683a719d486481831ee610048568657134100160e990770cea432420090ad03063dcc01c828108b2195c93b8051218e0014501966f0b6e420c857833922f1074e33a90c9064e422c2fb8401215a164c14081831ee6195c15389e10b9610a43f986771fce22e48638d9b03a6017a193c401215a0a0433a90c903063dcc32b8677218e133c83b805f115a58d47f390af00e60c9a267c401215a060c7b98677218e19d4864859300720a0432b81c121061e94b3782b5085221ec7f34401899e19d486485811fce1004845805920ee0aac0c18f730cae017c1939635215d160622c84011416422a200c6752192060c7b986570cee431c2008fe71b4241dc02f82a7064e074e85781d322f1100633a90c90cee431c15484010a77016483b440183063dcc32b832707730f9c8574281899e060c7b9827f05021ea483b41d3899e116406a8183058a387481481d303923dcc15f83b900e610021dcc2470c92195c19390af0b9e48349f6886506390ce622c8ea10c920ee429d833920ed14ee1dc81831ee6017c26743b98772100633a90c88773100483b81831ee60ee4267c677218d100615f908b08b2060c7b980d51d421dc415a80fb00b249dc02890ad218e00bc74480ab109a42dc9258d810f66115426d933f07260a0420090c2877309fc0398c2086bb208c33b833f1c3a0ad415f82c721160de41ae90c906120b7c83b88dd022e3f9a1aec5c5048214ea187c80b27c10a861f98f72853f017c13482ab00e63f9a134c27f00c200dc187824d27ca1fc4267961c84bb05ec13d830e80e738741538073211508feb1a908b22f20ad40c18f73047e431c152809d1d4a19d43f8880b051e17cc129c4b90c5508fe70e83f70ce215e4958826903171b7c01041838316000483b83f7218e0f2c08c818321921c14850827d0dde1b5c6158ad5047e22f44298e8d01822a7c99f8fe6847f000483b83f7218e04640c190c90e0a428413e86d729521d820c1c183000241dc1558fe7054e59648454183800241dc1fb90c7047e09f485083ed030508fe08c800120ee56dc456841b1fce180c85b41838232000483b83f7218e060c0498095000a56dc13990830102243ca7784550b0233120c1c33f06f2428a000c3f7218e3874025930b2192000408c8df500b20b6416f856b0ada42b415a83ed030642bc7f38f2f109a213c405924911723a14845932f0382420c934864f1d7a129c85f90a10772296a0c5c3f32159060e02c830900360974841400180964c2c864845907e642b400080058852106c7f381bb216d0006025930b21920fdc86385890cae0fcc8568df50ad608fc70e800121164cbc0e090830b72060c850827714061da432288b710f6487c15a8004830711643db829f0542) (ReplayFast.packedGroup 6 0x3cdc002891b1f6d0a462a6854b0521093620d9624806f22047a08405006e165408b867708a6093413d889888a722047a08677022e1654153849f1d3a004c0278e6300023a0c2298899a9de3b2a440ccb90809203620280370b2a22046f583f100a63d0413f880d0fe2093408b849e901b0fc47a0854d1019220644083f11e81220615584050a9a3a943f8880da4923bac1f38f0088d70fdc7a044059b6e10146f583f308d63b9a244c2ab277d0f7e2db854d0a9609cc032824d09120f7a202c40507e63b9a202c40502423c5a202c54d0a9217d420d840524962134746449f854e3a744068a0b03b2293c773849f1e6d21ee2a68d010a8e11246834577a07e266413144c1867e43842bb86ac848b09141a984c0848b09145c847619e963df42148f86865f0cbc3b044759ae211d242cc6d71135215e1f981928dc3004c00e86e090ab0874aae484f812e115416c484b88aa1c6a371c6e308fd1e6e3cd8072905f057c49692908b8f057c11185610b8e4a42415c3f70315203e1e783f88a0300bc23885008fb35324aad861b04c5189e2d286268e63179438487308faf1deca3947b78caa1a2a27bc61918d1058e35f8653255a0f848b2816309ee59423d9c94d1f0600023d5c37d05520aac83247a9a18a41cc1558fe28e7b1e944c440739b861cf4039426f8f5609bc13e91528f4b1ea4137827d20151e6e3d2879b0f5210a43d5d12104ee436a3d4cffb04ee3fa23d2c8f9085226223cdc26f04fa402c2149152832b32bc0ca425d995e0972234ccaf08d1001665780048ee732bc4ff4125995e0492352ccaf0d4903ae65780ea8eb332bc3ac476f995e273a0e7ccaf039d02b665780ac8be332bc2f841f9995e07e2082ccaf02090476657811c88ff32bc23f41a3995e068a19eccaf0679034665780d08edb32bc42b4203995e080a2e0ccaf0b810f8e65783e28ed332bc82740d7995e035a098ccaf02611d8665790348ebf32bc8264605995e1812395ccaf0e551d766578a5a8e6f32bc8144731995e4042396ccaf20011c2e6578a1e8e0732bc7c046eb995e244236fccaf1b9d1b766578d828db732bc52c468b995e29d2340ccaf0db919ce6578a088cab32bc4254063995e018a327ccaf12451936657870a8c9732bc48f44f7995e13da323ccaf1219191665789028c6332bc3454621995e48fa30accaf11d9180e65788e0826732bc09945fd995e21622f9ccaf0ed91796657875e841b32bc10645cf858e3eaa2e5ccaf14b916fe1f98020848732bc1218f64893f128424f45bb92964c8418086c106c2025c16f86770dd516be10e863901c61954418458fa1c23bfc4b045878c9a3f620c5ccaf031516065bc8083188915fe2c785be8af708441098b79012e2bca2b1ccaf015a360a2b0ccaf044627ea29dccaf0b4e19a450c87310ce618b228cc49909360002282c32701a904b60968c5889b709cc1fa449f893e0002267c5af1be912b625c828e8953130c6584407995e101a248d3310b060b62243cbc508f302f461442e58a320b92236c3bf013e1eaa0eac1d526ba1c0a234c8e10de10b46168907a87471e24aba439f887e4a22073c09701ce0e7c1d1836a81e703cc2ac440784ba48c21edcafd1f0a2b32036c04b00da378a1e9c2df012e428a19ac0130e590c962d4828f8c0219d4315425d8232191a0edd297105649520a6ce270c321dec9a541418aea49cc13541279876381a006c00d04b902867b1922d002a005c73f400d80fe0f9c821800d1fc64cd483080a107ce410c2ca83f3024e01847ae412787ce410c09383fb07e64cec7ae856b006e09443f8880b24920f6493483dd086e15843fe84132036026c072828e824f129c254905325ca15b499d40a1877a1654123823700fe184430a86cd01421ff496d900b086e0dcc2de8065204619fc1ed400d80fe0f9c82183f31eba01840208595048e184400688610f821fec4dc87af04a202864c186cc801b165403f83e720860fcc7ae806105460f2c1fd8611014216cc2b185bd0b7600341ec84a7095212b482984792046047c093882505da0c944178875092e10ba093c0410272091c3f8825108d21b342d58a0c801b0f9c82185bd0082091c1fd843707a61ff436680e527c21ff480d83e7208616f480585630b6615844058881051e003404d8413082215ac2bd84db245a11b4009801720a609ac2f592e2814305cc0308041077a16541238ddd1bc2184476f83dd086e129c25484ad0ffa414c366901b08f217dc811811f04a257943f887f901c602843ec93fb0422050203fc1270836108c03f814d2076076c7f18407061a0cd2203cfe307e63d7401b902d04f6570c3fc87bf07ce121c82141db87e63d7499a83e720c2410c0308d85061640b20a6c2c9024e107c20d91c3029a0fcc7e5840702f6076a203c127083e106c8e183e723aa049c20f841b2386053499a91f700fe0184a4381db8616468a0a6c1270836107c8e1842320b2014c860922d0b5612748fb407f824e106c20f807f2386016488d407f80fe049c20d8423059240ea03fc1270846097402984071b4e076c092814d012e01fa203c127080e0164839440788460974a5384070b5e1274891440788460f3c12ec0591ff5049e30881272096141412e8059221d097620381272096184428285950556466c1f98fc107ce097403091ce880f)) (q (ReplayFast.packedGroup 6 0xf9c00585ab0a96151c0218e33090a0a440b984971c7e217472288910e86136436794c480870fc41f3800b0a96151c021886111260a4477c817309b21b5c1868eba8087002c913801700260fc43e08043090a05cc24b8f1f106e3cb4b468d9509da39ec1dc85eb0d15108602c83f107ce002c1f98daf1afa365c1eb88610ff625ec1868d8a87d311246a1427180d209c41f383ed095a36441efc00b0a96151c189831b1d6e38b436b817b197258cc26c4271801609c416ed3351d9d09c600583e905ba167c13d88610ff609c477184210cde0f7c769427b85221da2138c3e90ed20fa40058677063638b41558595062209ec1388eb71cc2171494242dd87d2002c77083d710c21fec24f8ee305ba114c6c8449f87d23b841eb8421093e3b4a210c00b0b4a216c43396210146108474594031db5127e33a84618ace002a1efc74129810b7677083d710c21fec2c482dd1c5a00f415583df0622398413e94e91d6d114e230831b1c590fa699a800a85cf0c6400542dd8636002a130c68902462872034c00b00d20c646dd4069893637341f983f100b20f9c6b991fd1bc237046e9827f07ae05cc3e282e6801701a424f82dd04c2370400583f31ae5098602c80688017127c16e806907e2378413f849f05ba01a41f88de1001609846f3859107ce1b446e98eaf248e0a4216ec06900160fc404d83f300b20f9ca8f96450da212746f784b31c09026e08b83e880d3114c04d8edb092a002a033c06900ce0b7204dc00b08a6026c24e8e0088333b4c2fa840c81a302ac05484188137162c392826108a63b8c2d3800b0a9a15249fa809706f60c5400293af01a236447168ed301363adc2fa859d0819162e00584530b151da61fb8d908e4b077c2d346659aee386470482910836000a2d4c37b27e9169e24f84531b99167684387248b17120c76b4505884610a4769449f88a60984005849f1dc60f9c1f883f31dfa3cf46d983d70b161b4492488b71d5e09fc02c8e4c893f114c005854d0a96127c256850507e20fcc77c8daf00c20f6442d886708123c3cb228483092a4cec78f8f631e591416256854d0a963b3c77083f71b2201841ec88610ff60084184921b1c5912b61f383eb1dc1127e229800b0a9a152c2a386d1093e0f9c1f68d91093a120c24a8e011dae3b6c2568ed3081221a444884d902f60c2c75b44ad887e590c8078ea6893f002c22986d10ba6127c767800b0a8e127424184951c0a3bc477a812b01424cec02c8eed0ada38cc21192e3055632c420b8cb4893f1b442a6854b0a8e0f5c430885d10b61fec448886709b2102424e8483092a05b424f83f30232380476d84a98ed24bba24fc5d307f2016490d8e391c8a028471f446185563a92229c499001509860058453093209820ddc54d0a8e11640dd844b08aa34a40608b0488a7169c0058461051e114a230c3f107ce118424e95091c0911861f9854d0a9611841eb83d900c236ba230c85b2492219c45b80a308c211ac74c44618b6e1182235c67503a511862c585a70da2177c24e86572a12498c6fb4453893a542470442618a9a152c25c826107ee0fac6c88ecf00c20f6442d88670cde498c93d84199d16028c76942618f423734005854d1dc21b4420c84570892098438286ef1982301c0618d2a8833151c20c87050dde334458880c11a7110662a6854708b2113431686f7038a353a19cc67510050aa63cb8460854702e43088e870c5a00de3aa854903d207c43a6854729be49b46b092cf1619002e01b8f45001612b478b408b87ae2184021c7fb1971002e01b8f4500163d041fb83eb0b3a19bc6db8f010522216c433926301463a72005c2a91bd6002c6db83ed2cb23c0474e83d72486028a005c4531dce0aa46f580431ca200dc7a2800b1d3a028c925884d1d1a10643328f368017010c728827f08a63b9c2cd82a91bd600dc7a283270a0a0ce438281b5009e3b2c00082a30016022a229c2a91bd600dc7a18f448553010c728854b007a0aa477383f307ce0fc46db8f011e8209fc1eb953b10c2216c3fd88671d4a0304b1042a98b3617ea0ddc54d0a8e11542258cbc808700dc7a285a90a8e19d499b828f1bd6010c224844d0c5a06ec93684a9006e3d142d4828f1e2e4cdc6f5841d08a506ee3aa854903d207c43a685471a66332c586893d1ac1010e01b8f45266e37ac2d4828f0cea15342a480430e22537c0dd8cbb1a4e030c60141bb806e3d1433a85a9051e4cdc6f580430e22115c78b94e11b6e1534298831529de3cdc97c80011d9610840b88b86808715342a485471a8e32f4694862d018649b46024037808611ac78b83e71dce00dc72881bb1bd610a421f854d1c423a741548caa88d700dc728846b1dce164c20d824d10ce2144b398315000111ae1f380439e02127c6db846b249221341f98ee700863cbc6f54043893e36dc01b8e51062a0004021884d249211ae1eb846a8087010c2c983cd083610942478f171e6e0014794449f806e39442a6854b00c20f6442d8867093e37ac406824d03763c5a406c0371ca2127c6f58051246e3b9a24fc54d0a9601841ec9249109a00dc7288033080a114e02c8ee6880b164ca5d4037880a203477380371bd610a42298f0124a60a42229c0371bd620347738405115a09fc1f58f40806f203477380370fe2045c925824d1e2e1fe44298e8d084a) (q (ReplayFast.packedGroup 6 0x3b8c173849b1c3100de00180170172002c3388461032e1caca658039006e035201cc00b0a9a15242a38097089a115c6a38b95272207b2001c3f70005001600b8e09000a3842001c00b0b3e00b400c801700063b5c6c8868f0522216c43380391db6001476980a31d16090ca6286770be104569fa8097088900e6016849705ce3802001c019000600e4249811c8073000c2c9861100320f4400b800b0522492442688d9084a00e412081151e0a3c6c24d80ab22c2594c70684450be6013c04b845702ce2e7208ac0390b8a0904030800b0b3e005c347844f09360454002866506264fd418d8ebf02da272c71c411580161a3c12080171e1238440558609009e4b94a508dd90a0213e408a865480730a4443087c1002e002c0f4849b007200140d340398522126c43087c100161994735831300723afa0f4c29110c21f0400c800b1cde126c01c8e0d03770c4c76041a79c2239d4189803902e1047600b8da31b5200146ce40038a9a152c2c9841b049a000c92583d9109a5402034c0170016045c33a8567054500b600585ab079e005a00cc4810016121400c806904c200b2034c883246a1204005933507ae09ec770402d860e4cd47514019802e002ca538e00802f069c005802d00d200642ae811d05ce005c24d8e0c834f120400b411d89d6587c19e406985ce114a016c2e7002e00b4021c49b093d00b600c81bb0a62156c173801700d2002c0d3841d2c42492c4268f31093612040218e0d0b3e19dc276811d2ada00b20ddc01900d2005c2a68549034e10742248d26834f0b9c2168016805b0b9c00b80691c1238642c985fa803300b400c8537001500b600c8069005a1164225854d0a8e301469480bf160900b62a68547005a34a42a381a7005a01a400c844d098500b600581f90ace00b20d3c1a7012e113400c82e7002e01a42a68547180a34a45ca8427027e38420d3c01900d2151c075c4cd1961010e17380170936385200cc04305ce005c1e587550a9207a40f8874d0a96151c00c8e59037600b46998d2d034e03ac0f08afb044e21ec9058847108a1f4c467844b07c2263c69b41bb8032002c2a485470b4a1d043178b7d0c024e440fc8d328033010c00580190e7e0ee200cc00b2a26010c2258507036a005c034800b0d361d543a8854b0a8e14d41f481bb1a5a34dc69d83e100323c4c7ab858d0bf500660348017007e15342a58593080a18642fd884d2a36006477643e98a6a010c225854709d651a41738017079612ca021c2e7002e0f2c034854d0a92151c6a384471a5210a41f484eb0a6a010c259cf251c31010e034804300150fa62a685470a92351c0d382e700d229fc1f44453802e114c24fc4931c21114e24d8016888f151c2a682e7002e01a4694841d085b126c70443b9889618b2138c88504c107e600b8069083a109c78441bb802e01a4005841d0852109c78981971e1105c62498ec4808718040dd8626805b005c0348429084e3cca00cc0092c4d005e034801704e2380400c804303f205c4226844b085a0ee40cf83e1001600b4a8943b9836a00ec2a485471a6634dc29a8d3b0c5a3b8c24286191dae0ee42758ed2885b005c1388e010843125c76d417183f201a40b883e9837611720b8c271002e151c0fc854d1c02002c04b8119172a36440b8830d1d6d07e60348271002e0064021854d0a92112422a94df0e223b8c0508d491a4e185c6a540439c02002c2a681f90892115c1f48bf3027e010c5c343e98a9a0fa419c8ac087d3153406180bf15bd07e6005854d0a8e07e41f48c0483f3002c2a381f917f20fa60db85371db507e6226854703f22b0c19cc0c1005107e622685470186133200cc0690a96151c00c81f918121bdc2268d2d017e2c1a0fcc54d0a96115c2248c011a4a02fc5814019802e15342a4854b003207e422485331a8507e62a4854b0a8e355437b8535089634b46ad862d2c6e355a00cc01704e23b6c00c854d0a96115422494df045218b4692869103c1028629981a704520782021c30d131500b600584851dae1a3c27585051dc616943098805005a023200bc2710086005c28381f90a0e396400583e7003216ac05041f9808639642a685490a9608a40f081a707ce1124a3d948d1a85028625e808d0726531200cc50700d21d542a4854b0a8e355469686f7034e10ac225844d03c2355c58382272b4a344200bc2710086002c2d5833907e2016491383f307ce004c00a80170032108405083e907f6111c0fc842d089214cc208442d80161a6c3a8874d0a96151c6ad87230d8a10b20fcc1f92ca23922216c54b0a8e34b437b842d0896185c6ab44478e86002a1f4c00b0e86002c2a685490a96111c3578e490d1a07e47888efb07d1111e2a685490a96594422383e90a71111eb288533034e3bec28186f70ec61d9496585d122ca0d6c13240a18016489c00c801707ce0fcc2d583f100d215342a3968d1b2a028427785330a6a592c28486bf011a081c5de830d088e32f429d8b95055629847644421801616ac2a585471bde38cc6be81730522121442e8e3f11225a3405084ef09b214d43678508867301a40058339062e391219cc33907e636a41f38ef5052221843fd8ea507e23cb219cc2a505563a5419c8f32877358843e194cc81170f9c702404387e20f9c1f98059008635dc7028e15011637ba021c42100b2) (ReplayFast.packedGroup 6 0x2fca0cac19503b906b622a8bfb035a2fa40dd81dd871e2ffa0d6c1dd08aa06b45fa8bfb0f12025c55f821d177e18e40ed8be30682565440c8909108609e49dd41db86c223441fb8ff483771e7c2248bf30c723384283838117ce1bf40a68028834f0e045f34195977e0ec401481950b062afa0cac77b0c32065446988cb0fa6231c2248bf301c6502458f944f0042141c1fb843b1e310656a3781dc82572fa40d38be9032a2ff435f966b035a1e54afb845503da0cfc5fc812b11ea19b474f87390bc906560dd8be880cf07945fe806708aa07a2033c09300ce0fb4040406797f607945fe8bbf00f65a745f1806706922f840ed8257100e0a0a033c22d03e22fec0f28bfd177e025c55f807b0692019c0ca89cd17f10796116836907de2a3a033c39b17f62efc04b8abf12e625dc03d815f094e1124af0892d17e62ff47cb86b10c721e044928f4900ce079446688d300522024416887d05060a141918e2326de49a412d824b0d0e17e46c741f1812e2afc0498095033e036c071862117e606ac1f08832832b2ff41168bbf012e2afc049809500f6067c2838e1b17f2087c0ca8bfb1f2e24945f983e11f7a02045f1881b17c203d48b280cd0c4206ac79d4195845a06545df931f02be00a4167939717c20ec40c88e31062a2f8c12b9003219e0aac33a913a834f2efc0d3833f069e2ff44cc81ac834f025c55f807b02be069c5f98449283e2fe42688bfc83db11545fc815f12ea064c0c78fcf067e08b45f488f50a0e3a7c1028495092e1344384882708de00045fe8e1f0d0106ee0dd81e989a22fe20ddc45503760d3c5df41bb83763a4c03d8097157e069c0eec44917e506ee2248097157e2fec19f8831108a233c5f98f49177d06b65fd81a582be025c55f890707a20694a0f8bf2834b1e2471181a510fd069e10e80e312124a8c1ff874b0f962ff443b93f7120d06863c280e310a9065e0fa892082f7182c69884c51a7101be037806b045a05c40c8935325d605642ba838f263a54dc6c98799020901be035819703ba01bc0bd4197829206240bf806b05fe065c0fe8264832f01ac0248189045a025c0cf8197058a1b720cbc049004a08b40bf818905fe593418a806b0282025c0cf80ed0c2a06ac23d90e9071e061c32280ad058e0edc0cb87630e5a3314828848322ee4174152911e832f03b49d985e5208e06b2037c06b031201bc162856904ca0bfc33d417b8092025c0cf8615071e06ac2a04171845a057459c416787a24592092c75d1f6d015e00e8056823b5944347953280e319dc08e845901aa0e343b880710f2a4cc4377810508b2067c3f28021041248c208ec67708b23a843b8836506ce428c038879507f2014c505866d2662261c39692271f3d01d63c2885480e301c43ca83eb089659f468a94dc80e3116403a80710e6e39e208ac3b105f226da088cae9000a2b92068c44301ed02e617a82d8804f1b2401340a384da4a2a045c3310b9a09ac00f864680130bec004933081130b0cabb407781324cc2001c003068901a6001871680cf000c927406380061faa027c0030f69010e00187e6806b000c457402d809a489a00cd3531645005e32a826a8017134c65840098eda0daa002c4d71551000e002849b0006005c0058009294e3b3a004c3e7000a005c005854d0a920fb42568d91006a05cc00c856b0b4a16b47718e2d04fe32e43f887f924961efc044839f0012106200cc3e7000a0fb46c884851dae12b400b802d00323b4c21f929b09d6108201cc2a71d4900b600281730a96151c43688690ff622440164019803201a47714019803200140b9854d0a92152c2a385f5081a00244dc87bd0f7622443f9802d89b21b5c75b8309197238b200cc01704fe49d471640058006001400c808b1c0100660028017005a073400c957b006f025c06a4019802e073400c8037002e073404b93ae805b001400c8017005a025c0cf80390086070c0318728808700140168097033e005c027803908a2059201cc017001602940538621060e4ffca5380d11dae09c4751402d802e00b40ec957a805b0064016803787ce002c00b804f2b263b5c18383131d463adc00c8017009e048c3448261110e20a41768321024a01dc730402d83b2005a00cc00305ba002a002c2e7002e045c00c8017005a35dc01c81a11c32010c2838037000900e60168d770006381400b854d0a8e58c401c8e190e0a1a740c98dfd01aa05ec93683b9172900e600c854d0a8e00e42498005083634a201cc0031c0a152c2a3843f07c2382420d8d2c806f2744431824c805b000c1f68e0480330b9c2408e0c80070f44001802d07f2000c00b80670072044470a80191e3e00dc1bd93f509263cb2033c03707ae492445b85b70072006400580671c1a0c5471f80a30375019e00b8111006e00e4005806701720c5c6f740b9802e0c541bd93f509263912033c017022200dc1eb9249116e16dc051840700cd028e36b827d25b1019e01c8037002e05c42d48dfc8073126c01bc003005a005c77083d710b6219c0688037007226146c84039805a005c0018ee107ae216c43380191dae034401b81151c0221843e0800b00c226e413f83171c5900de01680031dc23b6c01b8d91092e0f7c7004037805a000c77083d710b6219c00b80d100323b5c088819f288a125c700806703cd000e001802d006e))))) (q (q (q (ReplayFast.packedGroup 6 0x4f0c5c642c385862e4c034851f17190a260348b8d05862e4c1448b8f1696160ca188aac84f70854293861909ee1d3cb4d406980d2000c1618b9305122e3c2248457170e2ab431c80e3285a2d2a034c38d00d20cfc87086ad03e707b47fa406980d20a2416e8b8e80d30b0c5c98289171e01a41c68b79166a115c556821d106207cc4208b91118e1e5ca40832b0a0e291c5c54069871a2de41cb8289171e0b0c5c9877b0d361a7c5c8879708ae2ab4224821d170e18e413d883110324d9c41f85d305a201a213dc33f04f50b4635886e885870b0c168826285872d2c1c78b7905122e3ca6f80032702211446787890892115c5c382c315590b7631c8449170d0b4616894df05b90b46168838916e10b4616882dd8726000c5c68521071e2de47588aad12921d7c81f42d184ea1aa414f8b8b0006115c556819905122e3c28a838f16f21e245218b4a851311545c6844b170e116455680e305a20e345a58003059e02f40de8b592d4e2e4c144838516e10b46168833f08aa15da168c45504c611545c68b7923f6211c452854516f211545c6878b0cee1164556821d12920b74168855885bb1afcb5287951272259c35385850bc90b4628f8b92858718e40718e2713ca2e4ca6f8002854b020c48442a390b21b3214ec2870e29009601280a9130d0a5630b87d68523126c01c40d5821e0352147c04b00410a1610e821717010a0e82d82a522e909ee87086ad0d82520a13cc6bd0bce4052138c76f1c6909b61bc826d07e647fa136cfbf1fe200ec834426998b22e341a68d0682e705cc113410d803a004c086810f282a17f20e9c67504ea1172058c1d3016209a418c8a4a84d3074c2df8ace816302c41368268816300e40e980b104e2303413c82a50942457213cc1d3016228920e9c31704d219d40e980b1062a0e2a058c0b104d109c613486750a9e09a4136902b0926409a136c67503a509a644d8269062e5162134c26d04d235fa136c89b094a0c541d0426980b2226a132cca508b22b6a130c11908960b6212dc6750f35015602580550325095e04b837a849b046497b41a9812602540d4424b817e0ce20bdccc502f603040154249844221bc5f642438e2a1042120c7ff03d904de2388136844f1eac1be9075054a4222102c10f0c99080e27d81f98a3a14a463d4135854e04d20fac27f1eb1074e2df862d03a619a425c870b071e0cd491641f199d251dc6a241958c06192c1fc40f181e218a40ca40d781ae09aa077c21f01dd0776070810326ae522a0d2c0bd055a4afc40b419595aa2bdc1a08af08257165415585e8807300e409580b1213d04ae0ca909303ba069401c81f1213a16240ca909307e604aa0d2c19507e2424a0cac195213e06940104195807206540f8c2c91fb906563838f69023207b4214803f0b261844202884d10a2202c46181e9210a07040ca41ed87ee008201cc039037628fc02c803980721c1c7b4403980723f7483381a507e6427c849816f091107a691e81551d0900e601c90930926426a0ddc317000100e60dd909707e2427484d83f307ce3da40c9909503d2529c00086ef0da200e4a5584a71e86427c20f871d173a0a7c6a04039807207b20f4c1e903db3d0c84f41e987e242741f3909507e63da401c8eab2956426425384748073045c02992f1210a0fc484e83f31ed221843fd803903bb016483341bb815606b6029811701a5069e5cd84d51aa50696a7081a707ee0b441f981a52125069ea709067038242143d08fdd054a173c0d6909d00d60fcc33a81a71f1a18b42ff860104d629dc3a291991eed06b608c93530ce24e649588579058e42f447d41a78cea094a0d2d067097211ac3d0828f210a3f7484b82a52b7106561f99093213e069484f907b213a419c0ca84da834b0fcc84981a51fba0fcc84992750b5a1a620d2d07b213a10a426d9067009652f434c419588523f7421282c9213504ae7b482ab07ce0fc484a826921390316b508b4106a2314205cc3e101ea194c101406783320a24124400380062fd426380b8800702e40018bf900ce04ac14e4067818a2c7c033822d06c64a42062c00317f2135c05c40038006031458f815f00ce0d8c99440c5817211245f9845517f6031455f8dd1177d000e22a8be9018a04ac6ac80b90f0a2c7c1a883ad108a233c423887d157e11245f980e3094e25cc4bb8bfb037618e4a37938f29ee388c42a85f50baa17641e894ab013e39c442d923517c6219c45586ff0005031604b8b1f0172135c22b8bf881730654ade80b906ce2ff205cc1952b7a2ff40d38bfb032a02e45f481a5035902e60ca81a717f6025c55f821f0f0e2ff44ba81e517ea02e45f980e30c7216ec0108be300f60254049839b02ae1ae495189cd0f96141c43b804f006a4dbc37a84e107f628dc5fb40b997fa069c04b897505b208b43cc809701ea194c2dd8021012a024c36e80c50ec61a2c14a83ed017103163cc80c4834f07a40f6870703ba116455f8195043e4a8c3e59297059e00a45f093e90512069a0f6c459157e07745fe8bbf06d22c7c041835f17c6065410f844b17e64a8c22c8abf0f964a5c47782cf17c107760ee81e988962fca0eec459157e038c0ca8be90f162efc3908b1f025606b62628bf4832b2fe422a8bfd17f206b458f8bfb032a2fa45df834d08ae2afc041844903772afc5fd87891212) (ReplayFast.packedGroup 6 0x501c0af85ed06163a4a0b5c1b3039600a40b5818302fa0c7c5a9416b8a4206cc36586bf19263354ac4816a839706cc1c8817d08822d4a0d9ccd70a3e060c0be8b5303ca4f0c652418389a233520bec183039632940d994df19ae1dfc10c920b108621043ee88c703e2135466a879706563334523869b05520cfc1ad8c931852054c0fc849d02f907e6041845715cd07c60d994df19ae14a465941b3805206cc66b81cb194a3a6c42387e303e2324c1a188b3199e115c573852d005204dcaa741f189aa33540d981cb2a920e520e5c1830396135466a81e183da1ada0e5c36509aa33520d9c16b074e4df40c1c4d3199d05ae1c78ca482830e0464d4137849602f465940f19d3e3cac25a40319e1600c202ac315046603c402c8055297a262c0c8922102b215b464540f18b0608cc3cf855f08aa0c5418b80590042012c9038f8b1e2a0e0432781b309de3eda06cc0a5044e12846d540c5842202fc14a40ab81560e4c055850701b207e409b852915ae08a4425845518fe573c6288067018a11240784137871a02aa078c5af18cd036622b82028157168c2958dd5178614445e080ab0d5209d414f40ab9baa2f0c28392f900ce135458b402f9f163c54026806b005d02a6613850701520e3c0148c27185a510444f87df0b062b1c4c8899501560e0460e86fd0c7e12749a140ab842a141c0b540a9a786307a015c02b0292006c0c9402b909605241c38393061a0be41b38cf91a3a346c37e869f000202a428381cb0dca23a49898485107a00ac33984e701b2345a054c1490031014e0a4822303c223fc34282010eb1006e1c6838700fa088c04b89d726620b7c324801b0cf2170200dc07d012e0b7c015819f13ea4cc4111813700360e4c1c380a90532171c0a2807b13ae212c18e8d9500a6025c0cf95f70d56242a029c0ab0b4a16ac777848d0956014c15581fa81570b7c99886490cf21b7a054c07d13ae4d4c13586a50ad2173418e94dd0281006e0158223026e025c0cf830900fa171c02c9221062e15b40924019812e067c111813700560e340c1801900360b7a029c1fb01e219744b0812b242e148c07f8c330fa221149ea8ce280330064029405b8dae019a00cc097033e00ac111964d026e00640c1850b040e0e4c1c689d705be128c0388d9304d5014e00c8097033e00ac11181370306034c11189d70c8a0974055815f063a26f43d94019812e067c11181370056060c4eb819300a60064135920d0ad2203a02bd11304fe3f12029c097033e00ac1118137030627cc054939d071a128a015c223026e275c04b8015012a592c9ce81932c820d8c015838711fe014c940805a80570254b25819304460d8c19f9641002a275c42580970a0e0e1c0158057043a0ea44218847105a1f4c141825505be23d422581f101c605ec0804283a73a025c02dc2df094619e43714057812a592c0c98097109659041b185070056077c02b805b07960e4c1418ca709a2328a141c2832626346a141c21f02563c0c0bd8559113e228c43887d1086a51e41c1844b047900ae04a802b032504de04b819f0dc100ae0a48223012e067c370836706c605244258097033e00acb25815f012a0e4c17c85610a72036609b84fc814b26ac14182a705564062028c649130d006e184845900a2034c05280d9071a4bc4251801b004104ae3c58ee48213108c09540d182120342045c75b01150a2635e846884df043c95b4025802a009202bc309051d004e00980568413083c2bd41bb862a06ea089c119022507f613788f88133067c04c41cf84e615fa0aec15d03f906f60e780ce830f061c2e1414182821aba0aac09706d504be1d8889a808b000c0168097033e08cc3cf838f06c6213c167844900421b0c03d809501260fb436e80452d161bbc0828208808b18b40228add196632ac7c98cb4808b02f40228aef15fe0d248d44045817a2bf430c8b00806f092c57480c3158900c61758cb4805b0ec401b8097074e08fc0188097047e40b401686d520c100b611983191fc60114829848f207600b40c94045931655446ca8473025d00c60b680670dde008418b83f3205a3fec81d859b008a00c2033cc5d1856019c63c81bd02aa30c41678c7d051232041668ad501820b745e3884b167e085c16a42dd8512019c63c81bd02aa30c416782cd15aa31f461580c11902084416ac55505cd0a260338c79037a08cc4cd806718f206f462e815518620b3c63e82cd15aa537c615861b178e31d4173863901c60b943a4862282ab019c63c815508ae2b520aac06718f2055422a8c7c82ab03e40aa41bd98ba313c0338c79037a0b74144884b167e086463e82d519010b9e2248c6485bb313c0338c7929be2f1c10981bd18fa1e24905884705ba2b5429589ea85bb019c22b8c7885ab185c29481eb9fe642e20dec06708aa31e2033cc2b05ba155c03385e119022f1c16a8c7d08b22b540de944103d6190444f42d580ce320416e8bc704f630aa033c2dd178e14840338c7d05aa2b5499c88a910920e3c9ea8c4e85ab025c16a41a983523f1a033c45915aa317461582dd178e14949e18c4f13d6208441c82cf18620384033838518850b761c68c4f072632049e1852318b90b46291958c85871df48da428999022f1c161845705110b0e63e8c4f15aa4f0462e4289989e31e42f093c280d30b0c1448b7900d2)) (q (ReplayFast.packedGroup 6 0x46422c803329b2372448e85b301f201a45a48b8516fe25045bd894509d226cc36685230c7252ac2ed814d246a0f2207cc0f91946328472d821b0ead03e6274830b02e500ce6288c451666312c6238c1f0156086c31c84f680230fc4004818102aa1bbc184811b0bd60f9c043808d03ee068c22686ef094e0cfc00893a90c7200cc6554011822e1b3c08c845901f2124415a8011020e53640ff9215041647e47e88599103d082ea9495ed228d07fe885940d21b5004608b833f023203e427489b30d9a0044185826d2a75068e377811908b2004ca6c811703460afc08084e90d9a0c2c13f95d1044d046e1f880090302055404386ef0612160c19f83e7089a115c08c809708b2046ca6c8491123a0ad40ff8cff08ae025c0088e17275200ce22b863904d6197c66140118232045c27489b30d9a09fc03083bd0bb6175ca7693a91ffa43ac41f86390c6a00cc11d809d106a3bac349886110220044174829283ff115c289411b889a115c04b84590026199c3898c6f015623d459d820b18c1021e0aa818107ce113400483f104ba1bbcaa28f9f038a29dc70383090e8e0c2c1c485830a0e0cfc22b809708b20e4c04380130e26553447a8c60810f025c35e84570232116407c94d9022e046c48e808703fe13bc11589f082ef025c22c87d882ab0a540aa83f10302071422b8459051e05da0aac15505290aa616d8d5f19d90a5614a8457012e116467f861b13e10a9e82b9054852b115c04b903f012e01a40c083f108ae11640aa81c5051f134ca344283848e0aac27481c12c2105562c181190bd60554010427580d2134c683426b8c7232f212ec58307ce115c04b85a104ba0552100c2012ab5060608c818084bb39c41ad8b9c823b1afc08e4253837e520a122c4ff046701fca11422b93661b3411384e9090a21ca105c21906e1048e09182ee84070274a0b8e84840302344f841d38a323e920bbc097045601a20b7c16f078e180421e820103a619d4192862d02ee28c40558391047e40aa100c00902dd074e08c816f03a605bc1e386010896094a067c049019e378a0fdc083184107e6306863c83e3007400a8de28197091406541cb822e54920e3c0f50c7506fe1fb8180837727ac44a41b181e2150c316905a832711ac058418f8efa148c38f400f904a33f433f800f0fdd052e0a488fe82730d9c0104133845e5222077cc6d0729036e071863901dd004e00981c7071a2f140dd94da8027004c38d8bc48027004c63580db098e019a06dc01318d6036c2628c7681b7036c19f81bb03262b4c2248c6301c604cc63f81ed22e504ce0c98ad318b602fc71e8c4c81b706ec626822f0026064c56983670892318c62d80e3017e051406d8e3d18fd036e4cd86a922e611dc1f8892a8027072c11780130d7e0d9c4174013839606ec117815f0d46019c06d833f1872262c73892730d9638c43fb80130296268c09940db81b6064c56981cb037631340f88c7f0a5a237c42387e308f206fa06dc19315a608440e581bb189a07c463f852d0d3e07e4639877f045e057c09c898b031e0cfc03d8e5f0dfa31040d8862101b623cc61441f98efe1bec4a98e5f02720cfc4c541f1874a072c117899b18e6316c0dd8c4d00ce1e141e28c28839731dc29084d100ce07949e18c4c838f064c16f41bb871e06d463f83811882064c5698487042214b49b587e10fa2064c5698449280a318a0c9c09708ae536a0acc0090e0902269778020808b3654458402d9c36115402a820b0f3e08b40c8815900fa065c3108193012e067c0b883f30922071c04a83f7037602dc04482bf008a1bc436d85e505a600b40e58eee808b08b40c8815902e21e7c0c9807d08aa071c04b81bb033e025405b80890c8e065c2fe80551c36212c31087630b9640ccae08540805b212c016879b008a1cf20e5c05b03fa1b5c01841c79c36115402a820b0f3e08b403e8197032605c41f9849108920fdc3fe9601208e1edc207899b09d6123477784ab0a2e056a0ddc097033e02542488a39016d06ce0f680210b7642f404981b32d161b0c16541b3a6a604120aec125025103ee15a80fb0ac60b2a0a0c15d2939049614682ab100101b60948309099e37d42b6811905b201b411686c3062a065c310812480db04642678e9106121bbc02a804b049a01b46f1805d028245548e591db0b7a2e748ed84a707ba49241c6884d0e023cbc830418389ae309a0a0c6ef0306050402d4183862a14648cb414184ee451424d81ba8267083409986b48253050409c812903764492094c12907ee47e20b5c27d00cd04a60b591ad0ba609f4094416b87e6116c0c4837e82830fcc28c91cc8253519c377806681af165489c40098b42160c00440878236035c17d400982521ccc39d8327012e1164042800908b2021c094870306161d14399830d0d7e12e4315860114f61eca006c00d20bd0406080816b1f51040604b82df020204de1c680288203060c04b8ae7196606d40e38101036604dc2248cbf01c61a540cc81408367335c65286071d3504060da809715ce04dc659821102d6331c0d98ccd089232fc07183fd02024d645b541b3845e266a0c1cccf02d61314663417d8a5e27aa0b5c16b199e05f45a981831c36141c3cf809715ce212c0148211045e0e3c1b1838119ae262c64d84af02721bf498b8cd5274a264a0c1c17d16a6) (q (ReplayFast.packedGroup 6 0x12038c21d0329009674381df03b20064373867700e219e441182d9080e0ec4743836b05f2009410380ed058a03d41f281ad07f1009637388230c920ec439b8329065a0bb4012847e823304642c340d982320dd2004c00901b10446004811080f3002403c40f7801203da0d4c11903510bfe00487668113002404441b3801206ca138c11904e100de004803685f7046454c4249801209220bdc00902f507a600481e885ef0024254412d801204b2075c00901d508fe004823e85eb046451741d580120752177c00907b50af600482bc85db002425142e9823238d2173c00906b90b960048a308537002414d41658012059216fc00909990b7600484c285b7002419d42d980121dc216ac00915f10b4e0048f8a859b0464510429582321b72149c00910dd0a3e004969483cf04640f341ab823206aa146c119127502de08c80b685170024a0a426d8012481a11ac009046909ae0048ab284d30024563426580122b32131c009157109760048aca84af0024575424180122b9211ec009155108ae0048ada844b0024574421b80122b7a107c009156d08360048b0e8417002457d420580122bfa0ffc00915a107360048aa68397002457141c380122b820ddc009156106c60048ab48347002456b419f80122c520cec009154906560048ac28317002457e418180122aaa0bbc00908b905ce0048af282ab002456e414d80122c4a092c00916150466004819e821f002416f40fb800602f427940d9806e0a6c12580c3069e2af200dc2172b16020c06c801b1982322464a8ddf0f95036610b808309ae006c64887c928d61f3a069c28d024a1f52066c78f08961cc204bc33f037502460db93c280ef306c616856f138d01462908002809b0124087809106f6378a017c67907ee115449a903e803721e423e4005809a01dc1c68455000a006c0a4822319a2328c3c2845915ca01ec22589d7197a1974484401b88aa3344651878508b201ec740844b01f50016026807708b2006c574800508b2013403b801b0cae0e341328149044600bc4eb89ee805f052447a85070031006e225801b009a01dc017845500a2487489b4051809a01dc1c6807b0cfa014404b8099843e502c95140979692135c65340519982135c5a6404d871a4cc422c819f012e033402681bd0131013622c819f012e033478a8f8b005e48741c6807711ca19d42258455009a01441f980d30ffa0462026c047009a012c148851a819b052404980cc812f006c03b8455173901de1c6845508b21e541c985ef126a1bbc34d801b06ba27c41c382a70aa640fc30e84df09161bf436c401b8292006a017c02f08b2067c035838d00ee006a017c459033e00bc201824d071a4cc416281c100d601dc33a811b012e0c740a688e5065e03620a6c11b080609340e084550cea105204bc11b08b2067c0178403049a0704035838d00ee115433a80971cb20364095881d2411036606c8c1a812f046c1c98459033e00bc201838d26620b140e080968257226c89b40978a0e11647c584550cea01ec1f68079016204ac89b95fd076501e660d80791af2025c870412b81625494ac5411b80d617bc3ca81048233549413140f7815a03dc37541179fc60aac86241139b56126c11340fb99462b944848cbc81f3095c0e681c30409039e02480671bc60464b4590bd020a06140bf81b3058203ea05fc0bf2809035e278853e819b01f42e340978256485a042c36710ae0fc41d540338b32035a000c48509060002011c5192151007e2f18022802346b48cb841b233d00260c0801100120334019809708ae0e3c6d8811908b2531ca6480f90042045c18585d301cd00460668085002204643c680210616044c39a86db032a062c35d86bf003d044e08c80210616004454f401f8226007c6454117ab5a1982085c61b12b10336019801108ae025c22c80cd021604040098d6b181e2eb410785831a321dfc905834d108e210443a8813001211346a694691a6e37e4061852f05663584219828707f636240e5410b819a00cc22b809708b21134a348583022e36c408d814d04d2042c001414d829a51a40aa85b5036105560f589db0a5e30120a6cd1d1aa2276c69d411b984e328c5a88cbd069a5532085cd070eee34a2066c5830236042c0198459029a09eca208527113e4f0c43888c7019a34240ce80c3252a129421a414d812e115c6d88459029a2fbc00189c30c7211345f5414da786148c001411b8066160c04b84d3170a514c9e1410b806600a40858c2d0236160c654411b812e2d5c1a688f50a4a32da085c0330052510445488491d36160c64f802908b24a7c08040cd88b208f2019c459019a160c019839302b500ce1c9844d0b420cfc066845708b2004c0198c4b2a9a3182019c4590026115c04b803308b2004c47a828b0156314a083c2f7196103e622b8176819b16841868393061603340ac801108ae025c22c806909a651a41bf40cd86160c240ac801108b203e41868117070e042c248908f061a004454f82250232116496d86052406083412080cd081e13ac31940f9822e0c240ac8011023209140ac8119070e4b6c18680e706b60e3422c80f9241a2ef417d40f9802204641fc408d892e12540004087912e4312008c25d010e05540c083e700120fc437783090b06046c2f5808d03ee068c0088009089a045c04b84a708ae) (ReplayFast.packedGroup 6 0x44c40398311021209a43d387f10422195c90f924b0922102415a94d72849003e2df8021017604840079159002a00d410e919522b243c4813803d0077124432b8134806b0054090902701b605bc01a824b04d21244998807308aa19e41c7806b01ae028a01ac0050921005610e91950242409c05090f0801f534c2df8021017608748ca90f1006a0484813921b0fe2487c06490f10242409c10e919522fe003c024803924361fd446187f90f8e1fc4405811f002a00f41fd80db1e72464c11b809d0bee3a1415a8063013e44c42dc805d0075027e15a825501ca098461140638242409c10e91951d0a0ad48788f3900e607a42489331272e05bc33c83b50ae6383cb2983e2801f0484813917f043a465406d90f11e72464c03187f10ff21fd440588c3001e01cc4c1953f22b259540a0400f826601743e3921f10160484813803d046e003c01c811f013e456404e85f71d0a0ad401dc03b0271027e4c189df013e44c202ec82507821a2409182b706da4b6c8ac400f904a202c0909027007a08dc02e82b513be456404e85f725aa003c1e084dc801f0c648cb88f7001e0b8c09c405d807a23748ac898325b602d4898836d1c6e048c02e81e7231d03268ac898313be44c4039809f856a535c08e4063843a465490d90f0806b16fc01080bb01b643c479c918d006a409cb2c915900c60944020809e80c716fc81387f100c63a1a04fc04d0071018e2df80210176036c002880b11ae0ad416b40358b7e008405d821d232a46342fa83bf22fe036c8788f39232608dc75a803d233a027c09f9159029e1fc43fc87f524961f1c461840900c6032479192450c4a038c37d82110206196c32c94250f9600d42db86830fdd053e8788dc5038201ca09fc5bf017643c410e91951e72486c3f887f51016230c0f44139a31e46441f684eb23160ef42db87b10fde019433f9131232e527478e9550826716dc08ec3ed2315036e06d87a10325036e28d965905e502ee2df80bb062a00e493a85ad075d02ee2df8021204e0fdc8c9804b297a465c37786d1035a001413640b9a26a43d4139919a81430ad446e403b885600ea031c423081500ee0db803b2a1d017e6588cb702aa27049ed8c98809f034c42f80a4805700ac686804f00d2018c0b984491a02038c425800308aa342431c942d193d00ae02780690056340c02f8062809f00ac2648d028057013c0318173089239c468083d10056342c22a8d09188a12ec711402b809e018c0ed80690056000c10481690d9604fcaa486a106b633dc170896d287a3432015c04f02d2018c2ab8173005608a4034821701421e5c73884bf06560f44acf954722f205ec05c84551a02509468440a180c6155c0158c4500d2342c05084551a11028603181731ba2036a027cc45009e02841b38c45009e02840318d0b017601ec18581328143018c749807b07ee1adc05d8d0a809f018c03484d51a161afc02782530d6d013e03180690892340426a8d0b19ba054c0b982170d5a05ec62290a308aa34249519425009e1f3c1e885d30fba0fe420b87db294e047499a813f0142000a06dc4491a0102ee031884b000608240b98455089234244928d0080c73bcc13a8d0701760fb44838062817704e413a4063898a340a02fc17308923404071884b000608bc4cd8d0503361154684820900be0d9c1ac8d0b188a33747a4839b02ae233c031405f8892340422a8d091096000c104817300be01ec1fb9173188a2494685405f8272131c685404f82e6038c6848c4502da374404194090176342c06d87cd00be1aa468387df05fe0874001804f053e141c9c28d04817701a405d817302f6578c68440bb9252062c1528012809f08743a3828d0e5d010e2939339113e231c3ef889d106a22a43be839929260dbc0cc936b0dfa20ec05d87230cfe053c02181f5009d025e19f852b0426025c0e2816d0372080c0fc822f02021e241d18847108a112441e887d119e086c31c83710cc6095c211899b0872072c1e884e516d6117c35981c2838b025c1d381b5038a08f204bc52b0426025a0dcc2130a5608f4101845502020e8c42387e3107a21d4110844919c2086c1b882570a62072c0cd83fd037210bc24784e484431e443cb82572aca0892101d581048107e60da833f08aa560407541c5805214ac0e282db2a9e134c3f08ca30fa208ac05f844919410716014852b03aa0cfc0e2960b2a9d07160e2810109a6115416f41c58cae043a07dc24b01f503a635486ef004a381c0ac8c3b0a0e1af43c68a5307260e241848551040603a4034824b0f461ebc5988b1716662cb46d28b3681d31e3435486ef02b20c2417d855106160e4c0128e071876141c35e833f14a6259c0e2810f26621e8c1fc8455253a08d43ae81f901d2190a101c44b021d07d606f8202838f170c2498072817f084405f40d18ca6071a057c0af01a1022e3b5808a83bf19d492e412982523f520d2c211034906260c4875882f716040b9401988aa1242000c441029200640ef939d0446592c1b383090442212c33c866d0b96183c83680010f7205ec0fa42218cee043a10ac21504220902038c293044201c41244017a5d63f1c00b421d8cea18b41c782e483f712dc52a41d990561bba0d6c037000632d405e82048233194408c4195aa3a0fcc1194043873a038402140f580d207ec0aa40ed8762)))) (q (q (ReplayFast.packedGroup 6 0x54002801d2a4a065401386d700d60934082806704fa4c0a00ec01d0896115403d803b0982012a002c015003a4cc4002845500e2112c03d82bf004e00ac00184c100d201e41d488470fa600bcb43803d2456082a017c015005d009e1fb83f3000a115403d8009007619d4478803722e6150a00ac095003a4cc41fb83f3000a01ec004803b0cea00540d48027036602dc01c9525032a00dc36b806704fa4c0c01a931c80730074225800508aa01ec01d804b12c200d61c482f0804f00540d4801d26620fdc1f9800500f6002414b82bf05820dcc30a8b61006a00dc4b08026806b0fb40b0827905e9009e03d809c802b0074998800508aa01c422583ed07ee0fcc03d8009072a1c648b98035050e0afc01b802b0006009c0078079075221044098015048e0c54156803901220b7200ac6750b9200ec32b801506ee0f3454888511406230c0fe80b90bea253a013c3f722e619e400e83f30cea25842c7927312f22d843b180d905fa55fc0134037807619d4a9281950dae019c01b8277003500d600e9331000a1b0c1ca80930cda19e422583ed07ee0fcc004803b0cea0bb4040803511e219ac36d87430eea0b341e1957f062a423201ac3f722e60074225800508aa01ec01d802b055e00d4020834f009702c403c4041a5fe000a01ac02b020e4f0c058834f1a7100761f68455003a01040258035019639c4a2d4035803a0b3c1c7844b045a013413381c101ee057c01a404d812a08b400e838f07e6001422a8009007602dc0c883150702000c01d86750cae0174b26870d009d012e03d800f071e001422a80f10a86027424c8319234d010600e8161059e1e741fb86f1011626641c7803587ee0fcc00284550a86071c199401d871e0fcc0028455001200ec33a891280374024806841b200900262258035001200ec22a804100360ec400e804b0a0e14940298028803b0d9c19f8241197a334465180e300ea0ffc00e824a80970d9c19f88f5194208ac65380e3043e1e0c2ac89471146092c3e892a3003b0c3403d80008037002401a845500820cfc00d804b003a051a025cb510d2e2d2200ec00908aa00742698240803b006c01a804b06b64cc415a86cf2146002422a80410cee00743fe803b0cea020c02683e700b23d747af89f71e9e3d2c7aa85b7057a22dc45f880b0ff64904128405987ce00d40048455008200ec125929900b216c40fb820080b3006c99887fd0cda002401a845507ce4a6402c82cb00960d6c3ca960103ae1eda02cc2070401013601d867507f21d84906961129b223744df404b88aa0024aad401b88aa00d400483fb06ca0d5c16781110096013400d8182809b0634596404b8222019c00d8b5480830cfc658804100d203d426b807906ca32d2020ccb106ce134465a40358b7e008401a84550cee00743fe800907f600ec03d8005012609c402083ed013a012c026825b01023312026c03b015602a411f8a6300cd012e002802908aa085403d803b0cea046c0d9804a8083001403d800308aa1ff400483fb196230840aa8cab042a07749518c830fa20b3c0d9884500564d9465a40358cee00240108455000a00a410a8035004211540048005005208540f884130ae601ec33b801d0ffa0fec01d867500820b3c9cb804b8f360162020c45507da0014014807b007619d4020804d0aca1f444228e9b00964bac08d8e71183604aa025c03b0cea012c3cd8076811717349cb407980f232c2025c04b00761cf412d80eb00f300ac0aa8099195501661348c2303ba3062025c03b184202a40b7401d861200846248059062e012c910856b082600740f88271066e2a7a004c355014202cc0048677266201e4002844b036645cc37781f1072a0c04121407981660082004c0b300420d5405080b3007602c433a865700f6115400283ed07ee0fcc00480b513ee1b346d589b30cda19e41dd85b70dae177c03388b711761e9413e88c31ffa3fac15b808b0d8e01e4052870d032e035c6da8774811700ec7f586751ffa17dc4fb86570e320e24066861f011610947f680a50cfe1d0c0ae40b586aa00ec05980b10142001400483f308960c5c62480ef0e12077c2758eb881670d5433a803b015f0c24186830b0147089c33a803b093a034a050c2cf104600841aa86750076028433b86cd08aa02c4167838f0f3a03b422583f30dae02bc03581050146019c0d686c72c0209f47fc40af8cea00ec36686d70226093c1d5806681431154167838f00b20e3422580211bea0c5c057856b082602cc0f886150a862a7a004c29b001206b41a7802a813f097447a81fe813b0a4400740659a720ffc105405f81be040a02ec9c500bd00ee02e8025007500d601a806880c713a402ec02500410136120825902a90106650822b194600ac071944b01fa32a43c180e9194d00feaad96a513e100f626b878b272a081201ac44b000a000c22a807b02aa32c465592a30fa2228c26b9441196a45cc65b4015807e372a007c02107ee16fc05d8021001e463400a902701b643c479c9193009a0fb401c918b008200d48988065039e0ad4248803b800a035201ac04d080607048ac8035266205c4a4e40358072010415a830f11ad005600785bf017608748ca90f1007a467400a81c122b202840e09159043a465401d90f0802b003c01085bf017608748ce9195231a17d406d90f11e72) (ReplayFast.packedGroup 6 0x30410f807716ae270c3a782d0800b00542ab800b013a186c00283e122ca0fec00980070a3a4ce2003c89f10e214742194005813a001400380771745001e009852326fd001604e861b009a004c10f80071116223c44488710fa2233c44e80ff0cc24ce46fd89e700f6174c283800502860fec1e58430800f004c04e851d000d00162ab821d01a2132c002926d054d00165d580051751001e30d87ad043e1e1c99c810b242e251c480889f03de037406f80070ea618dc31a881310e2024421a84330b1a02341fd816709610276009821f126e01dc5ab8e410c2e0b0c0a888a1113e2d0c4468871086a10cc1fd809d086e45941e883e1169e063c00f89c303de037406f85970ea618dc31a84b107aa001c046409d8026087c03b8b570586228c46786170f0e51bc5a6407780ee01362ab80130016013430b861b16ae00a412f8b432ab6155c3c6816313e101362ab80130496002c37c804d00522d0c2928933113e21c421983fb22ca0f844f8404d80264a1c2ab800b0a3a004c37c8b1b126210dc10f87872672042c90b8901128e228444f87530c6e18d40f780dd01be001c4468871086a10cc2c683fb011a45941e883e109622c82009c09f0106083c029819d00d214bc11e8013013a013204fc09f0106083c029819d00d23a1c11e80132832030c026801903621a7c83181cd037e177482f409f80a606740dd809f00d209641c78180813f014c0ce81bb047a013413d820e813b06040ea81ea813302fc9628f488087010c09d8956812f4b2c0df897080874ce444f87df043e010c09e9316811b0efc046840d140e21ac23387ec812308dc11d82b0811b11942319304811700440104087856a005200cc3b100aa00643cf83b103e6386c164821d03c2020c010802d0b7e0fdc008802305a64b2c6ca8775091a12ac28b805c80330ec400c8319023225c40ec4083871e0032011c06d00460fcc0e940238022020c1f986d70045020e00886ef07e605ac0114081809206f46f1401180f6003c036821d013a1264249808121fa469c17b8093030a05fc03d800f079609c41748011015a1914a2c93be810301ec18c809c80db0c5c0364027804e0d1c01e406d81023a4418483f3043a01ec006806d00aa014c74381fb047e020c067809d0da6008a040c30901020154006408186123a4437783f300f6014c0338083049a033c0404083801a3a4418483f300f601bc18a8081813a008c13b914e80ff0ec40064079854e186402c4013841e186402640018002004a03bc00105fd00c6000803080db0004036407580020402038c0010509019600082ea80c70004079406180020f4a02fc00105dd0176000815a80b3000467f4057800253d2029c00104d901460009406809f0004a34404d800209aa025c00116e901060008b5c807f00045cb403d80022eca01dc001181d00e60008bac806f0004106403580022da2019c001164d00be0008d5c805700045d34027800233ca00ec0011701006e0008bb4802b0004248400d8002043a005c00102ed002629e8186800b1aa40934001800a002c1d8800900560cfc22a800d061a000403883a9108e000c1858367051e023407d9282801b01ec002800b07620024015845508960d9c19f803b002a23d4283805300a1002601b8005061219dc004803b0cea007403d83f3032a4c0c139800d003600ec0048675000a002c22a801d07e623c433c8359293a1dd4162818909ea1dca006c0370cea002433b803b003a01ec0ca80050612002c1b3800d07e64c0c1398359004e527416281890359009e06383032295007601b8005061219dc004803b0cea00743d794d900fe108c387401d801600340028367003a070418583b10002009c65380970051009e0028309007619d4051400d806e00141848677001200ec33a830d05f20c2c01c824507ce009c0ca807f001a47648c494d9010e47a48908061023e070401986cd13d1009e01b8005061219dc004803b0cea1b44013803504fe00bc7ff4035807619d401a8f60807319dc004803b0cea01ec1f981950da20f0a01bc00500160d9c1d8833f00ce112c22a80370156027c01c80c1028d00e604f803918c2068462540398f0623d44a380e3188d00de01b800b88aa002a00ec30d0009002e225803d0cee001400e836505ce002c19f830d2c5a00e40558713013e23d41d480c118c2211c3e994048073007433b80050aa2002c1848009007619d401f87af0072536201fc005061a0c2c184803b0cea0704069849d044d00f6002830d007d0076002845b08aa0aec22a800b000a0c2433b8009007619d400e87af29b2556c01cc4230556366200ec4550382556c01d8675015e0012005c455003a002c034401d80d2007422a84d30259007622a8675000a0c2400e90a300c6070401c811528b500e6225801d0056001419f8069043200ec33a830921460ea442387d310861f7418591ff00c6070417c830d0cee0024b16866705aa00e4a6c87af1b32074433b962d000a0cfc33c805f25462934236811f14a633943ed40398cee00ec33a84e905060704a6c403784ca00141d8802b067e00ec225845518a63164b0480e30f160264283885500f6052c11f4035884604a2017c4232249009e02b91ea803b0ec4002c00500410056694820b1a723164071834f00c9001633c83f707e601ec004803b0cea)) (q (ReplayFast.packedGroup 6 0x51401080d9002a0e3c008806d043a00d4009800903fa065c0b8838d0c42006c00f8619005d007e019802517c9006e00d80250075004e10e80670dae01740184001800e00841fb800d00020084008806d002e08740fe8013004e18641c7801e804f015c90e8026803f00341a591dd0551004e00691730f3224d403c400783da00341c7800d004201b401c8007045a051400a8035002603640088009032e05c4310802b003e0892015c349050100260068015004201b40a4861500de06bc004401f801a0084008807b02e204dc03a87870dda08c2009c02100da01d41348c2d00ce087c005869b18420174055801e800f00dc003802b044a135c009402b800a003403a838109ae27644ee8c9d005604da01bc00d00420b4c3778799071a24d40448d95006d00e6006802100da309c01e8015006a334400580110692324418c8170806b0034116968b0f32079404285cb007200d201ec00d184e00845a88011068e0d4c648916919a100ee10e803b1826304430c86d7006100de036803680730c2c1d5403787e600d2005c00b0ae100563618014806b002c255403180164482011c00b1ff9003e0059107093641d2001c00b050e386c22487fd0a0e4c0c00181a500bd002e005807f0041002e1f98023001e05fc0c2814902ca01240058093002a014410e827113460e3c30a81ab0a82386c47880f100ba0fd48e240238046003c1b1806080470fcc005800f00a201f40cb821d048e08b41c78621028a0174022848c801f0004005c00d00460d8c005827d0115002e1fb800f006a0054162806b002e008c1b1822d043a0fcc0058095277e0a5401b876f0465003e00a82b5006a07040118363043a0fcc005807b001e09f41fb91c9006240ea01ac02306c608741f9800b048e00d41fb81fd0e7a1e6c244403587e6091c1fb807280470fcc040821d0016116c0458035004609f40df80370936045a01bd3bf09361e4a01ac45b011609f410e800b048e008c0df8073239240ec0e09167010e2372005c00b021a1432005c00d008e035407c8401109605c400a81210a1e002a000c035000200dc0298bc2800300e428f8037001a00041c68262800300e401b800d026e4dfc0004039810600dc0298bc8806f020c01b8035034600946164037806a00dc0ff800104f609a201bc035001a00140008025184e26444ca802b2ab100d601a800d0032019c041838d043a0b2402e823f0762024404540359c360032012c00d0afa02f400b806d001a009401b81b51d0d009603d80bd01fe1f4c4698035010606d4743806d002e08740278661201a3ff41398024806f0fdc01b4025804a31ea01bc037000100d603d8083017a084407f87d1114600d42908062806b003403680bd002e06d43678799013a45a401a80150126025411683690366025cb45828905720b043f4873d052a1704073829905e900d6006809d00f602f40368083002e06d41378035006f0ec439e40358002138c1ea402f89a213140174033824a132c0cf40278002009c1a983490069001e0038b5680470fdc011403191ba459a015c1990ef6149c02140258c3207fc03b8c58803b08743d4401b829a186401b4017802e00cc01040178382003400d869b0056005c1fb801c803700cc0158025002e00c40e0821d01a6006c0df86cd001a0c6401c827d005a289c0024039804a003400c81c1043a005c01580d3037e1b3402d801a806700ac00b833f02b2005415f801a806300c40e0821d0056005c18c80d2806300ac00b80310382087418080d2806300ac18e81c1002e02c4006838d004a00640e081bf0056005c10e81ad0dae1b32012c00d076200c400683b100420fcc00b81c1043a0094089403180da0082012c00d06160084035806f2a2d005e0068031004a06fc379809b076e0ed41d88015004204141638047080618c41458171002e1edc2b48d868063529c012c02b001a00540e0809b07020b1c1628025076e0ed418e81310c8e21940e48021146a100c05389a6805701b4150401d843a0edc069801b0d9a1b4c19f838d071e00ac4b5932b003900ae10e81ad0062019c13e8ffc803b0874366801b067e483497589b309d205e42db823f00ba08e47fe401b825e0032003ccd909ae334a002c069000a001c01c802b003614741c98033000a01d4009800700724f0c00e802b0036087c06083850762012c0cc8707269d00ae0098005000e00e410f807501820b0c291861d031e227c07080e310e2010401f843307f645941f08058800f004c00280750182020ca0c801b0c3a001c01e8779009a00cc74382110a5e4e9c0f1804b0056263434f88e720c62054180829d056501361c68005000e00f403a8083003618740098071003a4e4c42088c72a4d00160098053011a027c0028b1d00ee020c5c24005800a02340098053009a2c9403b838f176101de3bd852f02fa234c4749378809b01dc04680530026092c04180191652548402682110ef60e045bb4077811a01dc04fc3a70019023630b861b01062d5a03bc01300a6092c743800500ee023410e8b3b0bba417c04ec3f70af9024636b86d520be06fc831408d81061b3c0098053011a2cac5a080990892069a046c0832832004c029824b1d0e1a7c83181bf20be1b5c393407780a6004c58e8083170a05f4474898c809b020c5db400780320032002c013000a) (q (ReplayFast.packedGroup 2 0xfcc00582a30632000c016801d02ea0012003c00d000200641c6808300ea00a4010808f00220fdc1f98449000e30b412b8cd9196e02646614007801a015410e838d005201d41c08019000e002c18c802d001e185c182400980ca06b4011400780ea089464e80c519690006003802100020fdc0068017045a) (ReplayFast.packedGroup 0 0x341d8800d0002020c00c838d000e087402a8021011e002403d801107ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35179 : (runProg 6 (evenMask 217) (s35179,get4 s35179 0) p35179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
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
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h84 h86 h88 h90 h94 h100 h102 h104 h106
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35179 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,Z6917,(R u1 Z3 1)⟩,⟨(R u79 Z748 79),Z4366,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1875,Z5166,Z1875,Z1875⟩,⟨(R u113 Z2732 113),Z6131,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z153,Z3697,Z7065,Z153⟩,⟨Z990,Z4684,Z990,Z990⟩,⟨(R u44 (R u42 Z2138 42) 44),(R Z5312 u84 84),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u49 Z2926 49),Z6290,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3980,Z7251,(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z4875 u102 102),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2344,(R Z5717 u102 102),Z2344,Z2344⟩,⟨(R u63 Z3137 63),Z6599,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z594,Z4172,Z7591,Z594⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5009,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2537 113),Z5966,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),Z6756,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3542,Z6959,(R u65 Z26 65)⟩,⟨(R u15 Z768 15),(R Z4480 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1933,(R (R (R Z5199 u84 84) u86 86) u102 102),Z1933,Z1933⟩,⟨Z2775,Z6170,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z211 1),Z3760,Z7117,(R u1 Z211 1)⟩,⟨(R Z1074 u86 86),Z4726,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u42 Z2154 42),(R Z5365 u86 86),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z2992,Z6410,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z415 1),Z4032,Z7290,(R u1 Z415 1)⟩,⟨Z1343,Z4915,Z1343,Z1343⟩,⟨(R u42 Z2361 42),Z5751,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R Z3199 u30 30),Z6664,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4212 u84 84),Z7677,(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5045,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),Z6006,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3316,Z6790,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,Z7001,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4542,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2006 104),(R Z5255 u84 84),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2826 63),Z6212,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z263,Z3810,Z7167,Z263⟩,⟨(R u88 Z1158 88),Z4760,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2240 u108 108),(R Z5395 u86 86),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3051 127),Z6471,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4077,Z7359,(R Z480 u26 26)⟩,⟨Z1399,(R Z4936 u84 84),Z1399,Z1399⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5816 u102 102),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u94 Z3221 94),Z6707,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4277 u86 86) u102 102),Z7758,(R Z697 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5068 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),Z6035,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3359,Z6860,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,Z7035,(R u1 Z92 1)⟩,⟨Z960,(R Z4612 u102 102),Z960,Z960⟩,⟨(R u42 Z2084 42),(R Z5288 u84 84),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6255,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3873,Z7192,(R u15 Z308 15)⟩,⟨Z1235,(R Z4793 u86 86),Z1235,Z1235⟩,⟨Z2305,Z5606,Z2305,Z2305⟩,⟨Z3108,Z6559,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z550 79),(R Z4124 u84 84),Z7432,(R u79 Z550 79)⟩,⟨Z1430,Z4980,Z1430,Z1430⟩,⟨(R u49 Z2514 49),Z5863,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),Z6730,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z719,(R Z4312 u86 86),Z7806,Z719⟩,⟨(R u100 Z1796 100),(R Z5093 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2670 u36 36),Z6091,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3455,Z6893,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3510,Z6924,(R u1 Z8 1)⟩,⟨(R u79 Z752 79),(R Z4434 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1894,Z5179,Z1894,Z1894⟩,⟨(R u113 Z2743 113),Z6139,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3716,Z7080,(R Z165 u36 36)⟩,⟨Z1025,Z4696,Z1025,Z1025⟩,⟨(R u42 Z2142 42),(R Z5325 u86 86),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u49 Z2932 49),Z6304,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3990,Z7256,(R u104 Z386 104)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z4892,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u42 Z2349 42),(R Z5722 u102 102),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3153 127),Z6615,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z605,Z4180,Z7630,Z605⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z5023 u102 102),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2542 49),Z5978,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3273 63),Z6763,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3561,Z6974,(R u65 Z30 65)⟩,⟨(R u79 Z788 79),Z4504,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1943,(R (R Z5205 u84 84) u86 86),Z1943,Z1943⟩,⟨(R Z2801 u86 86),Z6182,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3764,Z7134,(R u65 Z226 65)⟩,⟨Z1086,(R Z4735 u86 86),Z1086,Z1086⟩,⟨(R u44 Z2191 44),(R Z5372 u86 86),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u90 Z3004 90),Z6416,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z440 65),Z4040,Z7298,(R u65 Z440 65)⟩,⟨Z1375,Z4919,Z1375,Z1375⟩,⟨(R u42 Z2365 42),(R Z5792 u102 102),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R Z3203 u30 30),Z6671,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4232 u84 84),Z7685,(R u79 Z656 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5049,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2574 113),Z6015,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3320,Z6825,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,Z7012,(R u65 Z63 65)⟩,⟨Z876,Z4550,Z876,Z876⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5262 u84 84),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u127 Z2841 127),Z6222,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z272,Z3826,Z7172,Z272⟩,⟨Z1167,(R Z4771 u84 84),Z1167,Z1167⟩,⟨(R u44 (R u42 Z2246 42) 44),(R Z5406 u86 86),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u127 Z3062 127),Z6487,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4086 u102 102),Z7374,(R u90 Z497 90)⟩,⟨Z1403,(R Z4941 u86 86),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5829,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),Z6713,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4282 u86 86),Z7766,(R u94 Z705 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5072 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),Z6052,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3380,Z6873,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,Z7043,(R u65 Z116 65)⟩,⟨(R Z966 u84 84),(R Z4620 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2095,(R Z5299 u84 84),Z2095,Z2095⟩,⟨(R u104 Z2888 104),Z6262,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3878,Z7199,(R u79 Z334 79)⟩,⟨Z1254,(R Z4797 u86 86),Z1254,Z1254⟩,⟨Z2319,Z5628,Z2319,Z2319⟩,⟨(R Z3118 u108 108),Z6568,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4138,Z7451,(R u79 Z557 79)⟩,⟨Z1439,Z4988,Z1439,Z1439⟩,⟨(R u113 Z2525 113),Z5869,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),Z6736,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4328,Z7815,(R u15 Z730 15)⟩,⟨(R u100 Z1848 100),(R Z5139 u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2681 100),Z6096,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3462,Z6901,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,Z6934,(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z4450,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1919 u102 102),Z5188,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2753,Z6155,Z2753,Z2753⟩⟩,⟨⟨(R u100 Z174 100),Z3729,Z7106,(R u100 Z174 100)⟩,⟨Z1048,Z4706,Z1048,Z1048⟩,⟨(R u42 Z2146 42),(R Z5348 u86 86),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u113 Z2952 113),Z6316,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4006,Z7270,(R u104 Z392 104)⟩,⟨(R u90 Z1329 90),Z4899,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u42 Z2353 42),Z5739,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3164 127),Z6622,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4189 u84 84) u86 86),Z7648,(R Z614 u108 108)⟩,⟨(R u94 Z1542 94),(R Z5027 u102 102),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2546 49),Z5991,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3293 127),Z6771,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z35,Z3582,Z6981,Z35⟩,⟨(R u79 Z793 79),(R Z4520 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1947 u40 40),(R Z5220 u84 84),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6198,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3771,Z7146,(R u65 Z237 65)⟩,⟨(R Z1099 u24 24),Z4747,(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2215,(R (R Z5386 u86 86) u102 102),Z2215,Z2215⟩,⟨Z3018,Z6444,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),Z4049,Z7333,(R u65 Z449 65)⟩,⟨Z1382,(R Z4925 u84 84),Z1382,Z1382⟩,⟨Z2377,(R Z5805 u102 102),Z2377,Z2377⟩,⟨Z3211,Z6694,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z660 79),(R Z4244 u84 84),Z7739,(R u79 Z660 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5053,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2593,Z6022,Z2593,Z2593⟩,⟨Z3325,Z6840,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,Z7023,(R u65 Z67 65)⟩,⟨(R Z889 u26 26),(R Z4592 u102 102),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u104 Z2065 104),(R Z5267 u84 84),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2850 127),Z6231,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3830,Z7178,(R Z295 u102 102)⟩,⟨(R u88 Z1218 88),(R Z4780 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u44 (R u42 Z2254 42) 44),(R Z5413 u86 86),(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R u44 Z3085 44),Z6536,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z517 15),Z4100,Z7392,(R u15 Z517 15)⟩,⟨Z1413,(R Z4948 u86 86),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5834,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),Z6719,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z710,(R Z4296 u86 86),Z7774,Z710⟩,⟨Z1765,(R (R Z5079 u86 86) u102 102),Z1765,Z1765⟩,⟨Z2645,Z6066,Z2645,Z2645⟩,⟨Z3395,Z6881,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,Z7049,(R u65 Z127 65)⟩,⟨Z973,Z4636,Z973,Z973⟩,⟨Z2122,(R Z5303 u84 84),Z2122,Z2122⟩,⟨(R u88 Z2898 88),Z6272,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z343 79),Z3882,Z7228,(R u79 Z343 79)⟩,⟨(R u90 Z1262 90),Z4836,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2329,Z5649,Z2329,Z2329⟩,⟨(R Z3122 u108 108),Z6579,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z579,Z4148,Z7466,Z579⟩,⟨(R Z1471 u30 30),(R Z4993 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2529 113),Z5882,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),Z6746,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4340,Z7841,(R u15 Z739 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5147,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R Z2695 u84 84),Z6104,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3488,Z6907,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,Z6942,(R u65 Z22 65)⟩,⟨(R u15 Z764 15),Z4466,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1929,(R (R Z5193 u84 84) u86 86),Z1929,Z1929⟩,⟨Z2768,Z6163,Z2768,Z2768⟩⟩,⟨⟨(R Z188 u84 84),Z3741,Z7112,(R Z188 u84 84)⟩,⟨Z1065,Z4716,Z1065,Z1065⟩,⟨(R u44 (R u42 Z2150 42) 44),(R (R Z5354 u86 86) u102 102),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨(R u113 Z2958 113),Z6339,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4018,Z7282,(R u104 (R u88 Z398 88) 104)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z4905 u86 86),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2357,Z5747,Z2357,Z2357⟩,⟨Z3177,Z6628,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),(R Z4194 u84 84),Z7663,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5034,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),Z5996,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3297 127),Z6781,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,Z6997,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4534,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1998 u40 40),(R Z5244 u84 84),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2814 63),Z6203,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z3794,Z7159,Z247⟩,⟨Z1142,(R Z4751 u84 84),Z1142,Z1142⟩,⟨Z2235,(R Z5391 u86 86),Z2235,Z2235⟩,⟨(R u63 Z3037 63),Z6456,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,(R Z4058 u86 86),Z7340,Z459⟩,⟨Z1390,(R Z4931 u84 84),Z1390,Z1390⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5812 u102 102),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3217,Z6700,Z3217,Z3217⟩⟩,⟨⟨Z693,(R Z4262 u86 86),Z7746,Z693⟩,⟨(R u88 Z1649 88),(R (R Z5057 u84 84) u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2598 49),Z6028,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3351,Z6846,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,Z7031,(R u65 Z71 65)⟩,⟨Z925,(R Z4604 u102 102),Z925,Z925⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z5281 u84 84) u102 102),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2860,Z6244,Z2860,Z2860⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3861,Z7185,(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4786 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z5417 u86 86),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3093,Z6548,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z539 79),Z4112,Z7424,(R u79 Z539 79)⟩,⟨(R u90 Z1423 90),(R Z4957 u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2478 u40 40),Z5858,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3248 127),Z6725,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4305 u86 86),Z7794,(R u94 Z714 94)⟩,⟨(R Z1787 u36 36),(R Z5084 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2658,Z6080,Z2658,Z2658⟩,⟨Z3418,Z6885,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z139,Z3682,Z7053,Z139⟩,⟨Z980,Z4646,Z980,Z980⟩,⟨(R Z2133 u106 106),(R Z5308 u84 84),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6282,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z353,Z3915,Z7235,Z353⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z4870 u102 102),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2339,Z5659,Z2339,Z2339⟩,⟨(R u63 Z3126 63),Z6591,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4156 u102 102),Z7486,(R u44 Z584 44)⟩,⟨(R u94 Z1481 94),(R Z5003 u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2533 113),Z5960,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),Z6751,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4354,Z7852,(R u79 Z744 79)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5161 u102 102),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u49 Z2717 49),Z6112,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3495,Z6913,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,Z6920,(R u1 Z4 1)⟩,⟨(R u79 Z749 79),Z4422,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1887,Z5167,Z1887,Z1887⟩,⟨(R u113 Z2733 113),Z6132,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z158,Z3699,Z7067,Z158⟩,⟨(R Z995 u24 24),Z4688,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u44 (R u42 Z2139 42) 44),(R (R Z5318 u86 86) u102 102),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u49 Z2927 49),Z6291,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z3982 u84 84),Z7253,(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1322 90),Z4877,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2345,(R Z5719 u102 102),Z2345,Z2345⟩,⟨(R u63 Z3140 63),Z6600,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z599,Z4174,Z7596,Z599⟩,⟨(R u94 Z1529 94),Z5010,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2538 113),Z5968,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3270 63),Z6760,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3543,Z6968,(R u65 Z27 65)⟩,⟨(R u79 Z785 79),Z4484,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1934,(R (R Z5200 u84 84) u86 86),Z1934,Z1934⟩,⟨Z2776,Z6172,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z213 1),Z3761,Z7129,(R u1 Z213 1)⟩,⟨Z1075,Z4732,Z1075,Z1075⟩,⟨(R u42 Z2155 42),(R Z5369 u86 86),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u90 Z2995 90),Z6411,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z426 1),Z4034,Z7291,(R u1 Z426 1)⟩,⟨Z1364,Z4916,Z1364,Z1364⟩,⟨Z2362,Z5752,Z2362,Z2362⟩,⟨(R Z3200 u30 30),Z6666,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4218 u84 84) u102 102),Z7682,(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5046,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2571 113),Z6007,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3317,Z6791,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,Z7006,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4544,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2007 104),(R Z5256 u84 84),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2834 127),Z6218,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z267,Z3813,Z7169,Z267⟩,⟨(R u88 Z1159 88),Z4764,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2241,(R Z5396 u86 86),Z2241,Z2241⟩,⟨(R u127 Z3056 127),Z6472,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z486,Z4078,Z7360,Z486⟩,⟨Z1400,(R Z4937 u86 86),Z1400,Z1400⟩,⟨(R (R Z2400 u102 102) u106 106),Z5823,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u94 Z3222 94),Z6708,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z702,(R (R Z4278 u86 86) u102 102),Z7763,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5069 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),Z6036,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3372,Z6861,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3661,Z7036,(R u1 Z101 1)⟩,⟨Z961,(R Z4614 u102 102),Z961,Z961⟩,⟨(R u42 Z2089 42),(R Z5289 u84 84),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6256,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3874,Z7193,(R u15 Z309 15)⟩,⟨Z1247,(R Z4794 u86 86),Z1247,Z1247⟩,⟨Z2316,Z5607,Z2316,Z2316⟩,⟨Z3110,Z6563,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z551 79),(R Z4126 u86 86),Z7433,(R u79 Z551 79)⟩,⟨(R u90 Z1432 90),(R Z4982 u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2515 49),Z5865,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),Z6731,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4318,Z7807,(R u15 Z726 15)⟩,⟨(R u100 Z1799 100),(R Z5118 u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2671 u36 36),Z6092,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3456,Z6898,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3517,Z6929,(R u1 Z9 1)⟩,⟨(R u79 Z753 79),(R Z4436 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1896,Z5183,Z1896,Z1896⟩,⟨(R u113 Z2744 113),Z6140,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3718,Z7081,(R Z166 u36 36)⟩,⟨Z1031,Z4698,Z1031,Z1031⟩,⟨(R u42 Z2143 42),(R Z5341 u86 86),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u113 Z2940 113),Z6311,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3998,Z7263,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z4893,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2350,(R Z5723 u102 102),Z2350,Z2350⟩,⟨(R u127 Z3154 127),Z6616,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z608,Z4184,Z7643,Z608⟩,⟨(R u94 Z1536 94),(R Z5024 u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2543 49),Z5983,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3274 63),Z6764,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,Z6978,(R u65 Z31 65)⟩,⟨(R u79 Z789 79),Z4510,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1944,(R (R Z5206 u84 84) u86 86),Z1944,Z1944⟩,⟨(R (R Z2802 u86 86) u102 102),Z6194,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,Z7135,(R u65 Z227 65)⟩,⟨Z1095,Z4740,Z1095,Z1095⟩,⟨(R u44 Z2197 44),(R (R Z5382 u86 86) u102 102),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u90 Z3006 90),Z6436,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z441 65),Z4044,Z7304,(R u65 Z441 65)⟩,⟨Z1376,Z4920,Z1376,Z1376⟩,⟨(R u42 Z2366 42),(R Z5794 u102 102),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3208,Z6672,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z657 79),(R Z4234 u84 84),Z7686,(R u79 Z657 79)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5050,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2575 113),Z6016,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3321,Z6826,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,Z7013,(R u65 Z64 65)⟩,⟨Z877,Z4552,Z877,Z877⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5264 u84 84),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z2846 127),Z6226,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z275,Z3827,Z7173,Z275⟩,⟨Z1181,(R Z4773 u84 84),Z1181,Z1181⟩,⟨(R u44 Z2248 44),(R Z5408 u86 86),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3063 127),Z6491,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4088 u102 102),Z7375,(R u90 Z499 90)⟩,⟨Z1404,(R (R Z4943 u86 86) u102 102),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5831,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),Z6714,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4284 u86 86),Z7767,(R u94 Z707 94)⟩,⟨Z1712,(R Z5073 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2634 113),Z6056,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3392,Z6878,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,Z7044,(R u65 Z117 65)⟩,⟨(R Z967 u84 84),Z4628,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2096,(R Z5300 u84 84),Z2096,Z2096⟩,⟨(R u88 Z2892 88),Z6263,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z335 79),Z3879,Z7200,(R u79 Z335 79)⟩,⟨(R Z1257 u26 26),(R Z4798 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2326,Z5639,Z2326,Z2326⟩,⟨Z3119,Z6570,Z3119,Z3119⟩⟩,⟨⟨Z562,Z4142,Z7452,Z562⟩,⟨(R Z1445 u84 84),Z4989,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2526 113),Z5870,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),Z6738,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4334 u102 102),Z7816,(R u15 Z732 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5140,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u100 Z2685 100),Z6099,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3464,Z6902,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,Z6936,(R u65 Z19 65)⟩,⟨(R u15 Z761 15),Z4454,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1920 u102 102),Z5189,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2756,Z6156,Z2756,Z2756⟩⟩,⟨⟨(R u100 Z176 100),Z3732,Z7108,(R u100 Z176 100)⟩,⟨Z1049,Z4708,Z1049,Z1049⟩,⟨(R u44 (R u42 Z2147 42) 44),(R Z5349 u86 86),(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R u113 Z2953 113),Z6328,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z393 88),Z4008,Z7271,(R u88 Z393 88)⟩,⟨(R u90 Z1330 90),Z4900,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u42 Z2354 42),Z5740,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3165 127),Z6623,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4190 u84 84) u86 86),Z7649,(R Z615 u108 108)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z5028 u102 102),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2547 49),Z5992,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3294 127),Z6775,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3585,Z6992,(R u1 Z36 1)⟩,⟨(R u79 Z794 79),Z4522,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1948 u40 40),(R Z5236 u84 84),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2806,Z6199,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3773,Z7149,(R u65 Z238 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4748,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2229,(R (R Z5387 u86 86) u102 102),Z2229,Z2229⟩,⟨(R u63 Z3024 63),Z6448,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4052,Z7334,(R u65 Z450 65)⟩,⟨Z1387,(R Z4926 u84 84),Z1387,Z1387⟩,⟨Z2378,(R Z5807 u102 102),Z2378,Z2378⟩,⟨(R u94 Z3212 94),Z6695,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z669,(R Z4246 u84 84),Z7742,Z669⟩,⟨(R u94 Z1645 94),Z5054,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2594,Z6023,Z2594,Z2594⟩,⟨Z3326,Z6842,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,Z7024,(R u65 Z68 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4598 u102 102),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u104 Z2066 104),(R (R Z5277 u84 84) u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2852 127),Z6232,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3831,Z7179,(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 Z1228 88),(R Z4781 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u44 (R u42 Z2255 42) 44),(R Z5414 u86 86),(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3086,Z6539,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z518 15),Z4104,Z7395,(R u15 Z518 15)⟩,⟨Z1414,(R Z4949 u86 86),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5837,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),Z6721,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4298 u86 86),Z7783,(R u94 Z711 94)⟩,⟨Z1782,(R Z5080 u86 86),Z1782,Z1782⟩,⟨Z2647,Z6067,Z2647,Z2647⟩,⟨Z3397,Z6882,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3675,Z7050,(R u65 Z128 65)⟩,⟨Z974,Z4638,Z974,Z974⟩,⟨Z2128,(R Z5304 u84 84),Z2128,Z2128⟩,⟨(R u104 Z2899 104),Z6278,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z344 79),Z3884,Z7229,(R u79 Z344 79)⟩,⟨(R u90 Z1264 90),(R Z4850 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2330,Z5650,Z2330,Z2330⟩,⟨(R Z3123 u108 108),Z6580,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4153 u102 102),Z7475,(R u44 Z580 44)⟩,⟨(R u94 Z1478 94),Z4998,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2530 113),Z5955,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),Z6747,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4346,Z7842,(R u15 Z741 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5157 u102 102),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2700,Z6106,Z2700,Z2700⟩,⟨Z3489,Z6908,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,Z6943,(R u65 Z23 65)⟩,⟨(R u15 Z765 15),Z4470,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1930,(R (R Z5195 u84 84) u86 86),Z1930,Z1930⟩,⟨Z2769,Z6164,Z2769,Z2769⟩⟩,⟨⟨Z194,Z3756,Z7114,Z194⟩,⟨(R Z1070 u86 86),Z4718,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 (R u42 Z2151 42) 44),(R Z5360 u86 86),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨Z2965,Z6344,Z2965,Z2965⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4020,Z7287,(R u104 (R u88 Z399 88) 104)⟩,⟨(R u90 Z1334 90),Z4906,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2358,Z5748,Z2358,Z2358⟩,⟨Z3182,Z6659,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z622 15),(R Z4202 u84 84),Z7664,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5035,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),Z5998,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3298 127),Z6783,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,Z6998,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4536,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2001 u40 40),(R Z5245 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2815 63),Z6204,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z249,Z3795,Z7160,Z249⟩,⟨(R Z1153 u24 24),(R Z4752 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2236 u108 108),(R Z5392 u86 86),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3045 127),Z6459,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z460,(R Z4060 u86 86),Z7341,Z460⟩,⟨Z1392,(R Z4933 u84 84),Z1392,Z1392⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5813 u102 102),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u94 Z3218 94),Z6702,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4266 u86 86),Z7747,(R Z694 u30 30)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5060 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2608 49),Z6031,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3352,Z6847,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z87,Z3645,Z7032,Z87⟩,⟨Z926,(R Z4606 u102 102),Z926,Z926⟩,⟨(R u104 Z2076 104),(R (R Z5282 u84 84) u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2870,Z6246,Z2870,Z2870⟩⟩,⟨⟨Z300,Z3862,Z7186,Z300⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4788 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2295,(R Z5589 u102 102),Z2295,Z2295⟩,⟨Z3099,Z6555,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z543 79),Z4116,Z7426,(R u79 Z543 79)⟩,⟨(R u90 Z1424 90),Z4962,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u104 Z2494 104),Z5859,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3249 127),Z6727,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z715,(R Z4306 u86 86),Z7795,Z715⟩,⟨(R Z1788 u36 36),(R Z5085 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2660,Z6088,Z2660,Z2660⟩,⟨Z3433,Z6886,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3684,Z7056,Z141⟩,⟨Z984,Z4648,Z984,Z984⟩,⟨(R Z2134 u106 106),(R Z5309 u84 84),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2912,Z6283,Z2912,Z2912⟩⟩,⟨⟨(R Z374 u24 24),Z3974,Z7236,(R Z374 u24 24)⟩,⟨(R u90 Z1316 90),(R Z4872 u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2340,Z5694,Z2340,Z2340⟩,⟨(R u63 Z3127 63),Z6594,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u44 Z585 44),Z4160,Z7487,(R u44 Z585 44)⟩,⟨(R u94 Z1482 94),Z5004,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2534 113),Z5962,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),Z6752,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4356,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,(R Z5162 u102 102),Z1871,Z1871⟩,⟨(R u49 Z2719 49),Z6120,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3496,Z6914,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3506,Z6922,(R u1 Z6 1)⟩,⟨(R u79 Z750 79),Z4426,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1892,Z5168,Z1892,Z1892⟩,⟨(R u113 Z2738 113),Z6135,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3701,Z7070,(R Z163 u36 36)⟩,⟨(R Z996 u24 24),Z4692,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u44 (R u42 Z2140 42) 44),(R Z5319 u86 86),(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u49 Z2929 49),Z6292,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z3986 u86 86),Z7254,(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1323 90),Z4879,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2347,(R Z5720 u102 102),Z2347,Z2347⟩,⟨(R u127 Z3151 127),Z6607,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z602,Z4176,Z7609,Z602⟩,⟨(R u94 Z1530 94),Z5011,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2540 113),Z5970,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),Z6761,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3553,Z6969,(R u65 Z28 65)⟩,⟨(R u79 Z786 79),Z4498,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1941,(R (R Z5202 u84 84) u86 86),Z1941,Z1941⟩,⟨Z2778,Z6174,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z221 65),Z3762,Z7131,(R u65 Z221 65)⟩,⟨Z1082,Z4733,Z1082,Z1082⟩,⟨(R u42 Z2156 42),(R Z5370 u86 86),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u90 Z2998 90),Z6412,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4036,Z7292,(R u65 Z434 65)⟩,⟨Z1366,Z4917,Z1366,Z1366⟩,⟨Z2363,(R Z5790 u102 102),Z2363,Z2363⟩,⟨(R Z3201 u30 30),Z6667,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4220 u84 84) u102 102),Z7683,(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5047,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),Z6008,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3318,Z6816,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,Z7007,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4546,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2009 104),(R (R Z5259 u84 84) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2837 127),Z6219,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z269,Z3817,Z7170,Z269⟩,⟨(R u88 Z1161 88),Z4766,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 (R u42 Z2243 42) 44),(R Z5404 u86 86),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u127 Z3057 127),Z6479,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4079,Z7361,(R u90 Z488 90)⟩,⟨Z1401,(R Z4939 u86 86),Z1401,Z1401⟩,⟨Z2401,Z5824,Z2401,Z2401⟩,⟨(R u94 Z3223 94),Z6711,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4279 u86 86) u102 102),Z7764,(R u94 Z703 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5070 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),Z6038,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3375,Z6862,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3663,Z7038,(R u1 Z104 1)⟩,⟨(R Z964 u84 84),(R Z4616 u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u42 Z2090 42),(R Z5290 u84 84),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6258,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3875,Z7196,(R u15 Z320 15)⟩,⟨Z1248,(R Z4795 u86 86),Z1248,Z1248⟩,⟨Z2317,(R Z5619 u102 102),Z2317,Z2317⟩,⟨Z3112,Z6564,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z555 79),(R Z4128 u86 86),Z7445,(R u79 Z555 79)⟩,⟨(R u90 Z1433 90),Z4985,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2518 49),Z5867,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),Z6732,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4322,Z7812,(R u15 Z727 15)⟩,⟨Z1817,Z5126,Z1817,Z1817⟩,⟨(R Z2673 u36 36),Z6093,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3458,Z6899,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3519,Z6930,(R u1 Z12 1)⟩,⟨(R u79 Z757 79),Z4438,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1897,Z5186,Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z6147,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3719,Z7097,(R Z167 u36 36)⟩,⟨Z1032,Z4700,Z1032,Z1032⟩,⟨(R u42 Z2144 42),(R (R Z5343 u86 86) u102 102),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u113 Z2943 113),Z6312,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z390,Z4002,Z7268,Z390⟩,⟨(R u94 (R u90 Z1327 90) 94),Z4894,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2351,(R Z5724 u102 102),Z2351,Z2351⟩,⟨(R u127 Z3162 127),Z6618,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z612,Z4186,Z7644,Z612⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5025 u102 102),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2544 49),Z5984,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3291 127),Z6767,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z6979,(R u65 Z32 65)⟩,⟨(R u79 Z790 79),Z4512,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1945 u40 40),(R (R Z5207 u84 84) u86 86),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6195,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,Z7136,(R u65 Z232 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4742 u102 102),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u44 Z2198 44),(R (R Z5384 u86 86) u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u90 Z3009 90),Z6438,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4046,Z7305,(R u65 Z446 65)⟩,⟨Z1377,(R (R Z4921 u84 84) u86 86),Z1377,Z1377⟩,⟨(R u42 Z2367 42),(R Z5803 u102 102),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3209,Z6691,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z658 79),(R Z4238 u84 84),Z7687,(R u79 Z658 79)⟩,⟨(R Z1629 u30 30),Z5051,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2576 113),Z6018,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3323,Z6827,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,Z7014,(R u65 Z65 65)⟩,⟨Z887,(R Z4589 u102 102),Z887,Z887⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5265 u84 84),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z2847 127),Z6227,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z284,Z3828,Z7175,Z284⟩,⟨(R u88 Z1216 88),(R (R Z4775 u84 84) u102 102),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u44 Z2249 44),(R Z5409 u86 86),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3068,Z6534,Z3068,Z3068⟩⟩,⟨⟨(R Z507 u106 106),Z4092,Z7385,(R Z507 u106 106)⟩,⟨Z1411,(R Z4944 u86 86),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5832,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),Z6715,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z708,(R Z4290 u86 86),Z7768,Z708⟩,⟨(R Z1735 u36 36),(R Z5076 u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2635 113),Z6063,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3393,Z6879,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,Z7045,(R u65 Z118 65)⟩,⟨Z969,Z4630,Z969,Z969⟩,⟨Z2109,(R Z5301 u84 84),Z2109,Z2109⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6270,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3880,Z7201,(R u79 Z340 79)⟩,⟨(R Z1259 u26 26),Z4827,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2327,Z5647,Z2327,Z2327⟩,⟨(R Z3120 u108 108),Z6571,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z565,Z4144,Z7459,Z565⟩,⟨Z1447,Z4990,Z1447,Z1447⟩,⟨(R u113 Z2527 113),Z5871,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),Z6742,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4336 u102 102),Z7817,(R u15 Z734 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5144,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u100 Z2687 100),Z6100,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3465,Z6904,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,Z6937,(R u65 Z20 65)⟩,⟨(R u15 Z762 15),Z4458,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1922 u102 102),Z5191,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2763,Z6159,Z2763,Z2763⟩⟩,⟨⟨(R u100 Z182 100),Z3735,Z7109,(R u100 Z182 100)⟩,⟨Z1063,Z4710,Z1063,Z1063⟩,⟨(R u44 (R u42 Z2148 42) 44),(R Z5350 u86 86),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨(R u113 Z2955 113),Z6335,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4014 u102 102),Z7279,(R u104 Z394 104)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z4903,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u42 Z2355 42),Z5742,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3166 127),Z6624,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4191 u84 84) u86 86),Z7650,(R Z616 u108 108)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5032,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2548 49),Z5994,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3295 127),Z6776,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,Z6993,(R u1 Z37 1)⟩,⟨Z810,Z4524,Z810,Z810⟩,⟨(R Z1950 u40 40),(R (R Z5238 u84 84) u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2808 63),Z6200,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,Z7150,(R u65 Z239 65)⟩,⟨Z1129,Z4749,Z1129,Z1129⟩,⟨Z2230,(R (R Z5388 u86 86) u102 102),Z2230,Z2230⟩,⟨(R u63 Z3025 63),Z6453,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4054 u84 84),Z7335,(R u65 Z452 65)⟩,⟨Z1388,(R (R Z4928 u84 84) u102 102),Z1388,Z1388⟩,⟨Z2384,(R Z5810 u102 102),Z2384,Z2384⟩,⟨(R u94 Z3213 94),Z6696,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z671,(R Z4250 u84 84),Z7744,Z671⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5055,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2596 49),Z6024,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3327,Z6844,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,Z7025,(R u65 Z69 65)⟩,⟨Z917,(R Z4600 u102 102),Z917,Z917⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z5279 u84 84) u102 102),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2855,Z6234,Z2855,Z2855⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3832,Z7180,(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4782 u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u44 (R u42 Z2258 42) 44),(R Z5415 u86 86),(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨(R u44 Z3087 44),Z6540,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4106,Z7396,(R u15 Z519 15)⟩,⟨(R Z1420 u26 26),(R Z4950 u86 86),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5853,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),Z6722,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z712,(R Z4302 u86 86),Z7791,Z712⟩,⟨Z1783,(R Z5082 u86 86),Z1783,Z1783⟩,⟨Z2652,Z6068,Z2652,Z2652⟩,⟨Z3399,Z6883,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3677,Z7051,(R u65 Z129 65)⟩,⟨Z978,Z4640,Z978,Z978⟩,⟨(R Z2130 u106 106),(R Z5305 u84 84),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6279,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z346 79),Z3885,Z7230,(R u79 Z346 79)⟩,⟨(R u90 Z1265 90),Z4855,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2331,Z5652,Z2331,Z2331⟩,⟨Z3124,Z6587,Z3124,Z3124⟩⟩,⟨⟨(R u44 Z581 44),(R Z4154 u102 102),Z7484,(R u44 Z581 44)⟩,⟨(R u94 Z1479 94),Z4999,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2531 113),Z5956,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),Z6748,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4348,Z7849,(R u79 Z742 79)⟩,⟨(R u100 Z1860 100),(R Z5159 u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2706 49),Z6108,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3491,Z6909,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,Z6944,(R u65 Z24 65)⟩,⟨(R u15 Z766 15),Z4472,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1931,(R (R Z5196 u84 84) u86 86),Z1931,Z1931⟩,⟨Z2773,Z6166,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z200 1),Z3758,Z7115,(R u1 Z200 1)⟩,⟨(R Z1071 u86 86),Z4720,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 (R u42 Z2152 42) 44),(R Z5361 u86 86),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R u42 Z2968 42),Z6347,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨Z406,Z4028,Z7288,Z406⟩,⟨(R u90 Z1338 90),Z4910,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u42 Z2359 42),Z5749,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3194,Z6660,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z630 15),(R Z4206 u84 84),Z7665,(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5043,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2568 113),Z5999,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3299 127),Z6785,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,Z6999,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4538,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2002 u40 40),(R Z5246 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2820 63),Z6210,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z261,Z3799,Z7161,Z261⟩,⟨(R Z1154 u24 24),Z4757,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2237 u108 108),(R Z5393 u86 86),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3049 127),Z6460,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z470,Z4062,Z7354,Z470⟩,⟨Z1393,(R Z4934 u84 84),Z1393,Z1393⟩,⟨(R Z2397 u106 106),(R Z5814 u102 102),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u94 Z3219 94),Z6703,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4270 u86 86),Z7755,(R Z695 u30 30)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5062 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z6032,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3355,Z6854,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z7033,Z88⟩,⟨Z940,(R Z4608 u102 102),Z940,Z940⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5283 u84 84) u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z2880 u40 40),Z6248,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z3866,Z7187,(R u15 Z302 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4790 u86 86) u102 102),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2300,(R Z5599 u102 102),Z2300,Z2300⟩,⟨Z3101,Z6556,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z544 79),Z4120,Z7430,(R u79 Z544 79)⟩,⟨Z1426,Z4963,Z1426,Z1426⟩,⟨(R u104 Z2495 104),Z5860,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3250 127),Z6728,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4307 u86 86),Z7804,(R u94 Z716 94)⟩,⟨(R Z1789 u36 36),(R Z5086 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2665,Z6089,Z2665,Z2665⟩,⟨Z3434,Z6889,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z146,Z3686,Z7058,Z146⟩,⟨Z985,Z4676,Z985,Z985⟩,⟨Z2135,(R Z5310 u84 84),Z2135,Z2135⟩,⟨(R u49 Z2920 49),Z6286,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z375 u40 40),Z3976,Z7237,(R Z375 u40 40)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z4873 u102 102),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2342,Z5700,Z2342,Z2342⟩,⟨(R u63 Z3128 63),Z6595,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z586,Z4168,Z7488,Z586⟩,⟨(R u94 Z1483 94),Z5006,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2535 113),Z5963,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),Z6754,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4358,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1873,(R Z5163 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2727 113),Z6123,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,Z6915,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3508,Z6923,(R u1 Z7 1)⟩,⟨(R u79 Z751 79),Z4428,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1893,Z5170,Z1893,Z1893⟩,⟨(R u113 Z2739 113),Z6136,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3706,Z7072,(R Z164 u36 36)⟩,⟨Z1023,Z4694,Z1023,Z1023⟩,⟨(R u42 Z2141 42),(R Z5323 u86 86),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u49 Z2930 49),Z6298,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u88 Z382 88),(R Z3988 u86 86),Z7255,(R u88 Z382 88)⟩,⟨(R u90 Z1324 90),Z4890,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2348,(R Z5721 u102 102),Z2348,Z2348⟩,⟨(R u127 Z3152 127),Z6608,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z603,Z4178,Z7622,Z603⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z5021 u102 102),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨Z2541,Z5972,Z2541,Z2541⟩,⟨(R u63 Z3272 63),Z6762,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3559,Z6972,(R u65 Z29 65)⟩,⟨(R u79 Z787 79),Z4502,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1942,(R (R Z5204 u84 84) u86 86),Z1942,Z1942⟩,⟨(R Z2800 u102 102),Z6176,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3763,Z7133,(R u65 Z225 65)⟩,⟨Z1083,(R Z4734 u84 84),Z1083,Z1083⟩,⟨Z2189,(R Z5371 u86 86),Z2189,Z2189⟩,⟨Z3002,Z6414,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z437 65),Z4038,Z7295,(R u65 Z437 65)⟩,⟨Z1369,Z4918,Z1369,Z1369⟩,⟨Z2364,(R Z5791 u102 102),Z2364,Z2364⟩,⟨(R Z3202 u30 30),Z6668,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4222 u84 84),Z7684,(R u79 Z648 79)⟩,⟨Z1606,Z5048,Z1606,Z1606⟩,⟨(R u113 Z2573 113),Z6014,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3319,Z6819,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,Z7010,(R u65 Z62 65)⟩,⟨Z864,Z4548,Z864,Z864⟩,⟨Z2029,(R Z5260 u84 84),Z2029,Z2029⟩,⟨(R u127 Z2840 127),Z6220,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z270,Z3823,Z7171,Z270⟩,⟨(R u88 Z1162 88),(R (R Z4768 u84 84) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u44 (R u42 Z2245 42) 44),(R Z5405 u86 86),(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u127 Z3061 127),Z6480,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z496,Z4080,Z7368,Z496⟩,⟨Z1402,(R Z4940 u86 86),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5828,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3224,Z6712,Z3224,Z3224⟩⟩,⟨⟨Z704,(R (R Z4280 u86 86) u102 102),Z7765,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5071 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),Z6040,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3378,Z6870,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,Z7041,(R u65 Z115 65)⟩,⟨(R Z965 u84 84),(R Z4618 u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u42 Z2093 42),(R Z5291 u84 84),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6260,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z328 79),Z3877,Z7198,(R u79 Z328 79)⟩,⟨Z1251,(R Z4796 u86 86),Z1251,Z1251⟩,⟨Z2318,(R Z5623 u102 102),Z2318,Z2318⟩,⟨Z3115,Z6567,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z556 79),Z4130,Z7450,(R u79 Z556 79)⟩,⟨(R u90 Z1436 90),Z4987,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2524 49),Z5868,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3255 127),Z6733,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4326,Z7813,(R u15 Z728 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5129 u102 102),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2678,Z6095,Z2678,Z2678⟩,⟨Z3460,Z6900,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3524,Z6933,(R u1 Z16 1)⟩,⟨(R u15 Z759 15),Z4448,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1918 u102 102),Z5187,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2750,Z6148,Z2750,Z2750⟩⟩,⟨⟨Z172,Z3721,Z7101,Z172⟩,⟨Z1046,Z4704,Z1046,Z1046⟩,⟨(R u42 Z2145 42),(R Z5346 u86 86),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u113 Z2946 113),Z6314,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4004,Z7269,(R u88 Z391 88)⟩,⟨(R u90 Z1328 90),Z4898,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2352,Z5731,Z2352,Z2352⟩,⟨(R u127 Z3163 127),Z6619,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4188,Z7646,(R Z613 u108 108)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5026 u102 102),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2545 49),Z5990,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3292 127),Z6769,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,Z6980,(R u65 Z34 65)⟩,⟨(R u79 Z791 79),(R Z4518 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1946 u40 40),(R Z5218 u84 84),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6196,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3769,Z7144,(R u65 Z233 65)⟩,⟨(R (R Z1098 u24 24) u30 30),Z4745,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2209,(R (R Z5385 u86 86) u102 102),Z2209,Z2209⟩,⟨(R Z3012 u106 106),Z6442,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4048,Z7306,(R u65 Z447 65)⟩,⟨Z1381,(R Z4924 u84 84),Z1381,Z1381⟩,⟨Z2368,(R Z5804 u102 102),Z2368,Z2368⟩,⟨(R u94 Z3210 94),Z6692,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4242 u84 84),Z7733,(R u79 Z659 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5052,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2577 113),Z6019,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3324,Z6828,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,Z7015,(R u65 Z66 65)⟩,⟨(R Z888 u26 26),(R Z4590 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 Z2064 104),(R Z5266 u84 84),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2849 127),Z6228,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3829,Z7176,(R Z294 u86 86)⟩,⟨(R u88 Z1217 88),(R Z4778 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u44 Z2252 44),(R Z5412 u86 86),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3071,Z6535,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z513 15),Z4098,Z7387,(R u15 Z513 15)⟩,⟨Z1412,(R Z4946 u86 86),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5833,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),Z6716,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4294 u86 86),Z7773,(R u94 Z709 94)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5077 u86 86),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2636 113),Z6064,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3394,Z6880,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3671,Z7047,(R u65 Z126 65)⟩,⟨Z972,Z4634,Z972,Z972⟩,⟨Z2121,(R Z5302 u84 84),Z2121,Z2121⟩,⟨(R u104 Z2897 104),Z6271,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z341 79),Z3881,Z7224,(R u79 Z341 79)⟩,⟨(R Z1260 u26 26),(R Z4829 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2328,Z5648,Z2328,Z2328⟩,⟨(R Z3121 u108 108),Z6572,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z573,Z4146,Z7465,Z573⟩,⟨(R Z1470 u30 30),Z4991,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2528 113),Z5872,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),Z6745,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4338,Z7839,(R u15 Z735 15)⟩,⟨(R u100 Z1854 100),Z5145,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2690 100),Z6103,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3467,Z6905,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3533,Z6938,(R u65 Z21 65)⟩,⟨(R u15 Z763 15),Z4462,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1923,Z5192,Z1923,Z1923⟩,⟨Z2767,Z6160,Z2767,Z2767⟩⟩,⟨⟨(R u100 Z185 100),Z3739,Z7110,(R u100 Z185 100)⟩,⟨Z1064,Z4712,Z1064,Z1064⟩,⟨(R u44 (R u42 Z2149 42) 44),(R Z5351 u86 86),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u113 Z2956 113),Z6336,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4016 u102 102),Z7281,(R u104 (R u88 Z395 88) 104)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z4904 u84 84),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2356,Z5743,Z2356,Z2356⟩,⟨Z3175,Z6627,Z3175,Z3175⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4192 u84 84) u86 86),Z7651,(R Z617 u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5033,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),Z5995,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3296 127),Z6777,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,Z6995,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4532,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,(R Z5243 u84 84),Z1977,Z1977⟩,⟨(R u63 Z2811 63),Z6202,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z244,Z3793,Z7151,Z244⟩,⟨Z1141,Z4750,Z1141,Z1141⟩,⟨Z2231,(R (R Z5389 u86 86) u102 102),Z2231,Z2231⟩,⟨(R u63 Z3036 63),Z6455,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z455,(R Z4057 u86 86),Z7339,Z455⟩,⟨Z1389,(R Z4929 u84 84),Z1389,Z1389⟩,⟨Z2390,(R Z5811 u102 102),Z2390,Z2390⟩,⟨Z3215,Z6699,Z3215,Z3215⟩⟩,⟨⟨Z689,(R Z4254 u86 86),Z7745,Z689⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5056,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2597 49),Z6027,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3328,Z6845,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,Z7026,(R u65 Z70 65)⟩,⟨Z922,(R Z4602 u102 102),Z922,Z922⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5280 u84 84) u102 102),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2859,Z6236,Z2859,Z2859⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3854,Z7184,(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4783 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u44 Z2261 44),(R Z5416 u86 86),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u44 Z3091 44),Z6547,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4108,Z7397,(R u15 Z531 15)⟩,⟨(R u90 Z1421 90),(R Z4951 u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2454,Z5857,Z2454,Z2454⟩,⟨(R u63 Z3247 63),Z6723,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4304 u86 86),Z7792,(R u94 Z713 94)⟩,⟨(R Z1786 u36 36),(R Z5083 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2654,Z6072,Z2654,Z2654⟩,⟨Z3417,Z6884,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,Z7052,(R u65 Z130 65)⟩,⟨Z979,Z4644,Z979,Z979⟩,⟨(R Z2131 u106 106),(R Z5307 u84 84),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6280,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z349,Z3886,Z7234,Z349⟩,⟨Z1287,Z4857,Z1287,Z1287⟩,⟨Z2338,(R Z5654 u102 102),Z2338,Z2338⟩,⟨(R u63 Z3125 63),Z6588,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z582,(R Z4155 u102 102),Z7485,Z582⟩,⟨(R u94 Z1480 94),Z5000,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2532 113),Z5959,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,Z6749,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z743 79),Z4352,Z7850,(R u79 Z743 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5160 u102 102),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2707 49),Z6111,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3493,Z6911,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,Z6945,(R u65 Z25 65)⟩,⟨(R u15 Z767 15),(R Z4478 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1932,(R (R Z5197 u84 84) u86 86),Z1932,Z1932⟩,⟨Z2774,Z6168,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z201 1),Z3759,Z7116,(R u1 Z201 1)⟩,⟨(R Z1072 u86 86),Z4724,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u42 Z2153 42),(R (R Z5364 u86 86) u102 102),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u42 Z2977 42),Z6348,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u1 Z414 1),Z4030,Z7289,(R u1 Z414 1)⟩,⟨Z1341,(R Z4912 u102 102),Z1341,Z1341⟩,⟨(R u42 Z2360 42),Z5750,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3198,Z6663,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z634 15),(R Z4210 u84 84),Z7666,(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5044,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),Z6000,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3300 127),Z6789,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,Z7000,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4540,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2004 104),(R Z5254 u84 84),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2824 63),Z6211,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z262,Z3800,Z7162,Z262⟩,⟨(R u88 Z1156 88),(R Z4759 u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2238 u108 108),(R Z5394 u86 86),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3050 127),Z6463,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u42 Z472 42),Z4074,Z7356,(R u42 Z472 42)⟩,⟨Z1394,(R Z4935 u84 84),Z1394,Z1394⟩,⟨(R Z2398 u102 102),(R Z5815 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3220,Z6706,Z3220,Z3220⟩⟩,⟨⟨(R Z696 u30 30),(R Z4272 u86 86),Z7757,(R Z696 u30 30)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5064 u84 84) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),Z6034,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3357,Z6859,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,Z7034,(R u1 Z91 1)⟩,⟨Z941,(R Z4610 u102 102),Z941,Z941⟩,⟨Z2083,(R (R Z5284 u84 84) u102 102),Z2083,Z2083⟩,⟨(R Z2881 u24 24),Z6254,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z305 15),Z3868,Z7190,(R u15 Z305 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4791 u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2303,Z5604,Z2303,Z2303⟩,⟨Z3106,Z6558,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z545 79),(R Z4122 u84 84),Z7431,(R u79 Z545 79)⟩,⟨Z1427,Z4964,Z1427,Z1427⟩,⟨(R Z2503 u108 108),Z5862,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3251 127),Z6729,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4310 u86 86),Z7805,(R u94 Z717 94)⟩,⟨Z1791,(R Z5087 u86 86),Z1791,Z1791⟩,⟨(R Z2668 u36 36),Z6090,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3452,Z6891,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z152,Z3688,Z7062,Z152⟩,⟨Z986,Z4680,Z986,Z986⟩,⟨(R u44 (R u42 Z2137 42) 44),(R Z5311 u84 84),(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u49 Z2921 49),Z6288,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3978,Z7249,(R (R Z376 u24 24) u40 40)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z4874 u102 102),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2343,Z5703,Z2343,Z2343⟩,⟨(R u63 Z3136 63),Z6596,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z593,Z4170,Z7568,Z593⟩,⟨Z1499,Z5008,Z1499,Z1499⟩,⟨(R u113 Z2536 113),Z5964,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3268 63),Z6755,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4362,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1874,(R Z5164 u102 102),Z1874,Z1874⟩,⟨(R u113 Z2731 113),Z6124,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3500,Z6916,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35179 ok35179)
