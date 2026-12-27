import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s37395 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 8707745989688981749780) (lf 57349)) (node (lf 30239724199943) (lf 1117012567442522202) (lf 134153975529546) (lf 30239724199943)) (node (lf 103367511432038939215052822) (lf 1008916274136809518) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130803) (lf 129755190755364) (lf 16712130803) (lf 16712130803))) (node (node (lf 5033287691) (lf 117658683621392) (lf 1062960569982205988) (lf 5033287691)) (node (lf 2039989) (lf 112155286831120) (lf 2039989) (lf 2039989)) (node (lf 123709890977997) (lf 1008926175378800730) (lf 123709890977997) (lf 123709890977997)) (node (lf 9445872513900345131228) (lf 1802335) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1220629) (lf 107214597963822) (lf 111062083518506) (lf 1220629)) (node (lf 47834058006599) (lf 117653516058648) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 1008919572671742016) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 108856349261832) (lf 3375377) (lf 3375377))) (node (node (lf 10477894764999764770828) (lf 1008908582051905594) (lf 852028) (lf 10477894764999764770828)) (node (lf 121509793849541) (lf 85769423683612) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980484301) (lf 1564767) (lf 16980484301) (lf 16980484301)) (node (lf 3473729) (lf 972854491232043020) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1204359) (lf 3449251) (lf 990910675210141716) (lf 1204359)) (node (lf 1400973) (lf 102258473893904) (lf 14765719640) (lf 1400973)) (node (lf 1777753) (lf 837769598329110582) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 945860936517435434) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 42332338626571) (lf 100066497314840) (lf 129749620686884) (lf 42332338626571)) (node (lf 1126004372998078634) (lf 85764994203672) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 794719) (lf 981884780365217846) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 1099000919121363032) (lf 2105591) (lf 2105591))) (node (node (lf 5838675991) (lf 123158389325870) (lf 1062942977796407338) (lf 5838675991)) (node (lf 7896134315035445444742) (lf 1008918473160097816) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274535) (lf 8043699260418551283784) (lf 7047274535) (lf 7047274535)) (node (lf 3473693) (lf 120959567183880) (lf 3473693) (lf 3473693))) (node (node (lf 990878240020267148) (lf 117660831105088) (lf 1099008059235991612) (lf 990878240020267148)) (node (lf 61028197556295) (lf 9298086840443081441308) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723052) (lf 12818645000) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3162443) (lf 14765096972) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 909820588183601188) (lf 4630618117)) (node (lf 92487031319406406267060242) (lf 918820090991050768) (lf 1098999269451268178) (lf 92487031319406406267060242)) (node (lf 8120901657) (lf 109963242963008) (lf 8120901657) (lf 8120901657)) (node (lf 8255332411) (lf 129749620613180) (lf 8255332411) (lf 8255332411))) (node (node (lf 1140973575) (lf 123156241842200) (lf 13153894438) (lf 1140973575)) (node (lf 516143) (lf 109955994992664) (lf 516143) (lf 516143)) (node (lf 141302345474209) (lf 1008908577555349562) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658067553) (lf 1062926485121237000) (lf 8658067553) (lf 8658067553))) (node (node (lf 10330573015638421454868) (lf 109964250480712) (lf 111062620389426) (lf 10330573015638421454868)) (node (lf 119310502125765) (lf 138546787516440) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449976939) (lf 8043708269816829296716) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 1098997064119549960) (lf 3211559) (lf 3211559))) (node (node (lf 1269903) (lf 109964249923656) (lf 129755526299716) (lf 1269903)) (node (lf 63227757748243) (lf 12080513070) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846315731) (lf 972882532268441612) (lf 16846315731) (lf 16846315731)) (node (lf 3424597) (lf 882786895388770324) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355835527) (lf 13086425104) (lf 129749620326436) (lf 13355835527)) (node (lf 16443154581) (lf 113261777895440) (lf 16443154581) (lf 16443154581)) (node (lf 12765570287405265141786) (lf 927853685504589900) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 68727732019261) (lf 13556768842) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1204243) (lf 107212853215260) (lf 14764802086) (lf 1204243)) (node (lf 1728707) (lf 123157382692888) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 9150593969139103825978) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 118753161674760) (lf 3227907) (lf 3227907))) (node (node (lf 10537361547) (lf 927848737836482614) (lf 891820483057057852) (lf 10537361547)) (node (lf 113813212455051) (lf 981883685282988060) (lf 113813212455051) (lf 113813212455051)) (node (lf 1941613) (lf 9298276019115222040654) (lf 1941613) (lf 1941613)) (node (lf 3227955) (lf 9395535884) (lf 3227955) (lf 3227955))) (node (node (lf 6509830161) (lf 113260637323342) (lf 9003074065242245660740) (lf 6509830161)) (node (lf 7852417045) (lf 927843783054671918) (lf 7852417045) (lf 7852417045)) (node (lf 139104664461493) (lf 105013293416468) (lf 139104664461493) (lf 139104664461493)) (node (lf 3408225) (lf 7969759133148945661972) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548869) (lf 3375473) (lf 111060607123476) (lf 548869)) (node (lf 10847144912192639614982) (lf 1117015863829921888) (lf 990910678834020426) (lf 10847144912192639614982)) (node (lf 119311441748119) (lf 1117004865827602478) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880247) (lf 122608834625574) (lf 16577880247) (lf 16577880247))) (node (node (lf 9597722763) (lf 123158389325840) (lf 852004) (lf 9597722763)) (node (lf 67624059232307) (lf 138546787123216) (lf 67624059232307) (lf 67624059232307)) (node (lf 121510733389981) (lf 123157382824032) (lf 121510733389981) (lf 121510733389981)) (node (lf 1139548161054703836) (lf 1826920) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10182728842672787832836) (lf 10939269166) (lf 14765342762) (lf 10182728842672787832836)) (node (lf 98531217785703672605851654) (lf 136347495432216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 117655261069376) (lf 7315693605) (lf 7315693605)) (node (lf 3490065) (lf 14764441608) (lf 3490065) (lf 3490065))) (node (node (lf 10478020867438799912972) (lf 1116994973108994106) (lf 120960372588604) (lf 10478020867438799912972)) (node (lf 121509793849485) (lf 8265042150715703230492) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211047) (lf 129755190755423) (lf 7584211047) (lf 7584211047)) (node (lf 3178821) (lf 107761535320076) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 3187075) (lf 1062970468271489044) (lf 1335435)) (node (lf 25841409253391) (lf 113254932348944) (lf 1802344) (lf 25841409253391)) (node (lf 5973401625) (lf 981884786405228598) (lf 5973401625) (lf 5973401625)) (node (lf 16712130805) (lf 1098983323848310826) (lf 16712130805) (lf 16712130805))) (node (node (lf 81000833945388945089052676) (lf 4295254040) (lf 882798990016725030) (lf 81000833945388945089052676)) (node (lf 35738222026781) (lf 900805692213133336) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 1135007169977516086) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 134148204068927) (lf 2056439) (lf 2056439))) (node (node (lf 12282159251) (lf 136350381572142) (lf 120958224924722) (lf 12282159251)) (node (lf 1646665) (lf 1008919572671741976) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 9298077857433082495048) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 111057654333448) (lf 3408159) (lf 3408159))) (node (node (lf 270351) (lf 123158389325888) (lf 7969885260326791331908) (lf 270351)) (node (lf 113813078204559) (lf 9298167905236374257692) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255348851) (lf 105012755988492) (lf 8255348851) (lf 8255348851)) (node (lf 3375437) (lf 7969939272735994298380) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000375941) (lf 10939293712) (lf 1098971775351734308) (lf 10000375941)) (node (lf 133603213615283) (lf 12079972368) (lf 1062970472834891864) (lf 133603213615283)) (node (lf 66526426767385) (lf 119858847760448) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980599019) (lf 13154902084) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154239495) (lf 136350381572120) (lf 13288128550) (lf 3154239495)) (node (lf 1441222253865320508) (lf 119852807602200) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 9445746397716005191840) (lf 7527172404258653405242) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658034753) (lf 909808493555515400) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269787) (lf 123157383241824) (lf 115460666966066) (lf 1269787)) (node (lf 118760746303684) (lf 837755296490569756) (lf 118760746303684) (lf 118760746303684)) (node (lf 8255266859) (lf 9150548943038434689100) (lf 8255266859) (lf 8255266859)) (node (lf 3162411) (lf 134148204068872) (lf 3162411) (lf 3162411))) (node (node (lf 1564823) (lf 927853686511222860) (lf 945863680867319876) (lf 1564823)) (node (lf 133605092909203) (lf 900819985864507438) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007157) (lf 1098983321835044876) (lf 2007157) (lf 2007157)) (node (lf 3424599) (lf 120956211462164) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13745036271621) (lf 13086605328) (lf 13153894436) (lf 13745036271621)) (node (lf 65424633258023) (lf 12080513040) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 112162266546252) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227619436) (lf 120959836610634) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5570256915) (lf 918841536836894748) (lf 801734196187250730) (lf 5570256915)) (node (lf 5167947781) (lf 918834384642424856) (lf 5167947781) (lf 5167947781)) (node (lf 1990887) (lf 918844280247222336) (lf 1990887) (lf 1990887)) (node (lf 3482023) (lf 6979633160) (lf 3482023) (lf 3482023))) (node (node (lf 14698111123) (lf 1008913531129298998) (lf 972885277557686332) (lf 14698111123)) (node (lf 8634058124478226456770) (lf 1135006072613863452) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129722662989) (lf 1117010363386036310) (lf 62129722662989) (lf 62129722662989)) (node (lf 3473719) (lf 9395552268) (lf 3473719) (lf 3473719))) (node (node (lf 1335331) (lf 981902379597906006) (lf 118760544075846) (lf 1335331)) (node (lf 7852302357) (lf 102262098051118) (lf 7852302357) (lf 7852302357)) (node (lf 1117027414004498612) (lf 12818284580) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3514795) (lf 9932603412) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 14765162516) (lf 548875)) (node (lf 10994520702000933650442) (lf 136352529055856) (lf 1062970471895367754) (lf 10994520702000933650442)) (node (lf 135804116164807) (lf 1117010363385823278) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 14967078950) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11476787339) (lf 136352529055760) (lf 120960372588580) (lf 11476787339)) (node (lf 32439015923739) (lf 1135017065582231568) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218653) (lf 138550545711216) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056879) (lf 15839518828) (lf 1056879) (lf 1056879))) (node (node (lf 98966516703378) (lf 112161125400622) (lf 7969939289228668715050) (lf 98966516703378)) (node (lf 113812943986823) (lf 981894675969933336) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443613413) (lf 1117012562409111616) (lf 16443613413) (lf 16443613413)) (node (lf 3375385) (lf 909834881834975240) (lf 3375385) (lf 3375385))) (node (node (lf 88521223348365) (lf 109964249595968) (lf 118754235842620) (lf 88521223348365)) (node (lf 130306960629901) (lf 7600977378459460927516) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449731119) (lf 105014769303560) (lf 7449731119) (lf 7449731119)) (node (lf 3342661) (lf 882782499758440460) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 4026843172) (lf 7158066364012550996100)) (node (lf 11142328850567594819598) (lf 7516389392) (lf 16375513192) (lf 11142328850567594819598)) (node (lf 66526426882121) (lf 918836590645182522) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712114393) (lf 11946156082) (lf 16712114393) (lf 16712114393))) (node (node (lf 9887797112474236461060) (lf 109964249595928) (lf 108856349261862) (lf 9887797112474236461060)) (node (lf 1423172670715281436) (lf 1008892084880637976) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1843297) (lf 7896125297933001785398) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 666609712007053320) (lf 2023647) (lf 2023647))) (node (node (lf 14429905047) (lf 138551552344110) (lf 7453367409167124955186) (lf 14429905047)) (node (lf 57730333745223) (lf 1008923970718318616) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642341) (lf 8265123239698251857992) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522847) (lf 1802248) (lf 3522847) (lf 3522847))) (node (node (lf 778267) (lf 136350381572160) (lf 7969903274725300846660) (lf 778267)) (node (lf 1071978770998050958) (lf 102266661453870) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255332403) (lf 860285394758287372) (lf 8255332403) (lf 8255332403)) (node (lf 3408207) (lf 972854492306014220) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1105927) (lf 10939293760) (lf 11945787428) (lf 1105927)) (node (lf 6863008549520194945170) (lf 112155286683664) (lf 9003074076237361938520) (lf 6863008549520194945170)) (node (lf 136904298930377) (lf 138550545711168) (lf 136904298930377) (lf 136904298930377)) (node (lf 16846315707) (lf 1004421477313478724) (lf 16846315707) (lf 16846315707))) (node (node (lf 113259295359110) (lf 107212853067804) (lf 14496235558) (lf 113259295359110)) (node (lf 1597507) (lf 138546786975768) (lf 1597507) (lf 1597507)) (node (lf 876645) (lf 9298059835337991585850) (lf 876645) (lf 876645)) (node (lf 17249050873) (lf 120956211331080) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107144219) (lf 136351522422851) (lf 129754318340146) (lf 6107144219)) (node (lf 50033081294923) (lf 1008892084880785436) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726091) (lf 1008918474234003532) (lf 15906726091) (lf 15906726091)) (node (lf 3359023) (lf 7231790286609372577804) (lf 3359023) (lf 3359023))) (node (node (lf 2214830105) (lf 1008918479804039244) (lf 972885278631592004) (lf 2214830105)) (node (lf 1089988771729391762) (lf 981884780365135918) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389599349) (lf 81370236289044) (lf 8389599349) (lf 8389599349)) (node (lf 3359067) (lf 81367887298580) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205138888510980100) (lf 107214597963792) (lf 107759119400996) (lf 9740205138888510980100)) (node (lf 11437512784544503480342) (lf 900819985864507408) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 121510733373595) (lf 981897980544761934) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025498824900668) (lf 1099000918181838922) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 12013707411) (lf 1008895937198424092) (lf 11408998442) (lf 12013707411)) (node (lf 125907571875973) (lf 918836583665713176) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 1135017065582231616) (lf 1925315) (lf 1925315)) (node (lf 3260681) (lf 93465468026888) (lf 3260681) (lf 3260681))) (node (node (lf 8043618171440365453450) (lf 1135014320695902262) (lf 13288128572) (lf 8043618171440365453450)) (node (lf 8634058124478159274122) (lf 7527109337371195686940) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408012) (lf 1117012562409291866) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3178813) (lf 7969759128750899150860) (lf 3178813) (lf 3178813))) (node (node (lf 417827) (lf 117660831318102) (lf 134153707094086) (lf 417827)) (node (lf 1531287650886516756) (lf 112155286831150) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 8121147507) (lf 516132) (lf 8121147507) (lf 8121147507)) (node (lf 3228003) (lf 81370840268820) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 7969939277134040809492) (lf 1204357)) (node (lf 12550758539) (lf 85763786211344) (lf 14765670482) (lf 12550758539)) (node (lf 8191327264458147414166) (lf 1117015860944044078) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077785) (lf 909832139498405930) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13624500363) (lf 10939121688) (lf 1062968266563715108) (lf 13624500363)) (node (lf 102816351084699) (lf 1117004865827602448) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520860) (lf 7527109351664846848054) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974959) (lf 1004421478253002834) (lf 974959) (lf 974959))) (node (node (lf 1237015) (lf 117660831105070) (lf 8707836073776157229098) (lf 1237015)) (node (lf 127008023109831) (lf 1135017065582231576) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 136347495825472) (lf 1892455) (lf 1892455)) (node (lf 3277083) (lf 120959432949768) (lf 3277083) (lf 3277083))) (node (node (lf 720662262378037388) (lf 112163272884288) (lf 129757136912444) (lf 720662262378037388)) (node (lf 1062970472097464460) (lf 918820093407363100) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856946281) (lf 778248) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293511) (lf 7969903243938975268876) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 118753161691172) (lf 2483101701)) (node (lf 11289668611578869858322) (lf 98966515712016) (lf 8707836095766389784658) (lf 11289668611578869858322)) (node (lf 8120967257) (lf 1008908583192756282) (lf 8120967257) (lf 8120967257)) (node (lf 8389615731) (lf 516156) (lf 8389615731) (lf 8389615731))) (node (node (lf 13758603405) (lf 112163272884248) (lf 118753161871398) (lf 13758603405)) (node (lf 1564735) (lf 12079972376) (lf 1564735) (lf 1564735)) (node (lf 1585337444088922144) (lf 1116992771199991862) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 9445859000902036996286) (lf 9395339272) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 18143619751945) (lf 12080144448) (lf 9002893911361545863218) (lf 18143619751945)) (node (lf 57729259970569) (lf 1008926169741606936) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004680) (lf 9150593976835685220424) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3260709) (lf 120960372588552) (lf 3260709) (lf 3260709))) (node (node (lf 1319063) (lf 918844288233209928) (lf 115461874925636) (lf 1319063)) (node (lf 6107619411) (lf 113261777895470) (lf 6107619411) (lf 6107619411)) (node (lf 16443662547) (lf 9395757068) (lf 16443662547) (lf 16443662547)) (node (lf 3162451) (lf 1062970467734618124) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4764803079) (lf 10939662403) (lf 491556) (lf 4764803079)) (node (lf 8929061901273685835922) (lf 102266661453840) (lf 1099008059235991656) (lf 8929061901273685835922)) (node (lf 136354006221000) (lf 981894682009878600) (lf 136354006221000) (lf 136354006221000)) (node (lf 9298289549712696230074) (lf 13289119814) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1224988445433233416) (lf 819744752848519196) (lf 16375513126) (lf 1224988445433233416)) (node (lf 680003) (lf 112162266251288) (lf 680003) (lf 680003)) (node (lf 942115) (lf 918836586081779770) (lf 942115) (lf 942115)) (node (lf 3162371) (lf 2550431752) (lf 3162371) (lf 3162371))) (node (node (lf 6107127819) (lf 100066497396790) (lf 9002983983354093436978) (lf 6107127819)) (node (lf 99740291233316286277107722) (lf 900818891990171676) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250187) (lf 1135019264605814860) (lf 16846250187) (lf 16846250187)) (node (lf 3506479) (lf 666609717644263436) (lf 3506479) (lf 3506479))) (node (node (lf 2214797329) (lf 1135019269370642508) (lf 1062970471492714564) (lf 2214797329)) (node (lf 7852466259) (lf 1135007169977434158) (lf 7852466259) (lf 7852466259)) (node (lf 139104933028083) (lf 9932890132) (lf 139104933028083) (lf 139104933028083)) (node (lf 3490139) (lf 972858889278373908) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1006739467) (lf 13086752784) (lf 1098987168514752548) (lf 1006739467)) (node (lf 1107989974220161174) (lf 918836583665713168) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8191345281055680184474) (lf 981902378591273046) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719085) (lf 14496292952) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12013756563) (lf 1116999920441557020) (lf 107763548586026) (lf 12013756563)) (node (lf 8412634141899923931268) (lf 1135009369000722456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 1008918473160097856) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195149) (lf 120958224842760) (lf 3195149) (lf 3195149))) (node (node (lf 33537319477269) (lf 927848738104918074) (lf 972888576092618812) (lf 33537319477269)) (node (lf 59928551710733) (lf 900805692213428252) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726093) (lf 105013293342740) (lf 15906726093) (lf 15906726093)) (node (lf 3350935) (lf 990889783952031756) (lf 3350935) (lf 3350935))) (node (node (lf 160535408844834) (lf 1008926174237950042) (lf 118760812511306) (lf 160535408844834)) (node (lf 65426780905495) (lf 123151745286190) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896983) (lf 115461539381284) (lf 7986896983) (lf 7986896983)) (node (lf 3211625) (lf 7748515297854340235284) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 90117) (lf 3260781) (lf 9002893894868871446548) (lf 90117)) (node (lf 56628540203047) (lf 1135026965952036954) (lf 7969939306820854759498) (lf 56628540203047)) (node (lf 103367511432038389123694614) (lf 1117002666804314158) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130791) (lf 134153237332004) (lf 16712130791) (lf 16712130791))) (node (node (lf 2885902347) (lf 117660831105040) (lf 14093533220) (lf 2885902347)) (node (lf 16644489396) (lf 123151745286160) (lf 16644489396) (lf 16644489396)) (node (lf 139103322218715) (lf 119858847940698) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606975724) (lf 1827036) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1677893651) (lf 102265520603182) (lf 7748542331546732412970) (lf 1677893651)) (node (lf 56630687948871) (lf 119852807749656) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047258149) (lf 1117005965339246656) (lf 7047258149) (lf 7047258149)) (node (lf 3408145) (lf 491528) (lf 3408145) (lf 3408145))) (node (node (lf 10478020867438799962132) (lf 1008913531397734458) (lf 15838576700) (lf 10478020867438799962132)) (node (lf 130305886871749) (lf 1116978477548437532) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 115461539487826) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3506497) (lf 120955674787852) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335431) (lf 3473785) (lf 972858890352525332) (lf 1335431)) (node (lf 1941675) (lf 4295163920) (lf 14496366680) (lf 1941675)) (node (lf 6510288983) (lf 100067638247478) (lf 6510288983) (lf 6510288983)) (node (lf 13872528070710259417176) (lf 972882534281707562) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 15944059559941) (lf 107214597963800) (lf 134148204068900) (lf 15944059559941)) (node (lf 1126004372998078618) (lf 98966515712024) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778331) (lf 1008906378532094006) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 14765514856) (lf 2105583) (lf 2105583))) (node (node (lf 3691175955) (lf 10939662382) (lf 1098971775352242218) (lf 3691175955)) (node (lf 8486430125394151096454) (lf 112157702848536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798631) (lf 8265060189303468556360) (lf 7986798631) (lf 7986798631)) (node (lf 3490077) (lf 13556596744) (lf 3490077) (lf 3490077))) (node (node (lf 990879889489035404) (lf 119857706909760) (lf 7453376426261984362564) (lf 990879889489035404)) (node (lf 12322920488879339945998) (lf 963856089681149980) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200723048) (lf 129755190755336) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3244363) (lf 9396092940) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 11408850980) (lf 2483200005)) (node (lf 102816619602099) (lf 1008892084880637968) (lf 1098993765584797778) (lf 102816619602099)) (node (lf 66526963769417) (lf 112162266251328) (lf 66526963769417) (lf 66526963769417)) (node (lf 8255266875) (lf 134153237332028) (lf 8255266875) (lf 8255266875))) (node (node (lf 3154255887) (lf 123158389325848) (lf 945863679390810150) (lf 3154255887)) (node (lf 1564859) (lf 112155286683672) (lf 1564859) (lf 1564859)) (node (lf 141302345441441) (lf 102262098100282) (lf 141302345441441) (lf 141302345441441)) (node (lf 8658067521) (lf 81366276538376) (lf 8658067521) (lf 8658067521))) (node (node (lf 10330573011789929414664) (lf 112162266251299) (lf 7969903264829696196658) (lf 10330573011789929414664)) (node (lf 118760746303684) (lf 1135043453861691416) (lf 118760746303684) (lf 118760746303684)) (node (lf 8255283307) (lf 8265069198701746569292) (lf 8255283307) (lf 8255283307)) (node (lf 3227943) (lf 14764802056) (lf 3227943) (lf 3227943))) (node (node (lf 1564827) (lf 1117002671837872200) (lf 134153572876356) (lf 1564827)) (node (lf 102158438020456222074355730) (lf 136351522422830) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 120959097995276) (lf 16846315699) (lf 16846315699)) (node (lf 3539285) (lf 9932406804) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13355901063) (lf 89620666875920) (lf 134148203708452) (lf 13355901063)) (node (lf 134152566751380) (lf 117659824472080) (lf 134152566751380) (lf 134152566751380)) (node (lf 12765696389844703002650) (lf 963882482523619404) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 70926889558077) (lf 14966931530) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3422724115) (lf 900827138327379996) (lf 129757136912422) (lf 3422724115)) (node (lf 1613893) (lf 12080513048) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 9298167921729048674362) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 6979616776) (lf 3293443) (lf 3293443))) (node (node (lf 12550643867) (lf 963870386754863158) (lf 909834881834975292) (lf 12550643867)) (node (lf 129207314784459) (lf 1008905283047260188) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930667) (lf 8265123247394833252438) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326259) (lf 76972793561100) (lf 3326259) (lf 3326259))) (node (node (lf 6510092321) (lf 113262784806990) (lf 111063962566726) (lf 6510092321)) (node (lf 7852466245) (lf 963872580610506798) (lf 7852466245) (lf 7852466245)) (node (lf 1135043461982863588) (lf 1062954525352886292) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3440993) (lf 990885386442326036) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 90119) (lf 3408241) (lf 8707773011286746021908) (lf 90119)) (node (lf 1400875) (lf 1117015865977405536) (lf 972888577166475338) (lf 1400875)) (node (lf 135804250415303) (lf 1008919572671741998) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 1564710) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403029131) (lf 10939662352) (lf 15838576676) (lf 10403029131)) (node (lf 33539064422427) (lf 918844280247222288) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103053766813) (lf 1117015864970772576) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609204256988) (lf 15838576703) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 99516339626131) (lf 13086752814) (lf 11409358890) (lf 99516339626131)) (node (lf 98531217821732469624815622) (lf 138546787123224) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 1117010363385823296) (lf 7852564549) (lf 7852564549)) (node (lf 3522833) (lf 6979813384) (lf 3522833) (lf 3522833))) (node (node (lf 86322065875085) (lf 1135014320964337722) (lf 115455700910140) (lf 86322065875085)) (node (lf 130306960629957) (lf 900805694897848348) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211023) (lf 105012755791880) (lf 7584211023) (lf 7584211023)) (node (lf 3195205) (lf 7748515293456293724172) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 3219847) (lf 1098999265290518548) (lf 1597579)) (node (lf 61026049810471) (lf 117653515730960) (lf 15839494252) (lf 61026049810471)) (node (lf 53332287348809) (lf 1008906384169500726) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130777) (lf 882810542271004722) (lf 16712130777) (lf 16712130777))) (node (node (lf 9887797105876965343236) (lf 10939269144) (lf 97860561813542) (lf 9887797105876965343236)) (node (lf 68723839311931) (lf 918820090991050776) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 7527172402059630149686) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 134153237332072) (lf 2056431) (lf 2056431))) (node (node (lf 14429642899) (lf 136347495456814) (lf 97863514685490) (lf 14429642899)) (node (lf 48933166964805) (lf 113257214492696) (lf 48933166964805) (lf 48933166964805)) (node (lf 135255904018630) (lf 8265105225299742343240) (lf 135255904018630) (lf 135255904018630)) (node (lf 3440927) (lf 1098989367538040840) (lf 3440927) (lf 3440927))) (node (node (lf 221207) (lf 10939662400) (lf 990900782826569796) (lf 221207)) (node (lf 131405532684431) (lf 1116978477548830748) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679251) (lf 122604942032908) (lf 7852679251) (lf 7852679251)) (node (lf 3391821) (lf 990907376138338316) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221601413) (lf 10939293720) (lf 97860561813540) (lf 13221601413)) (node (lf 133602810945683) (lf 100059182383120) (lf 1098999269853921368) (lf 133602810945683)) (node (lf 123709622509769) (lf 123157382692928) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980599003) (lf 13154115652) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301985295) (lf 136352529055768) (lf 1062958370958917670) (lf 5301985295)) (node (lf 11806492703664705601568) (lf 123151745138712) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1153045214564941984) (lf 8265042167208377647162) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969249) (lf 9932275720) (lf 8657969249) (lf 8657969249))) (node (node (lf 1946378259) (lf 12080930928) (lf 118759201898546) (lf 1946378259)) (node (lf 14497161414) (lf 85766202310684) (lf 14497161414) (lf 14497161414)) (node (lf 7181262891) (lf 9298122895628379537484) (lf 7181262891) (lf 7181262891)) (node (lf 3195179) (lf 666609713080860684) (lf 3195179) (lf 3195179))) (node (node (lf 1564815) (lf 963882483530252364) (lf 8707809066472044118084) (lf 1564815)) (node (lf 133605361344659) (lf 918834384642424878) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727597867123) (lf 105013292859412) (lf 68727597867123) (lf 68727597867123)) (node (lf 3473751) (lf 81370840072212) (lf 3473751) (lf 3473751)))) (node (node (node (lf 40133315338245) (lf 12080930832) (lf 945863679390810148) (lf 40133315338245)) (node (lf 65424633258007) (lf 136351522422800) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003542139091) (lf 1117004869854494796) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 111063493050442) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5570453523) (lf 927848736091652124) (lf 97867943788586) (lf 5570453523)) (node (lf 97926681079912863791333380) (lf 100063074762776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1008916274136809536) (lf 1892547) (lf 1892547)) (node (lf 3383707) (lf 93462515236872) (lf 3383707) (lf 3383707))) (node (node (lf 12550627467) (lf 100066497790006) (lf 120959432949820) (lf 12550627467)) (node (lf 8043708269824413548682) (lf 819740898383806492) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930637) (lf 9298276023513268551766) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506487) (lf 120955674607628) (lf 3506487) (lf 3506487))) (node (node (lf 303139) (lf 1008923975214694486) (lf 14765572166) (lf 303139)) (node (lf 1531287650886631492) (lf 1116994970222805038) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 1135041812513980596) (lf 122608700391460) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3539297) (lf 945837291111677972) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 9932963860) (lf 77978150488493595035746308)) (node (lf 10994736881380318601250) (lf 138549404860528) (lf 1062960569982451786) (lf 10994736881380318601250)) (node (lf 118211661586583) (lf 1008926169741606958) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 134155384815654) (lf 2039929) (lf 2039929))) (node (node (lf 13624270987) (lf 138549404860432) (lf 1098993765584617508) (lf 13624270987)) (node (lf 67623924949035) (lf 963882476215304208) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053652125) (lf 1135043457619820664) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056863) (lf 16375513151) (lf 1056863) (lf 1056863))) (node (node (lf 98966046916740) (lf 112163272884270) (lf 990907378151604266) (lf 98966046916740)) (node (lf 127008023060679) (lf 1008916274136809496) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 123152819290176) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 13153894408) (lf 3424537) (lf 3424537))) (node (node (lf 121506840682645) (lf 112155286831139) (lf 1062968266563715132) (lf 121506840682645)) (node (lf 1062970472097464516) (lf 7896125283639350624284) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943823) (lf 12818284552) (lf 16040943823) (lf 16040943823)) (node (lf 3162439) (lf 9002893890470824935436) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 3441021) (lf 107756703236132) (lf 1089541)) (node (lf 1466419) (lf 136347495104528) (lf 134156257230956) (lf 1466419)) (node (lf 48934106505241) (lf 927843789899939898) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249018073) (lf 120959098306610) (lf 17249018073) (lf 17249018073))) (node (node (lf 10537246859) (lf 112155286593560) (lf 111055640952870) (lf 10537246859)) (node (lf 1423205656265465914) (lf 85769423388696) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1585337444088922200) (lf 9150503894947532996662) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 2023615) (lf 76968229961736) (lf 2023615) (lf 2023615))) (node (node (lf 963870385950048390) (lf 102266662314042) (lf 107764085456946) (lf 963870385950048390)) (node (lf 57729259986953) (lf 117655261069336) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 981894677446475848) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178789) (lf 851976) (lf 3178789) (lf 3178789))) (node (node (lf 188431) (lf 136352529055808) (lf 990902981849858116) (lf 188431)) (node (lf 1071978770998018190) (lf 12080119854) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7718199347) (lf 882810539720867852) (lf 7718199347) (lf 7718199347)) (node (lf 3457359) (lf 8707836057283482812428) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1006706695) (lf 112161125400643) (lf 972875381952888868) (lf 1006706695)) (node (lf 8929061901273753084066) (lf 119852807602192) (lf 129757136912488) (lf 8929061901273753084066)) (node (lf 1117015867454570696) (lf 918844287226576968) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16846250203) (lf 122610312052804) (lf 16846250203) (lf 16846250203))) (node (node (lf 9346855575561) (lf 98966515769372) (lf 1802278) (lf 9346855575561)) (node (lf 565315) (lf 102266661453848) (lf 565315) (lf 565315)) (node (lf 876647) (lf 7896125300132025040954) (lf 876647) (lf 876647)) (node (lf 17249050849) (lf 81370839941128) (lf 17249050849) (lf 17249050849))) (node (node (lf 3959644179) (lf 138550546030716) (lf 134152364916786) (lf 3959644179)) (node (lf 99740291233317385855918146) (lf 1116978477548290076) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906726059) (lf 9150593979034708475980) (lf 15906726059) (lf 15906726059)) (node (lf 3408175) (lf 7453151215494289850380) (lf 3408175) (lf 3408175))) (node (node (lf 2214830097) (lf 112161125695564) (lf 8707836088069808390212) (lf 2214830097)) (node (lf 1089990970752647314) (lf 1008906378532012078) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121131109) (lf 882810540257738772) (lf 8121131109) (lf 8121131109)) (node (lf 3391835) (lf 882786895388786708) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205143286557491204) (lf 102265520603152) (lf 1062957271447273508) (lf 9740205143286557491204)) (node (lf 12282388631) (lf 1008906378532012048) (lf 12282388631) (lf 12282388631)) (node (lf 138003407855819) (lf 1008919578309034062) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245805) (lf 14094426194) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14161191059) (lf 1008913529384468508) (lf 93465468174378) (lf 14161191059)) (node (lf 125907840311429) (lf 1008908577555300376) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925283) (lf 927853678659469376) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 97860561813512) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 102265520652346) (lf 972886377069330492) (lf 1286173)) (node (lf 1679437) (lf 8264979100320919928860) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590604) (lf 1117015860944175200) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3244349) (lf 801717703512834060) (lf 3244349) (lf 3244349))) (node (node (lf 1400995) (lf 1117010366271782998) (lf 972886378143219782) (lf 1400995)) (node (lf 1761367) (lf 113254932676654) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 1564708) (lf 8121147495) (lf 8121147495)) (node (lf 3309923) (lf 1098959680723976212) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 990907376675209236) (lf 1335429)) (node (lf 15772115115) (lf 3087204368) (lf 14093713490) (lf 15772115115)) (node (lf 9076798002144061571222) (lf 136347495825454) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926621024345) (lf 12819185706) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 7453250302387237781643) (lf 12079882264) (lf 1098997064119549988) (lf 7453250302387237781643)) (node (lf 138001260109995) (lf 1135019264605519888) (lf 138001260109995) (lf 138001260109995)) (node (lf 9298167940976811278492) (lf 900819985864589366) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 909407) (lf 120960373481554) (lf 909407) (lf 909407))) (node (node (lf 1677910035) (lf 119857706909742) (lf 9002983978956046925866) (lf 1677910035)) (node (lf 118211393151111) (lf 927853678659469336) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449944167) (lf 138546787516480) (lf 7449944167) (lf 7449944167)) (node (lf 3375389) (lf 1098986069003108360) (lf 3375389) (lf 3375389))) (node (node (lf 8117288054694580748428) (lf 113260637044800) (lf 134155183489084) (lf 8117288054694580748428)) (node (lf 8707854107422429315212) (lf 9150503880653881835548) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 70926084186217) (lf 1826824) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342663) (lf 990902978091761676) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 134148203528228) (lf 4630585349)) (node (lf 11289920815357227327522) (lf 837755296490422288) (lf 9002984000946279481426) (lf 11289920815357227327522)) (node (lf 6510288921) (lf 102266661896250) (lf 6510288921) (lf 6510288921)) (node (lf 8389615707) (lf 1564732) (lf 8389615707) (lf 8389615707))) (node (node (lf 918820095354028164) (lf 113262784528408) (lf 129749620326438) (lf 918820095354028164)) (node (lf 532543) (lf 100059182383128) (lf 532543) (lf 532543)) (node (lf 12987084341976450662432) (lf 900822184887844922) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105473) (lf 972854491231649800) (lf 2105473) (lf 2105473))) (node (node (lf 48929945329673) (lf 13087703104) (lf 7453376416366379712562) (lf 48929945329673)) (node (lf 57730333745161) (lf 123152819290136) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196226605860044872) (lf 1117002666804641864) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3309861) (lf 115455700910088) (lf 3309861) (lf 3309861))) (node (node (lf 1319055) (lf 963880284506996808) (lf 118760409858116) (lf 1319055)) (node (lf 5839151123) (lf 117659824472110) (lf 5839151123) (lf 5839151123)) (node (lf 16443662515) (lf 12818939916) (lf 16443662515) (lf 16443662515)) (node (lf 3342675) (lf 1098999264753647628) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4764852231) (lf 2349006864) (lf 115454224334884) (lf 4764852231)) (node (lf 12148170901) (lf 12080119824) (lf 12148170901) (lf 12148170901)) (node (lf 136354476007624) (lf 1008916279774150728) (lf 136354476007624) (lf 136354476007624)) (node (lf 2072701) (lf 13288333382) (lf 2072701) (lf 2072701))) (node (node (lf 1224996691971784716) (lf 878301993364799516) (lf 1098993765584617510) (lf 1224996691971784716)) (node (lf 1614019) (lf 113261777895448) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 9150503897146556252218) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 4026826760) (lf 3187075) (lf 3187075))) (node (node (lf 6107389979) (lf 107214598045750) (lf 120958225285170) (lf 6107389979)) (node (lf 99740291233317385788735498) (lf 918833290499686428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 9298276018015710412876) (lf 16846250155) (lf 16846250155)) (node (lf 3522863) (lf 9002677717688710758412) (lf 3522863) (lf 3522863))) (node (node (lf 4362346521) (lf 963883583041880142) (lf 1098999268511744068) (lf 4362346521)) (node (lf 5973368853) (lf 102258876825646) (lf 5973368853) (lf 5973368853)) (node (lf 139104664576181) (lf 14966489108) (lf 139104664576181) (lf 139104664576181)) (node (lf 3539291) (lf 1098959680723795988) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1812045835) (lf 109962102112272) (lf 13556596772) (lf 1812045835)) (node (lf 1499317) (lf 981886979388424208) (lf 1499317) (lf 1499317)) (node (lf 9224371956933029675162) (lf 1008923976355545174) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 14967046232) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161240211) (lf 1135014318951071772) (lf 7969876238833885413418) (lf 14161240211)) (node (lf 1026930679425286276) (lf 109955995140120) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 112157702848576) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 97863514603528) (lf 3244301) (lf 3244301))) (node (node (lf 33537319477261) (lf 963877535123947578) (lf 14093533244) (lf 33537319477261)) (node (lf 59928551661581) (lf 918820090991345692) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 105014769737770) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375425) (lf 882782497342455820) (lf 3375425) (lf 3375425))) (node (node (lf 1315106069256880132) (lf 1008926176385433690) (lf 14765604938) (lf 1315106069256880132)) (node (lf 103367511432038939215151174) (lf 7516717102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986896951) (lf 122609640030244) (lf 7986896951) (lf 7986896951)) (node (lf 3309929) (lf 7969876226739257507860) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155653) (lf 3342701) (lf 108861583835156) (lf 155653)) (node (lf 10846928735012479320070) (lf 123156241973344) (lf 990907380299087946) (lf 10846928735012479320070)) (node (lf 119311441748167) (lf 1135017065582231598) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130775) (lf 134155384815652) (lf 16712130775) (lf 16712130775))) (node (node (lf 5033385995) (lf 119859854393360) (lf 14496235556) (lf 5033385995)) (node (lf 1531963) (lf 7516717072) (lf 1531963) (lf 1531963)) (node (lf 123709890977949) (lf 1117012566435889242) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606975708) (lf 1564776) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1946361877) (lf 107214866432046) (lf 115460130095146) (lf 1946361877)) (node (lf 98531217821735768226848834) (lf 123151745286168) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852630117) (lf 1135020364117164096) (lf 7852630117) (lf 7852630117)) (node (lf 3440913) (lf 115454224334856) (lf 3440913) (lf 3440913))) (node (node (lf 10478020867438799962124) (lf 102265521045562) (lf 16375513148) (lf 10478020867438799962124)) (node (lf 112713566560397) (lf 7527172387765978988572) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 14765514847) (lf 1957999) (lf 1957999)) (node (lf 3522881) (lf 1098955282677465100) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597575) (lf 3506553) (lf 9002983966861419020308) (lf 1597575)) (node (lf 1941645) (lf 109955994812432) (lf 129756868477016) (lf 1941645)) (node (lf 5973401673) (lf 918834391621926966) (lf 5973401673) (lf 5973401673)) (node (lf 13872528070710125199448) (lf 120959098241066) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 42333143965709) (lf 102265520603160) (lf 1099008059235991588) (lf 42333143965709)) (node (lf 1126004372998013082) (lf 837755296490422296) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 778327) (lf 100063074844726) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 129757137592428) (lf 2105567) (lf 2105567))) (node (node (lf 3691175943) (lf 13087146030) (lf 9003074050948594499626) (lf 3691175943)) (node (lf 8486466154191170060422) (lf 1117004865827602456) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 918844282663174216) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 972888576092618760) (lf 3522845) (lf 3522845))) (node (node (lf 270363) (lf 119859854393408) (lf 108864805060676) (lf 270363)) (node (lf 12322920488879339913230) (lf 9150548916650155622428) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200706664) (lf 134153237331976) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3293515) (lf 129751768203276) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 945849385739436068) (lf 4630683653)) (node (lf 133602945179827) (lf 85769423388688) (lf 9003074072938827055186) (lf 133602945179827)) (node (lf 53332287234073) (lf 113261777895488) (lf 53332287234073) (lf 53332287234073)) (node (lf 8255135803) (lf 1004413780731969604) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301739535) (lf 10939662360) (lf 972885277557686310) (lf 5301739535)) (node (lf 1564855) (lf 113254932529176) (lf 1564855) (lf 1564855)) (node (lf 1153045214564942040) (lf 1116994970222854202) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658034801) (lf 81367887151112) (lf 8658034801) (lf 8658034801))) (node (node (lf 10330573015638421454856) (lf 112162266251331) (lf 990902980641898546) (lf 10330573015638421454856)) (node (lf 118760746303684) (lf 98966515859484) (lf 118760746303684) (lf 118760746303684)) (node (lf 7315742795) (lf 9150512914241415659596) (lf 7315742795) (lf 7315742795)) (node (lf 3309863) (lf 134155183489032) (lf 3309863) (lf 3309863))) (node (node (lf 1826971) (lf 1135017065582231619) (lf 7969939303522319876164) (lf 1826971)) (node (lf 133605361377491) (lf 138550545711150) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 105012756545548) (lf 16309182643) (lf 16309182643)) (node (lf 3359063) (lf 945837291111481364) (lf 3359063) (lf 3359063)))) (node (node (node (lf 108861718642823) (lf 107212852920336) (lf 891820483057057828) (lf 108861718642823)) (node (lf 1499191) (lf 119858847760400) (lf 1499191) (lf 1499191)) (node (lf 12765696389844702937114) (lf 981896881033134156) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 70926889492541) (lf 1004418179181199434) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 5570207763) (lf 918820090991108124) (lf 134148204068902) (lf 5570207763)) (node (lf 5167980613) (lf 138550545711128) (lf 5167980613) (lf 5167980613)) (node (lf 1876131) (lf 1135009369001164858) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 111055640772616) (lf 3318163) (lf 3318163))) (node (node (lf 14698127515) (lf 981891933365026870) (lf 13153894460) (lf 14698127515)) (node (lf 120410282221707) (lf 98966516400156) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129722712141) (lf 981902374027870294) (lf 62129722712141) (lf 62129722712141)) (node (lf 3359031) (lf 1062926485121433612) (lf 3359031) (lf 3359031))) (node (node (lf 15100813469) (lf 1117005970372755534) (lf 7748542346939895201862) (lf 15100813469)) (node (lf 5973254165) (lf 981886979388424238) (lf 5973254165) (lf 5973254165)) (node (lf 9298276040563618513076) (lf 1098983322371915796) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3473761) (lf 801722101559345172) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 155655) (lf 3441009) (lf 115458653700116) (lf 155655)) (node (lf 32438747488267) (lf 1135030264486920288) (lf 8707836091368343273546) (lf 32438747488267)) (node (lf 119311441649815) (lf 1117005965339246638) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 122609640030246) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476770955) (lf 13087146000) (lf 16375513124) (lf 11476770955)) (node (lf 67624059232299) (lf 1008916274136809488) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103322218701) (lf 1135030263480287328) (lf 139103322218701) (lf 139103322218701)) (node (lf 1056891) (lf 15839256684) (lf 1056891) (lf 1056891))) (node (node (lf 99516339626117) (lf 109962102112302) (lf 129753781469226) (lf 99516339626117)) (node (lf 118211393167559) (lf 918844280247222296) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852564517) (lf 1008926169741606976) (lf 7852564517) (lf 7852564517)) (node (lf 3277077) (lf 134148203708424) (lf 3277077) (lf 3277077))) (node (node (lf 121506572230805) (lf 109962102112320) (lf 1098993765584617532) (lf 121506572230805)) (node (lf 121509793800333) (lf 9150485866255372320796) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210991) (lf 105013292728328) (lf 7584210991) (lf 7584210991)) (node (lf 3227973) (lf 7969876222341210996748) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 3375485) (lf 1098959680724336660) (lf 1335443)) (node (lf 61026049810447) (lf 119852807421968) (lf 16376365172) (lf 61026049810447)) (node (lf 66526963769431) (lf 102266661503034) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956283609) (lf 1004410480989077554) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 9887797112474236461066) (lf 4496818200) (lf 882803388063301670) (lf 9887797112474236461066)) (node (lf 68723570860061) (lf 927827290380009496) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 900819988549009462) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 134148204068959) (lf 2056383) (lf 2056383))) (node (node (lf 12282159239) (lf 136352529055790) (lf 1062947375842558002) (lf 12282159239)) (node (lf 57729259987013) (lf 1117005965339246616) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642343) (lf 963880278936961096) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473695) (lf 14093533192) (lf 3473695) (lf 3473695))) (node (node (lf 221199) (lf 7516741696) (lf 111063828348996) (lf 221199)) (node (lf 1071978770998051014) (lf 1134992876326748188) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679219) (lf 122604942049292) (lf 7852679219) (lf 7852679219)) (node (lf 3457357) (lf 9002956940865608237068) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221666949) (lf 10939293742) (lf 882803388063301668) (lf 13221666949)) (node (lf 102816619585683) (lf 102258474074128) (lf 1062968266563846232) (lf 102816619585683)) (node (lf 136904298930391) (lf 12080513088) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980598971) (lf 14966882372) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892706443) (lf 138551552344088) (lf 13556596774) (lf 13892706443)) (node (lf 11806492703664705601568) (lf 7516569624) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1153045214564909216) (lf 900822187572265018) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8657969217) (lf 945837291111350280) (lf 8657969217) (lf 8657969217))) (node (node (lf 1946378251) (lf 13087703152) (lf 14765408306) (lf 1946378251)) (node (lf 14497161412) (lf 918820090991198236) (lf 14497161412) (lf 14497161412)) (node (lf 16040960235) (lf 9150566957436944203852) (lf 16040960235) (lf 16040960235)) (node (lf 3244331) (lf 666609713215078412) (lf 3244331) (lf 3244331))) (node (node (lf 8191210140627507527822) (lf 981896882039767116) (lf 9002956971651933814852) (lf 8191210140627507527822)) (node (lf 1089990970954113218) (lf 927841584031383598) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121131123) (lf 860280997248581652) (lf 8121131123) (lf 8121131123)) (node (lf 3490135) (lf 1062930883167944724) (lf 3490135) (lf 3490135)))) (node (node (node (lf 40133852274697) (lf 13087703056) (lf 972885277557686308) (lf 40133852274697)) (node (lf 65424633159703) (lf 138550545711120) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439131) (lf 1135019268364009548) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227619388) (lf 1062960575552520266) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10134659219) (lf 963877533110681628) (lf 882798990016872490) (lf 10134659219)) (node (lf 125907840344261) (lf 102258876825624) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 109958679560256) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 909820588183601160) (lf 3211529) (lf 3211529))) (node (node (lf 14698111115) (lf 107214598438966) (lf 107759119401020) (lf 14698111115)) (node (lf 8634004080183119200394) (lf 7527091322972686172188) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788193594314408036) (lf 1008926170815397978) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 1098955282677284876) (lf 3359035) (lf 3359035))) (node (node (lf 319523) (lf 1008923977362178134) (lf 13288407110) (lf 319523)) (node (lf 1531272257321074708) (lf 1135009369000722478) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 1135043461982748852) (lf 111063492804644) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 3162467) (lf 972858889278554132) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 129752305074196) (lf 1106053)) (node (lf 10994736874783047434250) (lf 138551552344176) (lf 9003074068540780544074) (lf 10994736874783047434250)) (node (lf 135804116066455) (lf 1117012562409111598) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393833) (lf 882810541734133802) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11476885643) (lf 138551552344080) (lf 120960775290916) (lf 11476885643)) (node (lf 94905178124558541550665754) (lf 981896874993221648) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520908) (lf 837769590544482358) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1007735) (lf 16376127604) (lf 1007735) (lf 1007735))) (node (node (lf 810733704834072708) (lf 113262784528430) (lf 945849387216158762) (lf 810733704834072708)) (node (lf 118210990497927) (lf 109958679560216) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 1117015860944044096) (lf 16443547845) (lf 16443547845)) (node (lf 3490073) (lf 945863679390810120) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682637) (lf 112161125400640) (lf 1098997064119550012) (lf 121506840682637)) (node (lf 990904631520952460) (lf 8043699236229295472668) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911055) (lf 111063492804616) (lf 16040911055) (lf 16040911055)) (node (lf 3211591) (lf 108861046964236) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 3473789) (lf 108856349081636) (lf 872488965)) (node (lf 32439284424723) (lf 138546786795536) (lf 990910679370891346) (lf 32439284424723)) (node (lf 66526426882073) (lf 963872586918969402) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410315284696) (lf 105015306682418) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10537246853) (lf 112161125400600) (lf 491558) (lf 10537246853)) (node (lf 1423205656064114716) (lf 1116978477548142616) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1585320401457315872) (lf 963870383332311094) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 1958111) (lf 801717702841434120) (lf 1958111) (lf 1958111))) (node (node (lf 13745439023113) (lf 12080119843) (lf 7969876243231931924530) (lf 13745439023113)) (node (lf 57730333745221) (lf 1117010363385823256) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282196226605860044900) (lf 9150566955237920948296) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195173) (lf 15838576648) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614215221262) (lf 138549404860480) (lf 909834883848290372) (lf 86441664369572614215221262)) (node (lf 8781650092016033906830) (lf 109963242962990) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 891817738975625228) (lf 16577896691) (lf 16577896691)) (node (lf 3490127) (lf 9002983962463372509196) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1543577607) (lf 117660831105059) (lf 120958224842788) (lf 1543577607)) (node (lf 8929043885775664726162) (lf 7516569616) (lf 134155183489128) (lf 8929043885775664726162)) (node (lf 123159866687688) (lf 927851486481334344) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846250171) (lf 1062957277017636932) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143082815497) (lf 98966986522652) (lf 852006) (lf 18143082815497)) (node (lf 581699) (lf 12080119832) (lf 581699) (lf 581699)) (node (lf 942183) (lf 8043699252721969889338) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 1062930883167813640) (lf 17249018081) (lf 17249018081))) (node (node (lf 6107127827) (lf 837769597188259894) (lf 990910677223407666) (lf 6107127827)) (node (lf 99739700883462732043010058) (lf 837768497206870044) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943819) (lf 9298167931624653324364) (lf 16040943819) (lf 16040943819)) (node (lf 3440943) (lf 81373255860236) (lf 3440943) (lf 3440943))) (node (node (lf 4362346525) (lf 112163273179212) (lf 9002983993249698086980) (lf 4362346525)) (node (lf 8929206034056095482002) (lf 100063074762798) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389566565) (lf 909832138022010900) (lf 8389566565) (lf 8389566565)) (node (lf 3440987) (lf 9932423188) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205143287027277828) (lf 107214866432016) (lf 1098986069003108388) (lf 9740205143287027277828)) (node (lf 16577388723) (lf 102258876825616) (lf 16577388723) (lf 16577388723)) (node (lf 138003407855771) (lf 113261778174030) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245789) (lf 14093639762) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12013723795) (lf 89620667564060) (lf 1062942977796046890) (lf 12013723795)) (node (lf 1026932878649893058) (lf 102262098051096) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990851) (lf 963882476215304256) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 909824986230177800) (lf 3326217) (lf 3326217))) (node (node (lf 33537051025429) (lf 107214866481210) (lf 108858631045180) (lf 33537051025429)) (node (lf 59928551710789) (lf 837755300114546716) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788193594314358860) (lf 1135043453861691504) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3277117) (lf 97865930522636) (lf 3277117) (lf 3277117))) (node (node (lf 1466531) (lf 1117010368419266646) (lf 120959567462470) (lf 1466531)) (node (lf 48934106587207) (lf 117653516058670) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 778276) (lf 8121147479) (lf 8121147479)) (node (lf 3342691) (lf 7453367392674450538516) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 945837292588253204) (lf 1597573)) (node (lf 15771984011) (lf 12079792144) (lf 129756465823826) (lf 15771984011)) (node (lf 9076798002144061472918) (lf 138546787516462) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950943320) (lf 11409285162) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1155085) (lf 12080144408) (lf 129757136912420) (lf 1155085)) (node (lf 138001260044443) (lf 1117010363385823248) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135028616763637916) (lf 918834384642506806) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 115457138689183988937637950) (lf 1062964973599031378) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1677910023) (lf 119859854393390) (lf 120957688414250) (lf 1677910023)) (node (lf 127008023044231) (lf 963882476215304216) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 1135043453861691456) (lf 7986815079) (lf 7986815079)) (node (lf 3391773) (lf 13288128520) (lf 3391773) (lf 3391773))) (node (node (lf 990879889489084564) (lf 113262784528448) (lf 129749620686908) (lf 990879889489084564)) (node (lf 1062970472097415308) (lf 9298077833243826683932) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13577380161132323242088) (lf 115461539381256) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408201) (lf 115458116829196) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 93462515236900) (lf 1409392645)) (node (lf 11289920813158002606098) (lf 85766202163216) (lf 120960372768850) (lf 11289920813158002606098)) (node (lf 8120901705) (lf 1116994974249844794) (lf 8120901705) (lf 8120901705)) (node (lf 8389615675) (lf 115461539381308) (lf 8389615675) (lf 8389615675))) (node (node (lf 1171471) (lf 117658683621400) (lf 134148203708454) (lf 1171471)) (node (lf 516155) (lf 102258474074136) (lf 516155) (lf 516155)) (node (lf 141302345474265) (lf 918836583665762362) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658067577) (lf 120955674394632) (lf 8658067577) (lf 8658067577))) (node (node (lf 10330320810210796666888) (lf 109963242962979) (lf 108863597101106) (lf 10330320810210796666888)) (node (lf 12101532535098123534344) (lf 1117015860944044056) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 13282196226605860028488) (lf 1135017065582559304) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3326245) (lf 1098993765584617480) (lf 3326245) (lf 3326245))) (node (node (lf 1564833) (lf 1008916280780783688) (lf 14765555780) (lf 1564833)) (node (lf 7718264915) (lf 119858847760430) (lf 7718264915) (lf 7718264915)) (node (lf 16577880275) (lf 9396019212) (lf 16577880275) (lf 16577880275)) (node (lf 3375445) (lf 1098955282677825548) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2617434119) (lf 10938941456) (lf 118753161871396) (lf 2617434119)) (node (lf 16443154611) (lf 109963242962960) (lf 16443154611) (lf 16443154611)) (node (lf 1794139) (lf 109963243290696) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 13556596799) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1224996691971784712) (lf 837759151358033948) (lf 118754235842598) (lf 1224996691971784712)) (node (lf 1630403) (lf 117659824472088) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 9298077849736501100602) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 107756703219720) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957988797898440714) (lf 900827140072210486) (lf 1098999267303784498) (lf 85232590957988797898440714)) (node (lf 120410416455883) (lf 927840489754443804) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772246187) (lf 8265123242996786741326) (lf 15772246187) (lf 15772246187)) (node (lf 3162419) (lf 882782497342259212) (lf 3162419) (lf 3162419))) (node (node (lf 6509830169) (lf 981897981551394894) (lf 1062957271447568452) (lf 6509830169)) (node (lf 7852417093) (lf 900822184887795758) (lf 7852417093) (lf 7852417093)) (node (lf 139104933028069) (lf 945860935041040404) (lf 139104933028069) (lf 139104933028069)) (node (lf 3318163) (lf 765693304540315668) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2885787659) (lf 112163272884240) (lf 972888576092618788) (lf 2885787659)) (node (lf 16711606453) (lf 1008908577555300368) (lf 16711606453) (lf 16711606453)) (node (lf 9224371956933029609626) (lf 117659824685142) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 1802303) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14161436819) (lf 12080930862) (lf 990899681570095146) (lf 14161436819)) (node (lf 1026932878448541828) (lf 112155286831128) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315726437) (lf 1117004865827602496) (lf 7315726437) (lf 7315726437)) (node (lf 3293453) (lf 1062947375842476040) (lf 3293453) (lf 3293453))) (node (node (lf 33537050976269) (lf 981886984287633466) (lf 14496235580) (lf 33537050976269)) (node (lf 1495254455082893380) (lf 927827290380304412) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16980484325) (lf 105015306608690) (lf 16980484325) (lf 16980484325)) (node (lf 3408193) (lf 9395732492) (lf 3408193) (lf 3408193))) (node (node (lf 1315106069256880132) (lf 119857707090010) (lf 13556842570) (lf 1315106069256880132)) (node (lf 103366625961301253300994070) (lf 136347495432238) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986798679) (lf 122610042732580) (lf 7986798679) (lf 7986798679)) (node (lf 3342697) (lf 990899680093700116) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 990900779605344276) (lf 286725)) (node (lf 10847144907794593103878) (lf 123158389456992) (lf 9002956974950468698186) (lf 10847144907794593103878)) (node (lf 135804250415315) (lf 1008918473160097838) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880279) (lf 122608700391462) (lf 16577880279) (lf 16577880279))) (node (node (lf 5033517067) (lf 123156241842192) (lf 1802276) (lf 5033517067)) (node (lf 33539064487979) (lf 136347495432208) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766861) (lf 1135026964945403994) (lf 139103053766861) (lf 139103053766861)) (node (lf 1153060609606910172) (lf 852063) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1677893637) (lf 4295344163) (lf 118758665027626) (lf 1677893637)) (node (lf 98530627489893313900199942) (lf 7516717080) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693637) (lf 1008923970718318656) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 118753161871368) (lf 3457297) (lf 3457297))) (node (node (lf 10478020865789331144716) (lf 107214866874426) (lf 972892974139195452) (lf 10478020865789331144716)) (node (lf 130306960629963) (lf 7896107269240841109532) (lf 130306960629963) (lf 130306960629963)) (node (lf 7584211051) (lf 12818645087) (lf 7584211051) (lf 7584211051)) (node (lf 3547567) (lf 7453367388276404027404) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3539321) (lf 120956212019220) (lf 1204363)) (node (lf 15839084684) (lf 112155286503440) (lf 134154915053656) (lf 15839084684)) (node (lf 8120901719) (lf 927841590876684342) (lf 8120901719) (lf 8120901719)) (node (lf 136905775554777) (lf 1062954526829281322) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9887580933094851559428) (lf 107214866432024) (lf 93462515236902) (lf 9887580933094851559428)) (node (lf 9224227823600260169882) (lf 85766202163224) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 1116992771199598646) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 129755190755432) (lf 2105535) (lf 2105535))) (node (node (lf 5838921751) (lf 136347495284771) (lf 11945869362) (lf 5838921751)) (node (lf 8486466157489704943750) (lf 1135019264605519896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 9150503904843137646664) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 120959835652104) (lf 3359007) (lf 3359007))) (node (node (lf 270359) (lf 123156241842240) (lf 7748524331441874059332) (lf 270359)) (node (lf 131405532717255) (lf 1008892085954936860) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 860268902083624972) (lf 1990771) (lf 1990771)) (node (lf 3342667) (lf 134149814779916) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 972870983906312228) (lf 4630814725)) (node (lf 102816485367955) (lf 1134992876326060048) (lf 120960775422040) (lf 102816485367955)) (node (lf 66526963769369) (lf 117659824472128) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599027) (lf 13153894463) (lf 16980599027) (lf 16980599027))) (node (node (lf 3154239499) (lf 13087146008) (lf 1098986069003108390) (lf 3154239499)) (node (lf 1441187619047702560) (lf 117653515911192) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1013431976714764448) (lf 1135009369000771642) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658034785) (lf 882786895388639240) (lf 8658034785) (lf 8658034785))) (node (node (lf 10330573015638421438472) (lf 119858847760451) (lf 909824988243640370) (lf 10330573015638421438472)) (node (lf 13490503876) (lf 819740897712652316) (lf 13490503876) (lf 13490503876)) (node (lf 7315742763) (lf 8265105227498765598796) (lf 7315742763) (lf 7315742763)) (node (lf 3326247) (lf 129749620686856) (lf 3326247) (lf 3326247))) (node (node (lf 1237135) (lf 1135017070347386952) (lf 990907379896434756) (lf 1237135)) (node (lf 120410953375891) (lf 100059853537326) (lf 120410953375891) (lf 120410953375891)) (node (lf 9224480056519836713138) (lf 1062954524816015372) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3408215) (lf 972858889278357524) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13745036271623) (lf 10939121680) (lf 909834881834975268) (lf 13745036271623)) (node (lf 30239992635415) (lf 123157382692880) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825607806998102042) (lf 1008918478797406284) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 68727329366077) (lf 972888583004946506) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3422773267) (lf 918820090991370268) (lf 1099008059235991590) (lf 3422773267)) (node (lf 6778626117) (lf 100059853537304) (lf 6778626117) (lf 6778626117)) (node (lf 1925351) (lf 9298276008120105762874) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 311304) (lf 3350935) (lf 3350935))) (node (node (lf 12550627475) (lf 1008906383028650038) (lf 945863679390810172) (lf 12550627475)) (node (lf 129207314800843) (lf 1116991674104348700) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930661) (lf 9150593984532266614870) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424567) (lf 76969840787468) (lf 3424567) (lf 3424567))) (node (node (lf 15033704604) (lf 1135020368882270286) (lf 115462009143366) (lf 15033704604)) (node (lf 7852466197) (lf 1008908577555300398) (lf 7852466197) (lf 7852466197)) (node (lf 1135043461982863540) (lf 105015306240036) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3490145) (lf 97866467393556) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155659) (lf 3457393) (lf 118757188632596) (lf 155659)) (node (lf 58827831894059) (lf 136350381572208) (lf 9002983996548232970314) (lf 58827831894059)) (node (lf 135804250415255) (lf 1135020364117164078) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577650871) (lf 122610042732582) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624254603) (lf 136350381572112) (lf 972892974139195428) (lf 13624254603)) (node (lf 67624059232283) (lf 1117002666804314128) (lf 67624059232283) (lf 67624059232283)) (node (lf 123709890863261) (lf 136351522422896) (lf 123709890863261) (lf 123709890863261)) (node (lf 1056887) (lf 15838576735) (lf 1056887) (lf 1056887))) (node (node (lf 85771907383428) (lf 109964249595950) (lf 134151828045866) (lf 85771907383428)) (node (lf 127007486189767) (lf 963880277192015896) (lf 127007486189767) (lf 127007486189767)) (node (lf 6778560549) (lf 119854284357696) (lf 6778560549) (lf 6778560549)) (node (lf 3293461) (lf 891820483057057800) (lf 3293461) (lf 3293461))) (node (node (lf 121506572230797) (lf 109955995164736) (lf 120960775290940) (lf 121506572230797)) (node (lf 130305886822541) (lf 9298059818845317169180) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960495) (lf 12818087944) (lf 7449960495) (lf 7449960495)) (node (lf 3293509) (lf 990899679556829196) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597587) (lf 3391869) (lf 9003074038853966594068) (lf 1597587)) (node (lf 11142328850567594852366) (lf 123151744958480) (lf 15838576744) (lf 11142328850567594852366)) (node (lf 53332287348761) (lf 900822192135667770) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249018101) (lf 12819251250) (lf 17249018101) (lf 17249018101))) (node (node (lf 9887797112474035109892) (lf 13086752792) (lf 107756703416358) (lf 9887797112474035109892)) (node (lf 68723839311901) (lf 963856087935844376) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827023) (lf 9298059833138968330294) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 1099008064269221996) (lf 2023663) (lf 2023663))) (node (node (lf 14429642887) (lf 138549404860462) (lf 7305793456577180106802) (lf 14429642887)) (node (lf 40136939708425) (lf 1135020364117164056) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243913) (lf 9150548940839411433544) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490079) (lf 14496235528) (lf 3490079) (lf 3490079))) (node (node (lf 516123) (lf 13087146048) (lf 7748542345840383574084) (lf 516123)) (node (lf 999912930287337614) (lf 9298275991627431346204) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986896947) (lf 860280996711710732) (lf 7986896947) (lf 7986896947)) (node (lf 3359055) (lf 990910674673270796) (lf 3359055) (lf 3359055)))) (node (node (node (lf 107762072780933) (lf 13086752803) (lf 909824986230177828) (lf 107762072780933)) (node (lf 133603213598867) (lf 4295344144) (lf 1098997064119681112) (lf 133603213598867)) (node (lf 136903762043081) (lf 136351522422848) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846315739) (lf 1004418178778546244) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892706439) (lf 89620667023388) (lf 14093533222) (lf 13892706439)) (node (lf 1441222253865320480) (lf 136347495284760) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 843877) (lf 9150485882748046737466) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 972858889278226440) (lf 8657838145) (lf 8657838145))) (node (node (lf 3959660571) (lf 136351522422819) (lf 11946229810) (lf 3959660571)) (node (lf 1663051) (lf 927827290380156956) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 9298140910026889052236) (lf 16846266603) (lf 16846266603)) (node (lf 3309867) (lf 666609714691473420) (lf 3309867) (lf 3309867))) (node (node (lf 1318945) (lf 1008918477656555596) (lf 990910678431367236) (lf 1318945)) (node (lf 981902380672499858) (lf 963870381587218478) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389566579) (lf 860285395295158292) (lf 8389566579) (lf 8389566579)) (node (lf 3539287) (lf 1098959680723779604) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9739988966106397196292) (lf 100066497314832) (lf 120959432949796) (lf 9739988966106397196292)) (node (lf 11437512784544503578646) (lf 100059853537296) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 138003542139083) (lf 963883582035247182) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227553852) (lf 1098989372571549770) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10403094675) (lf 981891931620196380) (lf 909820588183748650) (lf 10403094675)) (node (lf 112713432342661) (lf 900822184887795736) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 1117002666804314176) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 11408850952) (lf 3227913) (lf 3227913))) (node (node (lf 14698373275) (lf 1116999922186387510) (lf 1098986069003108412) (lf 14698373275)) (node (lf 8634058123378647646346) (lf 7379535384781250838556) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429734148749317144652) (lf 9150593986731289870426) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3391803) (lf 93467883945996) (lf 3391803) (lf 3391803))) (node (node (lf 352291) (lf 117658683834454) (lf 129755660517446) (lf 352291)) (node (lf 1531287650886631444) (lf 109955995140142) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 2023543) (lf 122609103093796) (lf 2023543) (lf 2023543)) (node (lf 3195235) (lf 120956211658772) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138821) (lf 3178869) (lf 134150351650836) (lf 1138821)) (node (lf 10994736881380117200906) (lf 1135043458626453624) (lf 118761349382226) (lf 10994736881380117200906)) (node (lf 9076798002144061571270) (lf 123152819290158) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926621122665) (lf 1004410480452206634) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13624369291) (lf 107212852920344) (lf 118754235842596) (lf 13624369291)) (node (lf 94905178124558541550600218) (lf 1008918473160097808) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1008927827197264028) (lf 7379535399074901999670) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1007727) (lf 16375513183) (lf 1007727) (lf 1007727))) (node (node (lf 98966516703364) (lf 117658683621422) (lf 972870984980430890) (lf 98966516703364)) (node (lf 127007083520135) (lf 1117002666804314136) (lf 127007083520135) (lf 127007083520135)) (node (lf 134156258156740) (lf 1135030259721961536) (lf 134156258156740) (lf 134156258156740)) (node (lf 3522841) (lf 972885277557686280) (lf 3522841) (lf 3522841))) (node (node (lf 121506572181645) (lf 112155286855744) (lf 14764802108) (lf 121506572181645)) (node (lf 1062962225558880396) (lf 8265060165114212745244) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131407344877774) (lf 1564680) (lf 131407344877774) (lf 131407344877774)) (node (lf 3227975) (lf 111060070252556) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 311332) (lf 1409359877)) (node (lf 63225878470707) (lf 85764994203664) (lf 972892975212986450) (lf 63225878470707)) (node (lf 6510288969) (lf 981886985428484154) (lf 6510288969) (lf 6510288969)) (node (lf 2056315) (lf 1062954527366152242) (lf 2056315) (lf 2056315))) (node (node (lf 13758472325) (lf 112155286855704) (lf 115454224334886) (lf 13758472325)) (node (lf 1423205656265465884) (lf 1134992876326060056) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 12987084341976450662432) (lf 1008906379606097974) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1958079) (lf 882782497342062600) (lf 1958079) (lf 1958079))) (node (node (lf 48929945346057) (lf 12080930880) (lf 990899682106966066) (lf 48929945346057)) (node (lf 48933166948361) (lf 1135024762163740696) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040712) (lf 1008916275210747976) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3227941) (lf 16375513096) (lf 3227941) (lf 3227941))) (node (node (lf 1319067) (lf 138551552344128) (lf 9002920942854914785348) (lf 1319067)) (node (lf 1728595) (lf 112162266251310) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 909832137485139980) (lf 16846332147) (lf 16846332147)) (node (lf 3539279) (lf 120955675148300) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2617319431) (lf 119859854393379) (lf 107756703416356) (lf 2617319431)) (node (lf 8929061900174174208146) (lf 136347495284752) (lf 1099008066215379052) (lf 8929061900174174208146)) (node (lf 136354476007638) (lf 963880283500363848) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846119099) (lf 1099000917779185732) (lf 16846119099) (lf 16846119099))) (node (node (lf 10035172900632860393480) (lf 98966516031516) (lf 15838576678) (lf 10035172900632860393480)) (node (lf 614467) (lf 109963242962968) (lf 614467) (lf 614467)) (node (lf 942187) (lf 8265060181606887161914) (lf 942187) (lf 942187)) (node (lf 141304157634784) (lf 1098959680723648520) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 3959644171) (lf 878304194132918326) (lf 8707836078174203740210) (lf 3959644171)) (node (lf 99740291179273090748661770) (lf 98966516006940) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 1117004865827897420) (lf 16040943787) (lf 16040943787)) (node (lf 3457327) (lf 7748299120674179547148) (lf 3457327) (lf 3457327))) (node (node (lf 6509830173) (lf 1117004870861127756) (lf 120959433244740) (lf 6509830173)) (node (lf 5973368901) (lf 1116992771199516718) (lf 5973368901) (lf 5973368901)) (node (lf 13724936103172250681444) (lf 12819005460) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3473755) (lf 945837291111497748) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1138699) (lf 10939269136) (lf 13288128548) (lf 1138699)) (node (lf 16577388695) (lf 900822184887795728) (lf 16577388695) (lf 16577388695)) (node (lf 9224371956933029675210) (lf 1135020367875637326) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180253) (lf 14497079384) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14161207443) (lf 107212853608476) (lf 7305793452179133595690) (lf 14161207443)) (node (lf 918844288368394372) (lf 1116994970222805016) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990819) (lf 981896874993221696) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 11945787400) (lf 3178765) (lf 3178765))) (node (node (lf 33537051025421) (lf 918841538850160698) (lf 13556596796) (lf 33537051025421)) (node (lf 42336231399437) (lf 9150422815860589019164) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484331) (lf 105012756471820) (lf 16980484331) (lf 16980484331)) (node (lf 3326269) (lf 7969795157547918180364) (lf 3326269) (lf 3326269))) (node (node (lf 160531180961796) (lf 1135024766928781398) (lf 115462277578826) (lf 160531180961796)) (node (lf 65426781003847) (lf 119852807749678) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147447) (lf 1826852) (lf 8121147447) (lf 8121147447)) (node (lf 3178857) (lf 107762072190996) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 9002956945263654748180) (lf 1138823)) (node (lf 1053944578863022218) (lf 100059182202896) (lf 134154512400466) (lf 1053944578863022218)) (node (lf 9076798001593970114710) (lf 1135043453861691438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515480) (lf 14966669354) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 15944059559947) (lf 13087703064) (lf 134155183489060) (lf 15944059559947)) (node (lf 855786745484361882) (lf 1117015860944044048) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1135030266232406172) (lf 963870381587300406) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2105595) (lf 1062968272133914712) (lf 2105595) (lf 2105595))) (node (node (lf 3691192343) (lf 123156241842222) (lf 1098999266766913578) (lf 3691192343)) (node (lf 8486466157489772093634) (lf 981896874993221656) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274567) (lf 7896125307828606435400) (lf 7047274567) (lf 7047274567)) (node (lf 3440925) (lf 972886377069330440) (lf 3440925) (lf 3440925))) (node (node (lf 990879889489084556) (lf 117658683621440) (lf 134148204068924) (lf 990879889489084556)) (node (lf 1695823) (lf 8265069172313467502620) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171752) (lf 14765514760) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3490121) (lf 118756651761676) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 882798990016725028) (lf 2483134469)) (node (lf 11289920815357025861650) (lf 900805692213133328) (lf 1062970472432238674) (lf 11289920815357025861650)) (node (lf 5973286937) (lf 1135009372759359546) (lf 5973286937) (lf 5973286937)) (node (lf 8255332443) (lf 12818645052) (lf 8255332443) (lf 8255332443))) (node (node (lf 1140973579) (lf 117660831105048) (lf 909834881834975270) (lf 1140973579)) (node (lf 516151) (lf 4295344152) (lf 516151) (lf 516151)) (node (lf 123709890961569) (lf 927843783054721082) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658067569) (lf 76972793364488) (lf 8658067569) (lf 8658067569))) (node (node (lf 84628054144109948558278664) (lf 109963242963011) (lf 990900781618610226) (lf 84628054144109948558278664)) (node (lf 12101532535098123517960) (lf 136347495825432) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1925227) (lf 9298276015816687157320) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 118754235842568) (lf 3162407) (lf 3162407))) (node (node (lf 1269911) (lf 109962102440008) (lf 13154189380) (lf 1269911)) (node (lf 6107586579) (lf 123157382692910) (lf 6107586579) (lf 6107586579)) (node (lf 16577880243) (lf 945860934504169484) (lf 16577880243) (lf 16577880243)) (node (lf 3391829) (lf 81367887282196) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4765048839) (lf 4496490512) (lf 6979813412) (lf 4765048839)) (node (lf 134702322573461) (lf 112162266251280) (lf 134702322573461) (lf 134702322573461)) (node (lf 50033349713947) (lf 1135017069340753992) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084797) (lf 13557555274) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1224996691971768328) (lf 89620667170844) (lf 1098997064119549990) (lf 1224996691971768328)) (node (lf 1663171) (lf 119858847760408) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 9150566947541339553850) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 294920) (lf 3219847) (lf 3219847))) (node (node (lf 10537361555) (lf 918841538581725238) (lf 1062947375842918450) (lf 10537361555)) (node (lf 129206509478091) (lf 963869286773473308) (lf 129206509478091) (lf 129206509478091)) (node (lf 9224444023324234301610) (lf 9150593980134220103758) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195187) (lf 909804095509135372) (lf 3195187) (lf 3195187))) (node (node (lf 4362346513) (lf 1008919579315667022) (lf 1098986069003403332) (lf 4362346513)) (node (lf 5570600981) (lf 918836583665713198) (lf 5570600981) (lf 5570600981)) (node (lf 139104933028021) (lf 120959098060820) (lf 139104933028021) (lf 139104933028021)) (node (lf 3375457) (lf 93468420816916) (lf 3375457) (lf 3375457)))) (node (node (node (lf 5033271307) (lf 113260637044752) (lf 120959835652132) (lf 5033271307)) (node (lf 2039991) (lf 1135009369000722448) (lf 2039991) (lf 2039991)) (node (lf 9224371956382669815962) (lf 1135024765922148438) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527069) (lf 1802431) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7748434236364146507923) (lf 13087703086) (lf 9002893906963499352106) (lf 7748434236364146507923)) (node (lf 1630279) (lf 113254932676632) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 1135019264605519936) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 107756703416328) (lf 3326221) (lf 3326221))) (node (node (lf 85835946946058649289785356) (lf 981891933633462330) (lf 1802300) (lf 85835946946058649289785356)) (node (lf 1495237412451287052) (lf 1008892084880932892) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906676941) (lf 107764958093380) (lf 15906676941) (lf 15906676941)) (node (lf 3440961) (lf 945832893065166860) (lf 3440961) (lf 3440961))) (node (node (lf 1315106069256880132) (lf 119859854573658) (lf 129755928952906) (lf 1315106069256880132)) (node (lf 103367511432038939215151126) (lf 138546787123246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 12818645028) (lf 7986667575) (lf 7986667575)) (node (lf 3178861) (lf 882786897804951572) (lf 3178861) (lf 3178861)))))))
set_option maxRecDepth 524288 in
private def p37395 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f5c1f490c2a6d70f841ee8fd2a6d307541549367829e060a9b2c3e1238d4d8e1f483e123914d8636384a526b60ee43e887d3107a20c43ef87c70e86069c1ff535f83ae4d763f581830e4b1e1c392534783c64d1a9adc15b0c8a0ee423153598c9a0a829abcfc920dd12ee25084baa6ab12b42548452a6a7110421c842716614d463f1881f9042207a9a7c4a103ae12da9a6cf0b1d7e05f47694d0f9a120ee46874ebd9e123b440be8ebca007400c8ea83db23994d2e81591db07be49029a4c6a10d521a021e8c5c507a1436e256860b062610727f9cfdb21b60f7c8634f7f9fe646341ef916e87a303f41e84f7b964a02945194f4f9efe3d3c1ef8f7aa68f128436784b725ce0b329a2c2df0aba13e2956c04b25590a8e16182a285fb0e0417e534381e60f4a9a0c4ad0952115a99fc4ab095a0f3211ec1f104794cf617080f307a14cee32682a29f933f241ef9090a67333f45cd82a919b54cde17083d0a573147c02c85390ff701cc3fd86f38fba1bca3a8d2b90ea14cd606182308dcf148c2d7826909b6082437387f4854b0b0c152533385861934152533182c6067a997c5010a714cb60f7807d042d47ce8f991d1066646a28f9c339065e47ca7cdcf9b1f1e0dd47dc529d85ae152c94e8f44a6570ddc8ec5329858616dc2dd82a09e8b07bc04382168f1f1f743c7470f8fba1c3a3f8cf391e8a0f7478c474d89ce13a432c4743887212da383c1e10d9612842c682c101860a143ef87e5107a2044393875110761c1c40793270462036c06e85a10b46082c290805700fa00d42a384fd042e1d3c3a687dd10361b8c3f887430026136c10481230bf606d434e81490c6e0a92993c58d0582030c117480b8d7e18ec2b5866f0b4220bc418880a85971b0c165532589421b2c25c53238a0a199c2b95321a5561cca98fd3030da21ae298ec08704291d76414875ca6374c6c8e0850b24654c6e282850723854c6607e83d484df0afc13752e585764b9298bc03b05d543ae0f781f121d54c568dd837b1f3d4c4e047836aa62305940b0836aa61f1dec986c83d0ea14c2e25084b903024c263f0871d90621c72983c5a3260b4ae43d753038c92191c27c53018aaa165a97fc08f06d94bf697e91c125e646b297ed2fd06ee0dd47d252fda3fe0dec7cb52fb9e6a0dd479152f9835a036a97bc64b09161a1a97ac15108c94bce1bc83751f114bc6047836ea5df122c34452ed9e263cd41bd8eb8a5d73e84915837b23794ba625081e325ca12e4973c7830fcf1fa43f352e583c60b3a971c64502b60a52970c4ab0586195c35c52df8b8a03f412a41a38b6a13e430185e8834306840db81a2a593136c964857283fb140c0fe52dd8a4a017c18552db83f64b66038882b8e6a1bb641586eca5af05cc22e865b09394b560f5873303f94b4e2b892d190021cda967c7c5107a1c42966c049032e02ea965c7930f114b263ff88290fd907e60f581f8a58f07ac01f81fea58b15142b752c385d615cc3c6880190362002960c173021d4ac62b285368e934ac43a446e58f1e1b9495ec73b03f51e863d092b190521e22957c4f509c24ab61c682fca53f14340ff52918c1e04c420d47a583ae1e560da84b70e4e20f43ef475f8e721c36403870c8e7f1e8441486f68dbf188c36dc7150fd22092345c2bf023e17dc13886230eca20f440e41178c9611ea088c11700320442266c4a9099915d616f868a8ae315d426885708d17157404c836c85ef1954150406b89a614da004c0ef01da0732000c00125224a7c01c92af05b600cc17e80390a26422a003c53925621cfa000c0c300d60314948868b253e00e4004800300020dcc1c2907b0a8a0d5c3d286e50e9e001c3af400185b600cc956875f000e41643a4874b0db61b7c95e8795210a000483b834105ed4afe16d82f6a57b205c3fb84fd0cce186429c84d50bad1a2e01c90888d131a2434f868aa543018c018527183ea097c93847478012000c95043b1895e0ec2373c6e70e8d4aee3a287998fba1e6295cc83d10114ade41487a0a56b0b6c17e47938db61e4a959c793256320a43fb47ad90221eb2957c38f21154ab6019908d25270b6c94950418a8e151482052ab90521d22954c28d0565001e00380030a8e0852000c00900024a9e28f8308a54b0e2c17e47f98dbe1fe2951c6df0f294a862a283568ebf088482142fb85b60bea3a0c74110561d7a94fc03b007241a294ec357251a1d3a94dc57325331e8441487fea52f1afc2d1529590561d02949c51505f94a4601c80351ec14a3e0788114a51b1b943d2528b8e8220ac3a552898d8a187a943c8290e7d4a163b0928390361d32940c5210a7149fe0798114a4fb1f9493dc8110e0d49e6095812f006104b60968129006149de325816508f51bae06180dc859b0aec16646e98b1a1b2c25180c303c212e43ef87e50dd61ba43e88707101e119406d83790b4149d6048821e8bdb096c07882548bcf17b427085e6a4e710ec21c8423166949c607885bb04a949be0dc81bf033d49b60b0816506dd49ae35386a5031a064c0e65269837607040cf4f1f865a0ce419a8f1e83f707ac0fd5267939a49961dc89caa4c71a9c34f81630545496e025925aa4c3012408a525f87ae406a7a5d25d24be00d401c8f4aa4bf4974761803f1d61497601b803d00863aca924d24906f63eba92dc38505f9) (ReplayFast.packedGroup 6 0x4fde9b080daa7cb4f9406d53f58186036a9f9c6c109714fc62468686a7df0b948d653ed8a2a0bea9f5c6c327d30b3433793e7900e1df29f2c0c317854ed636993b4a7c701b406e53a982ca4ea29f0c1e327214e169c285a0a7bf0784036844509763f6c0a253dd869e0e8a9edc04b257d4f663898704a7af06b49df53d58e7a1e429e9c06d088a037c9e8d27d09754f3e322835108c94f3606583a4a797195c23f53c9820a05029e3c5ff024e10029c7c58b271d4f1606283a50666168a9e1c0c3277d4f0602480baa77f0b349cb80daa77b16349cd93870b414eee39288388e431c8406d53b982b6119297cd2f903094ede28982f4a76b079424884caa767079424784ca990b120464281510c76118c0c183e10cd94ec60b2847ca75f162c1d153ad87c246e29d5c79f106d4ea61ae847ca74f14249b793a5a5a215ca9d1c36101354e860b7865708f94e7e18683ae8b4b04140c1459f8b4a1a442cf539d83ae12e29cdc1d527331b3416653978e121e0a9cac6cf05994e4e3f38758a7231b3c16692e709714e3e06283a2a71b49ec06e538b901e168a984c185261212e29c4c58b06020e929c3c78510294e169bc84baa7071c543c15381a60a0e929bfc1510c764df61dc8462a6f712e49bcc7e710254dde95c80dca6c31ebc3804721a4f61c829adc63b08c54cd61bb9068a657201c3f0531da6e24c5e93e80dca6170e741cb835d09314bd60908140a5d3004c39652db836a1fca961c0db0b424ae63858814a54f031406e529f81fa171412b529d802a008408a470785861c1a3d2c4a10f49400e16992c2908f17d49b046e783da1b9a422c3332571210e0eb930a908300e496d483f9ff2400a3a1c6c70e8520f615d92e89063128c9ad482f86f24caa414c08725390bf616f82fc90430b0499a42cb85760b2a40dc2d3262d20462a5931c8fd3128c97a47dd85aa4a9a3ecc043253d1e1e28681fa83fb07ac0fe423983e208e20fbc1eb03ed0b3e15d82ce845f0b04117421383de084a10bc1ef042d08560f7821486b70b5c1ad46eb83be1baa25cc4a109710c1616a830486170b541854271857e09c2104c1ed0411081e0f68206840b07b41024231858208c21abc2d706ad08460f78210848307c4120423f83e208fa11dc1f104750b2615d82c8858f0aec16342eb85a60baa183c2d5060d0c2616a830887870b641e1446189461182232c4a308c90e8e25383a28e4f1e1c39347858f0e1e123adc7870eb51c5e3c387168e171e1c38541b58fd206d2391c7e90e451ed63f487b48f3f1fa43ec47098fd21c223bcc7e90f3d1c563f487148eef1de43bb473d8ef21cf237fc7790dfd1bd63bc86f48ec71de43b140138fba004a37ec7dd0df9203e408880e8f6720443d9475790221d5a3e0c8210f811f2641087c8900f20c441747d390621f4a3dfc8310f7d1eae41887aa8edf20c43b747ed907a1fb2371c83d0dc51f4641e87d08f8b20f43e247af907a1eba3b6c83d0ed91d9641e876482bb201c0ae4819900e20623bac8070ee91e8e40d87a28ee7206c3b946fb90361bea398c8290e611b6641486d88f7320a43dc469d90861a7241dc8470d391fd641f869c8fe7211434e47ef90821a723f6c83b0d39136e3f784da8e631fb426d472f8fea136a396c7f309b506d639781b48e571cb40da47278e6206d238cc72b03691b8e39381b482bb1c640ae40138dc6004a370c6e100251b7636e80128db31b640095375873a0dba0ffc1eb0a0a07fa9b9c04d25690a5615e8294852f0af414b44678946119a231c4a308c50fee25283fa87ff12941ff4403894a100a1fec4a507f910062528400874b129c1d2435585ae0d521acc2d706b10d4e16b83528967128425944b5894212d292fc3e524bd4a9616d92a4a6d712ac9b544b783c612da9acc2c326b1045e2558116a55b0b6c956534583e64d1299dc2c326754d0e1709342a6e3078499252e58d9e4b927a2c54b1e894c4616f9310a6270b7c98953198b8a4c62978c2df25e14dbe28492c6a5c70af497152ff85be4bfa96ec2d525b94abe02592ae85ef0b0c17b5277891649da1dac4af0769496e16f925a85f30b6c17c4477895611da17ac2db05e90dc616f837086d70b7c1b5436985be0da22f6c1f50bd90ebe25783ae875b12bc1d643b3895e0eca13cc2c504f10f3617083cc854f0b0c15342a185860a8214fc2c3053d49d60f9927484a307d4128425583ea09521eac2e107a90f3e17083ce864b0b74192441f895a107a20ec4ad0839106e256841a84b307d412c425383ea094a12bc1f504ad087e0f9821e864f0b74193432385ba0c8a18fc2dd063d0c8616e832086db0b7c1b6436f85be0dba1e9c2e107a5105e2568416883312b420c44c98952132223fc4ab08fd11ee255847a88f312ac23c447d895611f2936c2df24d9131e25484c6898b12a426244cb8952132a99fc2e1267d4a462569290a5bf07d496f536d809a4a4a863c1411fb71f8c389c8210e251ca639481b49fb33f647ed90df07ca431a3e6c7e90f991d9e41087669fe7058c0cc4fd79fae3fca952c51325494dae0b681169ff707d4326864704b112de25086cf096d3fe67fd83d907ce0f8c7fc501985524d1a7fdd01907c20f747fd5019a0320fa48e250c58c96122c34243d185c20f427ecd36b218a0fa47ec536b87ce0f8c7e94fd7a6d6)) (q (ReplayFast.packedGroup 6 0x88470d555da9e20f7c739555b8032009c05d45538586154ca9555598e7a07f2aabd2d10add4f569ea81fca9cb0a1ca7255559b5e54946db55538a3e14daaa8c74f0dfa5382aa7c0432a323632aa6c5b9266d552e023803b1b1d55262dc84f8aa8f13bc10f4df981c603946f394f11bf155163cc872c8e331d9c38c554389ce160aaa0c339265d1f2e3d987caaa0b54143fe553f81d61b62a9cc5112a7154f609094912a771b6c0a04751a9821d4441055398bc613bc2c155378a2219fc2f1553588d20f32a99c05900e554c600a8021022554be2e6952d8aca1cc2a95c08d043d54a603e80aaaa17542c3974c8b8dca0baa3eec03b06661cec3c7881b06f60dd428f833300b21ccc39d87350f261bcc3fc87dd00e601c429b81d9018a1664645552780721ccc0fe55258586548e2ae8099043d548601c81fca8ab515429c551fa81a14daa8ec5470e61546e2a58356aa3300e401b8dcaaa2f006495a540f8a06503c0fe551585524f82a89c4a7019606d2a88d2a30db9543e2868eaaaa1b007c05d550b8e7a07eaa84c56f2a0f2014a82c73d03f1540ea208182aa0301fca7fc73b0dfa02ba182c51f060953f623492f0a9f701fc05754f98a2a4ab2a7bc7391032175aa7ac38f25691c363868739296953ce2dc85e2a9e30b0c16294ef81fa171412c54ed8aa2160aa75c04b256953a6400856ca9cf536405542f9871e0be2a72c003000a085c942823e987f0aa461f54e3a84202baa70c07d015d537e32d85eaa9bb0a1ca6dc5472659536637d8736a9af0b14a6ac6310505534e2dc867f0bd553465ab8b5505562da2a67c61305055336289838b05e9532e199851f2993016418554c7880a4cf2a62c0f30225530e2dc9342a98316342d0549b886a526aa5fc2bd0c7a1fb2a34c1bb038251a2a5ecc41055630baa5dc6cd277f077c9df54b98f0a20eaa5bc3c9083d16fe2e185be8cdf18f433754b5808607daa59c0a503a60612a0ac0cb282951be0f080c528de12eaa58c335265d52be03994ad905607ea950c1cd24924a82a55c16f0cae11ea995c6c1265552a636a949e97871b4c5e154a7829e18f414a54a5891a1b4ca51c5810d0d52861a891faa93f0794264549d83c212eaa4dc1210bea0ffaa4cc2330b92098aa4bc2470545525621c8437162d524e098841ea92317d430f4f9b82be0662417cf9b105e46cc1bd9210a49303ec07b81cc9f6748347d9837723a5473e92491ce9963047c0908cb0a91f0b0c0b181cca91b1214265548b82c60a92a18c06d2861522621d9346a74703349d15461824e5182a43c04d0225521614b82cd29071dbc3be5451a8a20baa9cac1e32729520632293b8a8ff058c99d547d8b7617a2a3dc1df264e1b34986877b059d51e60e986bf014a50eaa15c7ed28554be60e987090e464be293ed27d01b551de09385ff036a1dac137542da85a036a3cac4a1085e04843ca547580ae0822a39c06d02894fce0eb93f2a8e318ec337546f874651b63d987e4a8d702e4998546981720662a33c0f104a15196098841ca65712ec995866ca8c70b8416f8478a8c317fc137545f86ca05b423e542f8b161c0438487af102650baa2dc35d28b5517609385ff25b5516e34f86a308fa07041d854598e261c62974c0570a424ba2a2bc15108c551563fc84daa51b0e941d1851f251a0d62a29c21700ae004c3a754518a721e2e3fc878aa89f0bfc1d7544d80964a92a25c65504360a92a09c2c328255126065820b2821511e389877f059d50d60b28485033d50960b782a2a7ef137c27785e899270864a1a4c8f8f921f8a645d3f7074531ae80a923307d20f848e0921d00964abc95f8c4f88960f325e1c48d09952d9e407859e94d704140c0494f978631ac6498b6714d6253c62781df013a4ed464586cf27ea49ec3f284b898d7323c62786c3129e2d9c05c8c6b013a29ac0ef943b17852d9e647894f16ce4ed46459425189d50063e987e096cf324c6478c4f129e50046458b6718d615ac62786c314d6077c5e1858d0b42511640a8c3d8f0a0b3a5b3c1e5091e4cc461e82ab22fd253e6478b67129d510e166818528831c8c3c1543f818a036a5b3cc4f0d9a02745358b6703a62f0c9fa943da4f61e04167494f991e313c366894f18d62d9c53580a503a62f0c9fa93fb0e0215849f2d30d190b4c9c4a8c20b044d253e6428c9316ce16046478bc312a2322c4a78c4e92a31b4c2468689073a1a1c28a86470bd1253e53581d312a2253c9c882a9187a1c1c9b84c85989e2d9c9f2809d19094f9653581d327f21e0c38493e4990b29ac0e993f90f061f9c9f98c8b0efa201c391879f0d860abc7be80a518d632148bf543b8ad64feaa1cc7c50fbe12eaa1bc45b082d50d61268030a867057c0b08030a863047c0a2542f874a0cc42d1542da4f61caa3d8c7d30f6150ae40485a0a853058c99954278a2a17a2a12c6cb10791ba60ad86450dd1508e35086a90d0d508637f8804a83f087c1135401991e29ac5e18c4f03c225444a7937127221c1ca00541d8da6506e3268686a833181c35c541786a250562c883a2a827194415185bf8b7e1ae2a08c591045d503e29c940d8ff21cd2a05c5ad0e6150263c187e70975501e1ab928da51a1cb2a02c55b043d500e32a82a4a8030aac61e53ff8c96120c34353fd8db24b529fdc0c30b1a4b0a9fcc2af0595) (q (ReplayFast.packedGroup 6 0x4af602f8206a53708fc94294daa2471bf495e50e5809a38be7178eca9d5f192c23b4ead8aa20db2717c3e11e6d0bce2ae836e81d3012c0268033002e005428a851305e60bc471783e11e6e005400b80331c5e03a41f08fa69d530a0422d40e9802a005c0198e2f07c2423400a8017006638bc1f09233002a005c0198e2f07b60f8407481eb01ca13ec26e82d903f61ccc39a87930ff23aa4756851f06660164712830b0db2184c1f9807f08b2483a756c03303f61ccc95b801524020d5c8f8839f06453aa601984fb03f61ccc3c984df002e0db41cf8e2909be005c1b6836f07c20f6c00a84dd095648b474a922723e211c4237832507520e9c206840b039a1ae425f863308b503a626f925921463ef40748f489d3f01fc1bc80aa81d34dbc39c87750e761c3c39981eb01ca00cc16c90e500ae03a436c807d00f2448c7568ea90066005c10f8285233e05f41588109056a076c09a8665036a38ee3c182ce9c5f38bc80940e985b203a403d86d89c5f3b2c27d8f551c5e405480b84df09f613747e18e3b20113a7624a8165093d399e24a849f1cab059423f4e3b86de0db40fd87330f260e7c71483d90b5640140fd84ab0e72206419283a91bae40448078471081a073425f8fe908b6199c30985d69c5f40547e183790a8a01fc0fd87330e761cdc95b86fd10020d64057857308ba05cc32d849d202138ae2908057040d0d5e03f854506ad38a628f833300b20c22713c52128e9389628f83330a710d5e1bc83569c47151c0fd9321265938861bd82ea9c331aa435085e10d05385630794929ba701fc2a2837925360d5a3b9c1fb056a1dcc39b4dc3807e00e475b4dc1843205ac14f4d7f81d608fc6bf81fa9b67097ca3e4dafa52a1cd26d3c5b91b1311a49a14d878d920b34aba861e9b0b14342d681fb047a35fe3ae87329af30dd46e34d77a7f21b8c3bd4ca983aa510a26ac50f08cf011c0fd415d82ba38ea11cd5130fe508de33f82118a2217aa0aecdf32aba06f40e182111b6636c46d38199008e143c07181fb0e661cec39c87370e6a1cf43ae870f0f1e20043fc846704c608dc11f84d50b4e05746e382390c2618c46e094b11b8908e6a9b8dc282bb1d74071823f0b4e135c11c92ab05a635dc70581ed058605746d7955506ea3084175856f0cb60f946e086310bc6137c10f8dc500ee14cc36c820117d508de07182d3058a0a1c6d7955519520f7c1f28dbf1b8637042dc86312a6e371c61082ab169608dc5b54ca9850e55546d780e305a60b1415682a91b8630846e3867f19522ffc11bc237176130861ba85450ae52ec670581ed0586080c100872f0db214fc03b821e88cf0b141f483e51b9253546e042119be655741088dd3008638ac6bf82251caa14240fd87330e761ce439b92ab0eba1c3c4008e1502bb1dd40718e0b05720a1c2a38467047e08e410982170cca19842d78267045608a404187f31b1206d40e8815c8aa704ec039446781c6382c15c82870a8e084c10b823f05660ad411c856d045608a404185af0b621b340bc826725b508462a982631c5e011c28781fb0e6e200439c87750e661d74955873d176208441108dcc84230a1c23382130422135c53dc00f047d119e14382d3044a378c2a38467042e003c11c44679c16080c1348267045208ac1438d7903da0ae42a382170e5e020c2d884670ada0acc15a86cd03aa4b6a233c2871e8a375461082b10d86382c101826904ce08a411582871e8a37546bc81ed05860ae42a38661042e1cbc6ef87f3010616cc3cf81b51bba119c0ef846914f5308616182af1bbe0e241128cbd1bc615ac661415d850e1dd415881db0d860b3c3c1877b036a1fb407380830c7605725d8c0470a1e07ec39a87f90e721dd439d870f0e661d7495585c91c160b0c15c80e307be0f94aaf828704723d1411f826704d2135c26a85a70426085c114808317620a046108d850cca362408282b103b60b3c3bf87830e26207c0da81450c3e361c19c85389b130b0c08482af15d9361615a810515f1308632d82b5020a05e46c0956c976330841408bb10bc5308626f85111d4a39b4ab98e9c9763196c15a810502f255b46c2867f1b11154e7178bb118420f7c1f483e50aa6143c0238e191c4e07ec39b88011c45154e2a98e291c42389428894d29c4f3abc74e8e9f1c4e16e431895772a55388e2a2837529bd386670c95252a5639bc73384df09de18c42f44e199c5238847128e231c3216e4ab986312aef137c2f454df8ae6196c1108e291c46379631885e69843143c0238dcd2a4a154ca958dd51bc614fc26f84ef06ea07ec39b8801264615cca6f8de49763143c0238e0b05860ae4162828703f62ec46168c210e661ce439a822904ce4aac3ba87f92aee35e41128a591bc6077c2a38217010650b2abbc28705860b146108e0b1762099c114820105a607b407186d901060b0c1628c211c162ec41018c2d05720a0c569861303b604145aa82b501721b0c61882cf05ca1e0c29c8d87036955d63c28826aae70e24a7e5571847e1d8c397556f8d9230f630f8c3d104d55b670582c30572099c0da878315da2bdcab5c6c9059d55a626f84ef0bc532665b68c9d05523262ab3d287040d38561108e14aa570b0ca9555659ce60f7474a556380ae01caaaec2c3058a557412d9466aac3076436293faaabb375caae8e48aabf) (ReplayFast.packedGroup 6 0x12eaaeac63108b502c62fb8622815b41bc1ba907e800702c400180acaba7058c151559fab3e188aae8c81f1019457e143915eab9f573c83383791eb9573e1bd83751ebd57162d680e3047d383e0718e0eab4f207430f54ad807252b270fc2d91c3d37be2808deeaa131424a844d7f8b6635faa9ec4352a7951de25294768f2b07743ca53d383b24f4a801c5072005568630395c4a8fb1af4a3e47dd8a0e1f723a8c58d0ea150c60ec9430a77b1b349de53c383be4f0a423c42d108d4d4ead395a0a4e74d4c939551d83c25472706c42d1c1930862838c20aa270b04a8954178196505a9e7c15b279d4fd60ef93f4a72307849c8474389421d0aae6c50f2b99370e0238dc2a96f181ca5b54a7855a529aa6bc26129ad529632694a4a91b0794a46543583aa4fe29d4c1e5286949de24493a88fb307ac3ec44ab895649daae6c04705d5572e28f85212191395e2808e56ab93147c18555c788d20dbaae2c4f709ea49e40188315083904560048114ab870d8406683ae88cf140423354658c1e5192ae0c5bb04ba17a2adfc1eb2b7b1b6439981f6a8fb10e4a3e55bb8bee09baadcc4b928da0e92adbc16508f556d60f284c6ab6712241e955b18a4e0c8aad7c06103993c3e78795af2b4e0ccc8df55afab423c4a787d5af2b423c3aad7d1a52b4f0ce419791ecab433ccc1968f1cab27096c0ce54ada95a01ba45fc1db028122f645e88bf09f156360ea81df03b628624f9c9f3085e2822ac5c43b204155de5ab956d820a2b52aacc2a916c554ae1548b5ea4e749cc59e92730852359aa8fc55d0132124c245836ea78b162c06287830f021c243da880f278a0372a2dc59309f10d76240835d28b6132c0db81bb08fa1aac1d8551d818649f49b8483d8d9e20f2a58c0c50b160e92a1cc5bb0bc5025e04b847106dd4d5635186ab0d014cbe3688634a643162cabf5319884620c4a0084b49c27075c0c24e11879e1384a8b4e0f8b5a08f2706c6c703ba50e4a4d4e098a2a53aa2f2c5bb0bc9381ea4887c5103920460f587d9264220426edc7990e7536b6a8f81fa895f147c29085191b5a383c6ed8e071c1212b42578341063d376e2908ddb07d20f7c7088e129bb714846d68e0f1bb655b47388e0d07ba384a708d33f1c1936b62908e111c264cfc6d68e0d07ae381a708c52107b20f9c98c8e0c9b5b148499f8e0d07b6126c70894f91b594c66ab68dda9d43096c0788e918092044a738c63126811bd637a879a9ccb00e402b94ae9cc7398cabb8ae09cc710b42238adc85f3144c02582f89ca7012c17d4e518a3e4b22727c34105f539360f784fd2a39387e07585b32ae1126e24d8df68f171e2c9974def866a52c43c582ea908b00d4422449b9ca2126c74846e580ae210224dce1f1bde1b94744849b06f63a0cac58e4c8937151c01f8503095212ac729873b0e6e1bf440094e10ae605cc32d849b1d051b966f78e891d060dcc01f8503070239343728e4e9c3f37bcac98e1e9ca700fc7324e519bde54ac1b9803f1d12140c72987911c9e3942729c03f2ab23a22728cdef2a560e0cad08e529c5b03ac11f4def9d0637bc7488e8909fa38b4731807f0a8a0de47288e711bed394625484ab0e761cdc37e8e509ce33a247488e2d1ccb13f40fd4e578672206a728c801015e15cc722c1732b1938b601f8df69c2f17dc3f64e058a4214da6f7ce831bb6565c7448e171c0a37bc2808dea9c0b01046f54def9d06376c70b8e2d0f221bfc6f795972ada38126f7c4a9095619fc722849906e605cc057807f1bdd391625484ab1c8938b6acb956d095212ac71683731c9a3944722c67f092938b670b95971d12393c6f54e17ab2e55b474484a90956140c01f8e170cfe125424c837302e638b43c88e4f1c8a01fc05794d92b4d393e17583391b3538b601f95589c2f00fc74485032b2e385c3728e509c2f3a2428181eb1cae565c7228e4f1c0e38b416b85b32b4e1ccc398854b0446385a72bd5971d124c6411b82231c0a07ac281803f2b4e1ccc39d878f1ca2391472b8e4f1c0e385c16b85ab0a961cc2728ce511cca0f747384e519d121a9425484ad0d620ddc72882eb0c6a0ca422a4e059bd638141ee8dfa846f16ec12f82369ca30ddc75082eb1ca20ca49aa4ea186ee0cd41754e9983c61b3c16792e7096d39467288ea107ba3a62ad6c4a9095a11529e8c0c503c24f4406e4e078a42381aad5c0f104ad38462908e10ab534de42d055a78a064b1aad2c2871e89568e2dd80f104be095aad0c3872a55567e40f87ee8613017c2928308a9eb012c28994f4ab3b4d44311405b80b61b62acdc12103ba10bc3609599a18e12eaacbc38b2b2b144c9b95593895612bcac8c0990aba0dc2ac7c5bb04ad562e1c0958aab1b196c24c558b895612bc1b58369002e137c95a46918d2212e298cc4ad09564c62ac4c01f06e1561e13c8282ab0b03c4089541181965042ac1c1d72afa12e2377c6fb0ddd5606366858b03be4e2e9c582ceaaff1b2c9b8957da6f2168a370c6fb0dc155ee36682c8a7174e2c3c05579a7ce19b203ad4ad00e955de21a8c7aaadb12b4255955ea67f16e499f555f81e60f3a98cc2e1263154ae25584af2a4b15441b454438da61244a4f53d7814a074c35f82af27ae510aa6fc65702de0a92a69c2af055a2bb2a49c6c30c764fa2a3ec4a10ba21d0c996d3510c3d)))) (q (q (ReplayFast.packedGroup 6 0x55d63649575059d1ad635b86b52e3749241e75719ac1e14ccabe56b38a66168ab29d6b3088210a4697431f8d5e149cb29831ead27078c0ed88c0a92b406c1ee8ffc967b5254b498b13087a2cf2b8bc6cd059d5c562878c8aae2710e4582571189722c129bcc6cd0b41167eb0593790b3d5c3e078810eae1b5a4ca4a8b04a70b1b2c9c2558b820a562a535c1d114d55c2e290940eae134e1c9cc4ce3ad9a171a61ec6c90bee30f21a2c2dd05b60d125d4d6b903b607545584b7397520aac1578b729753338c1548ba8ae0f18eca2b570584b2098a673c7ab0fc12dde67382ab055e2dda673cbaf0552339ab00c5272c015c0e72a8494951328ec54456d58d6e1ad42ab821f2daa02440e6530983c24c22995c5d108724caab80c5d1244d4c260529308aaeb55d431056ff80be08227c1c0a51f0529d60808140947728ec51e82ad14e95bf62b5866eadf7436c27c56f98bb6098ab7bc4852761345e3648d16adeb1d5c3b44a3b85560abc51d56f3acee5a8c2f456f1aaea52429f8c58127e15bbe0ed81d114795bb62a68582add715f427c56e981fa0f4a340c4830d014fc635586a327e15b9e53682af14715b960db84caadc70c6c03256e183ca1332b6fcbf10ad62ffab49c4412d255b768dd922506ea47e2b6dc01b005202eab6cc31100c9543600a950c9c5b16b471656d78216066268bc6bd1a2d57fe35b86b501ea57fab6ac0952d615b4e36482ccada32dfc66082ad1a2d587eb0f8b9d2d9f0aac5b8561fac3e0aa466e56cd81e6043a8bccf8122f20ddc8b456cb85562dbab64c56b24ad5b1e2028346ad8b149c193500186ee4002b61cc47185a20c462456c1ad3e3132b5fc6c70d92344a96cc03925b207dab5ecf2f23d20ccc91156bb8bea17dc65a56b983c6075c0ee8aa6acdb1294b3656b7ad6e0cd419d8efead6f45b419b8f0aad6b46448b483391e0d5ace5878427162d2cd621f843d084a2cd2b58c557043d5abe79791bb0672488a18fc527063d5a8e26e96a2ad5b346c5c082ad19855aae804901506ea3fdab26d6512c995aa658281d116fd5a9e2848074ad4b1b243668d3aad47137c2cb4cdf82a2053c66f56a1968a0abc5e2569f96ca0aa461d569d8a663d0c8fad1f5065e475ab4dc08b01120732b4cc015002e0342b4bc06106455a562aa92fead2710ec21f8d38ad2304c49a782789d770ce475d568f804e043a84ec1f303ea268c84e8972acf359e4388568d88820b2ab45c3b92cc55a260a881b48f4b05443d2568785c252ac5015685aba21882b41c6bd03a2110408296818ba259cab3fc1d12791574e12495d28ed756ec3b587e70e8559f61e285c6acf7537c24b567982a21b8ab3bc4e909de165ab3ac4a7279e1914b2f55f383a257cc16642cb820a076c15782cb2be71dfc3c187130e4657cab39c11f0bee54eab38c1b9083550961249424acdf376ca65566d8bea52fab35c10505ca3fda70fc1f11c3d51f60ee947cacd3058cb33c243054557ceaf98140accb1aac3518682acc71104a4d83ef0f7e1f1ab30c4a526fe18ecb2fc7d30fe9597601c92d92a41516e2ca945aacb7092415156598d7a174430f5657820a12d47edcfdb027d02c629980b0acab012408756538836105c0978322aca30b8416e8416a69f07d417085c509f1431e21d81dd020a431c9a7559988760484706949107c25662b27c64502b6118ab26d279083918962dc85e88c4318943478620ac7758ec5ff564b855618f4b24c5d10cd9591e06881cca6bb10dc0eb935cac331074b0c8416ac8b4cdc23f564383ba0fa4b1847b1a79e1ec4a0b5641820a2d12b1fc1dd023e58c2b1ec63b02a219b49dd8182ac7717445fe5639876e3852338c6bd0ba219c20c3c105030d58de24593b08dc31b84057553baa76187ab1ac6c709754d769ae84b4ac67009c01080d0ac63431c25a562fa2160ce487c562d826209e2b15c12707fd58a60828b64a6bf4d7c25c46f580b2532c37a8070ac4f3ae47d183391f114af63cc92bcac4b0ee41ff5623888210fc69d55e1abc234dc2248d72ac431ecc1d2561f855e4d1ab0ec35123ed586e2259464ac3304ac1e9561784864cecb0ac1bf04f1584e08f95ba8dbb1bb436e56118bea1002b07c6cb0975583666093cf1a19582e36584b2ac13120c23e51f38ece09c278fd1f31e3d581e76f906906724222b02c51f281d580e0048132994f14cc6534075807201d2b00c30d0b2d5166a2c8140abff03e40e6465d8cba1fb2afec16f02ce0f4aafdc0392a420ccc02c92d88db7051436d861eabf336bc0fd5567aace1cca760c039007e3b02afbcf35245e0ccc8f7510587ba4412afac4452939322e0238c8aa9d353a439b52bd8a4a4af2891c1b90999069e3e9877c831300fc8918002830f061c0d28188828f189441287150287051c0d38142abe706ac0c155f1871a4afa840d0731eca0ddc840559d8d8e5672af7d08520d20cdc76f55e5abca2cfc21d8d72abdb2c2421d8d14a13b05bc15340ad815a4272af5d57505991b7e2fb86df286157a62288282abcf048408f8cb4abcb110421c8b3a9e3f3cfc78f8f16abc7018c2068324abc311142238d3aa92b10eca4a55df8bee047c96d528b8d8e077422384ba90370dd440d4207a516081a3ccc7450f324b72aeec3790745576e01b8edcabb30c0420055d78c7e0d62acec4432b3a) (ReplayFast.packedGroup 6 0x29e01f81fb29b2029ac06d22523f20de47cf580b884e110459b4d49b01635242148b24b017109c2208b1cb01313c42718582b00f4aac399936eb00b00f40be80aeaaaf1424aab936eb007076c0ef8a2eb003151c2b957ff83de01f436c57fd8a2653b2645c3852f65134628783371915081ebfe84d1099e081c10a57fd83f6559c39984d325560852a06c5032a4250347125567aace07ea973d49d25ce5c5abfdc16503ca12140ce57f980da04fa3dec7d10f795fde30284168d1f1a3c34683b907fe118cbfac7d30f8d59e6b3c8140afe71214ada57db8da6120c26241178906045a0b6c16d2fb554ee08284412a755f4622d8457061a5f42b69d6e925214f9e33693e72da55fc61a097e0afa35f441d957ef8ca613e41b3847cafd705bc9e583d12fd55fb60b797eb8cae0a8abf4c8390f0a0b32bf3c1bd09955f962888582afc70ab465e57e18a2a0bd2befc59506320ecabeec18d021d5f6e0b48030afb3106420b81c70d5e0ecab38d5bd0c0a59c2bebc30f0b2a0ecabeac0a519515f4e1d683af0d5e5f460e3841eaf9f192c23f53cb82de4f2abe6c1c1075d5f2e39e96a8ac131b4c24196e52c11194e327865309f15f2602682faaf8f1abc1d3841eaf8b006c016810ead1f005cb4757c3880a11a4ae384ef07995f0636a84c4af7f0abc9f557bd8da61a12bddc04106aa1e8417557b9807e1e1a1adc4a70946021c2a5835aaf6f129c25184a50942358c1868d5caf6b1b4c26257b3809602eabd8c6050c695ebe010810eaf5b1cf49b74d3189461284244848f1a615eae12d81109bb7376c1824355894e128c1aa57a980424cdabd3c089011e0ec21a9c4a7094615141a94305894e1294182435580fe0d52b7dc2db05da5beabd2c79329955e8e02c8306af434aac041821702a61b6211ec5b304795e7e2499718af3b15141ac579b806a01c2bccc79b0e7a5482bcbc58b292d323eb078c8f08015e562ec85dd28b51b7e22486de85e7026417957938c161072bc8c5bf04a55e3e62f978d8ba2253abc5c5c10b7a1ae2bc4c6070d72170420f509187ba4242bc3c1d103a6289a2dac5b70b6a1ae2bc2c1df2de31b24b7882ceaf074bc432a855d05495e0631d8668aeff1a6431152cf820a10a40a092cf07fd5df6301860109f15dee16781b30efe1c4ca39577983be511ca1857778b1a2082b75c5772dd55dd62c585a0a87b077ca1e80dcaee704842fa86c9059e1dfc38987c9103e22fca4d83e10c3d584609084352c215dc6225830d069551ce0ec9472a7074e0cb8b576f8c96191c354844f265e1774b0c831326055276365949caedb1a642d1576b8bb24cbabb4c41300c60c92bb3c60508395d961578ca887970f2c23f57638daa114426257618aa20dc2bafc5290d715d761cc83952eb7144c17d575983be5cc2b42c5332d0a5acababc58d2d655d560ef82ccaea7077c36693c505995ace36296b2aea3207c382518ba87a036a782d16723160ce4782574f808607ec3afc75f02115d360ef9574ae9716e41e6573bae76477aba4c48f2b695c662c08688a90b013495f54098d8a5c623b7c6c903c64b9422194088ea71b342c68753045e06a40d694848ea71d4c986876f0ef60a5c0d29398ae8f5044a0a97398f6a1d62adec6d50999560e0f580572b79525e36595829fb7144c1c585829a0b0b747ed4cbf8132548ca4b803096fb2df465f82ad1a095b461558bac96e72dccb684d1b8d961b0468d55d18b3a574430e572b84325ce279ec50f1e795bbe0cb972a9a2f1b1c68b56bf83b25bbab1bc6c52d7d58263259608a84b195ca1253cd8b224f32ae9c6512ba555c63259636a96f04aca5b52a185ba4a82697c1f12ae134ae6958d39084634ba7edc52709f127ce0ee8fda93d727ac4f988c893d75d1c460843513d55d1e223842d117934ae21c8d2aae8b11b40b84cd999f633641548b98ae8727c41dc89fead2315541b44331ad224a42195c32b234a0cc48df5169a2d25c5482e432b86560cd48f657419f3e47e41bb91baae7f0c34a32501f907e3fe41f283d7203d5cf61f08f8aae77490c1ef902cae7305ac152572dae725cb47e7573987ba0fa47e2560ba436479c1998f2cab531b2cad4960a99af0aa466b573785522bd29bdc6cb26f616829c3d3872e2d5cd69bc86cd03b65112b99c24326b15ade08295f2ac630774b1856b5ad6e5ad2b98d38727315cbe2ef845aa70f4e1c9bc551b810e546a920c3db2481406e1f383d920355c9600d9724a08b0a1c6bf503fa09240fc1ee9044a6d74dac75651dd905607da285c50b21453cf6283850121413c5628185090a1e477276bd08b06ea41ea766cf151d8e3b341ee8ed69e2b3c541f483df1e793c5678d83e11e295cb61ef9092ae570124b665729a0d63f041f09074ae4f0ee4082900c9a57109c6955725805a07d40878262962734ac2148b12ac5f58bc77757239e06460419c9164a473015c91c572180ae5972928c50909fa425a91cc509108147861d39300a3a70f5c1f18f3ca39748e48e991e107b2472a91cd23907ae0f8c9225239a4a20f7491c50cb80b2015c865571f8b56175ab74c5c52dd15c760218ec6ad5314240fd53d580764f5472b50c980b2015c8645653961a11046934b35966a594a5d4cba92d515c4eb8e8d52ad73076cb8b55edabda1104b8956a9ad725aa2b8ec4411641)) (q (ReplayFast.packedGroup 6 0x274a1d88788e5322bc0ec887887f350049ae83f913661af480394791322242c16087a9105226a44ce883b029e1ca439391e513420484457499d8946129c4d2835d13394d769ae940183a222ba9aed00705c20b7c4ba93cb134a05441fc89b30d7a1ea448582c11322128c41d87290e4e4794b3089a0a3cb0b741708e1512b6047c457500785be0b8431e985c905326441fc89b30d7a1ea448582c105be0b8425081d7105212ec3ef87e70fe652fcc2e499192160b7416f85850b220eb44ce4829888e22ba394c90b018621e21fcc3f91352075c36082df05c21ca49e58975029e0ab441489a1084612ec3f0871d30c520a617082df279625d40a786052ca222bc227810526ba2642394c3f91352075c0b9865b005e0b6c00e82dd05c2269424c872513423854302895b2ca222bc087811f0842113c08290071ffa264419796568e4b075c360842326fe500425d43f9a8f226bcc3089a10e4a26941fc88788e4b1b54240946287f3054425181d31216030c2c686bf28f20dcc16082dd05be0b849bf83b92cc21f5c3e987250e521d5c3d982ad07f24c9ca58882923c951e64cc89af121651e443c587389063abac38c2db05be0e6c4178998b0df07849bd586d92d238544f648839c2a257a438c8711c2a220a430d28b10c161ae40796b2b0d361a450586cb142161a636286c7140d619e91591bd30cb0dd48fd54918d8a5242b72c8db1c2a23b2757c2df05c23aba471c58b27091f6eb7288e28e4b1f6c39298638b4a22ba3d6c6052ca11ea616e82e10bee17d44ad8e1513411a463d487ad0f5e1f9434883a2b0ab1214c2a540988865022c30c605089a5942c2fc48930a961764ba863b27962692c2dc1bf03720672c2cd23d07be409ac2bd01107be4862b72c89705b6219403698571e320f7c7685463adca518ac2bc2e11e7161560b29462a3570ccc8d5585382be042c0ce58518b820f32c27c5d1309b1104b39584ba7b652140cd55cf8ad64dea840d5cf2101612615794d0987f30fca68532b85564caa61dcc3b189a324415593e0b08f19f433b86b8adc346ec91383e9201d419e80b83df243d19be155866e9f0f0dec1bb8e6c9ebf3e1c7af804120cd3e1e01f80471f0d5b460ee96d0aa930b741899549308515362a6854f0d715b4606585912b71591eb4d964686630c4c3078330ad5b16e42f556298afe15e427c4ce5ac522b8a5bad6ad2da22dd41578ce4ada30aa4b685073832e56d2838c6d52dc13ed609598429e7b16e41e94f159e2a3cf483984fd20e13ea6a6c8fa907ba3ed2c22c2610221606ec0d8fa2b087181420d58179ffe0f9c8ef5635808a0baab16c2dd062604ac20d83c909f15546369848d0989549e059968ea8db03bcc0b4a7b850e29ec10b5389870e53b2074d2bf01d20bd2958c63f28ad4556062842b271251b4a4e514983c258d23e5c5f5086a04842c580c507461f2c1ff51478c1e58b23c5c3390f16395a8a1c4692dd144feaa894daa0ab086c32a82a68783016416c87930db20f04a6543bb80b2147c16c803509fa07bc03e854709b61cb495180130776532a7f3c37b1fce44ca237c55908de0dba827d78b07a53f9e82790551fce0dcca425055a0aa0b54827837906e60ca48a68fe722824dcc9b684fb09c2454c8a78d8920a2147c8a481eb0b563bdca9095270e6a1cc43fc92b0a0ab0dcc1bc904f20aa45347f39141227a4dcc9b6834109c2454c8a583d91b12452282ad4851fcd413e1bc8373209e006401392b509be41541db9844a0ab41548a583db229144ee28a85eaa09f610c77b8379308e413c8a590559dee0dcc01e905505ea453c1a09051229244f40f5952105b2039402c95fb0e66028436c50558a2a454c1f09148a09f4cdc82a8405209e4534c1f9146a0ab450cc1f9154a09f4cdc1f9904f307e44fc82a504fa276413ac23d84306f20f6c8a4914d307e450289dd847227544fe89f9847af32532ac21cef706e60de427784e1256a0bd400b984307b661168a691412b8e4522c21c37906e6453c8289141229654841b683410e660e7c89e87931c5161062dc983f88d20f4ac1ed19b07d245aab44c0c503aa0aec25397172b021e0cb448781101e1e0c3da87090d9a077cbba858b018a13f41d180db0a8a027c2b992992f391c6608f87192c254fee0e980a527f54e6e154939ab077137c27785eab0730ca417a5837833a53e40cc5835855a30b2c03d80729b94f763c187b50b1603149ee80c50f061e04384880f01b65dd404e8561073150662569418aedb16fc12c441589c2160a0d4c3510c8a056c9e784650fae06a43d983a281bf105419340d981b206a406f46238d8a1dfc3c0881f101e5db43115833857e047c393583189760fc43df87e099531b0c0a88ca8b05f0314a5d446589725004232565b8ca2596ab7ec6bf2df960b626e84e90bd54c169829416b057111425d557d8b1a1b2cabe949cb05311ac1e6581db03a3e9ac13d78d18d96096b748e14917326644ca8030916b22e445a8030b047050ca23c1db288d60861b982db30124bf211ec0eb0479607e28181f8a66b4cd483d581da3860dec919581ba37e0dec91758198aa20dbac0bc6a905455a064cc89d713b2257c45c81db0d7a5a02b01d603039960561bb8e5eb02707cc1135811872a5d841ce450b8a02142ac07c37b211553661eb83e31f59) (q (ReplayFast.packedGroup 6 0x4ac42408a0102a2123450b89bd013a5d940934f2185b60b7c7908393044a0e52790c02b003a275c79093b511f202ec44880a51f413c8627a84e30bc6275c50882db05c2285cc04856b247e47641ee92569e333c64790832d1e8547a60368f2891a3030c4684f5383a20764432496585ba0b842fa896499530b7c17087ed297e18ec7a949f583c24c5a4f4d5792869276e16e82e10bea17dcc3649bd8d7e1af450840d78e02035a4ddc4a5094627a24b0c2dd05c2258470a89da90e30b7417088708e530b741708121023e1ca24b2c5f70e51240616e82e11202385448c48bd85ba0b842fa85f72dc908e62c88238916302e40d0434593d238544b2434388420d0c1a248a3a4be3ff41ed91c689d7162cb984345868a108427a84e309e213ac9fe88a3117a27b445894a913e922c645188ed09e213ac27184f5117a0d1401782db003a0b84087810524be3ff21a2d1e911460d123d6c2af19510d0e16e82e1083206e4b2886a105b613341a1946308421eb44de88b0868b049ca4189bb068a27dc9fe89ed091a51e21a2c34527fa27b21a2c8ed055e1b0c27884eb09c613d445e81db068a1084017802b05b60074170810f020a3fe4b1e89e9090202eaa41c4f109d6138c27a88bd13eb11044fa5479868a1084015801d288602ea61fc5b3187d4ff625884f509c613c427593fd087622f29aec58507594796361943ca2470b044904f5393f64f2c4c149e58d9a168a4e1c58d1241244e0618912868b228c1a248cb85be6082451d35d08521094458434588420d143d68f531146232c8f292b09197232c22084391185232e505843b1195228e16e84212ca21abc16f82e10832071c0df86a908fe228c15f85ef0f5a05cc4f2912328c651e4c3489c31416280450b8a111276128431d87f30fce4e724e1c1d105ba0b7c1da82bf088e27ec4ef8a07141a128c0a8858b0c76577c0658920937b26f422389c2a8f30b6c16e834311612796017802500560074a3c848d13ca22d2a3cc4210f5a51e27a9c34506e63d4c21082dd05c210640df82df2ca21aa423f87ad29053d4e2108f530689279621082dd05c210640df82df2ca21aa423f89e50939520e24a947993ca230c21c88caa8c710843d69463088a1124505546388421eb44618443119526ee27a84e309e213aca3188bc868b108427a84e309e213ac45e843f068a26eaa31c421087641c44f6540191e6124c4e853fd884610a4461535d88420d12958c8f9091e275a942d5032ea949f6052951ca3d347a421087ad05ba0b8420c9651119606e4350843b099a282a8f4c4392246110446151e5888246a601780250056007444b848f1169448e2108f53aca21a8416e82e112df448c20c48a388420b7417087ad1c2a228c220896e93cb0b7421082e10832071c16f96510d5e0ed40df86a908fe1eb4017801d088210ec50089e51416510c246810f11f2275c4488105014a0d447a9502583aa05440c1501f8c761b0c3364fb3a906529a0e2c1c50d713e667d48f8c987f03ac4dbc287047e4a147a2408182c60a7a02dc08100b526be0f5803f00fe4ff24d4c1eb0a121514a8549a5b09230fa4aecfb312ba46c41bc8f8c93430dcc4ccc02b003a02ea4aec37506f63e62487c2db05ba3c7c1a282dd133225741328f2f210a47a4287803b03f61ccc943971500b2238442081271382243c366858d10421d443ac837b0e124fd24bad715210925761a2895d12ea266414089c3024e22c42fb81db0d92047c167877f0e26207c45f83e90c3d266616d8f1705ba46a44ba8345050241b44e181271162474401c81db03fa1ccc3c99773299525d61a289409037141c40d495b8b1a244a49dc58d1259242e16d82df05c246c41ee920291c31494b7f48b9a04a0f7c91d48798d521a0a394c9711c2a27da1fcc4871d5d049e1fc89b705b60b7c0938729109f16041c94729909e26a439483f9136e00ac00e93b50175213e394809d135e242ca8e8878824f1ca404e89af10f2242c093951d13511ca643c83f9136e1ca44d4884f11721234248901e9173213c1fc89b70e5226a443c88b9133202949da88e0917361c41fc8581136d213e39489a91f42049e1fc89b730e6269425189af121621e406182c1092223840e9815101b650b438091e5261a1f444d093271062049c105897512b65ccc49d4729935e21e448587292a3a21e41fc89b705c2213c4d284ab090e407a427c879135e0784485858d26f622e49b883f92afe13f46e987df261a208429093270a8e1f444db884f05a249f41b984932592238431f87e8a4fb117448589af10f24dc43ef930d264e082c25883f9136e266424b86e9285225d280fc999014a2382394c9af30e2158439448b990f207844d786cb1216163406183f9136e213c017802500560b4400e937b26e255fcadc87df0fca13f428f930d0f5e1f4493d9327275e037403e854b06f200d496488b90ae6124c24387ff11c226941e092b0a00f0b7c17097ce9367108480f499d818620a60f080da87f30fe44d486c1121621e406181e109721f9493d88291323027406d482987f226a4360887903c212e43ef930d121620a42b08c85135d20a641489ae915f078493e84b890530fe44d4872992161634c37887887f30fe447082db05be1ca43d4c48f01720e52394c7290cb62664c0489af0d7e242c16d82df25fa) (ReplayFast.packedGroup 6 0x615442a8a0d13ce1b1c43843bb857a1b141dd472983520fe447d88651122259415e83430e52615450684a10d8e21544f3887189661f7c3f68591126121560d483f911f60b7c1708e550d560b741d64729835225c41fc88fb112221c45068a031106128c4328965057a24c442a87ed0e22128c4328965057a0d0c3f987cd08ca27dc487844b119a271c3949473112921c60d48a0309460fe447d88651122259415e86c7110a21c43ef48858d8e0d0c259486585be0b8431b86451caa280a1fcc127112206a443283f9141a075c1a186c709761fac3c282a9272921c63f6893110ab163450a43f9912206a41fc886510e22154441c6c5142921c616f82e10c6e1914501848108ed215644882bd03520fe4432896505ba0b7c170887113ce0d744988a152fa626ec501858d10aa27da438c1a910ca28540d48865112a129c44881a910ca259415e858b029e074c06292db0e522332434c1b70d3e132a11cc4a70471219644886bd055a18f443243f9835221a431e83f913b121a60d4889107f2276435e82ad10cb174433688390f0a50d409343f987f206a446543f982e626620d4c1a9200e052417084ab30e60af4448834307f223cc43286c703c212ec3f588d110d2128416e82e10f2a60ccb72486987f20b840d484ab112d1b7636e807287f306a41fc9873068621a450589d090d306a4c3998690352401c0a49873024e0754154886902024d7c942888890d30aa401581a907f2007417084ab017661cc1a18869268e2222434c2db05c202947a748578bea2156b2f88308dbf1b142f9c5330dbd0d1616d82dd2d3906a61a281a90da60b7416f93b505a217cc265812703760ebc42a8857294223aa430c6c92d6d215644886c9068600bc012802b003a23a445a82a92d6d17ce0d482d10be627542f981a9276a23dc2f9834510aa224242bc1270552075444886c902b60b343c187230f3e060c9e781051175215609382a90d92056c09397d5111917ce44886c503520b449da83450c8a128c15e82dd05be0b842f988e9117a21543f996750f3e23ac41897d311d9215616e82df0b0a162c1d688ea8be717cc093484f9f1247647ce47438d8a0b74170895b0fe617d42fb8883139517ce44886c503520b449da834502b613d401582db003a0b7c0ea82a901761d0c97e95370be61e0c9cc45f38552191416d82e10be51d0e0ea802f004a00ac00e887d250a041445a45f38e461e7c9b4945702020f847bf43bb8b1659d21a2c1a9112227fc36293b511de0b444e6814f024e221415497d485a30b6c16f848d109d06a644882dd05be0b84c3481a9140e27fc42389f105a224942c897d313c50b4616e82e1108e27c470a896d0bee191425082bd0fda1f7c3a181e1111906a60d4837330d2196c15e889106860b441dd885713f60d14250891d110a16340f0949d2afa1f7c9c2852d0a620ef63f686410c864b221ddd869057a224416e82e1094619141dd89db13861fb43f988090f3e0ef42f989691c2a27b41dc88548be7128cc3489c31122276c3f688090e220d0c2f988c3023e59fa42ad4570be70dcca0089df05b60b7c1c985612ee911961dc962a877b0b7416f82e12fa620c44f643bbb0d20eec32284a3057a224442388710bee0ef43f687df10c10ef62c688688777056c32282bd03c24c644488343293a1f7c3e881e109460dcc32d846508c60ef41dd88550be617dc3f6858d123117ce1a1949d0fca203c3ef82d1122a1fb42d0957f0be6151429892c887770d0ca4e87eb0fbe078416e82e1077624543f685ef083e046439380c3120124562c6890087770d0ca4e87df0bee1fb42c5858d05ba0b7c17097d3122906a6c3482bd11220b7417081a913a227544ad89cd10fa211c250864526e224ec4e541a991220b7416f82e1035224b41dd8a0713fe211cbe989f0877706a44969869057a22441dd84a30c8a275c4ed89211386222434e87f5018649ec40787d30b424ee41bc80db03b2230a4ebc645094661a415e889106860b7416f84b30fce275c9ae87f293af17d42fb89010dd221c21ddc2bd11220d0c16d82dd05be0b844fd891d068a221425084b3018655f42c681e12a3a1f7c3f2937b261a1fb493d837906f608bc32080dd23460eec8d741a9b0d20d0c16d89d70b1606a44fd891d110a0784a37951d26f602749794a0ba032049a4ebc9ff0f6224921a2c2dd05c217d42fb8344927738543ef8e1712bd06a60d482bd1122276cb3a492db0d20af4448834313be278c4ee84a1108e19144b084b30bee1f9c3f9858d122923e67c78fab07ba3eea448c92d112224ec47c8a0b0686078425a87e5101e049c36794c1142124ee4488a1111f2282c49d8f2113ae24b4abf85690d960d0c0f084b50fca49ec16d82dd05be5474061837b06f20374a3791a31c524acc7124f2191f2282c16d82df142261a492b87e5101e24b4448951d1e42530292bc8f9141628441a1949d11213c862b0809d072d285e80b83dd1fed28061ee9016937b0b8480648f989ea00ac16d801d05be0b8479089bd13ae280450b93b511f2224405d80a525fa3e747c4953723b30f747d34a0189ea138c32d85e305c226f4c0482db13ae28442b591cb11963c84015801d017661540cb8c6a937b3c841b992b1090228042468a170c760b6c16f889103a626f41cb85612f7e049a4decf2106e6))))) (q (q (q (ReplayFast.packedGroup 6 0x7416e82e10cda20b43f685f7105e38544af8855a45a470c90f848f07be043c500484785ba47c216fc8910ba21af417384b7094e06a416f82e11306448c4ed93cb13f618ec336882d1952164449041079122174435e82e7096e129c27a84e30bc60d0c16e82df020e448c4ed9659103a48048f883a11951041e0938107055e22442e886bd09ea138c2f180ad06860b6c170922d2386487c8d483df03b65a04b39848f11b5041e16e82e11c2a20bc16e82e11c2a22442e882e709ea138c2f181a905be260c4f693cb020e27ea173c2e7024d1f8605681a905be0b844bb93cb13991c561dc83ff03564d6a25bc84709ea138c2f181a911220d0c16d82df05c2215425b91c3243e489c1ef922d142e21c435e887512f2277c9e5871513ba12643f08197100e0e5c2b0978090eb0b7416f82e12fa6115a438c2dd05be0b844c589e727965f4c50183b913ed12de423889105ba0b7c2e885d3096e279c50683ad1262225450a85852a3a07846e9937a90ab13d427185e3015a06a444882df05c225dc4ec93cb0ba21254916484f85b60b747874847815a224416e82df05c220bcbe9884713920794247884e905f02b40d48891005e007416f82e1105e17444c589d913ee23349e587a91406043cb9388fa905f13d427185e3015a00bc16d801d05c2470c90f83df142e48b4087882f091e499a427c0ad03522724a358978905f02b40d482df05c220ba423c2dd05be0b841f997d312c2279c4759683117520be24493cb12ed1d0e2fb947c8e2b1b1c25944b785b60b7c17091ad07ba47da1fcc2df2401050e2fb861e820f0ee490f40ad8352224416f82e1015a261c9e589ff028661a450381072e860d0c16d82dd05be0b84be989e306a246b4259935107f1041e05682e105be06a44c393cb13fe0b7408389f12fa658744f143f985ba0b8470a896d0bee0d0c463811f2c86187a083c891015a06a44c381070286281c1fc816309ea138c25b85e32b824cea1fcc5f505c20b7c9e589ff0686174450a894d0c9a59a44b684650f8a1f7c1fc44b785c2487a0a1c10705c20b7c0d480ad130e4f2c44884f509c6050cba193b50bc628542e8921e828702b425b814313c512de08380ad05c20b7c0d48987279627fc1a184f509c60d4425b97430e2a510c48585e3241d1c561a882db05be112c9f789c0896f0b8416f91f6820f02b417082df0352261c9e589ff11220d0c47b8151020e281c25b89e306a2243c38a974313e211843ea87c92936231a38ac8f7005e0b6c00e844b021e231cb3589c0896f02b417082df0352261c9e588f706e600ac00e82e10176223405281432e863e720a1c2dd05be0b84be94107815a0b8416f81a9130e4f2c4ff88f702a20dcc448802b05b6007425886c7092e02ec4468855014a3e3c1ef8842815b041c05684f505b60b7c97e82232a6e0b6c16f8143266a12dc9008377238512de01f81a911220b7c17085d303f61ccc95584b707ba0ddc8fb44b785b60b7c8d68f4521f1050e16d82e1109d041e0d480ad020e02741b9802b003a02ec11084912852260c43a951d1209041e1b9889109ea138c2f19809020e17442b59232820f13d427185e3015a0dcc0d482dd05be0b844c593cb093a280c4658197020e279c1d686ab0442522a083c2df05c20d44900900907c247da056c373112213d427182db05be02b42f19809105e12dc11082dd05c2041c0d4898b2d0e0ee44fb8e1509ea00bc0a1816329160a7c3548255083e06e4ac9414385be0b6c4d0882e815b02b40a18223266606dc09394290ac21c5436984ca8e2b0b9c4e188f303aa4e1a173c3431d31050e056837305b60b7c417802b003a0884a1480ba815b3abc0d4897f05ce041c0568688820f0b6c16f82e1240a471c1ba923e815b172416d82df03523abc4bf88910d8a0d0c16e82e1077225ec3a185f7108e15a4a11841f015a0464453861f104a207438a876504de35fc08380390285211e16f884724210b9e0d484f5005e0b74170822510aa0ee4173897b1c2a096242ac2db05be0b8490291c706ee3eaa173c1a905b60b7c1dc897b108e45148d9907f1ebe0b9c6bf484785ba0b7c17083512fa625e23a1c2dd05c225ec70a89568e5345ac1ee918889e31aa434244b78ba25b221fcc4b7024d06a644881a90e520fe427a84e30bc6174416d91c305be48041b984e309e20dd42c1923287f32244394863d057a0b74170884707f2615442a89cd094621c470a89cb10621e7c3a189d490e32154394884707f222441a19855139a257c2fb84a30d7a18f415e9659103a1fb44ad89d490cb0764b394855908e1ea41fcc8910e521af41fc8343117a049c155889703b657acb2c4847908e0fe4448872910ca23ca423c85511221ca427a84e30352178c142802f005613c42e8884704b2087c8ae911f050e466a42ac85511221ca443289d090ab1224448872910aa2196093863d03c64caa42ac729112218f415e89fb0946281c4ed86bd0686270c3f7881f2cb1211e16e82e11c2a0d0c22b890e8e530fe40d4889105ba0b8447d87291c2a27dc42a89d90f522834423985f14051ea616d82df0f5121560d482dd05c21ca470a89f7094a0fe447d88651122259415e82df10aa280c418879f142a1b141dd87f326ba279a42ac1a907f223ec16e82e10e5238544fb84a510ca22444b282bd0686) (ReplayFast.packedGroup 6 0x47ca89887f10d60a0444780b1105e21ec21a844711025dc44434241859e22d400080c3059e1e0c16088c5023e06d4a8984a1094a278450289ef287a5dc403689be82a70004160869b0b1a222c46280c3023e06d206cc77f0ece08e400081f503e606ac0a4829f01b21a642c6898510b20aac0a98157036225ac138822b207a227c77541b184f6252a06cc1f503e6052414f81b1035a1dec98682390d8600041608231045e1fb42918269117617fc2fa85f901b209043a082911de651d46d788c28e83255413f8988848307d476d904b28ea1d0412040d98556036413d895484830a440738240918700e40fb48bb910222d44f742698ef64c340d68001045e020c11881f503e6052414f8269109221cc15581530522412c44f8ef284d307d48a3877b261a06b4000823105821b0c0d887ed0a4607cc0a4829f116a25ac4c288c50bee09a4155904b1de644ac01c806d281d22d63c0880f0f061c2400081f326f222349fa4239800207d40f9887713561634461823902920a7c4b9814f02b6237c4d188b5044e4ea42b085f3a6f6269a11cc8c313561afc000858d10ee030c45d82c103ea08e44ac914704fe267c4d888ab094a17d409092da8473230c4d586bf0002163443b80c311760b0449b8281115626c408f85f72bbe08e425084a51336269c4cf97710be62632463c80f2981230e43b88bd83b222aa45dc6370c7618f484e48b98ef64c343c182c10186077c410826d0369229e0f2848f114d22d635f8001013a02e4a1d899489e70a542798296914f1b54265489f8072560a3a7c5630e6103663a780d9055e235244cd693134e077445548978b6653946bf489583ea07cc150829f0d525852448c561044d22362b086e7813a089a279c20f0dcd13b6b6d822684fb13dc0fa84e509e613b48a3827d13d50a3e14787ec911310ec4554885857e07d40f9912721e242d414888838526099c13492da90fb0314a1e487591e20aa44c0487190ee21cc1548862804b077c366802490db077cb8b4867a28e1162426cb67104520e624792688e9f24dc4a982ab126513ae0ef84ea8e970aacbaa42cdafea20c2103c63d27d500061038001119e0b349da891e859b20f44844001840e215448180011212248c36681f503aa23f4154826302020a9e16687830e464da210ac64b0d09081e47e892f1212081c46782af03aa00040fa93f90f061c8c1318101042a240c1539025123508569b48908840f24bc06c89030c7a242415589230d9a21b444c81db27d100064848001125e081c15782ab119e036448142079246000449785c912121b3410388cf01b2240c436863d0cd620e43c2957a840f000449785c91212081c48d8205840a407a103c9091246000449785c90d9a0a9c481863d13d1081641c8785286903660fa81f301010006000892310ce233c0fa81f326b2240c0a7890910e21b34baa87830e460364a59891081b3242443886cd2eaa1e0c39181f503e64d64481814f03aa1604c09809d02fe041444c400192460004060c5810172604a000c90910ce21c436697550f061c240fa947f120621340f481f3122221d4c09809d2976036405f80c10002081c2b4856510fa1ccc0fd9031207a412c10a874f0e96004c94a820490fb07d40f481f325564a1c36c8215214e43a4102c2350409081e0f990bb20c2081c87a487590e219fc8bf48718b9224240fa81f326b2240c15488fd119e177c49488991212076c220886725ce5e14ba6891f122e14cca21844b121921b60f985610ad6089c05c8910854f05bc153485583ea07cc9ac484f888e20ba423c6c9287920fe0ee843b09750c0618087af0f8a0e9434c95d8905f17dc08f87130ece207c0a096130c3e1f8608094988163112405847db8c4e18b435c47a9832e1dae04793c08ebf148428185388cdb1f64021875e8c071abc351863489eb180c29544e39ff220fc4d988b888cb316c41e8c4085931b0cabc82c886570cac78f43f9a43e16cc8a943a18076400a1a2c2ad18a10a9e0fa81f30cae0a9a1a1c1d503a621da173c47f08f2192c24f42dd8d9a4e2a093c1271dfe0ccc8b64127865e0cb47854025a78a5c5a00ec2dd024e1b34012801d128221b447f80c3113e0b86036943c803b0a0400e42df83b64e0c45f42dd909e27041a1890f003a11441738a0685b717fc23242d18b1a4c149bc41a9a56e546a083c6ab0d0902b615d81511aed00be0ee811f0ed500ae2518344803b0074012c2db05ba0d1a00ec01d0686116c487401d820e02b40178025005600740d482d1116906a616e82e105be041c36981a9089625ba0d4c2dd05c20b7c70a8107015a0d0c0d4848d09221f844af887d1ea623a425182bf023e244c1a2c1052cf106a608380ad03520b444dc41a9803a041c448802f09c606a41d0810f07f204141a2888d00da3b420d4c1a911220d144c343f9805e007408787da87431934369849128fe07940b186851b66067216fc10705a24ed416f80ad11d200bc012802b003a22d4087810513790b7e05692650fc1041e08382df11f613d427185e3005e0b6c00e88cd021e041450b89bc85bf0b9c0838a0d015a1ea44ec41079122174408382df074218ec1fc44b78896489a1fcc7e109ea138c2f1802f05b600741708854874313d427185e31122174416f8e9307f212dc42383a10d7a129c056802f05b6)) (q (ReplayFast.packedGroup 6 0x7a62c680c8830b0a0444c81f503e602c49ac89a712e621dc45589b10e5a06c40c289588363111c945882f0fc506164d38001018612842c682c103ea451c13e827f133e52744d887950bea0a3c3ef417f9302221c460947b050e584a0a9c0290162510c4d580d9940a23140f186cf25ca1dfc140827b141e213c4b540298052218c0a9800111ea163446f81df01b1054e01488d503ea07cc05893590052237443188df11ea09ec46c86cd000216340ef947b05160902014c0010052222c2c681f503e602c49ac8873029e21c443b83430d9a4e6c3c1877b0e46054c080817f013a089c2b093bc82a707d40f980b126b221cc0a7884902a6041442e41538eda000416081f503e63f746e88fe51fa23efc7f88ec50526140c02b84f30fd900a6000818502a6074c06180b103ea07cc9ac82c10052451c138898513de053c25281b10dc61dec16341b183ea451c4f78121118900a6000818502a6074c06182c1036200a4251815104e225ac50786c904d65d5206cc8b5273100a60d8818502a6074c01480d901621b4c4b58a0f13fa1b242fb864b09065d54342877f0b92207c30f84212fb506c60c28153016200a436981e90ac206c427689fd0c96120c34285df129513b69de8000836307a42b08001030a054c9de822502a625ac0d880b11f0616044e941b182a2128c0a981d3005202c424696db13a602940d841e9830a00a405881f3045a148c4fe81e90d1212342764523830a054c138c1d301b303649cc41e98162177c138814f094607a44a54271816200a411681f503e64d644c2897d094605440f4422d8da64ffa06cc0d9000107a60e9815300024e643c180c3058206d429180010b1a074c0a993990ef64c3441080c3045e1e1436681f503e602c49ac865b058207a445288a11096083c45c8203110620ec825912d045a19041384523805207cc058811f0242258c22682272aa25b6a0c2c15303a6000406180b100521b4c0fa81f326b2148c4d58693013a0894b6d848d0d121a1c2e486370c9606144ac88051362177c49b48059346128c000858d05821b14aef88aa830b07d48a3818504fe267c41289b1115610d4a48469383a602c400081f3044e15842c0899527f6029434986c5036226c43a0c27f12b108b600081f306e64fecb6d889082a708b415481f503e602c49ac815304f625644d581d31156047c14089b10d8a17dcb9285c92a751a6e2658239837209e2116c1f503e602c49ac8973130a00040e981d78b1a22d4b8b415392660aa449b402982a600a40fa81f301624d644d381d7135600041168227013a5474438422d800216342b0937a840316349c3415383ea07cc0589359005221d40008201055226142c68152840300a40fa81f301624d6400088f50b1a21d40a9c871019322d4972402982a608e401493e112b100a611c81f503e602c49ac802927c225ca014c23903ae12840648001058207d410090ab052200a42c6822d13564e54135c783036a047c462402983ea080485580c905260a44000820f0472075c25082c1005208c439687590eae06d4135869c805308e40eb8001018600a42b0937b111500a600080c9019640c4058865b005207cc11390bb0a121a6c2b987ff100a4adc39e951b09aa42cc64590ae8d3707cc11383732db508060648001041a08e40eb822b04521d0442c869b040109c628492c884034e543c181f52096000410081d7094202c416081e9036a047c091887b0ac216041128f73007e44ac77985032a4252b4399827110a61b6243dc1f5209644b428481f3044e02743678ef3277e52b242cc1d7094226ac36588848e830004114822b09420b04148872d1105075e0f181d711bd1cb636786cb135508e647882390002269c4438a05018652ea11cc0b103e602741138581139e029444341538472221c11c89a711e2054c4e781f503e602c49ac89810192000405296db1ece08ac50288b52735054e0fa81d503e602c49ac8981029e1604113809d02a606163918184847308e434dc1f503e602c49ac93e10a4725cc0a788de84e31b3c9df80a504e108e6000823901864f8443b4239816208e42c093e111be26ac4ca86cb261221da138c1e3000209a447a423983e6089c04e823904e2237c9c8886284e312840fa914700020b040eb81850dc61c743be9395133e048445542398e361dec709823884d31634b984239a72a237a0d8c00101860b040fa8f671ee6099ca1640c9847203244d388f10002221c5029327261e4e6a064c239000207cc064887711be26ac06181d30d964c9c3ac930d0e12202406d888d2981032600081f303c6032443188f5018616349938759261a1c2440480db111a4de2064c0010552053c9ca877b261a1db414b86970c86190411780c30192031c42481b0847307d40f980b126b200044c08873130a4c9c3ac87e726e106c60f9903d03ea43a485381e921e63bac290850300721cb426d8013252a08d4a3a41538f060b1a058c001016226d450988930b1a1b340ef81b0816308e405881df03b62172058c2390d8607d40f982cf016218dc34b863d0542261445a887281b3163445a40b184721b0c167877b000202c406c81530b1a06c645a82ce82a706c44b540d9800207d4445886f0b1a451c44a827f110221ccb36888e816308e436182cf01b21dfc40f87830002054c120888b10ba) (q (ReplayFast.packedGroup 6 0xccc8b8497b9f623aec7c649798a561e5206fc0df081e0d224bbc347081a0d324b9c57525f925c6204896f85ce125a4b6c6d10d0525ae0e0819d837606724b4c195031e07324b3c3f308ad25961cf857492c72a642e88a9a92c314848584463a2ea0ce4780424f849e13e21fec6790b690fee3f187df0f921f441fd83fd0d2a06ac231495f8a2a5ab24adca1d020a28e24acc16d08f50f5601083d492af026c01844778ca611da4aad4ff03ed254e284850d205d2536a559522929716fc12a494983d607b481b494191862cda23ac55906e1071623a81c49277485c8a5910722fa30fc8fc49378ca611f2499c07f0d490d960b68365013505ae0b5893182ce00c2497d4df2dd124b6a3893ab26b524a60e0931124da164c1d9492589fe4a02491c0270225045608a818b039904ae20d812b02252486a4a902a923f11049e4491d812a07321b5c36d06d6156423d488b8a1207e224dc49b111521be24d886e8fb7126c3ed491b89365e4248cc49b2c8d153624d854c922f126c82749158936611a489c49b2c05244624d976c921f126cb8d490d89365e22485c49b2d35242624d978a8b6b126c2da4115893604522dfc49b0b7d241624d92a09207126ca4749018936492247fc49b2825201624d88048013126c00446b989361ae20e6c49b039923f635e964891f70414c2642a783aa0aa415348f7960a108c58048f58936222c1914005801e001405548ef8daa1134bd846b1887631ea0d4c1a90e651a969b7803f29cd12be0cb9844893737dc6cd803909363a2425793412b5a0ca4309940e8937126c73d44ad8e6a1fe4aa9449b8936366a254c5b3047d126e24d84a9095a49ca24dc61311de1a943588e890c6a12bc99f88f31bf60f6c24d48f38072503a478cb13084610ec58748ef86763a22476cae111d7108c56e48e98b56393246fc4e90bd123761bd971491b700e4ab148d98cce400a24dce83267e126c6fd8e711b5637f4a7c83d71bd5235695594da912f0a1c44b48c5918a2e3a468c043281d233e3f2927b105123361e985b90c8e1a12465d2bf05ea005426e832281af076406b48c9891e52a2462d6cb16f1230ea698aa505562a9a38ac8370f3e20cc3e48714918310e421d8ace917b110421d8d5e9177537c12c4417882e04ac20c48b9864a3c3a45ac6bf0ad65302455c6f729c12246a9087330e6a4a1c3fc8e2704ca2242452d147050522862b593869133078436587af0fbe12e244ac0c310e5224e24683989123533c29c488f81c656fa445c0632b5d2226365939c910f029497c416f82de195cb33488582de195ca5583d105452206067803090ff06cc0a2487b90c6086c70c84f890ef02d4059874a90eb16e4afe933a834f05449ad81a7286921ce0f0931c882f105ca32860704a921c6325868281af0314090806d0602035a377c0dd01b6016401a807f00e61bbc057479983b201b49bb96b28a7b0134a62453b8f322382267c53d099e14ea2a9c0370aa521be293975e859b0b3416d401d803a32fa435c01d2c51218e00e96ea90bb0074bf74653803a194a0b6c01d02d9216600e943290a70074bb74851803a5df2427c01d2f29212e00e8c9290930074a2d4805803a4c7a0d1c01d03451e5600e9302825b0074096474b803a49e2018c01d006113e600e84f88b3b14cc2ce86990c391d06731894e8e5b0e1ca92402d805a006c0894235846a1b6237ac0e30b5a34ba349c47b302107160e181c48cdf115c1a5417f887605fa320c6bf287518060ef82ce8be71b0c3a545a58d8619ba291c58d13c9142e0ee982a89db0ddcbdd43cb83c64b9a06fc52901bd0d0e2e09828858f143c285429383c6600a147c08f19150a2e226967084fb0e0cbfe427182d20f2a120c6012ed507a63678d1a83af0afcaef418583ba56620bfc1d12cad057e0e885a482a70ccc37a40c98d86592a060c2bf28ed02c61f3924080bb057cb6b4029819e5b62000c0c9000221dc0bf93e1110d000600080290162054c9da80c927c22812000c05d135622f4000405d805203040584001800216340f9805d044e15840bf85f280bb265400080c30162027411280db0e021db40eb8569030a017425084a3134e08b44d14185830a032401480b103ea4b8c4d1848b22510176000858d261a2084993876d10a2030c0c280c905820a4414986e300ba13cc3f6817f0d96269a0ebc0010b1a030c06d8701261a2084993818501920b040fa8e41225a4b0c14886c50dc626c41338740830b07cc0fa80b126b2061404e800110e6030c0648985297625ca0c2c1f503e602c49ac8873019200041138561130a1634bac8972819300a405893b5030a0324000894910d607a44a54185935602c443b802903ae510c4d381851112269a0ebc877084206140bf89a6830b0784000858d018607cca4e93850fca158493d8991044d032601480b1019226ac9da81848193000406482811192223c50781d903ad03669da84568193032421086c901b2090442e81db2e2e1dfc417827b10dd09060a980d882ff00a49da80b082a7077c0eb800081b300a405893b501b1032601480b1288600040a9858d11320a040c2817f111e0324504417f8d9a00a4058944303ea07cc9ac82712e2e1dfc3b3817f0482213c42e417f82fe0002138c0290162510c138827b12cd09c6120885d04d7111c74c42418002) (ReplayFast.packedGroup 6 0xf7c7e152e7a6ae5c548b54ccba68e332c59052e3ae5a5ca26d6c5030a4236b296fc3d907ce3f12816d2df24860f6c81652df87b20f9c80e52d3a14e5c2c83052cfa37a5c5484352c3807e5c2a959c56b19194ac62148d689a07340c5fe8d110f62331294ad29519e94a86950842708522c22950cd0b08822c0294acafd086a33f2942c3e7243d4a062279766a4f341ec1bc908a93db27b482851c58a1a49628d8d71522f3420c1ee908c969f16342c58b4ea2cf486488491fb187e453284ecc4316b60abc6364d078cb22622120c2410a4e341a83ac577213941b68369074a26b44d48b74f8b87b23e2a836d06d07b241aa89ac3e307b2459a87dd135238a46c461f90fa9ffb45e48b44feb87ca0f5c7f54f8f9ffa3e3a936cb7717053ff60be8ffc848b0914b7c474d8e9a21ba790c1bf1e41499e0b6847ea4cb194c23d525f8d661a9c31a52578bfe0ee475d5249b04a115a720c0f51c8149064dd8794a47f002408952118daa1b4c2f349a393460de41bd8ff4885f299c50e842f14c515566448ae3085e31f21b4c55506d1481662d8e991881357eae384ef307d07160e28d5ea3b315541b751d1a0d2603c7b051a98bd61566b3b85b48aab15542ac51a388d20f3a8c4c3a70b6945d690083771f4d45b639a87f90ebd45768e19715211945161bb91e2a14f46fc85391fca25b60ecbf246b188521ac2895c3af075a06ec0e396d4a2531374aa15123a42e489c1f0900ea1eb1a5c9f550f39a762c5cb9a8ceea1d31b4434249cb858a272a859d17f1f4205f480850abac3249ca853c3771f4509061208862a13b15f4683507f9f5e05f48105061a1823da41bb90cca09f1b149fd504b8916068214cc299207b551c12c5031a3a2408c1f4924ea05f058c6cd50078d521a7c31a4fdd9fba548a800c2f32fda548a7fcd00f1f3e05f48be4ff18cce4b4a7f2c6af0d56171c4244fddafda56427e8d523072d2ac65588ba71e162d427d6c50303113eae1578cba9a0f1b446834f8d83e603f4a77821900613e0e0de81989ee7568486d886a9ebf25d48dd4f5b90920eca7abc86b1ea71aa4355852a88d711cc23583949ab7356c67e82af17353d465cc8d59055e33ea20ac4ef08293d3e07187189e4306e40cc48fb83a223ea02dc2d500b502b60ea80ac9e3f1af4c274f0b83b60802762c1db1d893aee0e88eba9c7f1424c0041438d92050a328c6511c7d1ea602595f08c9f0e243d442718c9e09c2780c4690702137c1b7802709c20f4a77fc00100613bce252945c9dd7074c942402b83a200aa4d7d5492ecd1c6616b89ae815b128c05644d9857e1c621e0c4d907813b6e0f797a09d8b109cbb94ebb82424b3a0c2c6c703092186220886086630cc4a32484b83ea212a468c52111a13abe9398e769d2733f42e88cfe92e70dcc4b94e89a62a4892127c03102ce093a741d4ef04364d3a73dd18522ca0fa47f44ce7991a312c1578b628d231a441bf437d86fa339c25c4e71a3f63e841bb91bc9cc71af49f34aff96062bb455f87b115fd093e000824f0549390607c81cc938f271c5b94e3f84920a824e3d61f138d386662595591871385e123829e9c27312c5708c8d1872076c15593ea999735541658b9697132e2469c8ceb199637f636482a69bf71a244388496849f086c12782a2868b0d146164df795aa58fc6114debaa46596c9a24dd18e96106a6d9c2a919a124ce1bc89329b57077457e4d9b812a087a4e3ccbd16f60ab467f4921a696271c9b289209aef2d6462082af18bd35be3a5840500c9357e48089169a5f072420f49bf937e1ae2691d5ff04a1346e828908320f6410c61f90589a0f21444ea86730d7133862dc8262997f199c79b4ca988d61252649c1d5059d322e3558686923f074448f4b8f821604340184b679db65c5477f4b37a3063df41bd916496270fa41f09166962353a40fd4b0f8ba20b224e7c86f139d2ade026975c954b16b44d4c2d71351285e1998ede942b05b423c4a13837e026c0964a1190b2244a507c0192c89283613183d109c5282e152816712960a82504c5110bc5281e4c281cc940b098c7f98258940700240874a018b6a178a4ffc3351d09182e305852a93fb13e44ddc60b137527ee99a8f6093ef137427485e293e701940b649f1a10a04ec7e149ef98ce3a6462149ed8b5a42324f5d08b1ec20de483d49e9892e21c424f49e78262183c121827893cb230c55b49e38b6a16fc13149e19ade357c67087b118311eb658c8afb15521eb458849df99d23a6469149dda3864eb47fb49dbab4258b4a5b49d9ac822ae24ebc08f076927564288634930b007c4c249d392124cda1b0c361076127466228bb32da22b524e7c49b06492736281974e9397266435c49c989d24cda20bd2df082d271e49083e92695270e07f80309383153c32884f8937f506430584f8937b13841e649bb862614aa47bc8f7087610a468349b983ba288a4dac6532cf926ce1ef83e91f5926c648489ab92024cda4d3cf511eb60f747ab49a3a002402a4d0c4bf03cd267e4378322933758fc64d49998c1a182427c499582da11f22acc5590d7126462209658931b27cc285498b8d8a1b1c69b49898c5218bc35c49878c221ae24c2c0270265260e7068d08930318ac31986b892ff0244068497d9c92364c19c8e3e88c73c0c4be9180824f049c231916092fb)))) (q (q (ReplayFast.packedGroup 6 0x118422593a92abd1186b63845686fb118487e82b70eee11cc235837d2b5216345f844739a262c1cb1f8ca486fb11acad4859f06fa146c2c3858d05a60b1c483872e88d734346608b05194634545fc84a302b61914a3c4461907a4c2459c877f0f061c4c3cf8461290206ac0a08af2824f049c088847308d609fc47c8223044a248460985bc91f31084228844f044624841db8c1316064d2ca6889a5118604146fb45bd9606534447c8d7688d7088c0938111124241f42398225009e0a0c8a3846b079a0f3c2de80f704f111ae111892120fa304c000822521d215fc2bc846b1332517c0968278a1d3451c49083b7082a4cdc07b82790bde2c0ca6889a511863aec6234473824e088c112857d0aee0444027800108e618cc31590e90d561ab43ca864b0a562484847c405271511ce0888473124125e634286ab12f13c26b608e192b523a64509c58d1765271e325985088e741f40008283058a266413c91470372071c5098457121e11ccbde4127844608942b0828104f646cc4e3812691f33af47848f8f0672409c0be8fb6824f423c1318101024e41bc6e181f723be1cec3c788f90fe248f48ed8339050a44dc6bf91c691f3332c47c9463054256343618637059e1df440386c30e5219a415785d11719049e22c8421076e304c09349c7938e09ec111947690d30a84434829ea8ef423c131924128b5477e163850d0a06477a920d6c72abd271e13d82232482088c8d9827b05020894080825b138e51dc22c5479818616340eb5477a9be1584a3b906f1b8607dc39d878f11f2476e784923d16ea14cc5bb48f9999623e4ae6872923b617445bb48f98e5223e446280a5147551dea6f84210ac20edc093c405024d51c666590f30ba250ec46188c5055a0abcb418c94824f51740938b752d3a2ddaa2ecccb28ba518e57d8b7919de5a0c64d545dab1a1b0c167877f0efa1f0440383ef0b4a17446674ccb99e2301469e8f0b1631271ea6f8329138e332c756c373259d332e2258415267a516a4e3c00108ae271c1a3886b8afe102c18989b510d5271e22b832908423ab44e3943b19963a4aa1dd0632e2a45ba756d68f1ce23ab41868346a36709ec1408223044a16042bb91b30da61a14323864d0c964904080968f26860dbc738943b1ce21fc491e91bd06724fa2a1dc329259d46ce2be827b05020004111845708b6465c34286a31376218c8d99241a11e098a8d9c6850d42096cb6385c6a32f1aac9204ab19d322ac287eca832876288a53ece99055229f2190c451089a0c8284fc90926793c26784916b0672465a848d13721fa471c61f91b29b6736cc678506fa13e4244837523da4aa475c1ee923c8e531ca48cd526da52249ca862cad315ca0aac56a4d6da4da312a466d0c51199304ea6f96e905420a7c2e095fc960760f47f74b0195ce2bb458182cd16012ce66b68b391e16304aa2dd219245a0f748de543bac7e29baa19c16508f14fe635486af137d423e12d892f124141f6b7494df253d414eb8a9164a08f423c823907d187e414a95dc41527f2127283cd67713c540ee81d830920f1238695d88e0a82743e48999413235950663ba82b6a82730fc8dc5401801e60129ffd09b2e2a47529fec6a90d5e1acc4df49ff9c9227fc73b53f9a9be095a497c92f29dd3386000822319c2537ca7782630a2216e4a79954d0626218a9b4c313000215e4435960113c53386b748ce107a54d8e0ec8f1ea69730ac63d8ae116c617fc75d46298a2218a4896854d04814c5604c829b043d335e67c8cd7172d40760ca818f12313ffeb9d9363203a0f747ff49b38ca611fa4d3c9a713665cf47c947fb80ae14843fd474d8e9a007c0109314a1df151c2a290ee91ff23fc9b4934aa7df53bc32b96e8a7d71e5434148f58936073447a80cd00614fa66748d27170a37f46645105a1f24414887491d812224729a5c8ff26954b462b892d111153e467f4916507be45ea75bc545274d25ee4bd8f911d7e0cd475b4f91866e0cec7c853e7a43a0f7c80a53cf9f3a0f7c7aa53c9887e10f4592531780da078498b850a92c3147c4b0455b8536156a9e2d7ed0929033e09780cea77f45948bb837523054ee66c98da50cce368a4ebc08913ad3b3e76783e91e81033e06796e2a75b5b9c52d49f3837e07044f953978c024e5c9fa539d880e5c0a9cdc81d0c394e66b89843b08722c929cad72b0542091c1528031037e070403247fb8ff614da930d55b24c1242e48580baa71724241e6537794762a6a9b2d36501754da610d84f8a6cb023c10e855e9a3b005419240c18186030257cc94f08721104570400981a200224f2cb731186111c5bb48c39186279458582a915f12dde5bb8d1c8cb31b349fd455b8ab619629afd7db06dd4d7628a94f2a6a30c5403241c5838a07326d7d5211b5e38aa9a5d40309f11a461a880c50d214d1e0db9402a683023c23a533f883649ca99ac6b910de1842995c01f00425d1424d531f802a5eba98ece4104b14c560b8849a885710ac2228adca62316349c2530f9c82095a7e6c84907593d967b2817d1f994c26b8b82cf2c6e35ca936cc390556323268ed26d198a0ab468e5305ae2a37ca556cb1b014a2ab2683c62f0b6a341a5ceccdd19fe0aa45ce474d8e9a0c92981d4bd18bd4be662c8c5f1882315c5ac83b9034d25069508b77084e11044a052f3a106) (q (ReplayFast.packedGroup 6 0x446c8ac923b05d24112056c1010ac215fc1c380ad2d6a5abc396c43d087e17b65848b43055e2ad2056c37306ee304c3968b3d08c217b4240943b16ce266c1f18b17180633bc5c68d351a7e42bc8768137045202b2396d3ff22d22ddc5ba88c50ba21b1466882a719e115fe24e94df0afe1696b5a84612d5d15fe9f48ccb28c6563436182cf0efa201c2d28ccd16de29dc9fd8bdc86fb07bc08085610cb615f42c0857726b215fc0b9944309162cf4b5789df21a24214911922706fa370c30b970a86fb5abc868974122fa452c8428f2f244e46ec1a785ad23be1b9473283dd03b20df22bfd35903de0404000968f0e5a25ec2bf96ae8e5b19f433b85610e5a2cd459e85ed099a06f44df858521e6266e2208afb1bfa2aa2396d3e90e5a120c463d8192e811cb65c48e9913362bea2bfc43d087e3dec55a43f9ab1a1b2416793870efe32b44178b1483df098c49784e280bf09140938001044608942b0827b08b6116425f83f3118e040412d8c3f07f20634085810d2752123c20a91292686017c2068af311e9017e11182250ac23c3c2bf938930321cb427d8077019a0ecc2c28aef13f6333c832903f20d640cc8268f5d1dba0b5402f92dd03de03ac01a951095df2c346938d2915164d8c65549fb85d2332c882917921e617448a99185208a487a2bfcf0f1bee27ec8ef8ccf13f60ba457743f98ac20894111845b118e12f422c968f263e15fc205840507f20dcc1c38df72e4658bcb038dc323be07ec39992ab1b120a147a2909f207747f419c8f229b132ddc5ba853315ef46fc90d83dd24610fe611182250ac244a424e832329be0e7c1fc97232c5e581c5bb8b751186370c8ef81fb0a661ccc95b8af7214e4ddca8d91e887f30e7c1fc8af788de0e9c57986b88aff1584210845b118e11641f984bd1e1e2bdc1b9857f0af20e1c2408df708b20004b668c13268600cc27485c11b1239244df858528e1362600082c72e2a4c141759059137e1e245bb88c50b2e1e4c1cf903b0ba236ca57bcf0f0202158420a849d29be2bdc9f493891b1213ec8299069199f370c0fd8ccf0e661e4c96e912f234e458482290f6a0a745e4174910528ba0f748a99045230930fe22d84bd0cee120c61f48c784c6231c7fec92f13b930fe000857d08b215dc9fe845b276a16041f9810104b65a3c9ac981915ee10142e3886315e621ba57bcf0f27d227ec6e191df15df07ec399879315de430496e91a495df418496e91451f2927767668fff10d70ce44ee4245848a0d321bbc37720da2bbc6e191df226a333c43591cd236e44e461f90fe90d70f648e484d18c325c2a1bbcfa910d60f8c1eb91d32126481c1bb84d095df43ec7fe486b9f523ff4823971506ee480c1ee920e848b0ca40938223044a1584435824504f6231c12d8193031a042c0868aef08ae4ea425e848f2abe0d1c57b8af309352bbe1948001044608942b0844b2d8e25dc1a382ff062a0c4c01890a9092a2bbc0498af303992bbe00089b3013613ec05e8d1b1b8607ec39a87f907f237dc83092d3214e58dc29085370b164e042d0424590d6049c245867d0cee12442bb857d0652088c112856108ae2bbc13188c70002272c92482451a092bbe000867704b62bbc1a3486b8652049c0008223044a158413d88c704b64c7c829834710d6112c25f84bd21222bdc854c373070e37da84fd1311afe46ba6fbd1052362346c89991652372370c8ef904495ef10548948611064e0e7c11182250ac22bcc2a683f9012e0ea448943f99a36370c0fb8733256e477c88283f9236237da1fccdc325a62bdc2e683f895ef418485385211b864b4c0fb873323be2ce488289490e622bdc2a58615240142461a39241298e120420a48c79e96098c119892f1d9a4b8c7eb8fff00ae07dc8ef970b0a42559c39987351cca4a1c3fc94750a6e584c36288c70ed1414e093867d0cee16041948001044608942b0825b2d1e4c7c1a38aef08ae120caaf981915e621bc43183270b4e171c1cf85ef15ed37dea8d9163226241148d74ccfa15a42bc861904521512bde4a491051a36370c0fb91df0e661cd495b87f916722bdc8d8951b23592bde83092d3214e148429b87310d8a2bda59cc2d305b246e257bc5870a9615247308e5d28552bceab28e4895df102c20283130b8e218a4bcc5212acd21ae22b849f10d61262093c127244246f41f1922c920f109c2208adc919b233421f843d16862c241558af6919b332c2f682ab15f6110467745ed999e1104577446b967a4882230c8c308822dda093c223044a049c0d0846108d617b413f86330b8623340f284ca919b088c11288cc91f3414c82c48cd81020684a2d845501e623342028f0f26062b5c620948918b51dde56b8bb518ba3c2c62045ed8506116c22c93a9228e5ba4a2d4473a9c2589a235c461044a049c111846b0c66113c239945a8b87519c2f685c329151ca62de8e991bed16f66258bbf15c23c2c644459f800215f44bc44738342000407988cd2abe4cf40b284e909c210542e0819f126e49dc0de9301213d11ae9348283058a11ac22581e52752243ca2d446b88ae451c83e945a88c3089409381a124d249bc00082230502043412d846108b611640f293a9033e058442c8065063635bcbb08e7120de370c8ef81fb0e761e3c3f88729247a395c8484461824e0894140945b0342) (ReplayFast.packedGroup 6 0x88c4bb9369062a070c0e58e4901fe5c540188fc92712026a1fdc3290dae12f496743f9ae2a504a11cc05f0a22570411c84550472017c33c86730cfe15dc21085110b920004112856104c2176c13d81a110c6116c22c84cb27fa06f443786b91e1e16142bf83f907f633b211cc05f0cf219fc2bb85112b8200041a3846d03460ff426582392bd10ff602f867f1cfe0ff2239d71526ad0ff602f851100020d1c23685e90cf219fc2c08421044a0ff42ac83a71ce227ba236c6790ce619fc2ed886310de0c4c0de84cb08ad1156433828287f7326c57d8b790d8a23ea163d58d270d09c6b5d8cb90bfe35a20e7d36b2a4904c621e84251acd049eb428b74814f0c64305405f8002088c02f80a7024e073c30189ff2d5e41d413886d50c6a18140984271ad5e5ad435a82c6839f5abc21e894e8263109421f8adc824f09c402f83fa815b4ff420d40a780be04c40e782830c6609c40938223044a11b405384bf089a02b41b98387276612040888f4b25f25c8cb03962f23be07ec399873b25561bf422a828518263d144d3903b1fea01f4c0244558e9a53444d2956d1bad02b62b09129082a0c9400a802102264cdc4ee8776814f108422a8405014e0dcc05697232c0e58bc6e191df03f61cec37e84bb02e611ca25dc11109324eb476694df00da230a056c4212409029e0008561093e125474e817329be02b427d87772e46581cb1796271ada01f40f48e99014e308c56a811f27bd11b678783fb8ac21dda0e7c58104e2017c2b081cf1c920fec23693b5022205743bb97231bae05f41728b5a88db11542028af2863703d420f41cf824e19dc02f81310506260433e85770c5609c411182250ac20fec5c4886f074e0eacaf181cf097e11349da8483039a0c94487811113f6007c0108f4b2c0e58bc0b891df050a07ec39992ab1e8a40ec8d641cf8ac2088c093805f026209c41fd867d0cee21bcaf18283130218ac2bb8b89075615f40008d050b0a10841128455080a0c6c2e3846d2852348c0e789b288db16040888497187e013c0b643fb9e1e1dda138c13100be08941a695e904e20fec0e181bd0332040421085610e510fee138805f0262049c11182250ac211b44638489069a57a41a382ff08420ca414186330c56113c2e1946913f60edc609890f039e0fec6b68c8d1902524c62543fb83d23a6425d8c4707f631222e1c1011246064c2e1818d0936020448980d107561ae431b8e131d322c04628959b188d231e1a695e90842158424a8e9d29be231c0cc81cf1425231e21081010e5111b6138805f02620d34af48421068e049c33e82830c56113c46381cf122909c602f8131069a57a42108329024e04441388e4908da0dcc982446d82ba392424b89ef13f611a4c0a4271844a049c1a6805f0222013c1a38329026200041118271093e1264a6f8283089e079c4fd863306864cac236886f13020c9c9d183ab120909c6112812700be04440278347065204c4000857d0aee19dc33e827127f2214443786af0c2224244fd4a138b7a26cc41e8a13187524562b089150b0a26ce2de883d270a31324cdc83d1899255e21d8ad891d710ec47548c78a9a0004111857d0cee122c48a8b89285234141d58d23121e171a138c54d0002088c112857d0b0224545c4849707560e9c424831104e205b44ab46b5a00e5ad4b57948b0cb310dc6b642c7886e339a098c1310d6a017c11182c704fe29dc59a96ae858f231c09886b500be088c2b0827f14ee2cd4163978f0b02510c32c8c52858f493c86f8f4123aa426c29082c71121196662e8bb514ba310432c8b58918f231c09886b504fe2cf4b5748c782621ad402f812704fe2cf44cd92272f1e231c49196e0918f08942c0848b118e277a4cdcb3d02225b8247ac193031a0732098c27f0d6a116430782c5024e332c25e854d089a04c435a826500be088c112914720fa107c4d9831919a2333c25f80010222248c078848f090a0634c0c88f50b06105401984fb2b560a144cd96072c5e07ec39992ab250e3d1481d8f11236a389c85f499baf1e266a668c22300be332c8a3907d044a049c13284910222333a4d9c9b3199f3d2c4fd960723be07ec39992871d9a3ffc7138fd699971ad413f845a987f160433b8915092e5f1c23f4b898cee245443785968d6b1ad41a64a77a28e41f494846b584fe0ca402f8127068e29dc2258127097a12fc02f8223044a2e244fd8c130d6a123c7cd93b5082a4cda35ac94f058a0d0c437800126560c9c35a8b6f2f1a4614a6889a530691ad61a1857d0aee120c4e583ab0d692e26093805f044a04442478485276a248cc0c894f16de5e344cd4b6f98a22d9e63f8ec515c92c5e50e8a5b1d8a298a491c017124529de1a38329058a115c8a38131080a0c344d989fb9fae3ffc76692e30a42477c44849b38222064c078818d02265a640e6499ba38642348ba9714919b451c1bed07d1c290dde299901280bf0a0402f42e9887e230a122c09b0e9502b689494ed1365017e0938223044a091402f827b03de096c1be80ad05d20dcc2478b3d2d5e3d7a174c0ad0102158417496b5119a5aba174c415015a0204080856106ee2cf4242934305d125ee15582c886ef332cb80857e85d31584577837719964e2427d857f0ba20ba44668441217a3c3473290628aff300c69d858d21e50ba68e191952136))) (q (ReplayFast.packedGroup 6 0x15dc2898001063e06a408383410a5613e411281a1044609ec131865104664d3c21085612fa2073c86982e9221208ac4084395988e2eec63e8c35277a2d7a1bec31f06fa017c14185130aee0cc4939922086fb09ec2b0903f04c60d2c1be91232bca49cc5b595ed061a162c2c6883d18150df607e8ce0863f15dc2c082230002017c28985610cfa19dc18f8613050209fc4ea84210682113c19e85bd0c423a64487848b1ef50c7e33e805f2b2e15dc2c08223044a144c2b0898306820c7c1be433da91659ea18fc421000209ec1318457046624bc9fe841f037e06e40e381c91e424ccc1ca858505d32ea45a8833d063e22043bc8aaf153e2a0c1748860930719dc33e805f0aee160428985611336000414189cb066216144c1499b8696017cacb857704460004289827b04c6266c68296010b8a29f69399122933719f42bb800100be144c4cd8a7d039253c4056499b8cee19f402f8581208d260e939899b0916260c4a78ae118f63b14625499b9752266a440cba911020c7c82649839d3256a468c8d0f13062c1a18fc0c3063d2d465d4904d18322f9c5658b5117f258dc827c105054d413674c938517f5411eacb92a524e6006473b89e3122222eca458496a07f1604819d59500bd40861d883af0b2a0c924eec45113ba0ec27fad17d230218648c24feba45a1864914499b947a4dec4cd4fcb8d6a2ddc5ba853324513f2613d8263272a09627dfc3db07ce4632703cfe907b645ea200c4350bea048470384009f573eac0fc8f61007a3f0a7d5c1f71f373f0c84183e121193e3e916921907c24042408d1fb210e44249168811202130d661a952b188d3dee6168c4918460b346234f4196be2a8c7628b569e23408492583e124693b0e12d9584918b557c0b288c49ce350349184e139e5a420c8f3940d243537f64cc874c87eb42c41fa90b687f30fe435a4df796ee18826d9cf5309f1071620484070389362636b845727f2107a6b3c0cd076534d6483894e8db717dc08f86da84a30b0c1284ce38d561abc12d8ce29a535a3cb668dd086c300c4066836099a333445b24d2383ca066268dc5ad19cf53dc0fc4b6babca2dacaf6457d83761332120c5770afa00041204cd1968a2d5c7858aa2999f4d0c20f4ccb9fee404c19c8eca9973253cbc68b6e93e712044f9847a992f06ec2654c3f8576076c45f94590e261dfc16786c919be2eaa61dc44125612ac65588ab2981f109c5154365a1b65864b2681c7025e0d925c4d52322552e0e0488b7d80c20342494cbbb298231f2127c0012a460264127419d876624a40ce4b6b85264e1a5a7c10d0e9623d2579d63703612ac6b9b8b06955f28bc50c8a212a2a288a0d8c1dd0361233e46784b2942304345084a7da32e26fa522c6c50b41290e59994c1158d28f64a78bbf16c63224633904f14cd187e363861e94270794247946a940b096cbf649ff8daa27524fdc1e5033e4cc46cd49dd837656f24d9c48f1161269eaad9654934b00ec0228ec2926f18642eb4915a6223132489c0b3016a00c2487c4210ac23c22482c5590bd1231e6178c4105522d621bec457109a0df414148c5a67a557c2748936914b10141e848819d3256a4542486784fe213645284568ef328f41638a448eef07040dd81988e9b248c089812d01e209e2374d6af0dd20cd419d8f128dd346fc19b8f32886311242188aae8d6b23146d98fab050a0ab446246598b1616345be8b4f055e303a317c2ff296118a615083448c4346047819059281a45c21a2c9a5068a5342305c57f059d171e2c687f28b870e9c1a345a59d322e045a793848aff20bc3bf433d867a3a649c38d5089e331345d98a5b185a31243748c4a88db20f4681844715fd0ff602e8a04819b033444043fba462470c19c8f36820f1a8c08343959c82244219eccfb17e24c4467c432b9d3232241008bbe863f2ea418f8e99096a1f8c3f2876724f620a40528b8316d6584c553431f97520c7c06d80a515622dfa18fc70524f61d9c3c0930919463454b098b0485d32a0c53e8a4284731a8c29541a98d4213c202fc05f035208e43188223063e5ad4b57828104224ca432c907105d10c7e02f81a90ac20a04318834d0eed08e602f81a90c5e000433f85810bbe18c473f86291e1e18c41a685df2f8211920d4c05f0446089411c833d2a7215e428885e32652179c130953906e653cc1a695c10b920e541fd96b513fe0cacaf7962f14020c7c1d3839f0352504a1fdc34d00020fec9c483fd167a133459a81b901590ff68b490472e2a43ea1cac3730dae5d242d2839487f310f45bb4395869a09ec2bf91691fd6459219ec05f0cf208e433f84c5069a11aa0d4d03b0352135211cc39500be088c28882390bc64ca42f382612a720dcca7984212b821724112856107fa09ec22d93b307f23c3cb9182ff16ea2ddc46185332d7e1884aba882515121de4036833c87f314442f193292a720dcca7985c907f64e241fc846d0aff23145ba8b7711861b1447d810519360a9c64b44bb82fa3f2a1fec4210dae12f40d083fb2e462ddc5ba8533109a18821fdc1a125ce4d5cb8a8f8f11890e5602f82230a2208e42f185e704c254e41b994f32b820894194834707f60ff422b839527120fe468d446d9f7e416c1ef905687f35c541fc9164872b0e5426581bd231215621fec3470652089402783730002) (q (ReplayFast.packedGroup 6 0x17c0e7838b0706026c1128ab6839f026c9db805e82c3439479640c196822acc1578b068137041c111805f0a26026c060838b0b0215e40b08451089645fc4a7811119722dbc7a082af2aee40aa0b0d7c1098a131c141869f036e0cc41528345129e241c8c740c18136041c112805f0a2603041a08451089657a408892b50032073c20a933702c1073e00085770da626642cf8483079e05864a78b171e8205840e78c6282c302947aa8fa707c23e72060c0c1082a44a402f85130b065bb413e809b0652041c11182250ac209c430986d513ba0c7c1a286350c0a4dcc95a8f4b002a00641939337072a0ba4816842907ea2b54290816085d345cc783905d232242e429288f284e3017c060809b020e088c14185130b06105495a8a77003209c495d8257268e131a138c2f71a6a0d1465c91948183017c28981070aee00044ff805f0a264ad400b85770136041c111828326be29dc28992b500324dccb0483cf0181073e56c8ec51885030669a91228137041c02f80c1013610841a08451089609c4177827b020e017c13e838b05d2088c00085130ac2073c1b2917f08d619447ab939488d737dc5ba88c30cb20b1cb5f846a86cb27cc7a9847685d30eb41d786a3192d09c6083809b0896017c06082230a261054aca827129be127413183d11f1d09c695a827b0353006402697048137017c060827d020e088c11280010a2606a41c5857905de131cbe084c5036e06ec350869f054a026c13889db06c909c68bf89412441073eb66892f04c506a602f85130182160c08382230352537ca01849d036e131a0d4c05f0a264ad400c937304c6030420a827b04b1030608386d30b02017c2899373256a098c00c80c10d0a04ae13d8ffa8183017c2c08513256a00cc00c801726e6098c08386d30aee088c112856109065ba41b781a908420d04228844b039e09ec13196e90cb600040958285266619440a48fcd04c608cc060854f05661dd439c8fab03ee174c84640c1ab1a030413893872d721b342c5858d0efe30344178bcc84e309c47098d71077235a2138c6c91d8a0b3c2bf8cb4818303049c3858b0b1a2b12060cb3315d62b340608a30825709ec13196e904e204ac7398e9507c2375a138c3af075a02f42c282e916025afc2a7846b04e2343c6848ebb1701153e7098d110772342a235ca450d8a2034409882f0f3e325464f883119410ba615d82c71562579c17484a51d8a30fc0828baa85d32e8c0158d648353160402f851326e6098c08384832dd206a40e7d18522f60f847f441a9820e1b4c2c0805f0a264dcc13184832dd215dc00084cd037202b411181b7266606f4891828100be160428992b500321584950827b122216141638c3b156105868168161281e4b7c84983db1f9d058622084271456077c30d8441084e5114521412b84f641e412c410780be144c111810705ea0e2c2c082fb009a22c433782811d5211aa083c16100be041c13e82250256113c0e781a903420e2c7ed92a51d3a125420a854f141d06a60d4822300be041c0e7866f0716127a0e7c161025610840d48561020209fc394412b8352088c174907d039e017c1c5812b1f1d0ba609581cf00be0e2c45881a902c2041c11190070c520c6a095c05f0a26058400081cf0af22144177838b0352158429e812b0b7a23ac91041cf8352058402f81070a26160c20a9373256a00640e782e904fe0952174c2250342088c17b83450635073e02f8513256a006408385830a9e4dcc20a96ed0352058413e82250ac2127c24a82e91e4239541d893372ece5ec417f86bb0b7a20f44e841a98502058611181cf044a06a40b081a1020e19be8bf834518263e3a18dd18f1fde0f9c8cd41cf82c2017c0e782ef0af2041c36b827d0446144c337834104c6000422b93fd0cee1aac33e827b1f9224bc18d467d89d21714be985968cef4ff44fe89e30b8a34ba337c161044a06a402f81cf0af2041c111800104c6068417786d70a2619bc9fe83650ca219da1b2c4f906260d92337c3d114f9058602f81cf05de15e4000851302c237f4141416184b6017c0e782ef0af206a4083827d0446089400085130cfa1abc35586b7054205841a0866f0ef2204493793b1199d2046b66810f01da36223bcc4e919c649a41d7859682c309f40b086768cfb017c0e782ef0af206a408386d7044a0004289867d068219bc9fe87790a5613e23bcd4b7021e49bc48681c3037a067a33ec25b00be073c17781a9020e09f4111800102c219dc14f80ef021d05861778223044a144c085926f24d205847b99273118a24ea0b0c161013519de8bf89e52441073e0d481070dae088c112805f0a265bb42c190330342073c18f837d868a45fa0e7c1070dae017c28985832066098c0e781a9082a088c1be94df048e0f4c7c7437daa2e096218fc54f05860bdc0e78a0a8353041c36b805f04fa08941c595971fb6153c0d4849f1d3a066422b81bd273a1532174c777093d06a6083805f07163f6c20a827d0352153c1c58223254a127c24a80191caa0a0c53b93368353041c02f838b1fb6153cacb86d704fa088c13181a9039f0b1413a854c8353127c24a892f1ca9041e000805f0a2615dc18f81a9020e1b444ea83410b3d041e112831f0b02017c1be9595034210842b08107147a27bc74c8b571766296c93e8c4c820f017c1be85812b2a) (ReplayFast.packedGroup 6 0x51ec60c4cb58b024eda0cec19d25fd21e635088789943312c616819f18924c646234c9f83863e0a645c0b9016a4ad261fcc952c9e3282588c509162130e617a92bf09ba3472605ca8117e233f467d8b0115f92f362ef8458977710240e64bab850211625d3c03f2a024b1a5d1c6312b812abe2c58aae926324c47cc4b9f821a013a292cb9f07ca14925cfd06b07b63f02474c2d911d12e1e1a582f4970305449be4b6b86a21c043d7938e867f0b9421e833e96a3188c4364b3386a24e3a1dec59907792cb63f281b327192c5e0ed84352de12c06061858d0f312bae35f856b2ee92ade0ec806d08921b24bbd943c9563031495383010e011f1ebb381b92b7906be2fa863b0772526c3e387c90fa61fbc0d7935a955f03140ec96b915134e1c3c187090f6a577406d4a7f9a6e3a646764a7d8a8e085a53bcfb32869148eb84852283c7078c67c81db1641078e0f18daa948b3e1c6bc8db6948714346734a3d8d46322a51dc485293d04c669584370261283e01c94ae80c710340314a0b89260682408c433174907060e08810940f0afc15d8c9a83631b1c0d84931a9b224c47c949ffa63e26aa4fecef91afe3ce24f1c1d3014a06024eecf0d22de0ce48cf49dba79a5ce4a0849d595520abc57d49d180ae40da4e5d07f231d270e00086d327d5270634c959c937348741ba91f6871f0e3c1c68688935f3fac91049ab8646112c19345278a4e47824cdcf3724620ccc8f8406380c604ca4ccc3331f29244692689111f6126366a19411180d260e5c68b87086a2aa24b8c605265d16fe22b96c708b5102620489aa8ab716fc2ad86b887ab0f54193495f8a4208224aaceb51fce3bf24a5d47f2789250662f8c5d0ad6314a499c64d0da61a0a498cfa91f1524a680082269223244484b491590de0c92488c9332415243e76b9068921b142443d4907878e0b9a475d2291e6247acafd908691bf619c96748c5a3de3cd484595fb245d225e28a97c89123137446f4883839e107a440cfb724a60dec8eb487b90ce428428290a290cf140c27f84fd2149218e626883d191121662a388968c4714cc311485583f65aa48e248518d5a1a0a41cc1cd1c820252151c001054641546d9465d8b321972334c2930cd11de6149877903b22a0a408c1c701fe0332406c529064d1de614986691609105ea3284168cf30c347e6466983c226e2128c25112950dae1b584788af3296c74c8a668aef5634553454f837e4cea292c3d71f8908e635082388a2718f431d8cd489231af4334447790b2270a1bed00f23760f7c90b419f833e312a14fc29f1b8224c2048c21f1b36024450342c7822653141b24211aa4e4b32103d195230e0f847f641dd861e3d6a083c22300be026c28981070b020e2c1c181dd05020974a79852483bb017c0838383071615e42c0851305c6026c11282230ac2179c4af821104fe18c4994837d000260b423b85e72f82172493788b10a9e040410388eb03b9041e04d8001058e041c14095390cfe19cc33c85db10c60d2c26283131d5e21ba120c2d92b7d041e112805f01364db42bb81a1058e144c111912d0cf209042f49329098a0a0c2f485b90ac24a442488f09020d090604d912d0aee0b1c1a58e7f048115de33f912c858f089402f809b26da144c111856100020d043189539256a570433f85770cf2068400b80190ef2176c431880d06da10849b690b30a4a55342258ba9058d20360538f5b192e115a3bcc09b0c62017ca9c82230a2657049ac822526da19fc0d086790aee10842b0800103461a6caf48f0922fd1ca628188908d371a6c4334685855a334a316c5032a0a14e2313d16d303d0026b478009021d1696a9c97e50c5a189c2a642c78b4a0b1a33ed1eb1e62421ca06922883bb07a4c1881dd05262c02103ca6715c207646468c4b187235b410345958142019cadf429981de5f7204ac0950531035e21980d6814f165405346778aba4c52279c69509e519be15e88828cb300546b7462989c2276a30dc1bf12e107ce362859c803b07cc00e45bd888a263206fc12f01bd045602481148b3f215443d4583857e3bca2a7c44f135d14968b3917e89eb161c2c48730892349ccb9f95e516d6162c45e8b2d08722ca21b0c3f506c111ae03f8394858f2dfc5d382c7173d105605c965487eb0c446b34245837e071c1224395807e25521b2c0ed083d0cc624781a0865702dc02742c78b160b1a190c25504a603e499942158da6120c10a42cd9872320463d82cd18550bde6368c43055630c2174c32b1766245462541cf8d424ff20cfc1e114b5041e3a0918e8137000402f8225020e026c0f281cf07060e2c41c9749116249bc0cf804d2eba21641a08064839f041c04d805f0a260bd40e7827188a241c20e7c1070136079411293a900be1584aca81a10eee3c847f981990922070c20a81cf05064c3c13c9147129e17bc69a8b1716de1af4b2c882510461e7c40796c3125232e4bc241cf84f60ff204dc1070446000402f85130136073c1c1838b0b0209c430986d52f82132c17d844d03760054810832105020ba41a2862085d31b5426581b7054a1aac27a89c084e3017c11181070136073c1c5858104e20ba422c82f70506451c83e8f8e863f2a2451d8a7f0552291a17bc27104c6017c11181cf071609ec4978f8e85d3131c26281b70d3e0a947e5917e84e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140c19c954100e2381473286c510c9302e02c95112995266675c89991f452e761bc91fc87230e4410849b58c0e26d25cac2612baa04449da8de494231d2c4414a0b83e254fa4f4c3391e5926160cb86888d671a8435486af141507a635397e6839307a435381bd0392065c26541c9839239244c280492d9a55920f4ce7f032e072472489850d660f74b778e3d039237cc4c28e7f032e392435682c30d4e07a2359ce491be61ab416186a71c8607a62878047013a08940fd868313d21cec1b9878f05d60c7c5b981e927a6230a0e4c6a7037a07242658627832e0e344d341c98c4e284400081c903961acc024845b08ae0d04032841f01e62e54b664a11837a1a9c2668a111cee189c0e486b300920004939841b1a5210740798315172b02cc0184a118d4e06f42668e77167a189e02482810222284419486131c163a143138df2942302e495f4a039d56199c7534985930a14546459844930b3924a6b8e7707ae098402484af298a3a6a003c0071c4d2476962807f29c51f5680283e123e118ae7058df31d0a5c846cb460b9422280a0b5c16b266516264c2891c8b0f18ac22c42518d4209d412843bd877a161c2c482a915f9162657885878b0e0ef40e8858905024ce43ea827b19320aa45ca8cc90892182a2c3c58904f6161c66c4b95820e16241409339197a29e45ca8cd7088e0f2c66c4b958b1209ec64c811f057e0a0499c83bd19c62e741168cd5088200ac0618bde96e3017c5a6c107276d215e6058ce88e3f0af438f47d58d8a33621dec3bd14811c7e32284a310ad1b7e36682bb0bee52e443643bd96f6077c2c4828126720ef42e48b7b0b122aac220956f0bee09ec64c43bd96f633646718b9d0b120a0499c86df172e1c7c36681df05762dc447288e7042a2e5425182dd0a6614b42988b8515565ae42208ec5270e1dec5c983bd0896185491346df8dbe4ce238fc58d16991b7e5208439079516266218b5b055230c22c3cc99023e340499c85f716f632f415e8993132e338c5ce86c50dbe340c1168cf711f611042e985cd123e00ac38986450946053c15e871f0faa1fbc53594810b16161c2c48079280d340e64c8d0126721b1408f8b7b218e335a36fcd0126722a0408386df19d134061408c4299cf02744a84ce399c65b3c5bd4ce3855e5f8a670d36f0e761bf439992b7007e151403f8359274e02bc22e8e44801b0034033974e999f14547294cb58a421ca23e5ce252aa638a4a6587cb2a65327e8ee88da895b140ca90833309592bfe281833300b2283a37dc07d25061bec40094db015e0ab4c004af38a8e15148814a0b8d721f6c9fb81a293db5e6471449e1a7ee17a40d185b91ba126369c993269197106c345c00110ee3c82336c0cd273d11b602f83bb8776041c65a43bb8cda0eec28a8c8a87771a2c336851500024ed450581a120961ddc79097e1256a089c00b80192a3e3cf4465846d2fe20eec10d88830c62115a1ddcc9f034219ec113898d0cea3c848258a0b276a0eecb5887db08ad0eee2108f3d04161724227841f1c2a17a42f783bb03c6278465c956f19f1278674c8afd193a2bcc67e43bb87763a643348d03096a58dc99643bb8ef232e4ab78d011a1a33041dd8d1288db19b43458c9f034219ec50582270a2a4ad400b898d00021ddcbf0951f1196412c00c8f3d0416005433a8f21276a196c1a5886f064e13e4c21853f043611b4667498d8b7616d4a3f96b0919714541d888492d6216eca3f468b8cda4db402680b909261a2ca3f839910a3548c113468b84be5612336d79f0d164dcc26f804d0cda089c42892751d8651fa428c68b10a25994344979f0cda089ca8f83b1009a082c97780ed02264ed4140825b119651fc236d39908da278422089bc90a31a2447a926b10a1232e9da8101023203b4089825b28fe232c3bc8cb92c6e26f40a087110e264c343e8877f131a0a4cb068d00937b28bc5828acb28f62cea465ce992c622bfc57e468b8cda4bbc43c868b044e3c84b3287770d12547c1d888cb137a184c43c92ef276a115c20f96e904c621324dec6131e425e7c9da8ce1170e10744de48cb8c265e7c9da88cb06823384b7482632b0d1a2eb32866d0eee1a24bcf82272a3e0ec464f8f2110f24bbc9da89ed0d16232c1a0932f19c34cfc89149edadd2098c4a786d1265e4e2c48b844f00324afa345c9ed0cb61a2a4f6c87b0d23219c284922e8cdb1a24bcf887925de599417193b50cb6065c64593db255e13ec26f92f119c20d041d6866d08ae0f34309868b9c261a2c717803903f61ce440c971f1ce247c2345d08d07c23f0a336c42106520274000817307e6113c43b841f2dd20f4c13180e1129e1a2c336908920f6422c76f89ed20ee414429682d70a8a532c0f895448cdb19b47998f231d963bdc79b8f350a5a010c552466d807219b496a468b94d231d46418c8918d22b8c0ec86908cdb1d743c986c519c648c480991ed229e19b470792dd0d15338e01c852d299647c48f791e3154a44f2670c689032e21e49778001276a4cbc670927310ee106cb74826315f1338643c932f2f3e4bbc64584df25e21a2495781970002196c670887708365ba479782632296488c9139085244a47e401c894f0b5a1514588852d135133861e69122999f60348429225274e3e7a414c0db10521de2149c293059d32e66b98d15153e) (ReplayFast.packedGroup 6 0x39641d884dd09c20f523c8c5032a1d07a60ae804d009600cc70581ed1052214404d879129e21a9c0f48da91b1e372c7008ded1c0637fc43d8df91bce0b5c03f85450b5a4ba20f4c6a729e2057402580331c16227c4a981e91b4a3724737915300ae0b5c03f888e92a705740258e0b1b8e3a9c6d18e371cda219c02b8f4e8d4f057435381bd0702132a0f4c50d29e2057402580191c16254c0f48dc51b4238d4751805701c60e0438c8e6a92a753c42d385ad07a6120471941e99c1614840ae8033135207a41c08e5e913f057402680331c16378480b8de31b9e14842d689a91baa0e0473f479182ba026c0268033002e382c0f682c30f2237846ee8dcb202e378c4a9852103fa0b642d587330e62393429f821f1b991e460ae804b10a229141c08df31b7639cc07282d90f22227c1f08e6e913f382c03f889e948b07a44144a038c562eaa428c15d0c564edc00b82c305ea137c10f804b044d20a64288019140620a4210815d0c560bd407484e11b2e48147428e7306664cdc2028e5890a3057402582c3013621440ae837300960e646dd8df31d1a338472f4a03905218ac75448298c5639dc92f8b3c8f2305748728d9c8c5737cc6cb862b0652382c742852114061e440e4954f0c5a58dc0fb85030e761bcc399928700ae39947138e2b00e2030c70580570c5603e43c881c9013a0ca46eb88290aa620bc3824a038f220724aa783291c160b1474294cf2e151e463c88dba92cf142473247919b2e041c705832902ba3a347428df309fa14849618e650e521e441a08e770c3204ec74a82611bad1e466cb81071d1a37cc9b787330f26382c1948e852586184c315834b1cb2259ca65462b820e057435381bd099a0d042658d810652382c15c8791013a072411092ad09f6365c02b95191d0a37cc7468e590c56386c6eb8979303e399416a81d90186151c09a87331db650b23c8c3291c160b0c11395231b2e3a146f98e8d0c5636ec72f852109fa18b473283791c1601a46dd8df303ee3a147468e5f0e6614842818545174e4a1ca3a9683274d15de2148d6a83ab0754b5f85768dff0e04697461f8bee187a373c50128a1057602f8e851c921b9c0ae809d0586089ca918a45058a280c37f826105051bfe2808d950672395cb8a87911bd2372c6f686ff1b6301fcc024d959b1e364c6c6897d1b29280e724954b1c16148430986311bde39da4bec17d174d05766dd81c902b91b9e373955d1c92382c6f9815d2a9607246e28db11b8e372411385210b5a082c4d495548dcf3924161809d0dce548c522897d1d4e38049ea8da292fb392404e8a4500823894724809d148a1354b8a873b0e6e25f437e8801140639ac19c8d949407382c03f8545184260149918a0310ca4ee2712cdff1bda37a47018d8f0672151446c4e1781c604225d2c42908822e92707c4052a99324e3668c929bfb54a40558079045d37de227834a9b6f03341d74d6f9ade40a26cdc33b0aa51eae3d5877c902f0afc2fb959e8ec3199c28285ad050e151cae28a7b0ec21ffc40b92830ada175c53e852d00221bd26c4c3791b1135c62028d9a8e93206c3a48d709b6704e409a92da9b5711a41794d9ba346009cbe14d898a8a01fc9919421300935e620284589ae30a1c0438a7c9adf46640be8fb89ad305f47dc86671f752c4e5898f7e919f1b2c4674d679f1205f48b24d65a40248cc1bc8fa694f74aac3ae85ad14f5357e1c090009317262c7e180371dbd35668f987549a87052499942318b1a08c22a6c4f90f2a15343434d39a3da19641b98d3926da404cbf8922924464a4c00c984107b6486a69cc65906e648c469c901323da48a49b994851e020d0490d83d9244534e632c837307c20f9c8f692292446486c1a08f0105e934be78092b5002e00646af48598a122162695c093019a0db232cc6591a0747f41ba91bf245242248fe837329f2012c9188d2b24461ea495783290682340c80981970d01340e79991ed00b200e40f582d70fb21ccc3c982212216021c36c8d0307e64b7486a4d2ba45253e4918837304220f9c8094c4f89165ba24dbc0e30b5a26da5cecfb525220952505d7fb189d1de60ca840912d11a06b4780ba8cb32e747d14629803e196227bc4ef0c5104560e4811482d700040b543f585b2282a011c02307e913a627b84e88cdf1b4c34046698b022dc2128c6af04a1059e0b38e1681f31de42588668812b03e404a4291852219ba694d2e52611347621090aa8e9b5f14694402d805a1d3268dc37b27cd34661bd93ce91ff000447f465980461962314c4f70c51186e225861a87eb00541fa49b58a1a346a49bc4ff126d13a627489b491c323841844d0f891a5c62340c64b0d01342e24288848fd303140a8835113c61c6c3d787d107461a5c3f44a178d8a1afc69f41d583a2074c0ea8a22930f422450b907687ab10141ea45298da6112c4c344198836106429483229a130be402f4d0381c2039499b921a931700e40218eca8d9f262c69c86cf19dd340668090890a0241a2680c5030a1e46fa671cce30d9a1b0c6ac4ce399f61afc67f40b181623c4266cc45d2f39335e1998c9899930dcc95f4c9980b200e450781fb1082503425681d90e661b14a9e97a490cb00e40fe87350ff2140c29083392a822194645c4411cc921962908057007207f4399928704121cd43fc873b0de6)) (q (ReplayFast.packedGroup 6 0x330e2538cc31be9356674380e91b3237d41948341065f54846ed8e5a860b0c141974d07865a3a1a182d2cb06090d6e1128dbd1d2e08946838e81020e4edc6fa97b90e66088c6978e4b256e1e4c1ee8e1d1cf239d41ad8e611ae2396c1838d989a5f0f8c7254d0786e636f46fa97b90e664adc1aa8e61070e3a0232bc6572ded0cbe2838e20860f129c2528059065e0c1a681c37506a533262538cc386ae5eb43d3413f80da1dcc9ec813e997735644104c97820e086c11346118c224302642d19d22be4482103cfe91f7e081a5e6ce1107992eee32c922e9763420cb8a91b897573c3c074960a833308848178198950f077c8c54959a19601ca0a2c06d03b21f8c3f2871324f605140d9877291270bfc1a5485190a20d2234dc031078e25620eec581091a1b4c34d80011a1e176c54393f103ba394c26283410a55077634d8893091a1b4c2c094230002343c2ed8a870a9a08b49da828f098a132c11381bb2b220774bef8bcc91271604449469b9a1e1a6c3189550969f14249d281fa96631924a0f452ba84614ac2a644318862260a34dc48d1a1e1b4c54384c5000217a42dd86b30d360a0a058cf110162406c80b485583fa215255acc971eb50a560a782949023204455a4b2b929e2d646178c4115ae1b248274a8991e6107a543c57b091a145434446119ed20dec86b45298c221ae225dcf630976417a037c06f0a511536037854c8ef301bc3bc4a8580de4c72359c06f0d652916037923e8c1701bc305458980de162248ac06f122924160378904881301bc204455b80de156a41cc06f1071169603785a4801301bc004409180de02420e2c06f0389242e037890a940701bc5a74a0180de41e24e9c06f211d23d603788f4939f01bc9c549c180de40724b4c06f12d126fe0379334936301bc68349ad80de274a4cfc06f261d263e03791d8931301bc720436980de0da22acc06f0ab1260603789be92f301bc500495380de273a48dc06f133d24660378988922f01bc4c0449b80de126a437c06f10dd1f6e03787da921301bc48d490180de2462479c06f122d16d603785b4917f01bc480480580de201235cc06f0d71073603781cc884b23c421f8425166122e603789b0913f01bc5dd488f80de062c5c78191093521461a58e529053097c947479180de59dc484477383b24f8a190c32126b11dbe0ef858b018a2a244364765a81214cc4e046b7ac2652640a146ad8a0625e2353c5db0bc213e2321c173022218acc1385e7202d18ae0828ad88b8f5ffc45545a980de46a2162c27b17950b0eb508bb285730f8c1f29016853f010c3b94235865222e2114d8652455083e57282af154508360ec938328e507a616085c6800f148400341c99a06428205bc001044202dc14f41c3867248ba0ded427068d01be0378df282bb01fc2a292e880df06f4037815d0c56225c28a82c31ca65f846d0954f1b160dcc28181fb0e761bf40e18d912a4636520e1c15d0c56225c6c6807d300a364a0dec06f02ba14543158e532fc23a14a90873b0de60bec00b8e0b00ae225c16181bd1cfe0e2c6eb8d9b1cee18c4113821f09de4fdc2f18bc31d5102a601c833b2e1501be74a8e851b2e070c6f9879103d200e40e4820d066602a40378e0b0a4207ec39987390e6a20643fc8535041e05746eb8e591ce614f42028a02841f18ac0ae8e0b03da0b642d5971f0e62158cbad8e8c83975f2427094c680df0ccc0e480391c16015c29087912a421ccc39d8735250e4adc37986fd0ff2389c71583e10a6a072c037858d046a5ae41078228846b2a1c1408a5a845310843bf877b0f924c349e38dfd1b6a36fc2028a0314c5083e3158cc902b9072e2c6815d00da072c43681df004a4e1c3c1870927ea0d5c73f8e731cbe3c0417e41cb96120a0456a40a9838608341998df31c16015c3c881e90a66185c0549521295a1ccc9438e2b0c56057435b81cb160e1dbc3008b3b0f061ed49e68b2b257e1a9c1d840a98c2e070c10685331be6072421080391c161e440f4806d03f61ccc9438e27023e02a454281d7a88e22fa054ce0b007207ec39992871c56389c3ae873d0c2e015c2908139057216b407195c503ae0b5c00880a9045208ac11a40a983f61cec37e95550c56057408292bf06e602a20ebce0b03da1cc436c8bb10b1e083c3218157018e35ec0eb42b98272382c01c81fb0e664a1c7138e2b0c2a185c02b85212c261da43b287670eae1dec16789ad0572173470581ed0e62163c11780c702061b6215cce0b03da0b0c11582b90e62083c66142b9857216a42d587ef1b0653c46be420d9be6072421080391c16015c3c882c503f62104b858e650e661cd430992870ff20a0c7138e2b1c0a026c10686ad2c261da43ab8c848d5b04041198262846b382c6c08290841b047c0ec862b1c1607b416182df028232ec4c78711261a1d9499395bb041a08d20e4ce0b0a4239dc19d86ac8387382c2908df30386365c0e48e770d5b186447941c98c5605740e487a91bbe10847058057013a37cc3c882c52a4221044688e650e66184c30b81d9250e0a0c7138e2b01860f56417870501b5070e6f9879103d2070c73b833b1b2d070e315815d05f2382c29081ed0f520f547528d9f1cd2548419982d70a8a1ccc0e187310b563a6a1eac62b02ba0e1495f41c38d5a070c0ae862b0f5211f435b81cb05f6) (q (ReplayFast.packedGroup 6 0x4afc00a8325080a40341a093db01d20bd426e92bf002a0c9420290830cce005c26f84fb0ac23e740be829f050a507a476c7cd06b5239e9e5841125c1239615f82bb057a325243acf551fee0dec80a485d872e4bf426d483b8a122e9a3ddcb2f0882358216dc42905b50106020803b008e3aca3d0c7a10f762aa2414d22b102f199c91647f5824258923d1c6750cf61ae23cbc12103b201b455844db96f62aac3fa84db1d8a2e4a26dcb7b0fea2aac26d8b85156e290226dc7f51482136c5cb8b7b1556111c1e58b9889b72decac687f50d920b3c3c0880f0f061ed45209771172203141f988e511ce2e6440b858b2eea4ebcac094b1150e1514296853105fe532c03f961b0f2e4a8c5b687a309b6575c336481794822e64366887d17211fd65cd828116b51fce2b387ef8ac651523f6c111009d1eee0828ad68f4304145ac479b820e089a39fd36d009a16ec414825f092644ea395ca91150e33c2371d7f70b72586236fc6c9150d1a4e600939715190c8e9e49652846f0c8cb4b812f046d194e01c971c89e302d402744aba30641647be8ce122ed11ee37b94fa878b194c23d83c510b909d6b74887484af09fc2f4424d8bba116a0fac40b137d04a6210926c81a307d406886750d3e1b8c36f85e108ca4a7c25593b5025202e41824129813a0dcc4a78af92c6e13c2068c6df0bc207d4232929f0956568c9da80d10d0e068435d809d01722be427840d18dbe178428a81f508ca16ec129827504ae04a4013929f0956568c26f93b50cf61ae40688969283d0346010802701a20eac68e924906f907d6a14824d043207d2126c4650dbe1784141824d0a2a137c2dd933709564ed422b92732852088410c872b04161a4c249937507351cae1b9836f12b91c9e7448f5e83eb07d423286df189e4ed4a14851504420e7410592eb0d274e643958a8119f233ec4cb8bf113261cfa0fac4650dbe17841418273049a50a410581630c9a14549da81f525223854210845b061a0c5401896990e4e3a4447a89730d262ce44a4872b150233e467d8bf10e7f33f438391488e573a646038a9728f63542393d4290dbe1454110804e8dc7506cad181a08dbf1194ae044f18dbe13c462146df9d32299c9cb8bbe8d631ac447644658c62177c1dd93b5069a1ba423241e981ca2732030c06103d11a7603088168cf301846d941af80c206ba336c0610dbd1976030865c85230184148455180c24b6a283c0612855136603084d88a030184c1944ed80c252fa264c061285912be03087ee894f018439541b580c206d2252c0610dc5128e03087268943018434e446780c220ea1c3c0610fe90d6e03087f286ab01843f643078bb61784424430593de255c633423792d25432030c3051cb601841838e4b046e0d6c025832f86824fb2030cd9900c20d6c73c8df51d0e18c419c83551bb20f7c73a85b92e2a0dcc7408d712a6e39841978e8e86ab08dc1ad84af1d010c1e73c806180c20f94183406180c20c1e740823706b653e47254061860e01846ec4115800203cc02480312a620454b7796cd0992223c350964c822b0794b664061846e0124030811503225b32030c237000203cc0248305011200c40308e5a822b08dc1ad8355037e098408a4355846e0d6c2dc933d000201240e695270e950cbe40d87a11a050c1e1eb8e74860b366474383051c960c1c6ac879a860b0c141ad85151ca608da182c329046e012c1ad85151b3227b4a7a929324b61e5c74783731a5e398211bcdbd065e08dc747837b1bea3a1c2539714846f0c1411b8e74860b3a041c38e86846f0c14740835b1bb208dc718832f0946129407585b307861eec39e8e8708ce37d2182ce81065e0c141f28e78860b14047478e87060a396c1ad83551cea36f4197837b0a0e16e417184a50942383c20280fb2a6a0d0c730839709da351c194832d897a12fc4a943059b7a0cbc020832d0609140674383551cea3a041c3c32f0a020d6c6de83871cc213b4253c3391b310e1e1c385512b8e009cc20435587be0cbe6de832f0652392c1aa8e81299a0e046618e8e86ab0d6c725851530720cba0cdc48502ca07940cd43538e7e53ea197c3531b7a392c3368e81065e0dcc1c08e6106aa1e9c39e838b1ad50cbe1ad85151bb2129c949832f2fc2006400d8e791b3204ec1ed8e750b721bfcaa68679155a28a2336c35b0a2a376425384a1034219b4949832f2fc2006400d8e791b3204ec1ed8e750b721bfc79e954d2fe619e4594466d86b6145425384a3094a128469883810912123c17789f91aba358cbdb866d296e19e26b5cd6b1d1d0cbe1ad8d992fe237d41978e8686a7392c6cc8e871d020d6c9b68373009a1454acb82fd1d1e39841a987a71ab31cf4a908df49a5f1e8c1a949ed894e1294bd1435b86b63a5c6de8e811a5e39d44f68e4b07d25bbc6ec49ed9d2e0d6c6de8e8100960e3495f8df51d0e27b46ac8dd893db129c1f38e79068236644f68e5a9ab30d6c6de8e811d2e34bcb778e749a5f0f741f08e4b0c4e3762683d7cb0f3533262a28b4e86b70d6c74041cb8682072a1adce9706b63a3c6ac8e751a5e39e46fa8d7b1c960dec1f48dd901e6332473091a3080a396c68397149af7356473a86ff19923982697cd2f1ab239d437f8cc3998639826acc3dd1c96330c7308e811ab20f6473c4d6ba6de37d26acc3811ab1) (ReplayFast.packedGroup 6 0x20ee9fb941e8feb548c1cd44ff85aa13fc7284797a466480484686091f4d195645381108c130de441d460788521fd2219c4330f2d04be097935089ef181c27b40f781ee1822329c65513050dae366836a88db11b40684625808e194a204c5150c49071e0e384088047008401144e989c213a2305c60b148901be228806e91670de46704009a63e00223f0c2d5181505a60b489068cbb166c32e41c5838a22e2204c1b908111836c2c91d68c13104c4e497688be71d549934597916a1904404809d27c910c62b590f52e610b260889010841b5ccc30686090b3d081603691e5036608320afd435055e51040af41e3952e2c9c57e82c905562bc4561820503c62c8459188b3116e4c943838a26859308145138afd27222c82102ca97164e090c26d8afd286a1e0c39182af05922c7c218820507c24092164ca97164e090c26d8ad915fa50d43bd930d055e289c59186bf0b2e2bc431e82a714ee1f84164459796462aaca6f424395fa289c56c8b231586163415d892d161a2a5c59386bf04862bc431e82ab0be61d4c3bd820b06aa1e6c04e827b0b2e2ba4bb88aac84872b0c59182430f36082ca3d424396462b0c2c682212916020431b824315d219b41408b24925b2c8c5138afd10da1e044078ac32eae2aa459241a5a92606944964aad8bfe2c72555c20b264e2b0a54bcafd16462a5c9da84db19261e0c3848a27155602749fa8ac29557289c5b88afd1646089c105947b15852aa61408ad8952f2bf441e8b2094831744464495392a64012485c1a11215285628a8ba294134c0c4fcc1e5091e4cc24f6d7ed283d26de1de9168934b1134a54499f807235fa4cac79f2e0d26266248c512e0e2d5a4c1c21b054125a601a803f1dbd255e0008db6808301046e18edd006a3d72492c1df1191245e26d81110c563fa2485d0b309b51e463c883d2917f58cc45f48e98c421cc20aec2d702b9051622281452be9232636197e9203d20461d68db701e23f920e0cfcd075e16e42dd81c08ef30d7c7e64761867624920aec03509fa0572397c173174d146e28d851d0a0d014e02980550991129e2538757045d1c363188a088d57245c22b46a98bce5e3480b469b8e0e5272319c17d300a003cba746299c9a5d1a310c5f10c72172c35e83552b4d170622688c88b2f2bf45918a27305e2c6a272c0471349011602280432bb5081657e8b27040a2c7a218cafd164e069c58f43c794b631345d9957d18950dae36486c31ae90c26218881113050b9e2848dd2807b00f43868109013e56fa0cec0f104b6521a0b6c6330dad00c602592930061039679b91f1211a326491840bbadd23e3a018c0bb0062012ca7584df09c24bc40728221268645fc761916681cb00c4a7584df25e253d405d80e52dd208840ce901122fe48a491691090ec24532072cf8f017700c49ed804b12924a4c956944d255e13ec26f84e525e20b9c24b82210d0212742258451097e2f3405d955b121624cc0448db704e6267c4a790eb033a0c245dd80e516ca320c63a8a6919ca1fa2072c52d13163e6c0fd87330e7603940b685cd07c226a48fb430998c631846348c651862162c362871e85cf065c01892ad09be4bc427d92af289a012c94993db1292262c11083bb092a282c7cd81eb03f61ccc39d873d01ca31ac0b683e12436384c8fb91e715e6173416b851f0e5d05b6809900d1fbe401428f88e881cb405c79b91f1243e016416c80e507c2004c9008087221d00c6018816d255a139426f84dd255e5134025929327b62524173830904420dac05e848b090a065c04e8421078e37dc1e885c0878f12142458221038e0dac65480bd032e027421086d7078e165c6db80fd0b83098c0ce88630af227bc46792b2878f0eb435c89c1080e5ea21b5d4df038e122c24284211caa1aa420f8457017a184c310809d050215e443188cf1ad90c26025803105ce02240b68197255a137c27d929327b60ca44a4836d0dfe0e7c4c58f9b03f61ccc3c982f785ee0dac3ea83e1061243621b5d21b23ce38a479642f7a0263b2c714900485cf0b9c018816d032e012c94992af032a0884a6f896904e61de42458485289a4f6c194894905ed09ce131898904e6096217bc98b1f361a2c22b86130c42384c17b87d52c0a2eea173c031255e05b43bc896900960884a6f848b090a06540cb92ad09ca137c94993db06522524210808f06da04b43a583b3150a115c2c282630c261884709898b10c615e46b687d51f365814abf419da30645448869015246626dc8ff416d80624ab427292af00964a4c9ed82210d02543405d828f2ab605b404494df1342242c44f861b05ce499c22881170c6e04cc1398263129e0d147f49577161e2dba018c04b00621a04018937309c22524aca80b3033a4cf41f9922b1e6248a48f590872cde222a0cec1652b6e0dac354869f0d5652344ab97d0806300049ed804b033a00c4a8680bb2ab605b450a89950112170499b889f0896079a018c949033a00040259433016625acbfd895708ae0f1c3148030833b012c4a4808f051e25acbfd925b09be067435595b70d36115c4abc6130cf91a6e00086290d35254e199901292930d049db8953129248741a080e892a70d042028c3892930d0417a84dd257e0054192840501d25fc490f834101d20bd426e92bf002a0c94202917b068203a4a4282f509ba)))) (q (q (ReplayFast.packedGroup 6 0x548c14280af237e088c8e090691f124dbc39b88010ae2166c2cc91650e721dd439992870566180413c453584464704834804321f208847c4936f0e721dd415a9164815f010c87c822b235a400411191c120d208847c4936f0e761bf402091650cb6199c8e191bd1b5646e412980af001614d47fb83db00ea46ea29ac223238241a402190f904423e249b78733250e46fc938826506ff257c8604253808643e48b282232382199c8e1865b044205cc6b38ff704be4272115c223238241a402190f904423e249b78733256e01042a2807f0c120d645a792d72379088e021822321f1010e021805f2381010e0218f12842716b4a728a7b25a9010e83480390426151c28491650086096c13081fb2266470c53d87328087084c1158f89005a012483480390086142412991c3237e548439992872182389c1329271226635fc93f91b884a7084c1158f8922ca00b483480390086151c3c387330e6e4aac4008217264601dc1b993c0845741a401c80430a12388a109d1651fee46fc72390690a12151c78995210e6e200439a87f90e761bcc02187332556085c0058d9b04264304115852100223934129859b250e389c2fd8f45235a020c06394db1f121ce43ba8535053e0acc71f8c930f560dfa29ace470cc215ac8de86790712078a129c56d0c4214d2021caa9111a3e247508ff70086470c554828507c246e494f827b29dd010e554828520d21424ad185bb237e3fdc021825d04a6430413281fb0e664a1c7138f12955344cc1439164953b04d4789488d8416223253ad1a5237e3c3cb02489991324e3a35bc1db023e29d435b49158bc619ec33a891493df4eac80f4989a462486c1f090128fab1f548f34309adc20c248e183e71fed26167ea90cf07c243624c1cc0f146524ee91290851f3e22cc8fc49239f2a47bc1bc91e2920b0ef447c48598852110454e46018186180454389830ef51d86570810516c51c3601c8c9e8d1b452c8839217244a45f442c90848cd3220c22b450b8b16142a2f2c58b260e4eba022c0451f8116f686480728b6b48444824587a77e4c4c59b45118b1a142e36285a288d7034c09e42f983c2142c59685bc84fb102c2c341278d1a1a5c2d1405f820e017a04dd0591e0642d46d7918080bf026c02f94cd112e0be409386692fc2575413e83730a220a0459e89cb212a3ebc23592088a23026c02f94cd2fc2225c17c8561116242cc66844c7a1b242349188daf1e6d0e0e30c876083e307ac0f8905086130ae4b704279a37e43047158f12824f026c0838d0900be225ca6681a116e2017c1c1809b020e533444b85811a12144413c828104ba53cc1118869024e1a842da84c70372106c8598309127516d644b8421216645fc18f86b516ee2dd44618b5116022d2a093c09b16e21444083805f0b02533413c825d044621a414085c9098a108438685b50b0a45fc35a812716ed09e66f297c1098e13142f2828303721a8413c47d7a76a0442373c5210dcd1aa632d86a8883b312c3eb8c47083a31323ebcc4b0cb61f5c453848f0bce2356bc6922c8faf2b5432d9577022215a422886a88ad310a4807441d8cb6112cbb88c45018a162cba48ad52aee0444808900f090211044a7828b0c0a56f41db81b9131210743eb82ff2c410c1616e846501350b7623282dd05021a242328985276a124ca428305124625b423792fc85bb0b74232900712d90b7616e848b092611943688281276a59941dd8421240a27bc6658f0f07f60b941f089d323710b762328688800f030c366858d03be21b49c3947b150e50f416e877f0ef615a40368767261a08c429080070a7251843fb829111a910be217834a952f3c0c8c0833b22f901d612e8de480a7154c09d805300e929de7ba8fe722a129161868574944f05440af49c9a6de548491744678e16119a3fac1dd091a52942c087f5044d260e9868ce7045d25ee67782af171925362c586cb28dd24b624084c489ef0bbc27b96fa920f18f44bd48f783ca1134ade48bfa1165c548e048b99ffe4b8cb858fd6911f22fc3c8484d805a5fea395d7e1276e19ba2aac82128a608ba0bfc17f036621ca22acb810d2a181a217c031068d089640f84ae832f25341794191980a51ec678418b83ae076464d8cf11e3e33ba094c619148500b6094828103220124522802d298a044c7da80bd20e6065c04e92210aaa10bc47b86cd150d04a6a93812900020124a62888f005a41cc1a5818a825300b48398197044a0a0c0949220844b00b400082252a4e223c1a54225a0e6062e59e8197244100b60c5819703220124112845708aa0a0c26586a100591156a93810b08aa10540184455844a062c000888f068e1162112c6310092065c05c803105021caa0c5c001032e06440598877109a3a840c58225089a1154447841f0d42132a112c84d08b6213405c88b88317213402494c51d523a8405c9147080a21345ca8225130a00c4080844d1e1e062c577484d80923b0c227844b017200c4426810b0002244c18a83469173065c3098031172a000402480b30cfa223c395d4c528b5062e5ca80b90062065c0c5872b05023a42395c0f328b5062e00088770316042c078845483172e541b9803100be4c6c000809d0322062c0cb8913130a073424d80bd1e1e2e54080845b09961aec3958cef150e2a3a395c0e50ba21caa45bd56904c5) (ReplayFast.packedGroup 6 0x13407985b92b665b32115d36d06e6013428a82fd0e7e53e410984fd1e063bdc75c8f231dbe00fc5d388b3055a12046bf94c31e59084eacb922f0426088e8c086672461084e9b68373009a145417e873f29f246048fe8fa3229e4224284803f174e22cc15684811afe530c90d4191a2fa199c9134183800a05dc0268341042608ac28a936d29f20bf41b9819123fa3e8c79991ed00b24224284818283230014115936d06e6013428a82fd0e7e53e40bb819104260d0427e82231e3a478c7ca913d006a41dc5d38173055a5b346bf91e6844700140bb8213009a08ac28a82fd29f2196c194851f04463ae47918edf0c5a00fc11d4223800a05dc109804d0456145417e81910cce0ca4080822320f613f464c423b9352184c2d385e2844700140bb82130a8a147c16a84fd04561cfc32d832903e20984111422b800a05dc10981910cce48c427e834123e2565c03a832902023264846419184260d041948f03230245c427e82d50a3e06448c2905903d600e4a9096050e66172c3a784ac832313f4026851526da53e417e83731efa45dc0c89058844714542f385eb0c26169ca2a4213ab2e460c1a0959723de0b5479a922f1d160ca4109837326da00c4845923310ce07ac0fc8ec12c0a12b432f86630b96185439984f50a0d084e1a0959723de48bc194804d042647fc17e83810a2a00c484592331d821744b024213ab2e48bc10985032115084e1a0959723de3cd402682230062084a111c3412b2e47bc79a804d071a084e7d2908b032301640c1c719174e03849604177800a013444b97c9290a5d6c27d84df09c20dcc0c1817710520e341c0819124663e9484591ff03f22e9c3998173055a4aac3ae8f45221a088c0ce91512fda38b411d41919052199c8468fa724021e5c01f88b302e60ab42409343243e35fcb87915282ef00140c18113112e0134a4283732f92138427d84dd2eb606441c6838102ee084c1158f61211241ec16b8dd30a8a01fc1cf93230ffe200c95b881906b211749a190830b565c7c30983bf033a07c422d8edf09fe123c4ff803525d240d2115c0050226225c026818303225d6ca42838d04260dcc1c081772f9213ec210810111161ccc39b875d0f7220042b984d70a8215142a18a431cba47f430986170c2a12bc1c3819d0f821f4c8a0845907da03ac1f98e2d29020f0a109c897009a5d6ca42838d06e60e040bb97c909c2137c27d8fa5211648bc8ff81f9174e1ccc0b987930eba3cd4109910d04460a1411581cb267a47bc1f994ca84574874716822a8427152c109822b833a4542111d68f043d0646026975b24560134bad8223112e1a2484388971f4248b4a42837325a24e9c2a384d7148648a429981911521088e111822a84774d0c90e422b809a5d6c9154223a90a0e141b997c909f6421c4458737100238fc2b98545044244020c1c04d290a5d6c82c9183030645fc0c5c373071a0e047be8eb722ed060e82c8897009a3c0c8c095210e6e200439d86fd0e664adc01c975b2306461471c948506e65f2427084fb020245fc1c6838109563df48bb84810c123a7c03f979d258a4d0c0e9917b08be16ac0c189a90e36147432e417ba85e4a9a0bbd2331f4e480475b908c8227225c0898f0320b23fd485a9181152e00e4b854113809a0bec27d92bf112e04040bb817b050214f432a81131f6a23c4215842482f7040444b804d257e0bec27d817702f6062c7618b3d166a5d245bb810f28da1d320c5c04d03164afa0bdc101112e013495f82fb09f605dc0bd818b83ba2cf20bdc17b087a11042e890d9211a399479b417b887a110458c417786e6017c8689227210a488c9128667303e4b4439987370b364a1c400857309ae15147978a4323f2015c71386130a660e0450792d904ca047c344818a815f151c53d40759e6a32fc78140438276385a002c04321f200141b9822104464bf4800807501e2096c128809925d611bc4b9839f05e647048348f8926de1ccc3c991bf1e2638a48d285270d72430408885210e524ea4a8f816d0dd101d60028373008643e4110822325fa4bac6d591b92a460a14800906922ca34047fb8d6707c20f6c14f91c32376196c03a400584464704834804321f208847c4936f0e721dd439d86fd22ca391c05783972a460a14002866502ee3fdc6b3980500060ac4005800f002201e403d81df007a2a740da8e3a82ef010c87c91650446470400286672386196c11080af072e548c142839d008234048348da7237235fc899829b04be179c3098a750a4e2462002c04321f2088411180af072e548c8e090691f124dbc39b88010ae24e9c26b8543050a001429a8d671fee05dc0b997aa82ef088c8e091bf0b320a14834804321f208847c4936f0e721dd4399875d0082459468091332fda35fc11d82b3237219b4a6189b52385001611191c120d2010c87c82211f124e9c26b936f0e6e20042b8873b0dfa1ccc3ae8041237e3eb400280ab02e6359c0058ff702ee08fc899417784464704834804321f208847c4936f0e761bcc8df8f132f3614cc088825f1486470a057c223238241a402190f904423e249b7873710021cec37e87330f724a1c0209165237e08ac8d682f3200211740578fad000a02ac0bd817704a6002c03c91bd0ae24e9c6d5859b0b32135c2a191b90786160c1bf40af808643e4110822b235a)) (q (ReplayFast.packedGroup 6 0x2340fd8eb92c4e3da43ee971510ca3e54220837325d64bf40808f9f1ae23462046c0531d7200ec17196271f463d84b858f6880a702347aa800b1f4e01ac1f38f9e80173d847d18053017e3e947c4808d1eaa49740358f9f03fa1ccc39d83db256e1bcc9f697e11f3a3e8475c801906e60e0419d85531e7a3e5c0058cd8817f3e24a668fa080a7041c1948fa51ec23e8c281808d1eaa49740358f9f1b723df40fc873b0de63ae420e813b2d4e00340bc817500a502360358f9f1f1205dc02a804d020e00041948fa5017e14549b683731ec214240fc8737100215ccc0084d30a8a3dbc7cb80991f4618b43098261011a1f5c4f08740817f3e9c02a8f8902ee041c7d2850500d63e7c7b081f90e7220641ec8f9d0a7a096c7ba85ad126e3e8a035c0bf1f1201ac0bb834101b3000428a804d04c218c408886b30bce0b1c06c406b9ec23d5405f8eb91f4601ac02b8f68817f3d847d184251f4e0e2c0e58f9d0b560b642868f891eea03ac14f8f5502ee01540838f7d06823e940fc8a431d723e54399861700720164afd8aff095a1e4c6c28d7f2b7e07642cc94cb02ae0a2405f858283973e9c2868f89076e3e8c1c5829f1eaa05dc0e581071f2a3e940fc8eb90a3e1ccc39d8735007257ec21287930de61fe43e58aa51ee910967d38fa307163e2414f819d1ea90e2e19481771eaa1f643998f890a1a0f847ce81eb1f421bfca668f971f4a0b5c2a28999080a3da41e8852128163dd214fcfa71f120f847ce8fa1053e3e941c58b4c853f3e2492e81fd0e66140c0f58fa10dfe3e5c16b85451ed2148446885cd0e6101ae7c4925d03fa1cd43fc873710021ce43ba873b0de61ccc281851500be18c45d18fa51eea10940398841020a04e409a842b1f3a53cc7be865b053e01ac15b828728f61ab47b4442b8eba36e412f83f502ae02fc26444258a2a2e8c7ba805f1f4a140c92e832913324fb417a801906e6383c7ce85b31f420e047cb92c50a5e26a220eceb91f4607f44158d9a87870294a1f43bf8c7a23f21c7c2c1094d0e1e78c837fa3ea0ce48d5436586524d4c0bb89531d9507a68089229210e486485981e8823b02945ac411b85c605da009c11b023a004a1accceb193633bc0d88afa868b0f6c1ec901685f32c4c7f442b98d42101c4d6427984f23c6c76383e71e2d0ac681882b9302d0a6694c874684f30ae47674253800a422c82c908d121e410446c423f8f423fa211ecc492c9e30b211dc3451fd108ae0f1810509b5084e69b843b14fd062e98888e317e5060e30286e281e301b417c40d3800a05dc08380d281df0d0408796cd06ca115a069c04d0d120eec08780f301da060c11388792cca000407784e709be157440289c301a6106c939893a81df009c07880ef2676507a0c1c38f134d034e1dd868910f259940268341033a0a64087968f2d9a4cec076841f280a1aaa04dc1070306062c046918523063c0c194918120b200e4a9080d30e663fd43c98341033a45c4893809b12c20b5471485ad135218a2069c0d32301062e8c1918109fa3c0c194810120b2084c8be8341033a45c489382d50a3e548464c818b0e6616b472690f08317147c7818039230613f4a908c990e6617242d687930d1226a4714818b12ca45da109d05906523c0c8c19181007213f4109940f0882399485a42138a4242d2035c4fd00d62c420c1d1811e06416401c86130652034eb8590b480ab015432d8177020e01c4046817700aa184c1949229210e18b429090d2811b09842f34071905245fa02ac177000a060c02a9597244a013403891ff05fa1bfc28a921d07b248ca038d597211648948c1821300e2443404686271f4902362819597258e0234399923325561cfcad2915080e3084cacb908b0a0648948c180711f4a00fc046923326da1cfc1b99151174e0ab46bf823b2439023628192c70e6a1fe401f8e8b0652198c32f8619281e146c2674071871a02349664055800a05dc0c18213009a08ac313823d0a2a1cfc17e80551f2e3d847ba803904763e742d989a90a423da202ac21309fa08ac11e804d0a2a0bf4acb873f03e20ca402a907b2282272439987350ff208ec8fb82d90b6601c43a7853680e314848664055845600d4080821309fa189c11e85c9009a145417e936d06e608fc39f88930652094c828807101a6035402a40d380fe15142b7891d0ffe0ab43ae92b704be5e74841845d298501c601a8e9f0df21bb44e8807080ab414403f803526da0dcc06994fb0dee4adc02a979d08ba117ca61908281a74144332866126da0dcc0268173055a034c3d3876304be5b34841425f81d612a2069c5991be201fc2a284fd2f3a0d5c22e94b129861ecc84184a10a3a387a02ac0d31be201fc01a92b72f3a0d5c22e94b129861edc84184a300aa0fd2129c07f06e613f45d386a5055e22cc2588261083908fe7be905922ee4dbc5d3854500fe1cccaab86a5256e1afc06a963d2f3908f6acb80010cb6084c115834b0c4e064427e804d04be08fc17e83810dfe137c04b82790326126c1298667211a487c7d3803913921ccc3ae8ec3211a454cc038d7f047a443c14282650aea49d4186860a84f3565c026849d2e1e5a3c4f6425f832201340b996cd2e1e094c33382ad211a487c4cf915284a746141ec917a847f1e5c3338f7d22ee182482c422bab2e08ac03a423ba6da) (q (ReplayFast.packedGroup 6 0x5b7206fc5df01a249cc70485db04c2017c3748005210a5c54910837d2a6a5b72068c05f0116177c70480d1276a037c11b931301fe1ba41a68b3d2dba277a07fc0d1011609842ef8e09276a037c11b9313067a063c12e8ea90b7e10bc4bb80ff062a16ca19ec00500be619c9cc92211d5216fc1948472846f03449da808b04f638242ef809d00be192c24595b725ee16fc35d833c81bf034404585e1014e037c24581650789037e045827b01a24ed470485df013a037c754833d0dd21b3a06fc08b0bb617840688513019e4ed407c827b04c2382412e947f0bbe172402f830d13ae214421080df12d6616ca11852b076a107c35d834f076e08dc1b384b30fc61f7c40f87d1187e187c66294811a210d9e47280f91a2634346608ca31a2a2c145fc86450bee20bc2c684ae846f017c41e8237183235cc54f82558b1a180211bce9900be55bc61e869914e618045e940df8f46103c20384f108ed03460688e090716037a022c4e50c4a011206fc08b0bb61784130825d1c120884068955b00be08b41e980df0cea11b427c82370b261e8c9b2803300be382478a825506ce3c3c251c40b0dd10d9e002805f1e2a0d9c205837d07ca0f5c8064367a5e617241b390051d9632648094367a5e60f7c0fd921b1e5a1f748f3423780be3c5432d9313046e0d9a236c6d300be08b478a865b09ce21bc97883679e1e262c00282550946133a06fc08b0bb6556c02f80d1045a0f4c704826104a10346045805f0442034412e85df0bc209840f3866308da543470486750cf61e8c24b85510abe11a423883671202037c2078b3d06f9198e70485df0bb6178432d83072d2a198cb978b3d0dd25b744db4663800a262c78a8329085e0d3428d85bf0a7e095480184a3ad560dd41ef91f688db022c70485df04c20014808825107ca16fc910433d8dd20d341ac8b3d1d321a4a12ad151243a422c886904523050946c2b800481a3022c12e82a081170344150846d04424ccc04592612a1a05ac025803329be556c2dd825504a21934142865b00be128c13f86a3147a263c79e833d2de65dc40028f1525e607ec39c87750cc6332cb9182e50c560ad2331c0050f425aacb8a44a381a20a84236955b04a216ec12a92612a1a08840b5804b29be193448c86b90f461b4c02f84a3065223341869313069a0014c3385bf08e50a86326822105410346068955b2b1e38248a394d5069a197ea6a86e90c53231c11f40d188ca0a0c02f80d1228d185e23293f6899f5c548209002800300042674477800211da305c00124c913de00084f68bf7000435345eb800220420e0c0010381172e0008778878b00041e245b38002244a295c0010a5516c60008ab4860f000418345ab80022e3a2d3c0011a551536000854c8b4b00045084245800209121b0c00106c1160e0008a028aef00044f940cd80020332056c0010159073e00081ce8ae700047e6456f80023d6a2b6c0011ba1154600089808a97000443b45358002214a297c001109d146e0008d048a27000442441a38002068a286c0010f2904b6000812c89ff00043a544f9800213e21f5d80b0aee2d0a0f4d6df17f5066e42c898280370dcc28a94f30016006c2f385150bc6066c94980172ad2017ca0f419ba84a574c24e401ba6da48840f48f3102764042005c51525265f8401885a5002e002c00d849f093a1144ab4943913d9006e28a97e10036114400584bd2526005cab4803126da066c1b785e312921ddc1d78558803718c4949801b006225249b68f21099d09060f185150c62178c00585e70482574cab494f32526006c00b8031129210849b682e30b921ddc7908883099e4ea40f284bd06de60dc4bc83af0292161427f83eb1a96334c4838cf487d7076409083eb19aa336c66e868f035d0fae15e83eb1a82353406285f51a9e144c35e855087d70ee441887bd07d513fe54d8a99152629e454a86bd0e3d090628a863128725f84210936d05c6172426d849f093a112c0f1810503a20fc43e18717054e5fb47f486851a95002e005803126da242a005c9490cfa184c28a943929e64a4c01985a5006225249b682e30016421c0f48a7711d63cc480892190142038c0338240899f1454a7995690cd112c61bc800a895310bc9ed44a78cee400205fc2e3017d128e22d96d288bf0e4c9a0839c887317442fa84271b0d08fe088823e854f10a497a421388723a62064cced162a117cb118d3b019234f410993b51716017c1168d3302a204140e886d318ba5a94ab582a703ae1e0c666811f0e4624cc32694a5195a060413097e12e563494106898f1345084e1098b14819333b458a8c5d03b61b0c167877f0efa201c22f8d3b2c463b1441780c91a5a32b44f38ccc88df21349d4445f8502317216ed3b505ba116a10fd3f70bce4cec10f442ba8fe11b43444425843e009cb479704883b102c406438b88960d32137c11f0bf60d542d8826e85b321d41f4981c82bb07b40ae42c78ac623a214fd50726450a2633381c2839700b43b54179892622c20bad06707ba0fa48064157a11a0fa47e140bf80aa026a046ceb900a60b8cb138f610a1e02347328f68811b014c17180411ec2023402f8fa5017e3e9c0ff87330e761e3c75c805f1f4a014c7b0850f03d60b8c02082d31f46589c7b48e571b5a1484a9740bf9f46172402f8fa500a63d8428782e30082) (ReplayFast.packedGroup 6 0x4fcc3f2927b0186095e3b98ad4847f312c11f93d114b508fe36386c1129e08560a28c5080a70b940294145813e1b4402f828104fe21c44b688790c9a4cbc21081452bd214d47bd8e990599051604f805f12da19341828281042a18a4344848d06e621e49978421047e119c1c08145095508fe140809f00be1a2410a848d12da1934182862910f24cbc21081111cf60516b608e190d9615e474c814515a9085604f83050da2157c140809f00be21e49978305022225b432688ef042a271c1504215889a027c10a861303ba25240748bcd1c2507463668254813f18c404f414983ba0bd207fc62b09b5027e04f97b50c62027c02f86d10d0e1924325864d147a03fc2ee85df08ca09fc0f38909111e052429a865f1ca64fb40bfc0170b95052602f80910d621a3207fc6310a5e2464297805f013e17642ee86d10c9a05240bf80ff1ca6172a07fc50d061e03fa0bfc017004e4a4c1b093ec829319340bf85df08ca09fc0a4865e82ff177c23281108293027c29a89c71146488204fc09f0cfe17742ef84650cb605240888fe9230605fc70383e5000a4ab437f808d22ee15141bc93a720b105fe23285df013e04447f4917d08a20f120a4c09f0cea177c23281490fb62a5c11f4149813e19fc2ec85dd0bbe11942898111047e3fa40a4848d0906245c17a8586829311942ef8761086e0f12078c069227d027e04f85d90bba19f428985850bbe119430980f1154628745718ab915b6074c061814915c21b2cabf88952a3a4e14adc84fd1089052650e848d0906078c56f83bf26c2505a078c09f0bb2177433e85130bbe11940788b65168a2d740a48b63091a120c26d8b610f620d445aa9747041609fc19041498bbe119451c88d711a61a6c3398b5681e3027c2ef8465022217642ee867d0a261614357867f0b9204140e880f114d2298452482c10196052453384b50d961f8c3ef98312b721f243e087af0fa20b8c17f83ef07460edc1a796ab14be121c53287a508aa046420f8a6282932984246848314be5a443428a6481e30744082809f0bb2177433e85130bbe03c424684830d1e030c0a48c7118c20544052872113c505262ef85dd0bb219f4289848d020a120c347817f01860b0435786750b92052463282570ee6314c228827f0d26495c317425782a2074408287050e021f243e087af0fa212941f794b108aa04641db82ff083e318a0a4c7e9077e1c04381930d0e3a4c9c4f1820b0292053c1528c3682ff31d463487e9190503c62ef88630bba176433e85130bbe027c23285850b92184c0e881050cb6095c365949726f605fc1e6983101e202941d084d30f15095e0e88c73177e312c70c82570ef65c5a12bd30d0f5e1f143e893272962082c17f94df18260c846408e1508aa31ea04fc5d90bba19f428985df08ca196c2a7809f08762d8c6448c7314ce095c6258c2b023e14aa04fc5df0a9e119450e889b113a2b8c5708ab926e21c1c1e1809e8a9f17642ee867d0a26177c232848d0906153c5518a1d15c62b6c0f1867915bd1a3e5de8bb90fd22eda317cc29184a1fa4613454f885212342ec85dd0cfa144c2ef84650a9e18bc51c8b6516ba1dbc26d462f8852153c2ec85dd0cfa177c24184210d5e041415486930d4218bc531868f14b11a862ee85d90a261abc2ef8c6f0d1e30ca349c483091a19f435785d90bba177c2328c63077a1a3eb0c82750a362e74329462f877e1fa43808c7919061ebc31796188a9f120c24684210bba176433e85130bbe1194abb8c490a9e31145ab87e914b5153e33e86af0bb2177c23283bd19ea09d420d8b9d0a9d1a161a890088cfb19d448c467996d60efa33bca3920322962339ce99078711942ef843b1546545456943bf83a60f0a156c2ad077d19a605a8b9e8ccb00b4b2a46178c2e60ea15cc6af057115862b0890c899f137c267466380be5992322c05f25ed10ae02f842a86670ccc3e5459580721652312c05f261509ce0dc8272827f076409f45cb8ce62cc22d9c22113f507d60fa86b88b270ca45d5455f80be37ea295c76f2d1113c602f897289cb017c90e41af8d7a06ba267c4ef0b95119e3d48ccf0d1109b60cf8764846315ac5834053814a014c9ed8004824b55dc354409f95da230c56a809f04f62b9a04fcaa715aa053c0ea8a230b1a030c45688a9099e048c092823103c609b458286cb115e222443982810146027c3f286dd30d62c22136c5811446163406182c10da6343c24687f50bbe1a1c04e8b090c6e036c36285f708cd08c65538ad503aa288c2c680c30582029406d870124f64c34118932704da0a3425086c505022c22267ca2301861634160838f09921316105809d0967017c1134477800a0fec57b83dd13d111ce24d89aa88db253c5368a6314b62874bc68b16883b3b14637440f93ea5272203c3d1267a098a1e6c843035a22ba1e2c7611d3255da195c2ef06550e2eb2d944b09f10d9e0ba8004867b3a4c74c8d530ba2355218ac49d1a461252150c2f91ffe3b3443588c6846f037c2ef80d108ae01be06f85df01a21164194827b276a176c02f822d079a09742f08261054210bc11b830f0a2614340374237aa1a3824989841d2d8a1e8cc3383bd25cd03fe51e852a81bf037c9da950d0da6017c1168e0904ba177c2ed85e101a21334374834d098a06dc0dd8b35122a4cec2b789b72626))))) (q (q (q (ReplayFast.packedGroup 6 0x140404f983b02a208ec624960125c104960928061129e05ee2208ad4824b035c625806108422b5421487c7188d035e030843b15a901860a08b5701ae312c62680e714b6074c471817b06e6049462880e714b631340a08b5701ae312c44c834f03a61b2c25c87e70b160314adc805f126a24e42a28185013a0e649908487028a147c27e8c49129e4b245d985f10c7e01820bdc14116ae035c6258c4d01ce162c52d81d3018a1b2cadc82ff00a6310c052842f0119049632d80e714b631340a08b5701ae312c44c834f00a62b54abb811104761aa409283b72796312424c87252b16113c6234125828255dc08886a900a6296c62680e716ae035c62581d30d9612e406287e30f82162cadc82ff07da0b8c0928c47089e0d22092ca5b189a039c0a08b5701ae312c0e986cb097203143f187c90b1656e4181818a81af050406b813f18a20444092413f842a039c1cf805f045a0c8206bc05308a20504abb8111201d014e0298c511882296c62680e70b16031406b929710261c2412b40d7989a014c62886bf1882296c0a08b5703a6039c06280d7067605ea06bcc4d188214cc4a780e714b605040628ad52aee04fa029cc4102822d5c0738c4d028a253c29980532f2e312a029ca5b01ae31040a2894f01ce31343628533013a014c02f80c503ba12341cd834f0bc9035e62082cd00a6085462882cd0282296c0738ad52aee044421f80d7201e1aa42268c46842b050424695770591067e1c6808c80a731040a0805316ad061636588ae8283061452d8ad5189a039c0cf8c4b0d9610ec41f894d0fbe0d3c98687af2962085411e957118a208fc0a0894e847f067c6258a5b15aa3134073843b042a3104365883f0fbe1ebca5882ff030a311c22792812fee152c790853d069108f656a819f189610ec10a8c4101ce296c62686cb107e1f7c3d794b105fe1f440c28c47047e113c3028183082e5fdc31a83b724c608f211fc19f1896039c1cf832115aa10ec10a8a5b189a1b2c41f87df0f5e52c49868185129e08fc2498c5102831d0c29d8140847f253c62580e714b6313456a86cb107e1f7c3d794b105fe1f443f1881f08760614623823f0b92179c215861f047a58e4611423f81ce0e7c19088d52f3e314210ac0e7047e296a0cfc185188e2b54073839f189a296c10a8321091e17044a7819f18822c045d94215830a311c24289a5090a2b5462680e70b16296c062894f033e1e64620419f95aa253c22093b518a25e342f38185188e112c9254185833e4ed4628818518920fcc6858c2d0c7a0af462686bf15aa10a409080e70b1609941db821511da0ffa10ac1851892067c2428ad501ce296c2fa894f042a52a2132cc4d276a314435f848502ca2b54073858b14b611e4adb834f0d3e4e3c51d87b3094217d44a7821588a210cc620419f830a312456a842914b63134073858b18961b2c4a6883f069e1f8c3ef95710f921ebc62894b10606062c1db83f7279613b4616418b81ce313452d8c4b22aa2b5409081d9073e24d449c8e0d07fe17e40c587f3078d061656a83f314b6313449a893908ba06146258ca10d9620fc3838bb2830b06144a780e7073e11744538320830b0ee456a8c4d01ce162c70681af18964ed462840e7988a039c0c2819f2ee211441388c4715aa55dc0888568833f3134625819f176616341328c432b9e0852132cad5030a31345d9858d0582312c36583290c2624d449c8a5b04de09b410a8265107e173c2ea986f2afe1f7c32e85630a3a5152136c1070652184c626893512722d5c136957702220514802901720264054628851f0a0a173c3f7426f830a313462586cb033e184c2e4809f04ca0a9404e95770c4a10ec171983084cb0dcc6268bb30b1a296c0618c4b0d96067c194893902e602e4046843b107e0f1c20787df00d2019c9868141045e1b9c2e381033061061652d8c41028a2b540c286d5087e0994abb8bb3018604fe09f811f04fe308a132d3b306a1061656a8a5b1882312c222806d060a31320a0cc4d14b65ddc5d940e7988a0d844a7814115aa312c94587e524f61f7c98687e3103e1d9c52d81d90fd631341d086c5030a311c1868bb305d20b04061858d133a2084117820b01ce233461140e78a0200bc137829101ce4a6a0a0cc45129e0d8456a83a1065231343628a5b2ee2311c0a08bb30506099447090371dce1d4486a80691a0e38a20a0cad50242296c0ec8c4d129e1b14b0884010f9e5e3438b8c5102824ed4abb43a1888e10d46259771188d0d864a78c4d14b6310456a85330d8a11241b08815104e5dfcb5943618e161c5c3b981b328e508fe036823e80a7310c0298a5a86a30d4404e8c43189a314452d8bb3116a20249869327041612ca1a8cc43189a314452d8ad503b219045d943219886296c6268c49188a2ccc3d7880906422bac628432194b631246268c43188a2ccc3d787df26e2312c3db870b276a0efc5ab42a5854a312a182c40f01862eca136ca5b189a0bfc62586cb033e09b462280c50b1656e2136c94f028a312c626817304da31041868c470d9624d449c8c5127e61f944078305084609b4620830d188e0bfc6258c4d033e323c0908ad4860b1a642fe85f90b421fcc2d142cd98963134152ca5b2a3a2eca150c42d0bea323c0d988ce84db0a846268c4b028a09b44a742a197662d5c6258a5b18a2) (ReplayFast.packedGroup 6 0x297462b84532f0a04fa018c19d00960cbc01880d9131500c6018838d1e62080c04d819d199e0ca4025832f0b9200c41c2838d29ea108404e8a1500b61424b5487330e761cd43c986f30ff248a48f595332bf60764b028e292996554c06285f525125d4406d405b83d6405474591ff245e47bc8a888c505ae07f402c8aff01c61ccc36c81d9026a016c042420380620e34843419d840600c41c6922c813708d4018838505c605dc02a809b071a08840ce9166846b00c40798414840700c41c6908700620e141b9838d29ea1a4491591fb0a8a0a7c8bf40ff891a03fa0a1cb19046a34fc2208cf1046a34fc62f80c9180a1634548886d0ef64c34410877f103e1d9ca3d86cd018607644e2827b195e050c08f9613040619b42e981d70522152437a42358502317a118c1db059e1dfc389887f28790856224862283eb0eac0fa41bda5fa0ca448241318cf601bc33f8131091a06f410a93b52fc24bf4a86809f046211642be90208463034497e421581924ed42468483013e17246938d2109b61b140f1810511f632acb458d1f0c1e1e8c1838c52837b04c424697e10cfe3c54037839f0cb600140de8339042a023481d8dd31e690856098848d2fc219ec33a8f0f10de4ed4a868234837b08548444131813e116c098908900de19fc0de94f90262243c118839f0cb6001419a907b211615146108299200504c611881bd29f201bc33f823b29f2001419a809f02625c541b980d08477196c0028215a3fa2eec10a922e846306f4a7c806f0cfe196c00291f9210a4894b6e8215808e33220dec39f00de19fc32d808d037a47e484282e7244906f604f8b3c80df19d433d809f00de008c1b98381034617840de821506be0c1c2fd855110de114c0988f0f1ebd085633f80230712121cac88226837b19fc33d867500460e240d185db0bc20e041a3886f268a089a0d1c023013e4fdc4488381090e0dcc0d1821504621e8c11d83250822102c0de80051ebe0f5c5d8423b8cf619d40118487013e4fdc0d182150476124c1c0806f00424a74067984108a604c41be423b86e2007c48d4231874e5624ad8421580460e041a681a300de027c29387a30816115a0d1c02307020e24243806f0cfe089cac88b8904ea0d1c787809f27ee0854a1b97d9049a068a011c06f0cf606d432281e1004653e41188f0f068e03245ac8a5d18a6316c93e8bb4846319ec0da8645004653e404f81e12a1a193c448846900de149c3d18231069a08d606883248463191417f84210816253c5d4809d1f22014c11094df2d3e30d470c82a10ced06f625182348047027c33f806f036a11a40f0847104764cec2dd85e90a2a008c0468005037a3c3c10a8e1524e2346c629421588a604c439341bd80de008c04f81b503c211c411d933b0b7617a428a867f0cf619d423486451122149c3d181bd0c1e0c942298131253a0df20dec0050b7649c40fa86e9042a0df4b8a85248047027c0da81e108e208ec99d867f0cf619d43228231044e4fdc1b685bb0bd214542e1834d037a008c0fa87ed109508ee04f867f03c220ec118c099044d078611b867f044e097480041b5836a08dc04f93f703c10856002808d10ea0dec1ef84e483c30bcc33f81d3a5e2089a037c48d0906027c0e9806f27ee4bc20e9c48d090606d617984b2835f07ac28f84fd2a4212b4a9687328317199c8c041858186076426c4183991a15ac644417b84622c2a0b7c95701e617aa0aed7eb0939021604284c8829f554c3fb87fd0f261cf4a6592dd03f63b62084c17d0e1e1bf4a0081088127024c5be411d823a2972091c1230369049e30c92c281cf1b34775402b802602049da84db005633d40738cfd03c6048409387cf0e2e247a093c0e719fa00ac67a81e3002602042fa949b076e049c08b860719ed049e0db802b19ea078c0738cfd0026020436985f50c0e33dc24184ca8103049c009808109b6090c073802b252a079467d8cfd19fe33d4029814119ee1214bfd93a930a619920a0c6bd0bea181c0d787152f021f142cc939a824f039c749408182e633fc0738cfd005633d47498c430282078c0829663077233dc0b78cbd01024eec156402b805609ec029408189b65e1c65e83bd26cd00ae0098c9d17e200ac9da8243029e33a4bb88cf319f6338c040811f0b222a0467e85f71976076467f80c3057e3a4c78f844113221b6c0818621104a207441187090f6a0d5440780db282a049c0ae977481032fc4009814f19d25dc4679802b03ca112c9da86d514760a04477888f030615642d48617173a0bfcb5193cd13621edc040875b2891053e009802b11ee2a04009802b048601b40ec93b519fe327467e86bd08923a4c36d402b99f6136c64e8013029e039c0158cfd19ee1b140f1885711f6041c2e4866e8057136c5408bf1018632740738cfd057e078c08f84410055053e26d814181ce33fc64e8cfd2d06078a092c03500ce1b82073c28100a5035e21f97f880272fc467c81e31502265c4c98cfb0876163406182c103c2583c20793112afa233c3ef87eb00ce01a498693271042151c03e801300c33b6c03088aa802714042528e2700261d12030c0c3029e052c2aa405380c2014c4a7406182f60182029c0e714b6313409282ff29621edc06b8c4b00c21084029814116ae074c06286d515aa55dc0888429188e181413f8c230c6a)) (q (ReplayFast.packedGroup 6 0x14c4a78a69004629b4b5c821514ba041c23685e72f1a112c91997490ad6297a04fc2191dfd01f603e883d00a501f65df8a671912014c43687830e1251ec26293f480c3208402b807d006a0182047cd3515ae5dc456d40078046023c00382712759001e029858d03be228402980230c262b94785876f000e5dc463b408f80a6008c2c6808f01865d64a5d856b014a09c45b4408f943a29b40ed856b04d1022602986cd01861634044808b011e250498b818318cd023e02981d9011e316c62995cf028a050a045c08903b21634029808b270d023e3b992b926f1022e02986cd0046022406182e11281001e2b5800718fd02260f18053028a077c02f859715c900ce7588ec906f23b52011c023178606ecaa8848d03ba0dcc01986d3276a02242c08393073a08b43438a3d011e11d41d989d30222332c30693571da25c5465a8fd28113008c68786d30066008c24693b5011215ecabb8ce50d9a256c12a89d881130514448850d2945008e01986d3276a017c01197db2f6a13340db81b90116034404f93f71c12145420481a30bd202b42dd933b011234d4c0640d180464ed4bed805f01a2051409540d180be5994068802301161b4c01993b52f6a5f6c02f80e7179a1bfc47980192ab64afcc06834b08221ae4326894f00a611047fa8aa305522b4a073c0d10066008c07392910505039e01980d11a6a008c01993b50222448a068d3b50066008cbed86d312e2180c4e78111224604441a292852019022e045802300664ed40888308811700cc01197b500be027c0d1808b25fa00ac0f18a5f129e0d3455b8c528117008cbda80330346027c36984cd03724ed4bed805f2a1a556c0458f3d069a04c2011c033276a04440a280e700be1b4c08e8005004605d468d93f7011a03442658229036e045c97840d180be00cc0d1813280470474073805f01fe034497e802325d503469da955b01a2553207fc11d01fe00cc9da8111028a039c02f866f0292556c49983cf08962caa0a4c2d90009047607f8033276a0514073805f006202340a48161179a112c08e41618062023401993b502223d2c4a480ff01ce017c0b085151f3626243ea81711c5e0b5402c817f2a4206bc39983c1014259720b8c2d51c264874796921f0b9a06ba0b0c031011a00cc9da81111e96252407f80e700be4ad40b88f9b13121f540b0869105aa01640bf83792a4206bc399873b0e6a59743c986f30ff202841e0833282ff405491983e1243905c695a801700be05140a48031129200cc9fb942706de16ec11385b52f9a087a0a4c0330da6120c33784cb1122145420481b70c1503fe073832905ca00140a492bf1292138400c85930e560f4a045d3b509b65e1c01581e30c5603fc3bf89170e260ef415389330116318a07fd56b2e2e355a073c03301ce4ed408884db0c5612fc80840e78da6132c24193b50066078c07f80e7089611440b885c918ca253cb458c6282e3039c22886d30996120c02f93b5025724cc04440e780664ed408886d3099603fc6298ccb12920d92019c05f0065022604481e28067039c11d8033276a136c0a282350cb6078cbc38089025605c4106961682e300ac6ab86cd1532078c0828cb3023e075c2958d4906465dc46a2412b805604142e484412ad61b24ab787830ef623ec0eb85ef0d321c8c98681b30356060404e8227041608bcb0b8bca8113022426d40e7847600cc9da84db028a08d449981e30113041401583bd10c2355c54c8cdf01cd00ce0bf823b046a1b4c9da8033126621e434196650c8e05c409581b5033a5434aad94eb2f6608441e984dd01125e9c139841b064e12a20dac033276a1b4c34186470c9224cc113827b084905c636986830c9208ec11a82f303a504ae36980330d0605fc11d93b525fa556c108812b04c500ce0bf823b046a4ed42ed81b500664bf4aad83d302e104c60988419166a5b720b8c21102670014b5583df137100ce0bf8675047608d40da85e10bb61b4c9da865b029253ac9498227002a00641e980330372133430d813304ee08fa019c5db046a05fc11d929300320f4c9da8017002a1784a7582270da605249b682e30cea06d432d81d5047e1abc0198171039a6034266834b037621bc1d883270c1e40f44f58bbb011a29dc70381cf202a12c480441cf82fa038c4e6813b07b63cb20e6c4bf068207342b9969880671abc2f7929300661784a7582270652176c2e481450cb60a1464b820d0b3e073c4df8519170e28542108a7713d62eec0fe940f0e661ce4ab7875d0eea0acc12f917a847f4a4c019801726da53ac17186b90aae5ac428d8285170e285453b89eb177601ac0fe87330e721d743ba825f22f6403411ec17d056905fe11d82350da64ed4bda84cb037206ec0a2941d0d121a1ca1185e10a1a08f4beb8369047e619c94994eb02fd08fe0f184db077a04141308fe8847b1784343850d2846116411e97df06d2619c1de917e847b5f8495f894926924d5400c8a88847705145e181bb2aa212340ee82350da6343c2ed85e10d0e508c2a6845f2fae5f7c22c423580be08b2101c107245507fe1948fe9017e23e209fd01307ca488a00ec4a7003903ee7f881fe81b321947ea409b9c1e101407d845306860cb2042d71506e619641ef8d712435016e01880050c620d1c78780c90b921084b8a83730ad6050c11b80d1129e) (q (ReplayFast.packedGroup 6 0x18ec16883b906b628a43e6944f0805014e0f282ab144228c450981e30ad6058ca258007275228b41688a2900a6007c24d836f075d014e0f28ff30b560864259403594621afc0d28a22804b10f40f9400780a6001c03e80230bce019c047894f004a02243bf8713006a1104762891f16d2174425b8b5e80cf00d4088808f000e253c05681b3108e04dc09a8121004a01f4011900f08961aa463f4007804a01f404480070f061c24056808f03be114432a80670366037409a8137201d019e03e8089000e009436a8451125a02b407883730f061c243bd86cd011e00d40ef82bb00ce234c46b8b61011612940618b448117077c0d6815502b22a1c09280dc80cf01f40448007004a1b54228892d0caa02b43c187230efe1c4c04781df0046022c6438947055e057c08281870296053409e80a300ce56fc7e1408b81121e0c391877f0e261dec04780ad03be0aec0a884a5020a11ac535408981e221b4056400781e2023c01a80ad000e022c26d8aaf0111022e3c187090116001c05680f100fa008c9eb8642811701f40118035015a2da463680a527ea2f12044c08f129e03c436680ad006a009403e80690115001e03e8023006a03c40128089213a001c16140898f0602b401a807d004602245b4888718d9022605680f1006a077c044843109b502263bf871301e202b49eb802500fa023c01a81df045602246309771054e318a078c08f006a02b403e802319222d9415780ff0f0603c43918c69014a061a07fc07d0046324401a8b65055e1b0cbaa80ac81e3009403e803516ca008c648808f01e2320c24097632d1a253a078c7830e460abc6729024811f01f40118ae515c6009403e808f129e114436a8035015a008c551820f286a4f5c3c181e30e461e7c4968adf0c762494068d02507c2515a047cae300fa008c572861300fa008c2f38035015a2a8c10785d127ae190c492922d09022b7a045cb5f2ee22d72030c5f5084e596201ac025065202b403e8035073e5dc4138894f00c2022c2e88add011e5e12045c07d004a09c4030802306d6253c2f38329015a5e34220974d0462423465a90d880d3077c167877f0f9210d40908b1729360f8416f406180fa009401a8271129e5dc40118b66806b01f405681df0046018401a8c9118ee1b34baa80d118da123c9ee403580c202b40ef803518ea022c01a807d15b603c44a780252e92112c20e403581e2253c361806102e6009419480ad03be0aec062806909d660bcbaa856b0f061dec3c087090f6a203c95393af2962142c01a80590dde53ec28f86f70f260c2c2fa865d162d01a6078894f00c201f401280ad03be01a46349749089610e463e406986e601a2078c07d04e20092044c6130111022e2188c6080c3017c03e8023011631d463b806118c215ac0568c7503be4e1c2c68bb8811701f405681df0046022c6488ae50d9a0344636848f27ba5ae2068c07d004632443b780ac8117017c030806980fa00941388068811302b4012832910da1dbcac08943128a039c0f140698d8602b4062817303be0aec4a780890b1621b43b7958110fa1b7c9c38783128625140f185310a5a01a43da8441058e11ec9d740898d8602b402f8bc10b221802030c07d0046229c24785e710510096030894f011601f4453808901a21b3405680ff022e01b401297532eaa1e0c38486eb1771009607f80f1011202b406882af004a2d7208bc0ff01120344056807d00462b6c107975281ff03c404580d10d9a02b403e802306ba03fc551820f15be50d40a889251dd61e0c1f0899481ff034405680ff24f61e0443640ff81e202b4044806d0ee61bac0d6815f168903c6045808900c2253c06886cd015a01f40118ae500da03c45b48105087e608a078c8a700f9022e03e8061129e034401180f101162f12078c0d100c2253c078808b815a022c03e40f1811203440568ab9087e0812044c061129e02b4068807d004602240788c5515ae01f40118c5f00c2253c36a835d276631645138b5881e301f40118061129e034436680ad03be162c06280f10b46204c40a87090f0a2ed406d9755011602745048d7681e32b5c49e893f00fa008c62f8061129e034436680ad01ce5d546bb9303142602260448bb481cf03142c586cd03be0aec3c1877b0f021c243da880f254e0e94bba80670a3e159c2b194550a7218e43fb83550f2617e41854061815a01f4011806102862adc572406181a21b3405680e72eaa1dfc3c0881f101e018429996b30d32184cbc6843d0c39018656b968d15ae24f449f80d10d9a02b407397550f02203c3bd876d261a1e0c38480f1185e18f45da858d0a22530445a86eb27861d4c41084ed0a62158c033806109e503c656b80d1015a039c1428bb50d9a5d543c0880f0ef64c343c18709298222d437593c301e24c9a073c0ad01a2077c03e8023055e039c5ac9303142625041008bb481cf02b455b82af015a034403e802300be077c55190c51426090c2cb8ab881a3032403e8ae3087e02b4036802319221b0c11840ad81a201f405680e704e228e2073c0ad00fa11440298a1d03b61b54534802314da0abc513843114ca24b452f40d194ba01f40568053143a1b540118a6d087e0b2c51c80d12766297a068c07d00a62874534802314da15ac7858a48815b02b4029807d004628e44a78a6d2d1a2872056c07d143a) (ReplayFast.packedGroup 6 0x8c0458be6819b0a04003401f802e007c10c816a811f20f45fe408b8116295c527826b0049022e460808b17fa0f2c60d408b800e084c078408195a22a849eb81e280c350d43c1879f0e460abc31d80d1119100ee02f8a8d019233ac0e88c0080272fd4b1d968b17f9002601d80070202017c130827b050200240098ea9091e521403084b3091e121416e817308420bcc09b89730f2e0dac0f189633046075c036811f19550186003826100be004c0048ea9091e521428b828108b20634086810b0076029c066838b11ea089c2068b88802700240c68193000e05cc140827b04b6017c01d8013097a1214225955f044e16242d5814909360a14ae98347054613ec01d80bf028a023415a89690ee21dd43ae873903f6414412f90828027001c004810d02160a0412d826100be00ec210810108ae018428b808b0102198c245828104f6017c113820b05e6022474c801309e20c340474081850209ec02f849509d2020474c822704160222040c081044e13c4800830d0a26023e06683b481170184003828108ae002402f803b00ce12241139591072d02264de808b011d018607782ed00121224003828108ae019c130810d077605b41a083f3031a042c0b9825b00be00ec113879101120e041b980bf033e07c43cb806100ee01fca0f91ff20f614fc2b0829e81df001c1308009077605b41a0828108ae0fcc194819302e609ec12d805f0076252c9b988e509f6137c113941f171249d480080772d4607147338797011a07c40a280610c6e25a493c8a771776248c0fc85ad136a572c16a814f0e6613d468b86150e6215942834009800e0a04130805f0012008c43c8ea902360134077411b800e00ec00480231d520a0422b805f0236019c1cb84872b2212ca08dc0070012008c754828108ae017c130966513765a3c12d803b092e2814274811b029a137ca0f414da68a12ca08dc0070012008c24b8a050502115c754805f007605a4087804d03790026b478007050209ec02f803b08420404004849f093a12f4502811b0292521497e885d077a02040f18ce32be5052622582270292507a08dc009000e096c02f803b12510026003828104c2017c01d810106e600241c0811b1d52116425e84810a2e05340a888bf11f2199c8ae415180ea0014b91828907f505360a1822706ca1574ac895230a4e0c642a8829d11fd046e003826100be00241c0851706e60a0412d8329068e046c240844b2abe00148ae83dd1761046e22b8499062613a41b184f880132684003826100be00ec08d814d009a0d04176816f0011053601d805f072d046e08d839680775bbc003826104220dcc3278391044200c423b803a82935ac4a0284e709de14a20a2c2e300a901864b4839521123b7c841905100c241da01dc0052e2a3b7c01d82528283443c8c286fb246504f66588ce303ad04de9d4848f05e64bf4015413382fa0d4c1ab4131811a404c84481090e7652d2096c689105242cc5d78533175904aeaf08b3e8043114401189f708965534ba5802106ba26aa092c43d15f504762c59296823317440a0411781724ea207fc05f1e6903c65fe8abf036209ec5e340eb80be2544056c98d2939024eaf295ed28f62302045ccb92c6e022c08f8093014758dc07c95ed1a262fe441785f2811f09ec056808f014658dc65c40ad94e620f453740a3823e023c65c8a83012711040eb408f907a57b4b1f408b80be2f4c6518255196d022610c944b0b49021e86b908b2bf238aa03ec6d712f1019e18695c3099e033c053834705da0bbc27c85a507923bfa030c0eb0fc10176011972e80a70ea404940359d322c1a012c05300ce008c51a8a23004a00d451681a71431014e0338053006a28b41db83b9051628aa029ca331446014c51a8023042628ba029c0251432288c1578035145a28cc0ea8a40806b28c401a8a350d7e286c2c6845d004a286442d885f00ba28bc51181d5055e50d49de85230f061dec2b3856b0ac61ed4986876d03c60d7451480cb28225054105808729be4a34510863909da16bc14a40358046019a012c007004a00d451a979f04c205e201ac089004a02e4511802313f228d451080610b8228cc2e88906804b019c0f18a31004628d42b580250daa0184029808b0c0a11345108a3b0c7a5bf45168837105a00d40ad879f0eda0edc14b94813086232c105834f0a9604341224025946628c40f1856b00a617443388833106a207c4078025144a041c8c140618116288431e805314460aec51886bf145601f42b581e3014628cc2e885f5011e28b41ae8a290b16089403040a380fa28c42b588a703c5023e4f7883080fb28ac0458a2100a601f436a81e514624ecc0f196fd106e1e7c4188a2d090a05941018a2530960b948b5407d8116288431e805314460aec51886bf146617442fa866b105a01f41aa408b80a628c450d858d0112284c0f1808b101628b2045c163289612142d994de8113014c51193e1145d014e029806680fb163450d4067945e017641e8a2280a7288c1558a21000e28c40f28a1303c615ac50d805300ce3fcc9d4805d021a28b406682d11451019e50981e302c6512c51880b500ce03342d38a2905a2195c5164067800e08840b3405394620aac5108a1b0b1a284c0f1856b03ca058c15d86bf1206046402980b50166152c0968a2b1a16287c2ff8a2d2f06)))) (q (q (ReplayFast.packedGroup 6 0xd92048c4bd012a018c066886f08e5023e01784b300be097412d83810dfe15d4017869103f21ccc3c989490b260e7c17b40838456078c09e802a804f09ec25980950502097412d94ef004e348c754845706520d0404740278966548c13d94ef04ba096c02f8083002e009c10e825909c24ad417d8e4f07320ca44d08091011f0fcc4c292dd0fa9020e259952304f6017c81e941f0032092c26f82fb256a0d041cc8b89134258cc54240659ade35a4333901680c342cc15a405d80ba1ad2017c00704b6097402f827b0a2e00bc334806109c628340f7868b1d063e3418e979280c300bc334805f04b6011412e88550e664a1c955827b2636004c160823300c2019417c8ecd1fae22e47ff8dad1c4e1c3437286c50bee1634b0981850ed21d9c3ab84af264e0a342a48083042d019649785c507a2071c20282211f1a1ddc0324061805e0a0412d825d0652116cbfd96e91e1e0314435808e805f017c12d804504ba2154399928704f64c6c119802f01460ac47ec827903de36b4b858e270e1a1b94b0996f500c1028e374802f84b6097413d8281002600bc01180a301e2082c110810506ce0f4422580c90286518c1578107a8f628fa082c25b009e017c12e931b1e063fa4083824704323bfc0288a0f05f22c0c082914310b9041e12d825d29de0be2078c25b04ba09ec077c92f06cd028e017802304b6097413d828100260ca422c80a301de08847fe40ef848e017c12d825d0a2e09ec02784b3012a08641c58eff063a3c3a051c32929de02047f489dd07c23c12017c42103aa017c12d804504ba2154399928704f64c6c009823301460884754892f065200bca6f8ecd1fae248445c8fff1c4e1c3437284991a860612017c05f04b6011412e88550e721dd439992872636004c160823305f23b347eb88b91ffe36b4713870d0dca58dc2c685f7005e20bc5b987550efe12bc32d9327059e4aa2051c1e7084209ec25980951d520ca4051821901dd028e259820b04f60a0412d825d00be53bc02288550e664a1c98d80131d9a3f5c45c8fff0dca36b4713870d03a202b405140ef84b6013c1238eff09360d1a073c35901921b3ca3d829301af2a3c012857f14e1034604a838b2079033625f84bd03ea20e2062c8a51ffd023e4528ecc81170e54046406985c601a2040c6b516ee0c7c5ba8b01118501a6787971480c3082c993801380d2008c0308a4f17f60204009802b019a2ff4b1d808b0882023c5f7853300da0b9419f83f10f7e1e72047c061019a2ff4040808b00d2008c5ff8a4f03b23c7c5e380132c7607a4083923304f6179a009c06100262afc220808e802701a403080c517de0dcc040802317fe004c225900f12ea0152009c06100d20314040802317fe2afc0098bf7090240440a28eac8027018403480230102033400940c5818a035c0308a4f17f62ff42998069004658ec0408bff0d7e2afc0368146818b03440308069018a2fd42e08281022103160308a4f01ae2afc0ec80690daa020401180c517fd035e030843f157d0346003806117f60204140837717f9031609080d70e221f440628bf306ba4ecc5fb937f16950316062830081030184040808f819a2ff2040c06117f601a40118bff0d7e17440408bef0a6610f404781e901a2124434a86972ba1023e045810100c201a408289b31695022e0308abe810301a4030808101165d245a58105157d022e040806100d2008c5ff8bfb0842112c55f8bf5020a04645a5811717ed0206030806900462ffc0808bfb010210842258abf17ea041408c8b4b2ff62fda040c061157e0184034802303d2041c220922480d3042c5fc806180c201a4066808b159501860308069019a2b3a030c0e70102109c210808f00d203c40128061158e5d24bb882430ede2b12040c08f0ba201a4003802503be55bc2fb827b15750186034802503be008c07886cd15420204a1a80610235039e03480f101ce03bc5a8802481df01a456040e780d210f4560408f80462b44034c069011e008c07880cd183e5ae43bf881f0ece1c4c00384410d6e09ec5ec408f819a022c0474069819a022c034808f81e2023cb5c877f103e1d9c389800708821adc13d8bd280d303c408e81db019a01a4a1a93d72d1a0414030815f0efe1e046048927125630540d58713101e0d7406b80e7181901a608e81db000e01a40778ab708821744762956f0bde17dc13d8007168e2f445e78bc92ff64ea4225810d016604542b640ef819a2d4c2378c1480d303c408e80cd0d9a01a45a9811f17ae21b4077877f0f02300c3e4880f05b6304422597712e9230345758c08823f09ec003406981e2076c00386cd2d7211042e889070efa55bc03488070bee5e042b582c5142609ec5a3411d83b6001c06680f10d9a295cb4684410ba228dc2378a530c76398c1558a4d142609ec5288a4b0ad620bc419978082372b241ae848127ba2b12047c08f1831039e073811c81e303c460e8023182e042e0038281011503c656680cd18361744003844114aa077c13d8c3d17a903be21f977881a320d44078833103e1672034c0cd17d6022c5f38abd17d21b145268bdb156e2f740688bdf155e2f84bb8806917c503460668beb17d203440458be701de2d2455e8a4d17b62adc5ee8bed2e92045c210844b17ca04645f140ef957a03445f68bdb019a5a345f540d1819a) (q (ReplayFast.packedGroup 6 0x150c2a081010e761bcc39992870a0610841a090c901ca16f4420861501aa39f486984af105e389a006c007003a098c00680650a2a0a0402f808d002201bc1c082fd2ad2178c11580172ba6507a006c065001e548439d86f30a0602348598189001a366c9104065800e007413185c92a421ccc95b92870e6e140c01c8cd720223fa40468fd50df638ac7ef89db06ae357c804400f800e007413182e300ca003c035801100cf01bc1c082408023548439d86fd0e664a1c9558503003a0044071806700ae38ac01e871929ba45da033d0b512fa433201ed5210e761bf401c8089003a004407187350ff21ccc943850300ae389c38c826722ee60140be863300f6062409c806d071e16347024011a28236c4893400f80ca0b8c0d081d52a421cec37e8503007201ac859808b29c206240068013001e004403d8079007a04d41c7858d0b1e5422032c0072a42007413185c90e664adc94387370a0600e41718fe919ae40440358fd5200a1bec715894913b60e041ab900880c70b8c00e8fe700d5018616a81ae805f0b8c0354027866a237200fcf4524250076003802f00be096c12e828104f600741108031125e007c058802f01724f6c1dd892f0062012c013834b00a706540c780b30172004c24d8eff048e03d44e0830d1a92066c1f592a103be165c61d820705562bd2013c92f005e00c4891401f803a088413d892f005e00c402f825d0d2207e439992ab04b60a3c03094eb2f66556c270807704b222ec142801f093a009c02991131fc60f8488f4061803a088413d892f005e00c412e825b071a02c2029ca7d1e8a402c1f39214804f009c88d911107c23f82013ca7d1e8a483200ec01304b60974140827b096602540138067003a017c34481a100a60d2c05896e907a24fbc522847c80a712cc105805f005e1a440fc87390eea0bd495f84df002e0c6ca0f8285014e0754064814300c201942cb8a3e803b019c013827b0966025402f802f04ba1a440fc87390eea0a04009805300c6008c1dd81e70696025424d801d07a23e3418982f11d05007624b896f003a548a031c02f0026017c14084b3004e09ec12e869103f21ce43ba809500ce014c12d80911a461b5c18a834b013e0074891952300c64e6204fd4ef07a21bfc10d960111cd0246033849f04f612cc04a825b062a004c140805f005e097434881f90e721dd4013805306960244891801d08c2081a048d4ef07a21bfc10d830d2c02104c4738b83098220e200ec249279615d4188830f003a0bc49a2405384ba096c02f802f05ea4afc27081a9050a024418a80532ff605cc59e917d244a064415a40918cb6008c59e917d1ff20ad2029c02f0416028c37f81d500a6603404880c90286165c04f405380c2014c54b40a3805e081c07491230646024406481430ad625ec2e8924480cf009c13d84b3012a082c02f802f04ba0a0412d8013014602ec0558d2300cd02ae017827b0966009c14080a30176082c12e825b00be004c055802300cf0d2c17f912324e65794af6806703a2276c45e802481770bbca7783d10432086c27f84f681570a0413d84b3004e028c04a825d04b600bc17682ef0696014410384612245028e105805f04ba1a440fc87390eea096c00980a30d120684058831b29de0a1405380c90286518c0328106814f017c04889cb10520ad2051c0950416097412d8013005e0e0405180fd0b8a53bcb7483d127de56cc243848103aa079c36b8b3d01ce5af407b849b11ce20e41d5891a8147028c69180a68147028c01180a7967a448a051d123012203240a1946328f6027e0128441151d02463968a96811f0dac16740898186031c05540638652603404689851aca049c5dd405180a20c5c1c54061819200aca3d8a8a80a7078c7a88d5b160214cc224891080a3091c04f402784f612cc04a805f005e097434881f90e661e4c140825b0842009c1248247043201440b983bb0eee348c754845706520d041f9812f1dfe0cac17880d10ade14642ba8797067a248c96e94c91dcd0146259802f00be097434881f90e661e4c013827b0502096c0288053274202ea029c05f04ba1a24142802f0d2207e439c877500a6065c2ba83d1019e029c7c68e8305e2017c051806280a70d3c02f825d0d12086412382490416096c009802f00a60d0417680d10472018422b806700e242ccba38ba080c3112c2d888852b21014e14d805f08b6014c030806380e2050a030c2850d2207e439c87752bee266c231866700c1014e031827d0a4e014c35c84c310710146259802f00be097434881f90e661e4c01382190536091c124828504f6025410587390eea0a0412d80131342023c0488949014602f406280232cca115c4b783ad07e6227c4bf80510112248cae48bba811308ac015883d0111031624f844b02b902f60ea845b004612f424e847f0572227c97080bd0b0a08bc986877b0192050cb8b946281472524afb899b08c6199c046823d06c9024601781d504161a440fc87330f26004c1b9809106520d0417782ed1dfe0344028851901465ba41e8848107e612ac185808d23de478c8028d8923e1028e7a5869103f21cec37e8733250e1e4c160808d130a0bdc10497470196504438c94fb0eb2052c091409183aa1084105801308b6008c24096e90122028c0648143142e518c167947b01ad028eb05899b07c2) (ReplayFast.packedGroup 6 0x3c3c37483df08b210147964027800e0074131401f801e000c003800d008a5aa439d878f0a120a0400e801f07ca098c01380332452488c02d82e5010900ceb1a806907be04fc91483290136486a013c007003a003402296a90e761e3c001800f04c6007c1f2809d0e6a1fe4399928705020ce472b87dd10360f7c1b982372ad2009c01990cd29fa433a019c509000e389c71589672472381446880c30272166c1ea4027800e00741318281046e55a4006805f2442237c12891eb25e2383c2df97fb2ab5007e0078007003a404c13185c901b1000e0068003003e00141f28ed3004e3ac2001c00f000e003402296a90e760074131801f1d963c0c37e808d06f623740be83df300a042400180790dd20ca4003827b0502575401180331e863cec04d80688067076406e870524f61c4c3c09431011e329c652401f801e001c00e8263001a0114b54873b0f1e1bf400f808d06f6237472b918102fa04240368002803f172400f8ccb11b9007e7ac88651e99003e002800d800e00740068019001e3cc200dc01d1e563bd40578eec801f0074003800d0032017c01c800f2302006c1308221005a21541478733255600cc8908c85003d00ce00e915b24aa02bc88e401b803a001c0068019001e017c131925300725aa439d86f30036438481380570aa60ca4667401b8062491a00cd4f9071a0844131400f8032001ca9087350ff21ccc955800d0062017c00e800f04c20884016806b051e006c019838321c500ce8a991252b4a485200dd157223256949064019801a0064313800d003200b4025802f0036001c006801904c20884a9087371002017c4148e3f2211006e0068019005a012c00d802f86e61a0200dc00d003200b4147822121de00e41718055169d00660068007003a098ca7c800faa421cec379800f0676006409d88db21a5006619d85031faa322c054400f800e003400e826329f200c4910400d800e017c00e800d1e06003c7748efb1e8e3afc284888b0e661e4c00c8261009a3d2433389b51e86002479f83d9084e10f479d92dd0dfe5b3469c872f1e510066006800f00be3d1c7818ebf003a3becc038ef1269a18247948d5f1e85003e006805f1e6a017c00680070032003c130801d1e5e3bdc79b8075005d003e046803f0032017c0068007303e1cec387873325563c0c140801d04c6003c01e837312aa0de4bf094dd0652006c0198ee51e4a05f470b844111a100f601e800e803700741318515069e0e0403780430bc655a4293809700ca01f4b2d8d2308c1006600680070502007404680190012098c02c837306f2006c0f08f2280b30064004803d811a00fc006981f0e6e140c781801d0df63b2c777817d0c12357c7914019801a3cc2007c08d007e0034003981f0e721dd42818f03050200741318ebd0c1212cc00782852a463c9a007c01d056a196c9ae89fc801b017c006922f0072001c00681f70e761bcc39992ab23020a0400e85090032003c7d1803d06e6196469c8fe70dfe0bfc16a805929ba010c131804d26e6521426f832900e62104050859507ea038491b9243222a043c2d3866701320eec2c183ea808714545c3403d801a460400c8039000e07dc39b88010e7220643999287007a098400b8509003a453c089923121aa088c1948c8b136900f600691810032003c7d1803903ee1cdc28486fb0e761bf400e803d202604ec098403da302445c811980500fe357c9054017a1ba005c9274019801a46040038281003a003c004826300321964037801a803300e40fb873b0dfa0234809980500fe019c8fe40178a1200e499180fb0cce134c26b85410a8651d42eb86c50d39003e914800d80be001ca9087350ff2003c00b8261001a489486b838324650036003801704c2003c00683732a421ccc955801d003252140468fe706f2001c13082e30502015405f834b01a6537417f806507d60c343dd89db098e00be2d68128803300e41718177245a434c910832909a1005e007800d000e0a0402f801d04c6005c281803900364894011808701f257b410095e4802f001c00e8263001e00341b995210e761c3c01c828100be006cbf08329011a3f9c1bc801703c26034866803d2011005e859922100864042007c00d06e6001ca9087350ff21ce43ba873b0de61ccc943850300720b8c02f801d1292003c1318101001252141948017219600bc4ac884123060154ae590d7014a14dc7158f0b056d005e1b989490a06018c07291eb0b5a0182007c3731292001ca9087330f26140c01c828100be0074bf092930652006453b808d0036432401185db1082115c05083f307ea532c8f38923307e47aa006c00700be0034007807104c200e400b4071801e003402f92250676435c80a803d82761c32007c00d00be435c006800f001200bca908733250e017c00e8e2b0966082c6af803d202901ae85d91a10706464a00bd2250676435c2689232801f003402f922a801b00340078009000e098408095210e6e2004281803905c60a0402f801d011a01540bb80d3274e38fc19481ff0696151403283eb002e0c340a08fdd2401019600e91071abe47e200bd3230c32134c31640119ece3e041c18f84801f017c003800d04c200e4171808d00e205dc9d3832909a6503c4d7808d00720b8c00681770652017c003826100e24e9c269940f2a421cdc40085710b36))) (q (ReplayFast.packedGroup 6 0x72019c00323a200a4016c009210d00ae001908a8053000c0028fc307d2457200dc003002e0034003801b04c2422c001845707e63d2c1a090590652108401084fd011a3b7c81b8fc320ee05f495e814f02a607440758b7e8037000c003801b04b6422c0019059011a42347e1800f1b1241ec37f90868043000c844401b801a001c00d8262802f000c0068007002e0884018802104c2002402496cd20dd0086003803100460ca4010825d2ad200960018f1520b2414476f90372112001484590430e921484143854720f6387c843957321050086003803104f603bc1314017801a005c00dc009005d005e001800d000e112c011827b0842005c00d91d1068e020c010801d80064bcc002401b8006013c113844b004610841318517012a47441a3808300a23f4200bc22700460d0400b89f726ba145400585e3065616dc2bb801b0732070425e8a00803756446f5824f037e00a200bc44b04c60f44007c0031f350036006800321090036003800f002e007c006828104c2006c0168049003a00944f288790e9a49ca012c02d04b64c7c05b401d805a269a00dc281044e082c220843b19710036003800f04c2007c00b80130502096c011800d003a088401696bf07f2006c0b38414803b089c00f801d021a5d24001900106464afc840401d887e008c00e400d8046001c007801700260a04130825b001a088401696bf003e006c1a6838d10d2118200dc003005a02740e593c11b822dd45bb83bd063e19040e481d10c32331c8a982872091003600982270416007c00697492002110400d800313d5006e0158a9928f6355a006c023001a0d34026810f2d1e1184076865309ee0fac95082af1749003611390010006004c01189eb0019005e00b801b05020094b86801303a2032409584431675006e00b8023003608840168281003e00d4009401b8046005c130825b044e082c00982810022006c019801f2e92275406085330bd900ce001822703c64004a429080802f005c016804900661a0200bc017044e082c140803d0049005e001825b004600dc110802d0502004c00b834d071a416443488c2802f00b40ea809d002d00de01182270416004c00881450699006e00190a10316428a008c025168251ec585400f8022003a00cc0230035003e0018007001e004c13d8281007e027405c8019210a00dc01c8016806f00940ef8125161100660018007001e0a0413d803f0172078c012801302e60ca400c9039212e4264770905d1f8e494402b803700e61fec378856b03a2506200cc28104f600fc00c83bb0699006605c809d00260a0400c80f9002d006605a80b9044209ec140834b069a56d49498019125e014a01fc0250026089c105803f066226f40498e99015a2c1a01fc0030342089c10581e3007e006c4de883d02f6422a01fc0030776547c840403d812626f200dcf210eee07940cc8839116d003e00382810026003c00d82210022000c842801f006a00e60118b3c806b000c04e80810bda0304a6f87ad0a66422200dc00f000e004400d4027819228fc0e88b78803b050c220897a8037089c105801304f60a04012801f0036008c4de8b3d004d003e007801d00670d341c6802f8006421a00ec007002609ec140879b041600740088013050200944de8093004f03ac01a401f8006416200ec00300464164008801b80060b04012801b0bda030425d8f650b361634a3d932716162b9c3ab86610bee1282007c013000e09ec14081d5001e0074aad8011004a030c04e801701b6037c93d826310f259943f287811ff61ae469486bb2e210076007879b04160044009802503c626f400d927d107a2c1a00dc025154e51ec559400f8026001c1408023001e027400d80118006004200dc1d5002f00940f180c301b649ec3c0808f1616165c583400f8006008c3cd820b20b20234001800f00233b7c00189f0801f00940f180c1014a51ec553400d80563d4426d81d1055e2a6a001c00d000603fa006c011000e003c001800d00be006c00b810104c2472c0798665003a0f8c873886524b100761b9805f12ba473c6d584b280370044007800d002e00241b9805f25d6072c1144017804e005c2e4800300be006c917809d001e135439a87f9008e143c001805f21ae021c6d6875f0dca5584732401b801e004428782d3001a017cc0d861110ca1b9473281030b2a023200bc00f0006017c0e14011800603fc00784d50e761e3c001805f1cae48ba001c01d001e001c00180111e06222c39982610442005c1b983750396006a00ec011001a017c9768017801e001c001801111161cec3c78261001a0a04ae686e90652002422c87f1080a0e1a008c00300220124016802f002d0046007800700725aa439a87f90e66000c1308101001a017c00b837b003e00244988011003a3ef44328f6c803b0dec1b9801d07c625747bb8dab015e3dc2008c0112301007e1bd82d30072142400e81eb11023de47b58fbb067214842d6952d1b59005e007800700725aa439b88010e72206439d878f0e664a1c0018261001a0a0472b95cd23020cdc00b83291cae002491e8d7906fd000e007801f0006009c01e805f1d9600cc97d8007046e0a0479883df2ad255cc7964033800e003402296a90e761e3c00f800f050200ca01ec01f000e003402296a90e761e3c007828106e600ceae683291996) (q (ReplayFast.packedGroup 4 0x4bcc2dc8a0b0b7d0006140834104c209ec0188f21044e0eec00c8000801f000c006802f0012422c001800704c6003c1a38f9b080a17142034015a3a200a2007c00320b200c48468fc3001e023437f8d8920f500460068007002e0044009825d000600c4b038221000e007c02e86530049004e0018007001a00c4b03908b04f6108400f801b00460d6474c803a8023000c8458003000e00441308017002a581c04690591f86004c0be8026802b000c003801104c23d2c12e801704f60034bf093ed2baa145482c8373002a008c4fb85e3003a261c4d58227073e00bc6af8003011a3f0c099907a803b1084064805d02861944a3189d50596004c10581068023000c00b800704f60754006842110f60044020960723a200ac50380c9000a0b4c01082eb0b321e243c68edf206e4a1c40081ed0a421b9c71582c70286600401180e68023000c8458003000e416400b827b001a004400489a104c63aa422c8023097a006c4c3894904fa103411384810ab620e41d58b828037000c0a1866721190046001905905c6005c34488170286089c009820b002205dc344812d00063b8c25d806d148d005e0068007002e006c018801d04c200b400185bf25e500b60188004803b000c0068031000a00b400181568037005c194800d000e006c01982610b7e) (ReplayFast.packedGroup 2 0x17c001800d000e0a040088001000a0974130802f08b6008c0f2848f2ad2002cb038199004a12ca002c001000e0a04008800d005e002400280130006581c00a4005801209ec0188ea903ca0cc41fe84e105e9000600382810022003400780010006001c1308281000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37395 : (runProg 6 (evenMask 217) (s37395,get4 s37395 0) p37395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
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
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 39] [30] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h42 h46 h76 h84 h86 h88 h92 h94 h104 h106
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37395 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,Z7135,(R u1 Z3 1)⟩,⟨Z934,Z4704,(R (R Z7802 u40 40) u104 104),Z934⟩,⟨Z2214,(R Z5469 u87 87),Z2214,Z2214⟩,⟨(R u127 Z3045 127),(R Z6226 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4026 u72 72),(R Z7270 u82 82),(R u1 Z207 1)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z4850 u72 72) u96 96),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2376,(R Z5577 u26 26),Z2376,Z2376⟩,⟨Z3224,(R (R (R Z6639 u40 40) u46 46) u104 104),Z3224,Z3224⟩⟩,⟨⟨Z459,(R Z4320 u87 87),(R (R Z7461 u40 40) u104 104),Z459⟩,⟨Z1770,(R (R Z5006 u76 76) u96 96),Z1770,Z1770⟩,⟨(R u49 Z2544 49),(R Z5728 u96 96),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,(R (R Z6830 u68 68) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R Z693 u46 46),Z4498,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),(R Z693 u46 46)⟩,⟨Z1955,(R (R Z5145 u96 96) u120 120),Z1955,Z1955⟩,⟨(R u86 Z2799 86),(R (R Z5927 u40 40) u104 104),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3617,(R Z6987 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,(R Z7163 u46 46),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4739 u72 72) u76 76),(R (R (R Z7823 u40 40) u46 46) u104 104),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2242,(R Z5509 u26 26),Z2242,Z2242⟩,⟨(R Z3095 u28 28),Z6326,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z251,(R Z4070 u76 76),(R (R Z7290 u82 82) u116 116),Z251⟩,⟨(R Z1495 u94 94),(R (R Z4906 u76 76) u87 87),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5603 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),Z6688,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4356 u87 87),(R Z7486 u116 116),(R u15 Z519 15)⟩,⟨Z1813,(R Z5025 u76 76),Z1813,Z1813⟩,⟨(R u49 Z2598 49),Z5756,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3455,(R (R Z6852 u46 46) u68 68),Z3455,Z3455⟩⟩,⟨⟨(R Z722 u94 94),(R Z4532 u96 96),(R Z7732 u94 94),(R Z722 u94 94)⟩,⟨Z1989,Z5171,Z1989,Z1989⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6018 u68 68) u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3661,(R (R (R Z7018 u40 40) u46 46) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R Z7194 u82 82),(R u1 Z42 1)⟩,⟨Z1261,(R Z4759 u72 72),(R Z7839 u46 46),Z1261⟩,⟨(R u42 Z2258 42),(R (R Z5532 u26 26) u96 96),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u63 Z3137 63),(R Z6527 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4106 u76 76),(R (R (R Z7355 u40 40) u83 83) u104 104),(R u15 Z305 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z4956 u76 76) u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2496,(R Z5659 u96 96),Z2496,Z2496⟩,⟨(R u63 Z3267 63),(R Z6729 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z588 u28 28),(R Z4384 u26 26),(R (R Z7605 u40 40) u104 104),(R Z588 u28 28)⟩,⟨Z1846,(R (R Z5055 u76 76) u120 120),Z1846,Z1846⟩,⟨(R u49 Z2701 49),Z5791,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3500,(R Z6877 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z748 79),(R Z4580 u120 120),(R (R Z7752 u40 40) u104 104),(R u79 Z748 79)⟩,⟨Z2099,(R (R (R Z5428 u26 26) u87 87) u120 120),Z2099,Z2099⟩,⟨(R u113 Z2955 113),Z6082,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3710,(R Z7043 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3976 u72 72) u76 76),(R (R Z7246 u82 82) u94 94),(R u65 Z127 65)⟩,⟨(R u92 Z1330 92),(R (R Z4818 u26 26) u72 72),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R Z2317 u46 46),(R Z5551 u26 26),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3186,(R (R Z6603 u40 40) u104 104),Z3186,Z3186⟩⟩,⟨⟨Z406,(R Z4148 u96 96),(R (R (R Z7392 u46 46) u83 83) u116 116),Z406⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4975 u26 26) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2527 113),Z5703,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3321,(R (R Z6759 u68 68) u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z646 79),Z4440,(R Z7688 u94 94),(R u79 Z646 79)⟩,⟨Z1901,(R Z5110 u26 26),Z1901,Z1901⟩,⟨Z2753,Z5837,Z2753,Z2753⟩,⟨Z3557,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z767 15),(R Z4638 u120 120),Z7768,(R u15 Z767 15)⟩,⟨(R u42 Z2146 42),(R Z5446 u87 87),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3009,(R Z6158 u116 116),Z3009,Z3009⟩,⟨Z3759,Z7077,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3826,(R (R Z7145 u40 40) u104 104),(R u1 Z7 1)⟩,⟨(R Z941 u20 20),Z4714,(R Z7808 u46 46),(R Z941 u20 20)⟩,⟨Z2219,(R Z5479 u87 87),Z2219,Z2219⟩,⟨(R u127 Z3057 127),(R Z6260 u83 83),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4036 u72 72),(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u65 Z221 65)⟩,⟨Z1454,(R (R Z4858 u72 72) u96 96),Z1454,Z1454⟩,⟨Z2383,(R (R Z5581 u26 26) u120 120),Z2383,Z2383⟩,⟨(R Z3228 u94 94),(R (R (R Z6644 u40 40) u104 104) u116 116),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4326 u87 87) u96 96),(R (R (R Z7470 u40 40) u46 46) u104 104),(R Z480 u26 26)⟩,⟨Z1788,(R (R Z5010 u76 76) u96 96),Z1788,Z1788⟩,⟨(R u49 Z2548 49),(R (R Z5740 u96 96) u120 120),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3397,(R (R (R Z6835 u46 46) u68 68) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R Z697 u46 46),Z4506,(R (R Z7719 u46 46) u94 94),(R Z697 u46 46)⟩,⟨Z1959,Z5153,Z1959,Z1959⟩,⟨(R u63 Z2811 63),Z5947,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3632,(R (R Z6994 u40 40) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R Z7168 u46 46),(R u65 Z29 65)⟩,⟨Z1141,(R (R Z4743 u72 72) u76 76),(R (R (R (R Z7827 u40 40) u46 46) u104 104) u116 116),Z1141⟩,⟨(R u42 Z2246 42),(R Z5516 u26 26),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u92 Z3101 92),Z6346,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z269,(R (R Z4077 u76 76) u96 96),(R Z7297 u83 83),Z269⟩,⟨Z1503,(R Z4911 u76 76),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5607 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6705 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4362 u87 87),(R (R Z7584 u46 46) u94 94),(R u79 Z550 79)⟩,⟨Z1818,(R Z5032 u76 76),Z1818,Z1818⟩,⟨(R u113 Z2634 113),Z5760,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,(R (R Z6860 u68 68) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z728 15),(R Z4540 u96 96),Z7736,(R u15 Z728 15)⟩,⟨Z2016,Z5189,Z2016,Z2016⟩,⟨(R u49 Z2917 49),(R Z6034 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3671,Z7022,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3895 u72 72),(R Z7201 u82 82),(R u65 Z66 65)⟩,⟨Z1268,(R (R (R Z4799 u26 26) u72 72) u87 87),(R Z7844 u46 46),Z1268⟩,⟨Z2262,(R (R Z5537 u26 26) u96 96),Z2262,Z2262⟩,⟨(R u127 Z3152 127),(R (R Z6542 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4114 u76 76),(R (R (R Z7363 u40 40) u83 83) u104 104),(R u15 Z317 15)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z4961 u76 76) u87 87),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨Z2503,Z5663,Z2503,Z2503⟩,⟨(R u63 Z3271 63),(R Z6740 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z618,(R Z4406 u26 26),(R (R Z7612 u40 40) u104 104),Z618⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5090 u87 87),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u49 Z2718 49),Z5805,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3517,(R (R Z6882 u68 68) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z752 79),Z4592,(R Z7756 u116 116),(R u79 Z752 79)⟩,⟨Z2125,(R Z5433 u87 87),Z2125,Z2125⟩,⟨Z2965,Z6098,Z2965,Z2965⟩,⟨Z3719,(R (R Z7049 u46 46) u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z152,(R (R Z3992 u72 72) u87 87),(R (R (R Z7250 u40 40) u82 82) u104 104),Z152⟩,⟨Z1356,(R (R (R Z4823 u26 26) u72 72) u120 120),Z1356,Z1356⟩,⟨Z2326,(R (R Z5556 u26 26) u120 120),Z2326,Z2326⟩,⟨(R Z3198 u46 46),(R Z6614 u46 46),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u1 Z424 1),Z4156,(R Z7412 u94 94),(R u1 Z424 1)⟩,⟨(R u42 Z1730 42),(R Z4982 u76 76),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u113 Z2531 113),(R Z5708 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3335,(R (R (R Z6776 u68 68) u83 83) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z657 79),Z4456,(R Z7692 u94 94),(R u79 Z657 79)⟩,⟨Z1918,(R Z5114 u26 26),Z1918,Z1918⟩,⟨Z2765,(R Z5860 u120 120),Z2765,Z2765⟩,⟨Z3577,(R (R (R Z6925 u40 40) u83 83) u104 104),Z3577,Z3577⟩⟩,⟨⟨Z811,Z4676,(R (R Z7777 u40 40) u104 104),Z811⟩,⟨(R u42 Z2156 42),(R (R Z5451 u87 87) u120 120),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3015 u106 106),(R (R Z6190 u82 82) u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩,⟨Z3763,(R (R (R Z7121 u40 40) u94 94) u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R (R (R Z7154 u40 40) u46 46) u104 104),(R u1 Z14 1)⟩,⟨(R Z1044 u22 22),(R Z4724 u120 120),(R Z7813 u46 46),(R Z1044 u22 22)⟩,⟨Z2229,(R Z5497 u87 87),Z2229,Z2229⟩,⟨Z3068,(R (R Z6280 u46 46) u83 83),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z232 65),(R Z4044 u72 72),(R (R Z7279 u46 46) u82 82),(R u65 Z232 65)⟩,⟨Z1464,(R Z4867 u72 72),Z1464,Z1464⟩,⟨Z2390,(R (R Z5585 u26 26) u120 120),Z2390,Z2390⟩,⟨(R u63 Z3234 63),(R (R Z6648 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4334 u87 87),Z7474,(R (R Z508 u76 76) u106 106)⟩,⟨Z1798,(R Z5016 u76 76),Z1798,Z1798⟩,⟨(R u113 Z2572 113),(R Z5745 u96 96),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3432,(R Z6840 u68 68),Z3432,Z3432⟩⟩,⟨⟨Z708,(R Z4516 u96 96),(R (R Z7724 u94 94) u116 116),Z708⟩,⟨Z1970,Z5157,Z1970,Z1970⟩,⟨(R u63 Z2826 63),(R Z5970 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3641,(R Z6998 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R (R (R Z7177 u82 82) u83 83) u94 94),(R u65 Z34 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z4748 u72 72) u76 76) u120 120),(R (R (R Z7831 u40 40) u104 104) u116 116),(R Z1154 u24 24)⟩,⟨Z2250,(R Z5523 u26 26),Z2250,Z2250⟩,⟨(R u92 Z3113 92),(R (R Z6423 u40 40) u104 104),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4084 u76 76),(R (R Z7344 u83 83) u94 94),(R Z273 u22 22)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z4917 u76 76),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2454,Z5619,Z2454,Z2454⟩,⟨(R u127 Z3258 127),(R Z6713 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4368 u87 87),Z7589,(R u79 Z557 79)⟩,⟨Z1826,(R Z5043 u76 76),Z1826,Z1826⟩,⟨Z2658,Z5779,Z2658,Z2658⟩,⟨Z3467,(R (R (R (R Z6865 u40 40) u46 46) u68 68) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z734 15),(R Z4546 u96 96),Z7743,(R u15 Z734 15)⟩,⟨(R Z2027 u104 104),(R (R Z5419 u26 26) u87 87),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2930 49),Z6050,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3682,(R Z7028 u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z88,(R Z3931 u96 96),(R (R (R Z7220 u40 40) u82 82) u104 104),Z88⟩,⟨Z1282,(R (R Z4804 u72 72) u87 87),Z7848,Z1282⟩,⟨Z2285,(R (R Z5541 u26 26) u96 96),Z2285,Z2285⟩,⟨(R u127 Z3163 127),Z6552,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4132 u87 87),(R (R (R Z7378 u40 40) u83 83) u104 104),(R (R Z349 u72 72) u87 87)⟩,⟨Z1659,(R (R Z4965 u76 76) u87 87),Z1659,Z1659⟩,⟨(R u49 Z2510 49),Z5671,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3291 127),(R (R Z6744 u46 46) u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4415 u26 26),(R (R Z7616 u40 40) u104 104),(R u15 Z622 15)⟩,⟨Z1873,(R Z5098 u87 87),Z1873,Z1873⟩,⟨(R u113 Z2732 113),(R Z5811 u120 120),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3536,Z6891,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z759 15),Z4608,(R Z7760 u116 116),(R u15 Z759 15)⟩,⟨(R Z2133 u106 106),(R Z5438 u87 87),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u42 Z2977 42),(R Z6127 u94 94),(R u42 Z2977 42),(R u42 Z2977 42)⟩,⟨Z3733,(R (R Z7057 u83 83) u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4000 u72 72),(R (R Z7254 u82 82) u116 116),(R Z164 u20 20)⟩,⟨(R Z1366 u28 28),(R Z4828 u72 72),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2330,(R Z5561 u26 26),Z2330,Z2330⟩,⟨(R Z3203 u46 46),Z6628,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u65 Z440 65),Z4174,(R (R (R Z7437 u40 40) u94 94) u104 104),(R u65 Z440 65)⟩,⟨Z1754,(R Z4993 u76 76),Z1754,Z1754⟩,⟨(R u113 Z2535 113),(R Z5716 u96 96),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3355,(R (R Z6790 u68 68) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z669,Z4468,(R (R (R Z7698 u40 40) u94 94) u104 104),Z669⟩,⟨Z1923,Z5129,Z1923,Z1923⟩,⟨(R Z2777 u22 22),(R Z5866 u120 120),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3598,Z6941,Z3598,Z3598⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4684 u120 120),(R (R Z7781 u40 40) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u42 Z2162 42) u46 46),(R (R Z5455 u87 87) u96 96),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u63 Z3019 63),(R (R (R Z6205 u40 40) u82 82) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3769,(R (R Z7125 u94 94) u116 116),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,Z7158,(R u65 Z21 65)⟩,⟨(R u86 Z1057 86),(R (R Z4733 u72 72) u76 76),(R (R (R Z7819 u40 40) u46 46) u104 104),(R u86 Z1057 86)⟩,⟨Z2237,(R Z5504 u87 87),Z2237,Z2237⟩,⟨Z3085,Z6318,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4062 u76 76) u87 87),(R Z7285 u82 82),(R u65 Z239 65)⟩,⟨Z1490,(R Z4874 u72 72),Z1490,Z1490⟩,⟨(R Z2397 u106 106),Z5589,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3241 63),Z6656,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z512,(R Z4348 u87 87),Z7481,Z512⟩,⟨Z1808,(R Z5020 u76 76),Z1808,Z1808⟩,⟨Z2594,(R (R Z5750 u96 96) u120 120),Z2594,Z2594⟩,⟨Z3446,(R (R Z6844 u46 46) u68 68),Z3446,Z3446⟩⟩,⟨⟨(R Z718 u94 94),(R Z4520 u96 96),(R (R Z7728 u46 46) u94 94),(R Z718 u94 94)⟩,⟨(R Z1974 u104 104),(R Z5162 u120 120),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2860,(R (R (R Z6003 u40 40) u68 68) u104 104),Z2860,Z2860⟩,⟨Z3649,Z7011,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R (R Z7183 u82 82) u83 83),(R u1 Z38 1)⟩,⟨(R Z1256 u26 26),(R (R Z4754 u26 26) u72 72),Z7835,(R Z1256 u26 26)⟩,⟨(R u42 Z2254 42),(R Z5528 u26 26),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u63 Z3125 63),(R (R (R Z6505 u40 40) u94 94) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4088 u76 76),(R (R Z7348 u83 83) u94 94),(R u86 Z293 86)⟩,⟨Z1553,(R (R (R Z4952 u26 26) u76 76) u87 87),Z1553,Z1553⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z5650 u120 120),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u127 Z3263 127),(R (R (R Z6724 u40 40) u68 68) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z576,(R (R Z4379 u26 26) u96 96),Z7596,Z576⟩,⟨Z1834,(R Z5047 u76 76),Z1834,Z1834⟩,⟨(R Z2671 u20 20),Z5784,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3493,(R (R Z6870 u46 46) u68 68),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z743 79),Z4556,(R (R Z7748 u40 40) u104 104),(R u79 Z743 79)⟩,⟨(R u42 Z2084 42),(R (R Z5423 u26 26) u87 87),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2946 113),(R (R Z6073 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3697,(R Z7032 u46 46),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3963 u120 120),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u1 Z92 1)⟩,⟨Z1287,(R (R Z4814 u26 26) u72 72),(R Z7852 u116 116),Z1287⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5546 u26 26),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3175,(R (R Z6574 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4138,(R (R (R Z7382 u40 40) u83 83) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4970 u26 26) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2522 49),(R Z5677 u120 120),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3317,(R (R (R Z6748 u68 68) u82 82) u83 83),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z633 15),(R Z4426 u96 96),Z7626,(R u15 Z633 15)⟩,⟨Z1896,(R Z5105 u26 26),Z1896,Z1896⟩,⟨(R u113 Z2743 113),(R Z5815 u120 120),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3542,(R Z6898 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z763 15),Z4620,(R Z7764 u46 46),(R u15 Z763 15)⟩,⟨(R u42 Z2139 42),(R Z5442 u87 87),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z2992,(R (R Z6143 u40 40) u104 104),Z2992,Z2992⟩,⟨Z3739,(R Z7063 u83 83),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4008 u72 72) u96 96),(R Z7264 u82 82),(R u1 Z195 1)⟩,⟨(R Z1393 u83 83),(R Z4840 u72 72),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2343,(R Z5572 u26 26),Z2343,Z2343⟩,⟨Z3214,(R (R Z6635 u40 40) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z449 65),Z4184,(R (R Z7446 u40 40) u104 104),(R u65 Z449 65)⟩,⟨Z1761,(R Z5001 u76 76),Z1761,Z1761⟩,⟨(R u113 Z2540 113),(R Z5721 u96 96),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3373,(R (R Z6814 u46 46) u68 68),Z3373,Z3373⟩⟩,⟨⟨Z683,Z4484,(R Z7707 u94 94),Z683⟩,⟨Z1934,(R Z5138 u96 96),Z1934,Z1934⟩,⟨(R u86 Z2789 86),Z5883,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3613,(R Z6967 u46 46),Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4694,(R (R Z7798 u40 40) u104 104),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2209,(R (R Z5460 u87 87) u96 96),Z2209,Z2209⟩,⟨(R u63 Z3030 63),(R Z6210 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3794,Z7131,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3814,Z7136,(R u1 Z4 1)⟩,⟨Z935,Z4708,Z7803,Z935⟩,⟨Z2215,(R Z5471 u87 87),Z2215,Z2215⟩,⟨(R u127 Z3049 127),(R Z6230 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4028 u72 72),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u1 Z211 1)⟩,⟨(R (R u92 (R Z1443 u76 76) 92) u96 96),(R (R Z4855 u72 72) u96 96),(R (R u92 (R Z1443 u76 76) 92) u96 96),(R (R u92 (R Z1443 u76 76) 92) u96 96)⟩,⟨Z2377,(R (R Z5578 u26 26) u120 120),Z2377,Z2377⟩,⟨(R Z3225 u94 94),(R (R (R Z6640 u40 40) u46 46) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4322 u87 87),Z7462,(R u42 Z463 42)⟩,⟨Z1782,(R (R Z5007 u76 76) u96 96),Z1782,Z1782⟩,⟨(R u49 Z2545 49),(R Z5730 u96 96),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3393,(R (R (R (R Z6832 u40 40) u68 68) u94 94) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R Z694 u46 46),Z4500,(R (R (R Z7716 u40 40) u94 94) u104 104),(R Z694 u46 46)⟩,⟨Z1956,(R Z5146 u96 96),Z1956,Z1956⟩,⟨(R Z2800 u120 120),Z5931,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3618,(R (R Z6988 u46 46) u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3862,(R Z7164 u116 116),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R Z4740 u72 72) u76 76) u96 96),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u42 Z2243 42),(R (R Z5510 u26 26) u96 96),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z3096 u28 28),Z6330,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z258,(R Z4072 u76 76),(R (R Z7291 u82 82) u116 116),Z258⟩,⟨(R Z1496 u94 94),(R (R Z4907 u26 26) u76 76),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5604 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z6690 u46 46) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4358 u87 87) u120 120),(R Z7487 u116 116),(R u15 Z524 15)⟩,⟨Z1814,(R (R Z5026 u76 76) u120 120),Z1814,Z1814⟩,⟨(R u49 Z2609 49),Z5757,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3456,(R (R (R Z6856 u40 40) u68 68) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z723 u94 94),(R Z4534 u96 96),Z7733,(R Z723 u94 94)⟩,⟨(R Z2001 u40 40),(R Z5180 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6022 u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3665,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R (R (R Z7195 u40 40) u82 82) u104 104),(R u1 Z43 1)⟩,⟨Z1262,(R Z4764 u72 72),(R Z7841 u116 116),Z1262⟩,⟨Z2259,(R (R Z5533 u26 26) u96 96),Z2259,Z2259⟩,⟨(R u63 Z3139 63),(R Z6530 u94 94),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4108 u76 76),(R Z7356 u83 83),(R u15 Z308 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z4957 u76 76) u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2499,(R (R Z5660 u96 96) u120 120),Z2499,Z2499⟩,⟨(R u63 Z3268 63),(R (R Z6731 u68 68) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4385 u26 26),Z7607,(R Z589 u28 28)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5056 u76 76),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2705 49),Z5792,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3501,(R (R (R Z6878 u46 46) u68 68) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z749 79),Z4584,(R (R Z7753 u40 40) u104 104),(R u79 Z749 79)⟩,⟨Z2109,(R (R Z5429 u26 26) u87 87),Z2109,Z2109⟩,⟨(R u113 Z2956 113),(R Z6086 u46 46),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3715,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3978 u72 72),(R (R Z7247 u82 82) u94 94),(R u65 Z129 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z4820 u26 26) u72 72),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2318 u46 46),(R Z5553 u26 26),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3190,(R (R Z6604 u40 40) u104 104),Z3190,Z3190⟩⟩,⟨⟨(R u1 Z414 1),Z4152,(R (R Z7393 u46 46) u83 83),(R u1 Z414 1)⟩,⟨Z1712,(R (R (R Z4976 u26 26) u76 76) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2528 113),Z5704,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,(R (R (R Z6761 u68 68) u82 82) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z647 79),Z4446,(R Z7689 u94 94),(R u79 Z647 79)⟩,⟨Z1905,(R Z5111 u26 26),Z1905,Z1905⟩,⟨Z2755,Z5853,Z2755,Z2755⟩,⟨Z3561,(R (R Z6914 u82 82) u116 116),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z768 15),(R Z4640 u120 120),(R (R Z7769 u40 40) u104 104),(R u15 Z768 15)⟩,⟨(R u42 Z2150 42),(R Z5448 u87 87),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R Z3012 u106 106),Z6162,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3760,(R Z7078 u46 46),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3827,Z7150,(R u1 Z8 1)⟩,⟨Z1023,Z4716,(R Z7809 u116 116),Z1023⟩,⟨Z2223,(R Z5484 u87 87),Z2223,Z2223⟩,⟨(R u127 Z3061 127),(R (R (R Z6266 u40 40) u83 83) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4038 u72 72) u120 120),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u65 Z225 65)⟩,⟨Z1455,(R Z4859 u72 72),Z1455,Z1455⟩,⟨Z2384,(R Z5582 u26 26),Z2384,Z2384⟩,⟨(R Z3229 u94 94),(R (R Z6645 u40 40) u104 104),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z491,(R (R Z4328 u87 87) u96 96),(R (R (R Z7471 u40 40) u104 104) u116 116),Z491⟩,⟨Z1789,(R (R Z5011 u76 76) u96 96),Z1789,Z1789⟩,⟨(R u49 Z2549 49),(R Z5741 u96 96),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3399,(R (R (R Z6836 u68 68) u94 94) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z702,Z4512,(R (R Z7720 u94 94) u116 116),Z702⟩,⟨Z1967,(R Z5154 u120 120),Z1967,Z1967⟩,⟨(R u63 Z2814 63),(R Z5954 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3633,Z6995,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R Z7169 u46 46),(R u65 Z30 65)⟩,⟨Z1142,(R (R Z4745 u72 72) u76 76),(R (R (R Z7828 u40 40) u46 46) u104 104),Z1142⟩,⟨Z2247,(R Z5517 u26 26),Z2247,Z2247⟩,⟨(R u92 Z3107 92),Z6410,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4078 u76 76) u96 96),(R (R Z7321 u83 83) u94 94),(R Z270 u22 22)⟩,⟨Z1504,(R Z4912 u76 76),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5608,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6706 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4363 u87 87),(R (R Z7585 u94 94) u116 116),(R u79 Z551 79)⟩,⟨Z1820,(R (R Z5033 u76 76) u120 120),Z1820,Z1820⟩,⟨(R (R Z2645 u83 83) u116 116),Z5775,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3463,(R Z6862 u68 68),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4542 u96 96) u120 120),(R Z7737 u46 46),(R u15 Z731 15)⟩,⟨Z2022,(R Z5190 u120 120),Z2022,Z2022⟩,⟨(R u49 Z2920 49),(R Z6036 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3672,(R Z7023 u46 46),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3899 u76 76),(R (R Z7216 u82 82) u94 94),(R u65 Z68 65)⟩,⟨Z1271,(R (R Z4800 u72 72) u87 87),(R Z7845 u46 46),Z1271⟩,⟨Z2273,(R (R Z5538 u26 26) u96 96),Z2273,Z2273⟩,⟨(R u127 Z3153 127),(R (R Z6543 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4116 u76 76),(R Z7368 u83 83),(R u15 Z320 15)⟩,⟨(R Z1629 u28 28),(R (R Z4962 u76 76) u87 87),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2504 u104 104),Z5668,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3272 63),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4410 u26 26) u120 120),(R (R Z7613 u40 40) u104 104),(R u15 Z619 15)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R Z5091 u87 87) u96 96),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2719 49),Z5806,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3519,(R Z6884 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z754 79),Z4600,Z7757,(R u79 Z754 79)⟩,⟨Z2128,(R Z5434 u87 87),Z2128,Z2128⟩,⟨Z2966,(R Z6102 u82 82),Z2966,Z2966⟩,⟨Z3721,(R (R Z7050 u82 82) u116 116),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z154,(R (R Z3994 u26 26) u72 72),(R Z7251 u82 82),Z154⟩,⟨Z1357,(R (R Z4824 u26 26) u72 72),Z1357,Z1357⟩,⟨Z2327,(R Z5557 u26 26),Z2327,Z2327⟩,⟨Z3199,(R Z6618 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z426 1),Z4160,(R (R Z7416 u40 40) u104 104),(R u1 Z426 1)⟩,⟨Z1735,(R (R Z4988 u76 76) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2532 113),(R Z5713 u96 96),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3341,(R (R Z6782 u68 68) u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z658 79),(R Z4458 u120 120),(R (R Z7693 u46 46) u94 94),(R u79 Z658 79)⟩,⟨Z1919,(R Z5116 u96 96),Z1919,Z1919⟩,⟨Z2767,Z5862,Z2767,Z2767⟩,⟨Z3578,(R (R Z6928 u46 46) u83 83),Z3578,Z3578⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4678,(R (R (R Z7778 u40 40) u46 46) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u42 Z2157 42) u46 46),(R Z5452 u87 87),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R Z3016 u106 106),(R Z6196 u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3764,(R Z7122 u94 94),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R (R (R Z7155 u40 40) u104 104) u116 116),(R u1 Z18 1)⟩,⟨(R Z1045 u22 22),(R Z4726 u120 120),(R Z7815 u116 116),(R Z1045 u22 22)⟩,⟨Z2230,(R Z5499 u87 87),Z2230,Z2230⟩,⟨Z3071,(R Z6292 u83 83),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z233 65),(R Z4046 u72 72),(R Z7282 u82 82),(R u65 Z233 65)⟩,⟨Z1465,(R Z4870 u72 72),Z1465,Z1465⟩,⟨Z2394,(R Z5586 u26 26),Z2394,Z2394⟩,⟨(R u63 Z3235 63),(R (R Z6649 u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4336 u87 87),(R Z7475 u46 46),(R (R Z509 u76 76) u106 106)⟩,⟨Z1799,(R Z5017 u76 76),Z1799,Z1799⟩,⟨(R u113 Z2573 113),(R (R Z5747 u96 96) u120 120),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3434,(R (R (R Z6841 u40 40) u68 68) u104 104),Z3434,Z3434⟩⟩,⟨⟨Z710,(R Z4517 u96 96),(R Z7725 u94 94),Z710⟩,⟨(R Z1971 u104 104),Z5159,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z5986 u68 68) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3642,Z7000,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z3876,(R (R Z7178 u82 82) u83 83),Z35⟩,⟨Z1235,(R (R Z4749 u72 72) u76 76),(R (R Z7832 u40 40) u104 104),Z1235⟩,⟨Z2251,(R Z5524 u26 26),Z2251,Z2251⟩,⟨(R u92 Z3116 92),(R Z6434 u46 46),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4085 u76 76),(R (R Z7345 u83 83) u94 94),(R u86 Z281 86)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z4918 u76 76) u120 120),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R (R Z2475 u40 40) u46 46),Z5623,(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨(R u127 Z3259 127),(R (R Z6714 u68 68) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4374 u26 26),(R (R Z7590 u40 40) u104 104),(R Z562 u76 76)⟩,⟨Z1828,(R (R Z5044 u76 76) u120 120),Z1828,Z1828⟩,⟨Z2664,(R Z5780 u120 120),Z2664,Z2664⟩,⟨Z3488,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z735 15),(R Z4548 u96 96),(R Z7744 u46 46),(R u15 Z735 15)⟩,⟨(R Z2028 u104 104),(R (R (R Z5420 u26 26) u87 87) u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2932 49),Z6062,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3684,Z7029,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3939,(R Z7222 u82 82),(R u1 Z89 1)⟩,⟨Z1283,(R (R Z4808 u72 72) u87 87),(R (R Z7849 u46 46) u116 116),Z1283⟩,⟨(R Z2289 u106 106),(R Z5542 u26 26),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3164 127),(R Z6556 u46 46),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z354,(R Z4133 u26 26),(R (R (R (R Z7379 u40 40) u46 46) u83 83) u104 104),Z354⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4967 u26 26) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2514 49),Z5674,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3293 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4418 u26 26),(R (R Z7617 u40 40) u104 104),(R u15 Z630 15)⟩,⟨Z1892,(R Z5100 u87 87),Z1892,Z1892⟩,⟨(R u113 Z2733 113),Z5812,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3538,Z6893,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z760 15),(R Z4610 u120 120),Z7761,(R u15 Z760 15)⟩,⟨(R Z2134 u106 106),(R Z5439 u87 87),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u42 Z2979 42),Z6130,(R u42 Z2979 42),(R u42 Z2979 42)⟩,⟨Z3735,(R Z7058 u83 83),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4002 u72 72),(R Z7255 u82 82),(R Z165 u20 20)⟩,⟨(R u92 Z1370 92),(R Z4834 u72 72),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2338,(R Z5562 u26 26),Z2338,Z2338⟩,⟨Z3208,(R (R Z6630 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z441 65),Z4176,(R (R Z7441 u94 94) u116 116),(R u65 Z441 65)⟩,⟨Z1757,(R Z4998 u76 76),Z1757,Z1757⟩,⟨(R u113 Z2536 113),(R Z5717 u96 96),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,(R (R Z6807 u68 68) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z671,(R Z4470 u96 96),(R Z7700 u94 94),Z671⟩,⟨Z1924,Z5134,Z1924,Z1924⟩,⟨(R Z2778 u22 22),(R Z5869 u120 120),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3601,(R Z6960 u94 94),Z3601,Z3601⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4686,(R Z7788 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2189,(R (R Z5456 u87 87) u96 96),Z2189,Z2189⟩,⟨(R u63 Z3023 63),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3773,(R Z7127 u94 94),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R Z7159 u46 46),(R u65 Z22 65)⟩,⟨(R u86 Z1058 86),(R (R (R Z4736 u72 72) u76 76) u87 87),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u86 Z1058 86)⟩,⟨Z2238,(R (R Z5506 u87 87) u120 120),Z2238,Z2238⟩,⟨Z3088,(R (R Z6322 u40 40) u104 104),Z3088,Z3088⟩⟩,⟨⟨Z244,(R (R Z4065 u26 26) u76 76),(R Z7286 u82 82),Z244⟩,⟨Z1491,(R Z4875 u72 72),Z1491,Z1491⟩,⟨Z2398,(R Z5598 u96 96),Z2398,Z2398⟩,⟨(R u63 Z3244 63),(R Z6658 u46 46),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4350 u87 87),Z7482,(R u15 Z513 15)⟩,⟨Z1809,(R Z5021 u76 76),Z1809,Z1809⟩,⟨(R u49 Z2595 49),(R (R Z5751 u96 96) u120 120),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3451,(R Z6847 u68 68),Z3451,Z3451⟩⟩,⟨⟨Z719,(R Z4522 u96 96),(R (R Z7729 u46 46) u94 94),Z719⟩,⟨Z1975,Z5163,Z1975,Z1975⟩,⟨Z2870,(R (R (R Z6004 u40 40) u68 68) u104 104),Z2870,Z2870⟩,⟨Z3651,(R Z7012 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R (R Z7187 u82 82) u83 83),(R u1 Z39 1)⟩,⟨(R Z1257 u26 26),(R Z4756 u72 72),Z7836,(R Z1257 u26 26)⟩,⟨(R u42 Z2255 42),(R (R Z5529 u26 26) u120 120),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u63 Z3127 63),(R (R (R Z6506 u40 40) u94 94) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4092 u76 76),(R (R Z7351 u83 83) u94 94),(R Z295 u72 72)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z4953 u76 76) u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2479 u40 40),(R Z5653 u96 96),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3264,(R Z6726 u68 68),Z3264,Z3264⟩⟩,⟨⟨Z580,(R (R Z4380 u26 26) u96 96),Z7597,Z580⟩,⟨Z1838,(R (R Z5051 u76 76) u120 120),Z1838,Z1838⟩,⟨(R Z2672 u20 20),(R Z5786 u120 120),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3495,(R (R Z6871 u68 68) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z744 79),Z4568,(R (R Z7749 u40 40) u104 104),(R u79 Z744 79)⟩,⟨(R u42 Z2087 42),(R (R Z5425 u26 26) u87 87),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u113 Z2947 113),(R (R Z6074 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3706,(R Z7033 u46 46),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3973 u72 72) u76 76),(R (R Z7242 u82 82) u94 94),(R u1 Z101 1)⟩,⟨(R u92 Z1317 92),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5547 u26 26),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3177,(R (R Z6575 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4140,(R Z7387 u83 83),(R (R Z377 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4971 u26 26) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z5678,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R (R (R Z6753 u68 68) u82 82) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z634 15),(R Z4428 u96 96),(R (R Z7627 u46 46) u116 116),(R u15 Z634 15)⟩,⟨Z1897,(R Z5106 u26 26),Z1897,Z1897⟩,⟨(R u113 Z2744 113),Z5816,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3543,Z6900,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z764 15),Z4628,(R Z7765 u46 46),(R u15 Z764 15)⟩,⟨(R u42 Z2140 42),(R (R Z5443 u87 87) u96 96),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z2998,(R (R Z6144 u40 40) u104 104),Z2998,Z2998⟩,⟨Z3741,(R Z7067 u83 83),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4010 u72 72),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u1 Z199 1)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z4844 u72 72),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2344,(R Z5573 u26 26),Z2344,Z2344⟩,⟨Z3215,(R (R Z6636 u40 40) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z450 65),Z4188,Z7448,(R u65 Z450 65)⟩,⟨(R Z1762 u106 106),(R (R Z5002 u76 76) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2541,(R (R Z5722 u96 96) u120 120),Z2541,Z2541⟩,⟨Z3375,(R (R Z6815 u68 68) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z685,Z4492,(R (R (R Z7712 u40 40) u94 94) u104 104),Z685⟩,⟨Z1943,(R Z5139 u96 96),Z1943,Z1943⟩,⟨Z2796,Z5895,Z2796,Z2796⟩,⟨Z3614,(R Z6982 u94 94),Z3614,Z3614⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z4696,(R (R (R Z7799 u40 40) u46 46) u104 104),(R (R Z887 u20 20) u22 22)⟩,⟨Z2210,(R (R (R Z5461 u87 87) u96 96) u120 120),Z2210,Z2210⟩,⟨(R u63 Z3031 63),(R Z6212 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3799,Z7132,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3817,(R (R Z7138 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R Z938 u20 20),(R Z4710 u120 120),(R Z7804 u46 46),(R Z938 u20 20)⟩,⟨Z2217,(R Z5472 u87 87),Z2217,Z2217⟩,⟨(R u127 Z3050 127),(R Z6232 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4032 u72 72),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u1 Z212 1)⟩,⟨Z1447,(R (R (R Z4856 u72 72) u96 96) u120 120),Z1447,Z1447⟩,⟨Z2378,(R Z5579 u26 26),Z2378,Z2378⟩,⟨(R Z3226 u94 94),(R (R (R Z6642 u40 40) u104 104) u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4324 u87 87),(R (R Z7468 u40 40) u104 104),(R u42 Z472 42)⟩,⟨Z1786,(R (R Z5008 u76 76) u96 96),Z1786,Z1786⟩,⟨(R u49 Z2546 49),(R Z5731 u96 96),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3394,(R (R Z6833 u68 68) u94 94),Z3394,Z3394⟩⟩,⟨⟨(R Z695 u46 46),(R Z4502 u120 120),(R (R (R Z7717 u40 40) u94 94) u104 104),(R Z695 u46 46)⟩,⟨Z1957,Z5148,Z1957,Z1957⟩,⟨Z2806,(R Z5939 u46 46),Z2806,Z2806⟩,⟨Z3619,(R Z6991 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,Z7166,(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4741 u72 72) u76 76),(R (R Z7825 u40 40) u104 104),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u42 Z2244 42),(R Z5512 u26 26),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R Z3097 u28 28),(R Z6334 u46 46),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z262,(R Z4074 u76 76),(R Z7292 u82 82),Z262⟩,⟨(R Z1497 u94 94),(R Z4909 u76 76),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5605 u96 96) u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6694 u46 46),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4360 u87 87) u120 120),Z7488,(R u15 Z529 15)⟩,⟨Z1815,(R Z5027 u76 76),Z1815,Z1815⟩,⟨(R u49 Z2610 49),(R Z5758 u120 120),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R Z6858 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z726 15),(R Z4536 u96 96),(R (R Z7734 u40 40) u104 104),(R u15 Z726 15)⟩,⟨(R Z2002 u40 40),Z5181,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6026 u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3668,(R (R Z7020 u40 40) u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R Z7196 u82 82),(R u1 Z44 1)⟩,⟨Z1265,(R (R Z4765 u72 72) u120 120),Z7842,Z1265⟩,⟨Z2260,(R (R Z5534 u26 26) u96 96),Z2260,Z2260⟩,⟨(R u63 Z3140 63),Z6540,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4110 u76 76) u120 120),(R Z7357 u83 83),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z4958 u76 76) u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2501 u104 104),(R Z5661 u96 96),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3269 63),(R (R Z6737 u68 68) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z590 u28 28),(R Z4387 u26 26),(R Z7608 u46 46),(R Z590 u28 28)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5088 u26 26) u87 87),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2706 49),Z5794,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3505,(R (R Z6880 u46 46) u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z750 79),Z4587,Z7754,(R u79 Z750 79)⟩,⟨Z2121,(R (R Z5430 u26 26) u87 87),Z2121,Z2121⟩,⟨(R u113 Z2958 113),(R Z6090 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3716,(R Z7047 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z3980 u72 72),(R Z7248 u82 82),(R (R Z139 u68 68) u83 83)⟩,⟨Z1341,(R (R Z4821 u26 26) u72 72),Z1341,Z1341⟩,⟨(R Z2319 u46 46),(R Z5554 u26 26),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3192,Z6608,Z3192,Z3192⟩⟩,⟨⟨(R u1 Z415 1),Z4153,(R (R Z7396 u83 83) u116 116),(R u1 Z415 1)⟩,⟨(R u42 Z1723 42),(R (R Z4978 u26 26) u76 76),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2529 113),(R Z5706 u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3326,(R (R Z6771 u68 68) u83 83),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z648 79),Z4452,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u79 Z648 79)⟩,⟨Z1906,(R (R Z5112 u26 26) u120 120),Z1906,Z1906⟩,⟨Z2756,(R Z5854 u120 120),Z2756,Z2756⟩,⟨Z3572,(R Z6915 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z788 79),Z4644,Z7770,(R u79 Z788 79)⟩,⟨(R u42 Z2151 42),(R Z5449 u87 87),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3013,Z6166,Z3013,Z3013⟩,⟨Z3761,(R Z7096 u94 94),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R (R Z7152 u40 40) u104 104),(R u1 Z9 1)⟩,⟨Z1037,Z4720,Z7810,Z1037⟩,⟨Z2224,(R Z5486 u87 87),Z2224,Z2224⟩,⟨(R u127 Z3062 127),(R Z6272 u83 83),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4040 u72 72) u120 120),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u65 Z226 65)⟩,⟨Z1456,(R Z4864 u72 72),Z1456,Z1456⟩,⟨Z2388,(R Z5583 u26 26),Z2388,Z2388⟩,⟨(R u63 Z3232 63),(R (R Z6646 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z502,(R Z4330 u87 87),(R (R Z7472 u40 40) u104 104),Z502⟩,⟨Z1796,(R Z5012 u76 76),Z1796,Z1796⟩,⟨(R u49 Z2550 49),(R Z5743 u96 96),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3417,(R (R Z6838 u68 68) u94 94),Z3417,Z3417⟩⟩,⟨⟨Z704,(R Z4514 u96 96),(R Z7722 u94 94),Z704⟩,⟨Z1968,Z5155,Z1968,Z1968⟩,⟨(R u63 Z2815 63),(R Z5958 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3635,Z6996,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R Z7171 u116 116),(R u65 Z31 65)⟩,⟨Z1145,(R (R Z4746 u72 72) u76 76),(R (R (R Z7829 u40 40) u46 46) u104 104),Z1145⟩,⟨Z2248,(R (R Z5521 u26 26) u96 96),Z2248,Z2248⟩,⟨Z3109,Z6412,Z3109,Z3109⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4079 u76 76) u96 96),(R Z7322 u83 83),(R Z271 u22 22)⟩,⟨Z1510,(R Z4913 u76 76),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5614 u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6707 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4364 u87 87),(R Z7586 u94 94),(R u79 Z555 79)⟩,⟨Z1821,(R Z5034 u76 76),Z1821,Z1821⟩,⟨Z2652,(R Z5776 u120 120),Z2652,Z2652⟩,⟨Z3464,(R (R (R Z6863 u40 40) u68 68) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4543 u96 96) u120 120),(R (R Z7741 u40 40) u104 104),(R u15 Z732 15)⟩,⟨(R Z2024 u104 104),(R Z5191 u120 120),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6040 u83 83),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3675,Z7026,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3915 u87 87),(R Z7217 u82 82),(R u65 Z70 65)⟩,⟨Z1273,(R (R Z4801 u72 72) u87 87),(R Z7846 u116 116),Z1273⟩,⟨Z2274,(R (R (R Z5539 u26 26) u96 96) u120 120),Z2274,Z2274⟩,⟨(R u127 Z3154 127),(R (R Z6544 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4120 u76 76),(R (R (R Z7370 u40 40) u83 83) u104 104),(R u79 Z341 79)⟩,⟨(R Z1630 u24 24),(R (R (R Z4963 u76 76) u87 87) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2505 u104 104),(R Z5669 u120 120),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3273 63),(R Z6742 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4412 u26 26) u120 120),(R (R (R Z7614 u40 40) u46 46) u104 104),(R u15 Z620 15)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5093 u87 87),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2727 113),Z5809,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3521,(R Z6885 u83 83),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z757 79),Z4604,Z7758,(R u79 Z757 79)⟩,⟨(R Z2130 u106 106),(R Z5435 u87 87),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u42 Z2968 42),Z6110,(R u42 Z2968 42),(R u42 Z2968 42)⟩,⟨Z3722,(R Z7051 u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z159,(R (R Z3996 u26 26) u72 72),(R Z7252 u82 82),Z159⟩,⟨Z1361,(R (R Z4825 u26 26) u72 72),Z1361,Z1361⟩,⟨Z2328,(R Z5558 u26 26),Z2328,Z2328⟩,⟨(R Z3200 u46 46),Z6622,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u65 Z434 65),Z4168,(R Z7434 u94 94),(R u65 Z434 65)⟩,⟨Z1750,(R (R Z4991 u76 76) u96 96),Z1750,Z1750⟩,⟨(R u113 Z2533 113),(R (R Z5714 u96 96) u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,(R Z6785 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z659 79),(R Z4460 u120 120),(R (R Z7694 u94 94) u116 116),(R u79 Z659 79)⟩,⟨Z1920,Z5118,Z1920,Z1920⟩,⟨(R Z2775 u22 22),(R Z5863 u120 120),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3589,(R Z6931 u83 83),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4680,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u42 Z2158 42) u46 46),(R Z5453 u87 87),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R Z3017 u106 106),(R Z6202 u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩,⟨Z3765,(R Z7123 u94 94),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R (R Z7156 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R Z1046 u22 22),(R Z4728 u120 120),Z7817,(R Z1046 u22 22)⟩,⟨Z2235,(R Z5501 u87 87),Z2235,Z2235⟩,⟨Z3073,Z6310,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z237 65),(R Z4048 u72 72),(R (R Z7283 u46 46) u82 82),(R u65 Z237 65)⟩,⟨Z1470,(R Z4871 u72 72),Z1470,Z1470⟩,⟨(R Z2395 u106 106),(R Z5587 u96 96),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3237 63),(R (R Z6650 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4340 u87 87),(R Z7476 u116 116),(R Z510 u106 106)⟩,⟨Z1800,(R (R Z5018 u76 76) u120 120),Z1800,Z1800⟩,⟨(R u113 Z2575 113),(R Z5748 u96 96),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3437,(R Z6842 u68 68),Z3437,Z3437⟩⟩,⟨⟨Z712,(R Z4518 u96 96),(R Z7726 u94 94),Z712⟩,⟨(R Z1972 u104 104),Z5160,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2849 127),(R Z5998 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3644,(R (R Z7002 u40 40) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R (R Z7179 u82 82) u83 83),(R u1 Z36 1)⟩,⟨Z1247,(R (R Z4750 u72 72) u76 76),(R Z7833 u46 46),Z1247⟩,⟨Z2252,(R Z5526 u26 26),Z2252,Z2252⟩,⟨(R Z3118 u116 116),(R Z6438 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4086 u76 76),(R (R (R (R Z7346 u40 40) u83 83) u94 94) u104 104),(R u86 Z290 86)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z4919 u76 76),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R (R Z2476 u40 40) u46 46),(R Z5640 u120 120),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨(R u127 Z3260 127),(R Z6718 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z567,(R (R Z4377 u26 26) u96 96),Z7592,Z567⟩,⟨Z1832,(R Z5045 u76 76),Z1832,Z1832⟩,⟨(R Z2669 u20 20),Z5781,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3489,(R (R (R Z6867 u40 40) u68 68) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z741 15),(R Z4550 u96 96),(R Z7745 u116 116),(R u15 Z741 15)⟩,⟨Z2029,(R (R Z5421 u26 26) u87 87),Z2029,Z2029⟩,⟨(R u113 Z2940 113),Z6066,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3686,Z7030,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3950,(R (R Z7223 u46 46) u82 82),(R u1 Z90 1)⟩,⟨Z1285,(R (R (R Z4810 u72 72) u87 87) u120 120),(R (R Z7850 u46 46) u116 116),Z1285⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5543 u26 26),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3165 127),Z6562,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z364,(R Z4134 u26 26),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),Z364⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z4968 u26 26) u76 76) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),Z5675,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),(R Z6746 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4422,(R Z7623 u46 46),(R u15 Z631 15)⟩,⟨Z1893,(R Z5103 u26 26),Z1893,Z1893⟩,⟨(R u113 Z2738 113),Z5813,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3539,(R (R Z6894 u40 40) u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z761 15),(R Z4612 u120 120),Z7762,(R u15 Z761 15)⟩,⟨Z2135,(R (R Z5440 u87 87) u120 120),Z2135,Z2135⟩,⟨(R u42 Z2982 42),Z6138,(R u42 Z2982 42),(R u42 Z2982 42)⟩,⟨Z3737,(R (R (R Z7061 u40 40) u83 83) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4004 u72 72),(R Z7256 u82 82),(R Z167 u20 20)⟩,⟨(R u92 Z1371 92),(R (R Z4838 u72 72) u96 96),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2340,(R (R Z5563 u26 26) u120 120),Z2340,Z2340⟩,⟨Z3209,(R (R Z6631 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z446 65),(R Z4178 u120 120),(R Z7442 u94 94),(R u65 Z446 65)⟩,⟨(R Z1759 u106 106),(R (R Z4999 u76 76) u120 120),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2537 113),(R Z5719 u96 96),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,(R Z6810 u68 68),Z3359,Z3359⟩⟩,⟨⟨Z677,(R Z4472 u96 96),(R (R Z7702 u94 94) u116 116),Z677⟩,⟨Z1930,(R Z5135 u120 120),Z1930,Z1930⟩,⟨(R Z2779 u22 22),(R Z5872 u120 120),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3602,(R (R Z6964 u40 40) u104 104),Z3602,Z3602⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4688,(R (R Z7791 u46 46) u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2191,(R (R Z5458 u87 87) u96 96),Z2191,Z2191⟩,⟨(R u63 Z3024 63),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3774,Z7129,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R Z7160 u116 116),(R u65 Z23 65)⟩,⟨(R u86 Z1059 86),(R (R (R Z4737 u26 26) u72 72) u76 76),(R (R Z7821 u40 40) u104 104),(R u86 Z1059 86)⟩,⟨Z2240,(R (R Z5507 u87 87) u120 120),Z2240,Z2240⟩,⟨Z3092,(R (R Z6323 u40 40) u104 104),Z3092,Z3092⟩⟩,⟨⟨Z247,(R (R Z4067 u26 26) u76 76),(R (R Z7288 u46 46) u82 82),Z247⟩,⟨Z1493,(R Z4892 u72 72),Z1493,Z1493⟩,⟨(R Z2399 u106 106),(R Z5599 u96 96),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3247 63),Z6666,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4352 u87 87),(R (R Z7483 u46 46) u116 116),(R u15 Z517 15)⟩,⟨Z1811,(R Z5023 u76 76),Z1811,Z1811⟩,⟨(R u49 Z2596 49),(R Z5752 u96 96),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3452,(R (R (R Z6849 u40 40) u68 68) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R Z720 u94 94),(R Z4524 u96 96),(R (R Z7730 u94 94) u116 116),(R Z720 u94 94)⟩,⟨(R Z1976 u104 104),Z5164,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2880 u40 40),(R Z6006 u68 68),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3653,(R (R Z7016 u40 40) u104 104),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R (R Z7191 u82 82) u94 94),(R u1 Z40 1)⟩,⟨(R Z1259 u26 26),(R (R Z4757 u72 72) u96 96),(R (R Z7837 u46 46) u116 116),(R Z1259 u26 26)⟩,⟨(R u42 Z2256 42),(R Z5530 u26 26),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u63 Z3128 63),(R Z6510 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z300,(R Z4098 u76 76),(R (R Z7352 u83 83) u94 94),Z300⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z4954 u76 76) u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2492,(R Z5654 u96 96),Z2492,Z2492⟩,⟨(R u63 Z3265 63),(R (R Z6727 u46 46) u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z586 u28 28),(R Z4381 u26 26),(R (R Z7598 u40 40) u104 104),(R Z586 u28 28)⟩,⟨(R Z1843 u40 40),(R Z5052 u76 76),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2673 u20 20),(R Z5787 u120 120),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3496,(R Z6873 u68 68),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z745 79),Z4576,(R (R (R Z7750 u40 40) u46 46) u104 104),(R u79 Z745 79)⟩,⟨(R u42 Z2089 42),(R (R Z5426 u26 26) u87 87),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u113 Z2952 113),(R (R Z6075 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3707,(R Z7035 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3974 u72 72) u76 76),(R (R Z7243 u82 82) u94 94),(R u1 Z102 1)⟩,⟨(R u92 Z1318 92),(R (R Z4816 u26 26) u72 72),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨Z2295,(R (R Z5548 u26 26) u120 120),Z2295,Z2295⟩,⟨Z3182,(R (R Z6601 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4142,(R (R Z7389 u83 83) u116 116),(R (R Z378 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4973 u26 26) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2525 113),Z5679,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3319,(R (R Z6754 u68 68) u82 82),Z3319,Z3319⟩⟩,⟨⟨Z643,Z4432,(R Z7629 u46 46),Z643⟩,⟨Z1899,(R Z5107 u26 26),Z1899,Z1899⟩,⟨(R u113 Z2745 113),Z5828,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3553,(R Z6907 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z765 15),Z4632,(R Z7766 u116 116),(R u15 Z765 15)⟩,⟨(R u42 Z2144 42),(R Z5444 u87 87),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3002,Z6146,Z3002,Z3002⟩,⟨Z3756,(R Z7071 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4016 u72 72),(R Z7267 u82 82),(R u1 Z200 1)⟩,⟨(R u92 Z1424 92),(R Z4845 u72 72),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2345,(R (R Z5574 u26 26) u120 120),Z2345,Z2345⟩,⟨Z3217,(R (R (R Z6637 u40 40) u46 46) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4314 u26 26) u87 87),(R Z7449 u46 46),(R u65 Z452 65)⟩,⟨(R Z1763 u106 106),(R (R Z5003 u76 76) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2542 49),(R Z5723 u96 96),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3378,(R Z6816 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z688,Z4494,(R (R (R Z7713 u40 40) u94 94) u104 104),Z688⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5140 u96 96),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u86 Z2797 86),Z5903,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3615,(R (R (R Z6985 u40 40) u94 94) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z4698 u120 120),(R (R (R Z7800 u40 40) u104 104) u116 116),(R (R Z888 u20 20) u26 26)⟩,⟨Z2211,(R (R Z5462 u87 87) u96 96),Z2211,Z2211⟩,⟨(R u63 Z3035 63),(R Z6216 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3800,(R Z7133 u46 46),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R Z7141 u46 46),(R u1 Z6 1)⟩,⟨(R Z940 u20 20),(R Z4712 u120 120),Z7807,(R Z940 u20 20)⟩,⟨Z2218,(R Z5477 u87 87),Z2218,Z2218⟩,⟨(R u127 Z3056 127),(R Z6256 u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4034 u72 72),(R (R (R (R Z7274 u40 40) u46 46) u82 82) u104 104),(R u1 Z213 1)⟩,⟨Z1452,(R (R Z4857 u72 72) u96 96),Z1452,Z1452⟩,⟨Z2382,(R Z5580 u26 26),Z2382,Z2382⟩,⟨(R Z3227 u94 94),(R (R (R Z6643 u40 40) u104 104) u116 116),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u42 Z474 42),(R (R Z4325 u87 87) u96 96),(R (R Z7469 u40 40) u104 104),(R u42 Z474 42)⟩,⟨Z1787,(R (R (R Z5009 u76 76) u96 96) u120 120),Z1787,Z1787⟩,⟨(R u49 Z2547 49),(R Z5739 u96 96),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3395,(R (R Z6834 u68 68) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R Z696 u46 46),(R Z4504 u120 120),(R Z7718 u94 94),(R Z696 u46 46)⟩,⟨Z1958,Z5151,Z1958,Z1958⟩,⟨(R u63 Z2808 63),(R Z5943 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3620,Z6993,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R (R Z7167 u46 46) u116 116),(R u65 Z28 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z4742 u72 72) u76 76),(R (R Z7826 u40 40) u104 104),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u42 Z2245 42),(R Z5513 u26 26),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3100,Z6342,Z3100,Z3100⟩⟩,⟨⟨(R Z268 u22 22),(R Z4076 u76 76),(R (R Z7296 u83 83) u94 94),(R Z268 u22 22)⟩,⟨Z1499,(R (R Z4910 u76 76) u96 96),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5606 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6702 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4361 u87 87),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u15 Z531 15)⟩,⟨Z1817,(R Z5028 u76 76),Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z5759,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R (R Z6859 u46 46) u68 68),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z727 15),(R Z4538 u96 96),Z7735,(R u15 Z727 15)⟩,⟨Z2015,(R Z5187 u120 120),Z2015,Z2015⟩,⟨Z2912,Z6030,Z2912,Z2912⟩,⟨Z3670,(R (R Z7021 u40 40) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R Z7197 u82 82),(R u1 Z45 1)⟩,⟨Z1267,(R Z4767 u72 72),(R (R Z7843 u46 46) u116 116),Z1267⟩,⟨Z2261,(R (R Z5536 u26 26) u96 96),Z2261,Z2261⟩,⟨(R u127 Z3151 127),(R (R Z6541 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4112 u76 76) u120 120),(R Z7361 u83 83),(R u15 Z314 15)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z4960 u76 76) u87 87),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R Z2502 u104 104),(R Z5662 u96 96),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3270 63),(R Z6738 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z591 u28 28),(R Z4403 u26 26),(R Z7609 u116 116),(R Z591 u28 28)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5089 u87 87),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2707 49),Z5803,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3506,(R (R Z6881 u68 68) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z751 79),Z4588,(R Z7755 u46 46),(R u79 Z751 79)⟩,⟨Z2122,(R (R Z5432 u87 87) u96 96),Z2122,Z2122⟩,⟨Z2961,Z6094,Z2961,Z2961⟩,⟨Z3718,(R Z7048 u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z146,(R (R Z3990 u72 72) u87 87),(R Z7249 u82 82),Z146⟩,⟨Z1355,(R (R Z4822 u26 26) u72 72),Z1355,Z1355⟩,⟨Z2321,(R Z5555 u26 26),Z2321,Z2321⟩,⟨Z3195,Z6610,Z3195,Z3195⟩⟩,⟨⟨(R u1 Z423 1),Z4155,(R Z7397 u83 83),(R u1 Z423 1)⟩,⟨(R u42 Z1729 42),(R (R Z4980 u76 76) u96 96),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2530 113),Z5707,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3328,(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z656 79),Z4454,(R Z7691 u94 94),(R u79 Z656 79)⟩,⟨Z1911,(R Z5113 u26 26),Z1911,Z1911⟩,⟨Z2764,Z5858,Z2764,Z2764⟩,⟨Z3575,(R (R Z6921 u83 83) u94 94),Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),Z4648,(R (R Z7776 u40 40) u104 104),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨(R u42 Z2152 42),(R Z5450 u87 87),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R Z3014 u106 106),(R Z6182 u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩,⟨Z3762,(R (R Z7100 u40 40) u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R (R Z7153 u40 40) u104 104),(R u1 Z12 1)⟩,⟨Z1038,(R Z4722 u120 120),Z7811,Z1038⟩,⟨Z2225,(R Z5487 u87 87),Z2225,Z2225⟩,⟨(R u127 Z3063 127),(R Z6276 u83 83),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4042 u72 72),(R Z7278 u82 82),(R u65 Z227 65)⟩,⟨Z1457,(R Z4866 u72 72),Z1457,Z1457⟩,⟨Z2389,(R (R Z5584 u26 26) u120 120),Z2389,Z2389⟩,⟨(R u63 Z3233 63),(R (R Z6647 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4332 u87 87),(R (R Z7473 u40 40) u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨Z1797,(R Z5015 u76 76),Z1797,Z1797⟩,⟨(R u49 Z2551 49),(R (R Z5744 u96 96) u120 120),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3418,(R Z6839 u68 68),Z3418,Z3418⟩⟩,⟨⟨Z706,(R Z4515 u96 96),(R (R Z7723 u46 46) u94 94),Z706⟩,⟨Z1969,Z5156,Z1969,Z1969⟩,⟨(R u63 Z2821 63),(R (R Z5962 u68 68) u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3639,(R Z6997 u46 46),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,Z7172,(R u65 Z32 65)⟩,⟨(R Z1153 u24 24),(R (R Z4747 u72 72) u76 76),(R (R (R Z7830 u40 40) u104 104) u116 116),(R Z1153 u24 24)⟩,⟨Z2249,(R Z5522 u26 26),Z2249,Z2249⟩,⟨(R u92 Z3110 92),(R (R Z6422 u40 40) u104 104),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4080 u76 76) u96 96),(R (R Z7343 u83 83) u94 94),(R Z272 u22 22)⟩,⟨Z1516,(R Z4915 u76 76),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5616,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),Z6710,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4366 u87 87),Z7588,(R u79 Z556 79)⟩,⟨Z1822,(R Z5035 u76 76),Z1822,Z1822⟩,⟨Z2653,Z5777,Z2653,Z2653⟩,⟨Z3465,(R (R (R Z6864 u40 40) u68 68) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4544 u96 96) u120 120),Z7742,(R u15 Z733 15)⟩,⟨(R Z2025 u104 104),Z5192,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2927 49),Z6042,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3680,(R Z7027 u46 46),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z3930 u96 96),(R Z7219 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1280,(R (R (R Z4802 u72 72) u87 87) u96 96),(R Z7847 u116 116),Z1280⟩,⟨Z2276,(R (R Z5540 u26 26) u96 96),Z2276,Z2276⟩,⟨(R u127 Z3162 127),Z6548,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4130 u87 87),(R (R (R Z7377 u40 40) u83 83) u104 104),(R u79 Z344 79)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z4964 u76 76) u87 87),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2509 49),Z5670,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),(R Z6743 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4413 u26 26),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u15 Z621 15)⟩,⟨Z1871,(R Z5094 u87 87),Z1871,Z1871⟩,⟨(R u113 Z2731 113),Z5810,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3524,(R Z6890 u94 94),Z3524,Z3524⟩⟩,⟨⟨Z758,Z4606,(R Z7759 u46 46),Z758⟩,⟨(R Z2131 u106 106),(R Z5437 u87 87),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u42 Z2971 42),Z6118,(R u42 Z2971 42),(R u42 Z2971 42)⟩,⟨Z3724,(R Z7052 u82 82),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3998 u72 72),(R (R Z7253 u46 46) u82 82),(R Z162 u20 20)⟩,⟨(R Z1364 u28 28),(R (R Z4827 u72 72) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2329,(R Z5560 u26 26),Z2329,Z2329⟩,⟨(R Z3201 u46 46),Z6626,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u65 Z437 65),Z4172,(R Z7436 u94 94),(R u65 Z437 65)⟩,⟨Z1751,(R Z4992 u76 76),Z1751,Z1751⟩,⟨(R u113 Z2534 113),(R Z5715 u96 96),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3353,(R (R (R Z6786 u40 40) u68 68) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z660 79),Z4464,(R Z7696 u94 94),(R u79 Z660 79)⟩,⟨Z1922,Z5128,Z1922,Z1922⟩,⟨(R Z2776 u22 22),Z5864,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3591,(R (R Z6939 u40 40) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4682 u120 120),(R (R Z7780 u40 40) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u42 Z2159 42) u46 46),(R (R Z5454 u87 87) u96 96),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨Z3018,(R Z6204 u82 82),Z3018,Z3018⟩,⟨Z3767,(R (R Z7124 u46 46) u94 94),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3842,(R (R Z7157 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R Z1048 u22 22),Z4732,(R (R Z7818 u40 40) u104 104),(R Z1048 u22 22)⟩,⟨Z2236,(R (R Z5503 u87 87) u120 120),Z2236,Z2236⟩,⟨Z3082,Z6312,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z238 65),(R Z4052 u76 76),(R (R Z7284 u82 82) u116 116),(R u65 Z238 65)⟩,⟨Z1471,(R Z4872 u72 72),Z1471,Z1471⟩,⟨(R Z2396 u106 106),Z5588,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3238 63),(R (R Z6651 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4346 u87 87),(R Z7480 u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨Z1801,(R Z5019 u76 76),Z1801,Z1801⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z5749 u96 96),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3439,(R Z6843 u68 68),Z3439,Z3439⟩⟩,⟨⟨Z715,(R Z4519 u96 96),(R (R (R Z7727 u46 46) u94 94) u116 116),Z715⟩,⟨(R Z1973 u104 104),Z5161,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R (R Z6002 u40 40) u68 68) u104 104),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3645,(R (R Z7009 u40 40) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),(R u1 Z37 1)⟩,⟨Z1248,(R (R Z4753 u72 72) u87 87),(R Z7834 u116 116),Z1248⟩,⟨(R u42 Z2253 42),(R Z5527 u26 26),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3124,Z6442,Z3124,Z3124⟩⟩,⟨⟨(R u86 Z292 86),(R Z4087 u76 76),(R (R Z7347 u83 83) u94 94),(R u86 Z292 86)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z4920 u76 76),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2477 u46 46),(R Z5647 u120 120),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u127 Z3261 127),(R Z6721 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z574,(R (R Z4378 u26 26) u96 96),(R Z7593 u46 46),Z574⟩,⟨Z1833,(R Z5046 u76 76),Z1833,Z1833⟩,⟨(R Z2670 u20 20),(R Z5783 u120 120),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3491,(R (R (R Z6868 u40 40) u68 68) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z742 79),(R Z4552 u96 96),Z7747,(R u79 Z742 79)⟩,⟨Z2083,(R (R Z5422 u26 26) u87 87),Z2083,Z2083⟩,⟨(R u113 Z2943 113),Z6070,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3688,(R (R Z7031 u46 46) u116 116),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3954,(R (R Z7238 u82 82) u94 94),(R u1 Z91 1)⟩,⟨Z1286,(R (R Z4811 u72 72) u87 87),(R Z7851 u46 46),Z1286⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5545 u26 26),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3166 127),Z6568,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4135 u26 26),(R (R (R Z7381 u40 40) u83 83) u104 104),(R Z375 u40 40)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4969 u26 26) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),Z5676,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6747 u68 68),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z632 15),Z4424,Z7625,(R u15 Z632 15)⟩,⟨Z1894,(R (R Z5104 u26 26) u96 96),Z1894,Z1894⟩,⟨(R u113 Z2739 113),(R Z5814 u120 120),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3540,Z6895,Z3540,Z3540⟩⟩,⟨⟨(R u15 Z762 15),Z4616,(R (R Z7763 u46 46) u116 116),(R u15 Z762 15)⟩,⟨(R u42 Z2138 42),(R Z5441 u87 87),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z2987 u26 26),(R (R Z6142 u40 40) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3738,(R Z7062 u83 83),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4006 u72 72) u96 96),(R (R (R Z7258 u40 40) u82 82) u104 104),Z194⟩,⟨(R u92 Z1377 92),(R Z4839 u72 72),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2342,(R Z5565 u26 26),Z2342,Z2342⟩,⟨Z3211,(R (R Z6634 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z447 65),(R Z4180 u120 120),Z7444,(R u65 Z447 65)⟩,⟨(R Z1760 u106 106),(R Z5000 u76 76),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2538 113),(R Z5720 u96 96),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3372,(R (R (R Z6811 u40 40) u68 68) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z679,Z4480,(R (R (R Z7705 u40 40) u94 94) u104 104),Z679⟩,⟨Z1931,Z5136,Z1931,Z1931⟩,⟨(R u86 Z2788 86),Z5879,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3604,Z6966,Z3604,Z3604⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4692,(R (R Z7797 u40 40) u104 104),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2203,(R (R Z5459 u87 87) u96 96),Z2203,Z2203⟩,⟨(R u63 Z3025 63),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3793,(R (R Z7130 u40 40) u104 104),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,Z7162,(R u65 Z24 65)⟩,⟨(R Z1075 u87 87),(R (R Z4738 u72 72) u76 76),(R (R Z7822 u40 40) u104 104),(R Z1075 u87 87)⟩,⟨Z2241,(R Z5508 u87 87),Z2241,Z2241⟩,⟨(R Z3094 u28 28),(R (R Z6324 u40 40) u104 104),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z249,(R (R Z4068 u26 26) u76 76),(R (R Z7289 u46 46) u82 82),Z249⟩,⟨(R Z1494 u94 94),(R Z4899 u72 72),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2400 u106 106),(R Z5602 u96 96),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3248 127),Z6682,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4354 u87 87),(R Z7485 u46 46),(R u15 Z518 15)⟩,⟨Z1812,(R Z5024 u76 76),Z1812,Z1812⟩,⟨(R u49 Z2597 49),Z5755,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3454,(R Z6851 u68 68),Z3454,Z3454⟩⟩,⟨⟨(R Z721 u94 94),(R Z4530 u96 96),(R (R Z7731 u94 94) u116 116),(R Z721 u94 94)⟩,⟨Z1977,Z5168,Z1977,Z1977⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6014 u46 46) u68 68),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3658,(R (R Z7017 u40 40) u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R Z7192 u82 82),(R u1 Z41 1)⟩,⟨(R Z1260 u26 26),(R Z4758 u72 72),(R Z7838 u46 46),(R Z1260 u26 26)⟩,⟨(R u42 Z2257 42),(R Z5531 u26 26),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u63 Z3136 63),(R (R Z6522 u94 94) u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4100 u76 76),(R Z7354 u83 83),(R u15 Z302 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z4955 u76 76) u87 87) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2493,(R Z5655 u96 96),Z2493,Z2493⟩,⟨(R u63 Z3266 63),(R (R Z6728 u68 68) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z587,(R Z4383 u26 26),(R Z7601 u46 46),Z587⟩,⟨(R Z1844 u40 40),(R (R Z5054 u76 76) u120 120),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2700,Z5788,Z2700,Z2700⟩,⟨Z3498,(R (R Z6875 u68 68) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z747 79),(R Z4578 u120 120),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u79 Z747 79)⟩,⟨(R u42 Z2090 42),(R (R Z5427 u26 26) u87 87),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u113 Z2953 113),Z6078,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3708,(R (R Z7042 u82 82) u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3975 u72 72) u76 76),(R (R (R Z7245 u82 82) u94 94) u116 116),(R u1 Z104 1)⟩,⟨Z1324,(R (R Z4817 u26 26) u72 72),Z1324,Z1324⟩,⟨Z2313,(R Z5550 u26 26),Z2313,Z2313⟩,⟨Z3184,(R (R Z6602 u40 40) u104 104),Z3184,Z3184⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4146 u96 96),(R Z7391 u83 83),(R (R Z379 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4974 u26 26) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2526 113),Z5700,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z645 79),Z4436,(R Z7630 u116 116),(R u79 Z645 79)⟩,⟨Z1900,(R Z5109 u26 26),Z1900,Z1900⟩,⟨Z2750,Z5833,Z2750,Z2750⟩,⟨Z3555,(R Z6909 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z766 15),Z4636,(R Z7767 u116 116),(R u15 Z766 15)⟩,⟨(R u42 Z2145 42),(R Z5445 u87 87),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3004,(R Z6154 u46 46),Z3004,Z3004⟩,⟨Z3758,(R (R Z7075 u40 40) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4018 u72 72),(R (R Z7268 u46 46) u82 82),(R u1 Z201 1)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z4848 u72 72),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2347,(R Z5576 u26 26),Z2347,Z2347⟩,⟨Z3220,(R (R (R Z6638 u40 40) u46 46) u104 104),Z3220,Z3220⟩⟩,⟨⟨Z455,(R (R Z4316 u26 26) u87 87),Z7452,Z455⟩,⟨Z1765,(R (R Z5004 u76 76) u96 96),Z1765,Z1765⟩,⟨(R u49 Z2543 49),(R Z5724 u96 96),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,(R (R Z6829 u68 68) u94 94),Z3380,Z3380⟩⟩,⟨⟨Z692,Z4496,(R (R (R (R Z7714 u40 40) u46 46) u94 94) u104 104),Z692⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5144 u96 96),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u86 Z2798 86),Z5915,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3616,(R Z6986 u94 94),Z3616,Z3616⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z4700 u120 120),(R (R Z7801 u40 40) u104 104),(R (R Z889 u22 22) u26 26)⟩,⟨Z2212,(R (R Z5463 u87 87) u96 96),Z2212,Z2212⟩,⟨(R u63 Z3037 63),(R (R Z6222 u82 82) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3810,(R Z7134 u116 116),Z3810,Z3810⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37395 ok37395)
