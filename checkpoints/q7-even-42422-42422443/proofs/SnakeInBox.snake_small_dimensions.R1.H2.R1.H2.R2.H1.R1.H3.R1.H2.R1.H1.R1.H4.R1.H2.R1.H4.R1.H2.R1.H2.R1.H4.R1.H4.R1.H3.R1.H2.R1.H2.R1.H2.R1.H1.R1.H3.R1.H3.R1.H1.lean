import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s35673 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 118753430536242) (lf 57349)) (node (lf 1564823) (lf 1080977173353726030) (lf 1564823) (lf 1564823)) (node (lf 1513271053890756686) (lf 119861129461846) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980484325) (lf 7453115184498247565320) (lf 16980484325) (lf 16980484325))) (node (node (lf 9740061028098481635332) (lf 3309923) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 58827026571307) (lf 9297861658262689251352) (lf 58827026571307) (lf 58827026571307)) (node (lf 8191327264458147414166) (lf 74773166784520) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986896983) (lf 8560036924712169029644) (lf 7986896983) (lf 7986896983))) (node (node (lf 13892706439) (lf 954870333050617872) (lf 13892706439) (lf 13892706439)) (node (lf 2040001) (lf 8265069172313467502620) (lf 2040001) (lf 2040001)) (node (lf 1826911) (lf 12818546724) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 1062942977795899428) (lf 1056879) (lf 1056879))) (node (node (lf 10330573011789929414664) (lf 11678277678) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15369674949) (lf 138550008840236) (lf 15369674949) (lf 15369674949)) (node (lf 7986798631) (lf 122608834625586) (lf 7986798631) (lf 7986798631)) (node (lf 3408145) (lf 11409260586) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597575) (lf 3260747) (lf 1597575) (lf 1597575)) (node (lf 10805813401) (lf 1080983768276009050) (lf 10805813401) (lf 10805813401)) (node (lf 133604958691475) (lf 8265096221399022469198) (lf 133604958691475) (lf 133604958691475)) (node (lf 16175194287) (lf 747672310303211528) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033517067) (lf 3457393) (lf 5033517067) (lf 5033517067)) (node (lf 24741897609229) (lf 9298023787849274884120) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709622509781) (lf 1004413776973873164) (lf 123709622509781) (lf 123709622509781)) (node (lf 70926621122665) (lf 76971988615180) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 720655664502898824) (lf 954870333587488792) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16980123835) (lf 1080958476085461032) (lf 16980123835) (lf 16980123835)) (node (lf 140752589668568) (lf 1004421475300212774) (lf 140752589668568) (lf 140752589668568)) (node (lf 2056383) (lf 108859436351524) (lf 2056383) (lf 2056383))) (node (node (lf 6107127827) (lf 13087752250) (lf 6107127827) (lf 6107127827)) (node (lf 1035945575395639430) (lf 119858445107246) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960349040680) (lf 1062957271447494724) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522845) (lf 14496235570) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3293523) (lf 4630683653) (lf 4630683653)) (node (lf 24741763391493) (lf 85771570872336) (lf 24741763391493) (lf 24741763391493)) (node (lf 64327135158341) (lf 9298239993616737894484) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107241) (lf 127552476479496) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887580933094851559428) (lf 3375485) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11142328850567594852390) (lf 9298140881439586730008) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1794139) (lf 778260) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 13153894420) (lf 2056315) (lf 2056315))) (node (node (lf 15944596496389) (lf 981874339434151964) (lf 15944596496389) (lf 15944596496389)) (node (lf 16979959965) (lf 14227767336) (lf 16979959965) (lf 16979959965)) (node (lf 1925351) (lf 13154115652) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 93469628776486) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129505521685) (lf 1008911880586788928) (lf 51129505521685) (lf 51129505521685)) (node (lf 8634058124478159274122) (lf 113262180548666) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 1044946171204460618) (lf 7315742763) (lf 7315742763)) (node (lf 3424553) (lf 115462009143366) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208302727) (lf 3244381) (lf 11208302727) (lf 11208302727)) (node (lf 127005875364007) (lf 116557896908816) (lf 127005875364007) (lf 127005875364007)) (node (lf 14497259730) (lf 860280996443275272) (lf 14497259730) (lf 14497259730)) (node (lf 16577880275) (lf 76968230027276) (lf 16577880275) (lf 16577880275))) (node (node (lf 11611119757) (lf 1335363) (lf 11611119757) (lf 11611119757)) (node (lf 30239992635415) (lf 95667980976156) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 129757338238996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 115454895603732) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282175639) (lf 138549404860456) (lf 12282175639) (lf 12282175639)) (node (lf 2105537) (lf 100067101294636) (lf 2105537) (lf 2105537)) (node (lf 7852630117) (lf 14497079384) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 882796791798988838) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 16107462768) (lf 221199) (lf 221199)) (node (lf 61028197556295) (lf 8265096213702441074752) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722662957) (lf 118753631895640) (lf 62129722662957) (lf 62129722662957)) (node (lf 3326259) (lf 15838576720) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 90119) (lf 3260741) (lf 8707908145663846449220) (lf 90119)) (node (lf 8191210140627507527822) (lf 1080980466318344227) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728595) (lf 138552827412566) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 9126969352) (lf 1957999) (lf 1957999))) (node (node (lf 684626317392527492) (lf 3228009) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 58827831894059) (lf 1008889885857480728) (lf 58827831894059) (lf 58827831894059)) (node (lf 1777753) (lf 1062972116733624328) (lf 1777753) (lf 1777753)) (node (lf 16712130803) (lf 765688908641288204) (lf 16712130803) (lf 16712130803))) (node (node (lf 9346855575561) (lf 1080953530431176720) (lf 9346855575561) (lf 9346855575561)) (node (lf 1531963) (lf 9298113862040845713436) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 129749620613156) (lf 778319) (lf 778319)) (node (lf 974959) (lf 13556596772) (lf 974959) (lf 974959))) (node (node (lf 119307280507017) (lf 864791194952532022) (lf 119307280507017) (lf 119307280507017)) (node (lf 1630279) (lf 9298113870836938735660) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 122610042732594) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 93463857479722) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3490127) (lf 1335443) (lf 1335443)) (node (lf 15100813465) (lf 1117015863829921888) (lf 15100813465) (lf 15100813465)) (node (lf 8929206034056162730178) (lf 8265123242996786741326) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040911023) (lf 7305676339897124077576) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 3178869) (lf 13624254603) (lf 13624254603)) (node (lf 1351104630041640972) (lf 119856968712216) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123709622509721) (lf 972854491702034444) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872528070710259515480) (lf 945832895347048460) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 87970662154376) (lf 1008913529116033048) (lf 87970662154376) (lf 87970662154376)) (node (lf 12550774941) (lf 1080959575597105192) (lf 12550774941) (lf 12550774941)) (node (lf 843877) (lf 12819185706) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 127550328799268) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 981886984287633466) (lf 10537361547) (lf 10537361547)) (node (lf 50033081278475) (lf 138550143057966) (lf 50033081278475) (lf 50033081278475)) (node (lf 136905372803303) (lf 1004418178912763974) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473695) (lf 950322) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (node (lf 10773348921001831055364) (lf 864770297587630096) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 64327672078421) (lf 9298167939321234718810) (lf 64327672078421) (lf 64327672078421)) (node (lf 132507124990184) (lf 882780299929878536) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9887652997286160605188) (lf 3359103) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 131403384971431) (lf 9150666008041444212760) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398212635) (lf 122608700391444) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615675) (lf 14093533204) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981046451145187346) (lf 1080953531236483100) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 516151) (lf 16107044904) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 14966898758) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 8707628905994274553894) (lf 17249050849) (lf 17249050849))) (node (node (lf 10478164982626875818004) (lf 13825761358) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15906414733) (lf 131953878499386) (lf 15906414733) (lf 15906414733)) (node (lf 15906726091) (lf 118753631862864) (lf 15906726091) (lf 15906726091)) (node (lf 3391789) (lf 129755660517446) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981061849222) (lf 131951059927056) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1761367) (lf 14966390792) (lf 1761367) (lf 1761367)) (node (lf 68727597867109) (lf 945832893064839180) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5301739535) (lf 734170311808974864) (lf 5301739535) (lf 5301739535)) (node (lf 11437512784544503578646) (lf 7822284264148849655836) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 68725718605909) (lf 516132) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889558125) (lf 7785381908) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282159239) (lf 11544059948) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 105564659515436) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 1826908) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 1044926379995037734) (lf 3350935) (lf 3350935))) (node (node (lf 778255) (lf 16644595832) (lf 778255) (lf 778255)) (node (lf 100949364644899552838074382) (lf 117661569302606) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429734148749317144620) (lf 122610042962008) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3391803) (lf 129756465823826) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 972888577971781706) (lf 1106053)) (node (lf 4362346525) (lf 1008923975214694486) (lf 4362346525) (lf 4362346525)) (node (lf 102158438020456222141603906) (lf 138553095848026) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7449960495) (lf 74774575480840) (lf 7449960495) (lf 7449960495))) (node (node (lf 83572548509830) (lf 3244397) (lf 83572548509830) (lf 83572548509830)) (node (lf 129204361732267) (lf 7822194189957278826520) (lf 129204361732267) (lf 129204361732267)) (node (lf 66526963769431) (lf 1004393985764278284) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880279) (lf 111060070252556) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035172900632860393480) (lf 878296495538143256) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11585104751532957843482) (lf 9298167905236374257692) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827023) (lf 12819152934) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 753700) (lf 2105595) (lf 2105595))) (node (node (lf 14563942553) (lf 954870335600754742) (lf 14563942553) (lf 14563942553)) (node (lf 12027736546106338197510) (lf 9150593961442522431532) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781959) (lf 129757338239026) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 1062942977796210730) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3244369) (lf 872488965) (lf 872488965)) (node (lf 8265006124671490523280) (lf 1135039058432458864) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8929206034056095482002) (lf 8265123246295321624660) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 62129856946281) (lf 9127215112) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624369291) (lf 3252619) (lf 13624369291) (lf 13624369291)) (node (lf 11611234445) (lf 138548666662936) (lf 11611234445) (lf 11611234445)) (node (lf 136903762026649) (lf 1062972117002059788) (lf 136903762026649) (lf 136903762026649)) (node (lf 136905775456473) (lf 294932) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3422724115) (lf 774708756574732316) (lf 3422724115) (lf 3422724115)) (node (lf 1581213) (lf 864793387331960872) (lf 1581213) (lf 1581213)) (node (lf 942183) (lf 1004413778987139114) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 115456506216484) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111123) (lf 1116994973108994106) (lf 14698111123) (lf 14698111123)) (node (lf 12175328519691862294538) (lf 105565330604086) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 131957033582820) (lf 1062958370959122502) (lf 131957033582820) (lf 131957033582820)) (node (lf 3195173) (lf 115461874925636) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3227993) (lf 1543577607) (lf 1543577607)) (node (lf 56628003282983) (lf 1134986279256391696) (lf 56628003282983) (lf 56628003282983)) (node (lf 64327403610133) (lf 1564767) (lf 64327403610133) (lf 64327403610133)) (node (lf 1990771) (lf 8707773004689676255240) (lf 1990771) (lf 1990771))) (node (node (lf 11610988683) (lf 3473791) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176664260774) (lf 10469310492) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825607806998102042) (lf 14965932052) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599019) (lf 15838576660) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 102265520603176) (lf 1237015) (lf 1237015)) (node (lf 1564855) (lf 1008922871206674472) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 655423) (lf 1990819) (lf 1990819)) (node (lf 17248952513) (lf 111061815083046) (lf 17248952513) (lf 17248952513))) (node (node (lf 10537361549) (lf 14228676692) (lf 10537361549) (lf 10537361549)) (node (lf 15839346828) (lf 116561118134336) (lf 15839346828) (lf 15839346828)) (node (lf 16846250187) (lf 12818743376) (lf 16846250187) (lf 16846250187)) (node (lf 3408175) (lf 13556744266) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1122313) (lf 3473761) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 8265096187314162008080) (lf 57727112241161) (lf 57727112241161)) (node (lf 65426781003847) (lf 891817738707189768) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724918087124272316500) (lf 76969169682444) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5301985295) (lf 774708755769425936) (lf 5301985295) (lf 5301985295)) (node (lf 1107989974220062870) (lf 117658213859356) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332555767837) (lf 14965686308) (lf 53332555767837) (lf 53332555767837)) (node (lf 14020102025499227553884) (lf 945847186716147748) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1253401) (lf 963864889196724268) (lf 1253401) (lf 1253401)) (node (lf 1663171) (lf 9298023798844391161900) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 15571083368) (lf 15906676933) (lf 15906676933)) (node (lf 3326217) (lf 91267250487334) (lf 3326217) (lf 3326217))) (node (node (lf 1319055) (lf 16913031292) (lf 1319055) (lf 1319055)) (node (lf 999912930287337614) (lf 136353267253326) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175177963) (lf 14966227036) (lf 16175177963) (lf 16175177963)) (node (lf 3522875) (lf 129756868477016) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 115456506298450) (lf 1597573)) (node (lf 6509830169) (lf 1135024764781297750) (lf 6509830169) (lf 6509830169)) (node (lf 133605092925651) (lf 136355548954736) (lf 133605092925651) (lf 133605092925651)) (node (lf 110620845065368920025317422) (lf 972852292208590856) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5033271307) (lf 3211631) (lf 5033271307) (lf 5033271307)) (node (lf 8633859947400709554314) (lf 95667712540696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53332287332377) (lf 12818939916) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577650871) (lf 9395994636) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035389081661512712200) (lf 10939990040) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1126004372998013082) (lf 927836086473162792) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332555800609) (lf 1004411579695415334) (lf 53332555800609) (lf 53332555800609)) (node (lf 2105535) (lf 1044942872669356068) (lf 2105535) (lf 2105535))) (node (node (lf 1946378259) (lf 1080963977066709046) (lf 1946378259) (lf 1946378259)) (node (lf 127007486173319) (lf 105564793733166) (lf 127007486173319) (lf 127007486173319)) (node (lf 1908841) (lf 972885278027612228) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 13153894450) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3162451) (lf 1409392645) (lf 1409392645)) (node (lf 352291) (lf 9150269686876188377104) (lf 352291) (lf 352291)) (node (lf 64327403610195) (lf 8855446078252865290324) (lf 64327403610195) (lf 64327403610195)) (node (lf 70926084153425) (lf 9127460872) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 15944059559947) (lf 3506553) (lf 15944059559947) (lf 15944059559947)) (node (lf 129753983303820) (lf 8265105198911463276568) (lf 129753983303820) (lf 129753983303820)) (node (lf 9150593986187843240088) (lf 122606686879764) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 17249018089) (lf 7784923156) (lf 17249018089) (lf 17249018089))) (node (node (lf 14161207443) (lf 10940022812) (lf 14161207443) (lf 14161207443)) (node (lf 16980123805) (lf 12885426216) (lf 16980123805) (lf 16980123805)) (node (lf 1925349) (lf 1062972119015325738) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 7785381924) (lf 8658034801) (lf 8658034801))) (node (node (lf 8043618171440365453450) (lf 13087801408) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13893197963) (lf 123157516910646) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 945866978798223434) (lf 1925227) (lf 1925227)) (node (lf 3326245) (lf 129755526299716) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617434119) (lf 3440987) (lf 2617434119) (lf 2617434119)) (node (lf 88859811084653856798556166) (lf 102264245534736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327135043605) (lf 74773166194696) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896947) (lf 945830696323792904) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537279629) (lf 10939293736) (lf 10537279629) (lf 10537279629)) (node (lf 32439284424723) (lf 94568469331996) (lf 32439284424723) (lf 32439284424723)) (node (lf 1126021967331868874) (lf 122610042732564) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846315707) (lf 107758314094612) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 548904) (lf 5838675991) (lf 5838675991)) (node (lf 175930450911294) (lf 1008923970718318632) (lf 175930450911294) (lf 175930450911294)) (node (lf 7315726437) (lf 14094426194) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 127554489745446) (lf 3187075) (lf 3187075))) (node (node (lf 270359) (lf 14631329882) (lf 270359) (lf 270359)) (node (lf 44535523139655) (lf 131954281152576) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941613) (lf 1044950569250971730) (lf 1941613) (lf 1941613)) (node (lf 3522863) (lf 14093533264) (lf 3522863) (lf 3522863)))) (node (node (node (lf 22541666230281) (lf 3162467) (lf 22541666230281) (lf 22541666230281)) (node (lf 1333122667058069512) (lf 85772107743256) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 103367511432038939215052822) (lf 105012487913480) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147507) (lf 76971988254732) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892722831) (lf 10939924496) (lf 13892722831) (lf 13892722831)) (node (lf 12953510041) (lf 136349911810076) (lf 12953510041) (lf 12953510041)) (node (lf 12839366271999406669852) (lf 14965932068) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249050861) (lf 909820588183601188) (lf 17249050861) (lf 17249050861))) (node (node (lf 48929945329673) (lf 1080958479508570156) (lf 48929945329673) (lf 48929945329673)) (node (lf 1459212463387459588) (lf 119858310889516) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7986815079) (lf 1564788) (lf 7986815079) (lf 7986815079)) (node (lf 3260685) (lf 111062083518506) (lf 3260685) (lf 3260685))) (node (node (lf 1269903) (lf 981897979403911246) (lf 1269903) (lf 1269903)) (node (lf 62128917192783) (lf 123159530176596) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823917) (lf 630578717038575624) (lf 132507057823917) (lf 132507057823917)) (node (lf 3440961) (lf 950364) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 7969939303522319876164) (lf 90117)) (node (lf 1826967) (lf 1135020366734786638) (lf 1826967) (lf 1826967)) (node (lf 1513262256791076880) (lf 123159664394326) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 15906676909) (lf 8559919828922833928200) (lf 15906676909) (lf 15906676909))) (node (node (lf 9740061028098951421956) (lf 3342691) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 32438613270539) (lf 774702701744554008) (lf 32438613270539) (lf 32438613270539)) (node (lf 9076798002144061571222) (lf 1044909887320743944) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986896951) (lf 93467883945996) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892968591) (lf 963859940119330832) (lf 13892968591) (lf 13892968591)) (node (lf 2039961) (lf 8043735265026314502172) (lf 2039961) (lf 2039961)) (node (lf 794719) (lf 6376095780) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 409636) (lf 1056863) (lf 1056863))) (node (node (lf 10330573015638421454856) (lf 13087653934) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 14295801989) (lf 8265069181109560524844) (lf 14295801989) (lf 14295801989)) (node (lf 6912794663) (lf 122609103093810) (lf 6912794663) (lf 6912794663)) (node (lf 3440913) (lf 127554758180906) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1204363) (lf 3293515) (lf 1204363) (lf 1204363)) (node (lf 10805813393) (lf 1135026963804553306) (lf 10805813393) (lf 10805813393)) (node (lf 133605361377491) (lf 8855392031758801862734) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040943823) (lf 8707610875103090622472) (lf 16040943823) (lf 16040943823))) (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964965) (lf 113259898847256) (lf 59926403964965) (lf 59926403964965)) (node (lf 136903762043093) (lf 122604942393356) (lf 136903762043093) (lf 136903762043093)) (node (lf 66528306077785) (lf 1062926485121794060) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 79724123619464) (lf 963859940656201752) (lf 79724123619464) (lf 79724123619464)) (node (lf 1532077) (lf 1116987273641295912) (lf 1532077) (lf 1532077)) (node (lf 123709958062240) (lf 122606687322150) (lf 123709958062240) (lf 123709958062240)) (node (lf 2023663) (lf 1062960569982205988) (lf 2023663) (lf 2023663))) (node (node (lf 6107127819) (lf 927843788759089210) (lf 6107127819) (lf 6107127819)) (node (lf 8486466157489704943750) (lf 123156980039726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757368004648) (lf 1062972120760156228) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359007) (lf 753714) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 55528357437477) (lf 7822122127965194256400) (lf 55528357437477) (lf 55528357437477)) (node (lf 46734814781461) (lf 8265123247394833252438) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419347177) (lf 129751499767816) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9887652990688889487364) (lf 3391869) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11142328850567594852366) (lf 8855446045267516456984) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133398278219) (lf 1826836) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615731) (lf 13288128532) (lf 8389615731) (lf 8389615731))) (node (node (lf 46731190542357) (lf 981891931620196380) (lf 46731190542357) (lf 46731190542357)) (node (lf 1135012671697289372) (lf 14362001448) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1990887) (lf 14966882372) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 7305676356389798494246) (lf 8657838145) (lf 8657838145))) (node (node (lf 51129237020685) (lf 1080969474624847936) (lf 51129237020685) (lf 51129237020685)) (node (lf 15906463941) (lf 116560715481146) (lf 15906463941) (lf 15906463941)) (node (lf 7181262891) (lf 1062972121162809418) (lf 7181262891) (lf 7181262891)) (node (lf 3162411) (lf 118760544075846) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3277149) (lf 13355786375) (lf 13355786375)) (node (lf 819750800901554310) (lf 117657408552976) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118761551708356) (lf 9127321608) (lf 118761551708356) (lf 118761551708356)) (node (lf 16846315731) (lf 9395404812) (lf 16846315731) (lf 16846315731))) (node (node (lf 6346382602072256233604) (lf 116561319460899) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65424633258023) (lf 100066027552796) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817045) (lf 14966226964) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 118753430536212) (lf 2072701) (lf 2072701))) (node (node (lf 14429659287) (lf 819749701120606252) (lf 14429659287) (lf 14429659287)) (node (lf 1597507) (lf 7822239236948668891180) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 14496292952) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 8707755006783841157158) (lf 3293443) (lf 3293443))) (node (node (lf 778267) (lf 16107044931) (lf 778267) (lf 778267)) (node (lf 43435743043599) (lf 8855392024062220468288) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930605) (lf 1044953867785855064) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359031) (lf 950352) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155655) (lf 3293509) (lf 1044942873474957380) (lf 155655)) (node (lf 1318945) (lf 1080980471888609364) (lf 1318945) (lf 1318945)) (node (lf 50033618231379) (lf 123159932829786) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211023) (lf 882780298318872584) (lf 7584211023) (lf 7584211023))) (node (node (lf 684626317392527492) (lf 3309929) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 1116976278524985368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53332287348821) (lf 122604674252808) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130791) (lf 9395650572) (lf 16712130791) (lf 16712130791))) (node (node (lf 44531361898509) (lf 1134996725959720976) (lf 44531361898509) (lf 44531361898509)) (node (lf 32439015923739) (lf 8265123215508996046876) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843423) (lf 129757338239012) (lf 1843423) (lf 1843423)) (node (lf 974943) (lf 655396) (lf 974943) (lf 974943))) (node (node (lf 14563877015) (lf 12215148598) (lf 14563877015) (lf 14563877015)) (node (lf 56630687948871) (lf 8265105209906579554348) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257831) (lf 127556167467058) (lf 15638257831) (lf 15638257831)) (node (lf 3178773) (lf 8707755008982864412714) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3539279) (lf 1597587) (lf 1597587)) (node (lf 12953329809) (lf 1117015865977405536) (lf 12953329809) (lf 12953329809)) (node (lf 8043744303020015894674) (lf 9298239990318203011150) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040714415) (lf 7453250292487068925960) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 3277173) (lf 11476787339) (lf 11476787339)) (node (lf 1351139264859291684) (lf 123155503644696) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 136903762043033) (lf 1004421473555382284) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466164312) (lf 8707836057283482812428) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1204243) (lf 1116982327987077144) (lf 1204243) (lf 1204243)) (node (lf 16980074669) (lf 837769590141796392) (lf 16980074669) (lf 16980074669)) (node (lf 876645) (lf 11409285162) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 129749620490276) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 1008908582051905594) (lf 12550643867) (lf 12550643867)) (node (lf 12175328519692063694914) (lf 8265096203806836424750) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136905372803301) (lf 1004421477447696454) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490079) (lf 108864805060676) (lf 3490079) (lf 3490079)))) (node (node (node (lf 107761535877253) (lf 3539287) (lf 107761535877253) (lf 107761535877253)) (node (lf 10773348923200854310916) (lf 9664004112) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51133264076821) (lf 9150666047623862812768) (lf 51133264076821) (lf 51133264076821)) (node (lf 140753663541484) (lf 8560172030501967134728) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 95117487743115) (lf 3383707) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384971407) (lf 9298275989428408090648) (lf 131403384971407) (lf 131403384971407)) (node (lf 104575551798932480008470554) (lf 122608834625556) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255332443) (lf 14496235540) (lf 8255332443) (lf 8255332443))) (node (node (lf 10182981044251920580612) (lf 1116982328255512604) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 516143) (lf 16643981352) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 13557555274) (lf 1925315) (lf 1925315)) (node (lf 17249018097) (lf 11140481062) (lf 17249018097) (lf 17249018097))) (node (node (lf 10478164982626875817996) (lf 13826023502) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15839346884) (lf 138550948364346) (lf 15839346884) (lf 15839346884)) (node (lf 15906726059) (lf 122610042732624) (lf 15906726059) (lf 15906726059)) (node (lf 3440941) (lf 13288505414) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 13355901063) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 136349106503696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48934106587207) (lf 105012487667720) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727597867093) (lf 76971988123660) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154239499) (lf 878285499884830736) (lf 3154239499) (lf 3154239499)) (node (lf 11437512784544503480342) (lf 8265006121918684200988) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 51133398294557) (lf 1564708) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 11140382756) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642887) (lf 13087637548) (lf 14429642887) (lf 14429642887)) (node (lf 680003) (lf 7822284272944942678060) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 15570108479) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 1062940778772955174) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572614215221262) (lf 16912449571) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405532717255) (lf 119860592590926) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314407980) (lf 127556167467100) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3440955) (lf 14093811794) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 111058459787338) (lf 1138821)) (node (lf 6509830173) (lf 1008923977362178134) (lf 6509830173) (lf 6509830173)) (node (lf 102158438002440724053245970) (lf 131956428636256) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7449927759) (lf 9127100424) (lf 7449927759) (lf 7449927759))) (node (node (lf 83572548509828) (lf 3260781) (lf 83572548509828) (lf 83572548509828)) (node (lf 129205167055019) (lf 8264916047727113371672) (lf 129205167055019) (lf 129205167055019)) (node (lf 53332287348761) (lf 860280996711710732) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880247) (lf 9395896332) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389073414974177288) (lf 819744752580083736) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12550758555) (lf 819749693805658152) (lf 12550758555) (lf 12550758555)) (node (lf 1843297) (lf 14966636582) (lf 1843297) (lf 1843297)) (node (lf 2105591) (lf 15570108452) (lf 2105591) (lf 2105591))) (node (node (lf 14563877001) (lf 963870386754863158) (lf 14563877001) (lf 14563877001)) (node (lf 12027736550504384708614) (lf 9298167914032467279916) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 14966226994) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 93466273644586) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409359877) (lf 3260753) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 1135043456478969976) (lf 1335331) (lf 1335331)) (node (lf 1744981) (lf 8855419056655101018196) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 107761266884616) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13624500363) (lf 3375481) (lf 13624500363) (lf 13624500363)) (node (lf 15906218155) (lf 9298086838244058185752) (lf 15906218155) (lf 15906218155)) (node (lf 136904298930329) (lf 122604942688268) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712130793) (lf 107756703219732) (lf 16712130793) (lf 16712130793))) (node (node (lf 5570207763) (lf 819744752848519196) (lf 5570207763) (lf 5570207763)) (node (lf 2072769) (lf 12482723880) (lf 2072769) (lf 2072769)) (node (lf 942187) (lf 105014769614890) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 118753430536228) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627467) (lf 1135009371618508858) (lf 12550627467) (lf 12550627467)) (node (lf 99740291233317385788735498) (lf 113261912113206) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355080093924) (lf 122608835002438) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227941) (lf 118760409858116) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3277145) (lf 2617319431) (lf 2617319431)) (node (lf 30239321546759) (lf 94567664025616) (lf 30239321546759) (lf 30239321546759)) (node (lf 64327672045637) (lf 122608834625599) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986913395) (lf 1044909887320621064) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321394720901) (lf 3506559) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 954848888546983964) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407855819) (lf 115455096930324) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 950292) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910035) (lf 105564055535656) (lf 1677910035) (lf 1677910035)) (node (lf 1564847) (lf 1080980466318344232) (lf 1564847) (lf 1564847)) (node (lf 1597603) (lf 1564752) (lf 1597603) (lf 1597603)) (node (lf 17248821441) (lf 11140726822) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805813389) (lf 14362632278) (lf 10805813389) (lf 10805813389)) (node (lf 129755929673868) (lf 117660629778496) (lf 129755929673868) (lf 129755929673868)) (node (lf 16846250155) (lf 14966227024) (lf 16846250155) (lf 16846250155)) (node (lf 3440943) (lf 127556905664586) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13745036271623) (lf 3490145) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727112224777) (lf 9150539902853831098384) (lf 57727112224777) (lf 57727112224777)) (node (lf 103367511432038939215151174) (lf 1004411577682149384) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13724936101522781798484) (lf 882782497342259212) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9731956875) (lf 819744752043212816) (lf 9731956875) (lf 9731956875)) (node (lf 1581239) (lf 119857237147676) (lf 1581239) (lf 1581239)) (node (lf 68725987057693) (lf 122608700391460) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020088513050675347548) (lf 1062940778772611108) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 13745439023113) (lf 981879287706239020) (lf 13745439023113) (lf 13745439023113)) (node (lf 1728707) (lf 113261241024556) (lf 1728707) (lf 1728707)) (node (lf 129757943210180) (lf 15839256684) (lf 129757943210180) (lf 129757943210180)) (node (lf 3178765) (lf 11408916522) (lf 3178765) (lf 3178765))) (node (node (lf 1564833) (lf 954876383787122766) (lf 1564833) (lf 1564833)) (node (lf 1071978770998050958) (lf 138552290541646) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980484331) (lf 1062977062656868447) (lf 16980484331) (lf 16980484331)) (node (lf 3350935) (lf 14496464984) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 1044953867785830488) (lf 1138823)) (node (lf 4362346513) (lf 1135024762163740739) (lf 4362346513) (lf 4362346513)) (node (lf 118211795902611) (lf 138554572243056) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175194347) (lf 74772964999176) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885804043) (lf 3285391) (lf 2885804043) (lf 2885804043)) (node (lf 8633913990596238000266) (lf 102264782405656) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 66526426865689) (lf 9396019212) (lf 66526426865689) (lf 66526426865689)) (node (lf 2039929) (lf 127552744914956) (lf 2039929) (lf 2039929))) (node (node (lf 79724190736521) (lf 13087473688) (lf 79724190736521) (lf 79724190736521)) (node (lf 1581243) (lf 954857684640038952) (lf 1581243) (lf 1581243)) (node (lf 106390194929471084095537184) (lf 1004413778718703654) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056439) (lf 1062957271447273508) (lf 2056439) (lf 2056439))) (node (node (lf 3959660571) (lf 1135007172595253302) (lf 3959660571) (lf 3959660571)) (node (lf 1035945575865442498) (lf 113261375242286) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66527500754985) (lf 1004421477313478724) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391773) (lf 13556596786) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3195219) (lf 2483134469) (lf 2483134469)) (node (lf 417827) (lf 9297843639466133225488) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 9150593983432754987092) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380161132323242088) (lf 115457848393736) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 24740152582155) (lf 3539321) (lf 24740152582155) (lf 24740152582155)) (node (lf 1433647) (lf 9150548914451132366872) (lf 1433647) (lf 1433647)) (node (lf 1117012018962530456) (lf 122606955347988) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 17249018073) (lf 11140382740) (lf 17249018073) (lf 17249018073))) (node (node (lf 14161240211) (lf 13087506460) (lf 14161240211) (lf 14161240211)) (node (lf 1417373) (lf 954868679756480552) (lf 1417373) (lf 1417373)) (node (lf 1990885) (lf 1564722) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 1062977062656868388) (lf 8658034785) (lf 8658034785))) (node (node (lf 1286173) (lf 927847087293972544) (lf 1286173) (lf 1286173)) (node (lf 15772377291) (lf 131953610063926) (lf 15772377291) (lf 15772377291)) (node (lf 7449976939) (lf 972888576562495562) (lf 7449976939) (lf 7449976939)) (node (lf 3162407) (lf 13154287684) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 4765048839) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 105562780467216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119311307530437) (lf 74773166325768) (lf 119311307530437) (lf 119311307530437)) (node (lf 8255332435) (lf 8560262102494514708488) (lf 8255332435) (lf 8255332435))) (node (node (lf 11611021453) (lf 94568939282476) (lf 11611021453) (lf 11611021453)) (node (lf 11289920813158002606098) (lf 7822194192156302082076) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 999919527894007962) (lf 6376095764) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846250203) (lf 1044942872669356052) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 1597480) (lf 5838921751) (lf 5838921751)) (node (lf 1441222253865320480) (lf 1117015860944044072) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852597349) (lf 14093639762) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 129753513033766) (lf 3219847) (lf 3219847))) (node (node (lf 270351) (lf 15033720928) (lf 270351) (lf 270351)) (node (lf 61028331806795) (lf 136352327729216) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727060930667) (lf 1062964968028889170) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162419) (lf 14496235600) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79790579942186610048679940) (lf 3195235) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 8043483061248158040088) (lf 1400875) (lf 1400875)) (node (lf 119311441748167) (lf 122604673957896) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147495) (lf 1044912086343516172) (lf 8121147495) (lf 8121147495))) (node (node (lf 11745222795) (lf 13087408144) (lf 11745222795) (lf 11745222795)) (node (lf 16711688375) (lf 138548935098396) (lf 16711688375) (lf 16711688375)) (node (lf 12839492374438441861148) (lf 115455096930340) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 140754468946156) (lf 93463857414180) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 10330320810210796666888) (lf 1116987276527599660) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1459221259480481796) (lf 123156845821996) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274567) (lf 950367) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 11409162282) (lf 3293453) (lf 3293453))) (node (node (lf 1564827) (lf 1008919577168183374) (lf 1564827) (lf 1564827)) (node (lf 53331750412305) (lf 131955623329876) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980517101) (lf 6124949611188743929864) (lf 16980517101) (lf 16980517101)) (node (lf 3473729) (lf 129757942218856) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 8560262135479863541828) (lf 155653)) (node (lf 1564815) (lf 963886881576763476) (lf 1564815) (lf 1564815)) (node (lf 1513271052884099088) (lf 131955757547606) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980484269) (lf 8707493781512778776584) (lf 16980484269) (lf 16980484269))) (node (node (lf 84122371432583) (lf 3178857) (lf 84122371432583) (lf 84122371432583)) (node (lf 58827831877675) (lf 10200875032) (lf 58827831877675) (lf 58827831877675)) (node (lf 9076798002144061472918) (lf 1062954524547579912) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 765688907835981836) (lf 7986798647) (lf 7986798647))) (node (node (lf 7600842263877932630150) (lf 981874338628845584) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711688345) (lf 8265096193911231774748) (lf 16711688345) (lf 16711688345)) (node (lf 778331) (lf 14966030372) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 13153894436) (lf 1007735) (lf 1007735))) (node (node (lf 10330573015638421438472) (lf 954870335063883822) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 15369543813) (lf 7896161321232462676012) (lf 15369543813) (lf 15369543813)) (node (lf 16040927463) (lf 14965932082) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 129753781469226) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335435) (lf 3342667) (lf 1335435) (lf 1335435)) (node (lf 15100813469) (lf 1080987066810892384) (lf 15100813469) (lf 15100813469)) (node (lf 120410953375891) (lf 9150539936938691559502) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040943791) (lf 93467615510536) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403029131) (lf 3506545) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964941) (lf 116558433779736) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311441764505) (lf 945832893937762316) (lf 119311441764505) (lf 119311441764505)) (node (lf 113643749955258445950943320) (lf 76973599227916) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 87970662170764) (lf 963877532842246168) (lf 87970662170764) (lf 87970662170764)) (node (lf 1532061) (lf 1135001672419213352) (lf 1532061) (lf 1532061)) (node (lf 140752589668512) (lf 1044957720237375526) (lf 140752589668512) (lf 140752589668512)) (node (lf 2023647) (lf 111058459639844) (lf 2023647) (lf 2023647))) (node (node (lf 6107389979) (lf 927848738104918074) (lf 6107389979) (lf 6107389979)) (node (lf 1663051) (lf 131953073193006) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044840) (lf 122608700784708) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3408159) (lf 15570108466) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (node (lf 10773096719422698307588) (lf 8855139796094808195088) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 64327135158293) (lf 9150593984532266614870) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153054011731837160) (lf 9127755784) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9887652997286160605194) (lf 3416479) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11142328850567594819598) (lf 9150593950447406153752) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 67626206978131) (lf 14965686292) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615723) (lf 13556596756) (lf 8389615723) (lf 8389615723))) (node (node (lf 10182728842672787832836) (lf 1008895937198424092) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 532543) (lf 14630469672) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 13289119814) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 7453250308979743342630) (lf 17249050873) (lf 17249050873))) (node (node (lf 10477894764999764770828) (lf 1116998271643877440) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13624713357) (lf 119859250413626) (lf 13624713357) (lf 13624713357)) (node (lf 16040960235) (lf 122609103437898) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 13288308806) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208351879) (lf 3293533) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981531652258) (lf 119856431841296) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14295908548) (lf 12818907144) (lf 14295908548) (lf 14295908548)) (node (lf 137455464243410) (lf 882782497342128140) (lf 137455464243410) (lf 137455464243410))) (node (node (lf 1171471) (lf 119857706909763) (lf 1171471) (lf 1171471)) (node (lf 65424633258007) (lf 102265050841116) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725987057755) (lf 122606686879780) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732084845) (lf 1044953867785797652) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159251) (lf 837764099630121004) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 9150404810258172526636) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1564764) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 8560199068592405823526) (lf 3318163) (lf 3318163))) (node (node (lf 188431) (lf 16107724912) (lf 188431) (lf 188431)) (node (lf 100949364644900102929465358) (lf 9298167925027583557696) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792429613) (lf 1062968266563772504) (lf 68726792429613) (lf 68726792429613)) (node (lf 3424567) (lf 118761349382226) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 1062957271984472132) (lf 155659)) (node (lf 2214830105) (lf 1117009268907638868) (lf 2214830105) (lf 2214830105)) (node (lf 63228026216531) (lf 131956025983066) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584210991) (lf 945830694041583624) (lf 7584210991) (lf 7584210991))) (node (node (lf 79174032212100) (lf 3178861) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884532266470469812234) (lf 7084324427007554584600) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 66526426882133) (lf 76972189450252) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130775) (lf 107761535320076) (lf 16712130775) (lf 16712130775))) (node (node (lf 44531361882121) (lf 734172511369134104) (lf 44531361882121) (lf 44531361882121)) (node (lf 67623924949035) (lf 9298140883638609985564) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827035) (lf 14966226980) (lf 1827035) (lf 1827035)) (node (lf 909407) (lf 14093533220) (lf 909407) (lf 909407))) (node (node (lf 10805780617) (lf 13087719478) (lf 10805780617) (lf 10805780617)) (node (lf 12027736550504854511682) (lf 9150548925446248644652) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911047) (lf 127550328922162) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 8707773023381373927466) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 1135030262339436640) (lf 15100813457) (lf 15100813457)) (node (lf 8929188018558074372242) (lf 8043744303011894837332) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8855513644349823500462) (lf 765686708812726280) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624270987) (lf 3309941) (lf 13624270987) (lf 13624270987)) (node (lf 1351139264859291660) (lf 131951596797976) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 136904298930389) (lf 76972190040076) (lf 136904298930389) (lf 136904298930389)) (node (lf 13872528070710259417176) (lf 1062926485121892364) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1543675923) (lf 1116999920173121560) (lf 1543675923) (lf 1543675923)) (node (lf 16980074653) (lf 12214255656) (lf 16980074653) (lf 16980074653)) (node (lf 942181) (lf 14966669354) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 7785283620) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698127515) (lf 1008913531397734458) (lf 14698127515) (lf 14698127515)) (node (lf 12175256455500754599946) (lf 9298113871936450363438) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1117024664621465828) (lf 122608834805830) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522847) (lf 111063828348996) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3178841) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 954842291477217296) (lf 1368103) (lf 1368103)) (node (lf 64327403610181) (lf 9298240000213807661152) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753663541480) (lf 882780301540491272) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731940491) (lf 3408255) (lf 9731940491) (lf 9731940491)) (node (lf 131403384938639) (lf 819740897712603164) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825608357357961242) (lf 111057050353684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 753684) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981046450943836164) (lf 1134996726765027356) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581247) (lf 16912449576) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 13556768842) (lf 1925283) (lf 1925283)) (node (lf 17249018081) (lf 107763280150566) (lf 17249018081) (lf 17249018081))) (node (node (lf 10478164980977407000588) (lf 14227767331) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13557596300) (lf 8265096210403906191418) (lf 13557596300) (lf 13557596300)) (node (lf 16040943819) (lf 12818546768) (lf 16040943819) (lf 16040943819)) (node (lf 3457325) (lf 13556645962) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 13356032135) (lf 13356032135)) (node (lf 22542605918217) (lf 138548129792016) (lf 22542605918217) (lf 22542605918217)) (node (lf 65426915254343) (lf 882810539452432392) (lf 65426915254343) (lf 65426915254343)) (node (lf 112434676557187077582389332) (lf 747674506507878412) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301723147) (lf 734172510832263184) (lf 5301723147) (lf 5301723147)) (node (lf 12282290327) (lf 113260167282716) (lf 12282290327) (lf 12282290327)) (node (lf 68725718605853) (lf 778276) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227619436) (lf 882796790993436708) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14429905047) (lf 927836092177694764) (lf 14429905047) (lf 14429905047)) (node (lf 1614019) (lf 8265006130714777223212) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 15570821224) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 972868785151868966) (lf 3211529) (lf 3211529))) (node (node (lf 1319067) (lf 16912769148) (lf 1319067) (lf 1319067)) (node (lf 113813078204559) (lf 123159127523406) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788191944845590572) (lf 127550328922204) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3473723) (lf 14496268376) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 129749620588624) (lf 1204357)) (node (lf 2214797329) (lf 1117010366271782998) (lf 2214797329) (lf 2214797329)) (node (lf 102158438020455122562727954) (lf 136354475212896) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7449927727) (lf 882780298319003656) (lf 7449927727) (lf 7449927727))) (node (node (lf 1138699) (lf 3309933) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 9150359763266782461976) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 66526426882073) (lf 765688908842614796) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781975) (lf 115458116829196) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035389081661512728588) (lf 837759151089598488) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16845856939) (lf 864785690750451752) (lf 16845856939) (lf 16845856939)) (node (lf 53332555800657) (lf 122606686978086) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105583) (lf 15838576676) (lf 2105583) (lf 2105583))) (node (node (lf 972865490711134344) (lf 981884785264377910) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 127008023109831) (lf 7822239238048180518958) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 1004411581708681284) (lf 15503777959) (lf 15503777959)) (node (lf 3424537) (lf 8707836073776157229098) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3293521) (lf 2483101701) (lf 2483101701)) (node (lf 303139) (lf 5756068777307456864272) (lf 303139) (lf 303139)) (node (lf 51133264076883) (lf 9150566961834990714964) (lf 51133264076883) (lf 51133264076883)) (node (lf 62129856913489) (lf 108860778528776) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 8043735262827291246616) (lf 130303739125901) (lf 130303739125901)) (node (lf 1117015867454570708) (lf 6375637012) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16712130777) (lf 115454224138260) (lf 16712130777) (lf 16712130777))) (node (node (lf 3422740499) (lf 837759151358033948) (lf 3422740499) (lf 3422740499)) (node (lf 12953428125) (lf 954865381221548072) (lf 12953428125) (lf 12953428125)) (node (lf 106994141370981130044981282) (lf 93464864456746) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 1062968266563715108) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111115) (lf 12885426211) (lf 14698111115) (lf 14698111115)) (node (lf 14698537163) (lf 116560447045686) (lf 14698537163) (lf 14698537163)) (node (lf 136355549880550) (lf 111063492853834) (lf 136355549880550) (lf 136355549880550)) (node (lf 3260709) (lf 13154091076) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 4764803079) (lf 4764803079)) (node (lf 56628540153895) (lf 95667175669776) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132995510293) (lf 122609103093823) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852679251) (lf 1062924286098538504) (lf 7852679251) (lf 7852679251))) (node (node (lf 95117487743109) (lf 3539327) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664227982) (lf 1008892084880736284) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410684874907) (lf 122609640030228) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 945863679390810132) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910023) (lf 327715) (lf 1677910023) (lf 1677910023)) (node (lf 1581121) (lf 1117009263874179112) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 778320) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9482761497348356702400) (lf 118758396592166) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 87971467575436) (lf 14362894422) (lf 87971467575436) (lf 87971467575436)) (node (lf 15839297676) (lf 119859653066816) (lf 15839297676) (lf 15839297676)) (node (lf 15772246187) (lf 115455097012306) (lf 15772246187) (lf 15772246187)) (node (lf 3457327) (lf 129755928952906) (lf 3457327) (lf 3457327)))) (node (node (node (lf 22541666164743) (lf 3514795) (lf 22541666164743) (lf 22541666164743)) (node (lf 1333122667058085924) (lf 9298113855443775946768) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 103366625961301253300994070) (lf 909832137216704520) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724936103172250566740) (lf 76971182948364) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9731956871) (lf 837759150552727568) (lf 9731956871) (lf 9731956871)) (node (lf 1499289) (lf 123155772080156) (lf 1499289) (lf 1499289)) (node (lf 68725718556701) (lf 122608834625572) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020102025498824900700) (lf 91267250044964) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 48929945346069) (lf 1008900885470511148) (lf 48929945346069) (lf 48929945346069)) (node (lf 1613893) (lf 116559775957036) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 15838576735) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 107763548586026) (lf 3195149) (lf 3195149))) (node (node (lf 1826977) (lf 963883580894396494) (lf 1826977) (lf 1826977)) (node (lf 1071978770998018190) (lf 117661971955796) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 15906726061) (lf 129757338304620) (lf 15906726061) (lf 15906726061)) (node (lf 3375425) (lf 15570108508) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 1044953868591235160) (lf 1204359)) (node (lf 6509830161) (lf 1008926174237950042) (lf 6509830161) (lf 6509830161)) (node (lf 133605361361107) (lf 138555109113976) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194343) (lf 74774575611912) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885902347) (lf 3375473) (lf 2885902347) (lf 2885902347)) (node (lf 8633913991695749628042) (lf 105563317338136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 66526963769369) (lf 14966423564) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528440393833) (lf 129751768203276) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88520417976457) (lf 927831143637172248) (lf 88520417976457) (lf 88520417976457)) (node (lf 12953542829) (lf 981879282806915112) (lf 12953542829) (lf 12953542829)) (node (lf 106390194929471084095471648) (lf 122606687223846) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056431) (lf 107759924707364) (lf 2056431) (lf 2056431))) (node (node (lf 6107144219) (lf 864793393975787578) (lf 6107144219) (lf 6107144219)) (node (lf 963883583311200390) (lf 116559910174766) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642281) (lf 107758515617860) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473693) (lf 655410) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3227987) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 702640709391581200) (lf 1368227) (lf 1368227)) (node (lf 64327672045651) (lf 9298167936022699835476) (lf 64327672045651) (lf 64327672045651)) (node (lf 13577380161132323242064) (lf 118756383326216) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 15944059559941) (lf 3187075) (lf 15944059559941) (lf 15944059559941)) (node (lf 61026049777679) (lf 8265123213309972791320) (lf 61026049777679) (lf 61026049777679)) (node (lf 1117015867454570648) (lf 516116) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712016089) (lf 11408850964) (lf 16712016089) (lf 16712016089))) (node (node (lf 115459056910483) (lf 927831143905607708) (lf 115459056910483) (lf 115459056910483)) (node (lf 2072749) (lf 1135012667535654952) (lf 2072749) (lf 2072749)) (node (lf 1876163) (lf 1826866) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 127551134302244) (lf 8658034753) (lf 8658034753))) (node (node (lf 15944730714125) (lf 963875884313002048) (lf 15944730714125) (lf 15944730714125)) (node (lf 14698504331) (lf 138550679928886) (lf 14698504331) (lf 14698504331)) (node (lf 8255283307) (lf 1004421477716131914) (lf 8255283307) (lf 8255283307)) (node (lf 3309863) (lf 111063962566726) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120685952352403462) (lf 8265006115321614434320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118761551708356) (lf 122604673597448) (lf 118761551708356) (lf 118761551708356)) (node (lf 8255332403) (lf 8707836055084459556872) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537246853) (lf 102265520676922) (lf 10537246853) (lf 10537246853)) (node (lf 11289920815357025861650) (lf 8043555121041219354652) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1126021967331868826) (lf 127550328922132) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846250171) (lf 6174670868) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893331) (lf 119857706909736) (lf 10268893331) (lf 10268893331)) (node (lf 1441222253865320480) (lf 1135030259721961512) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7047258181) (lf 14966997074) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 11141021734) (lf 3227907) (lf 3227907))) (node (node (lf 778273) (lf 15033983072) (lf 778273) (lf 778273)) (node (lf 44535523139599) (lf 138551351017536) (lf 44535523139599) (lf 44535523139599)) (node (lf 68726792478765) (lf 1062972121699680338) (lf 68726792478765) (lf 68726792478765)) (node (lf 3277107) (lf 753744) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9739988966106397196292) (lf 3228003) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438747504683) (lf 8264843990133075312664) (lf 32438747504683) (lf 32438747504683)) (node (lf 135804250415315) (lf 972852292678778888) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147479) (lf 76973598867468) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 927831143100301328) (lf 13892706443) (lf 13892706443)) (node (lf 16711606425) (lf 7822347314543632957468) (lf 16711606425) (lf 16711606425)) (node (lf 12839492372788973043740) (lf 122609640030244) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056891) (lf 972870983906312228) (lf 1056891) (lf 1056891))) (node (node (lf 84628054144109948558278664) (lf 1116999921515298860) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11953940565910645915652) (lf 131952938975276) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 1826932) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 115460130095146) (lf 3326221) (lf 3326221))) (node (node (lf 1826971) (lf 1008919579315667022) (lf 1826971) (lf 1826971)) (node (lf 62127843434513) (lf 136353669906516) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091565) (lf 76974940848136) (lf 139104396091565) (lf 139104396091565)) (node (lf 3506497) (lf 15570206824) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 548869) (lf 3227973) (lf 107759924904004) (lf 548869)) (node (lf 1826959) (lf 1008922877850550356) (lf 1826959) (lf 1826959)) (node (lf 1513271053890756624) (lf 136353804124246) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 9298240007368016167084) (lf 74769206771720) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 84122371432581) (lf 3211625) (lf 84122371432581) (lf 84122371432581)) (node (lf 32438747488267) (lf 954846689523728408) (lf 32438747488267) (lf 32438747488267)) (node (lf 9076798001593970114710) (lf 1062924286098661384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 7969759128750899150860) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 1008895936393117712) (lf 1187857) (lf 1187857)) (node (lf 136352328237208) (lf 8855392004271011168284) (lf 136352328237208) (lf 136352328237208)) (node (lf 778327) (lf 127550328922148) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 13288128548) (lf 1007727) (lf 1007727))) (node (node (lf 10268893321) (lf 837769597188259894) (lf 10268893321) (lf 10268893321)) (node (lf 1026937276495052932) (lf 8265096202707324796972) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577798375) (lf 122609640030258) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 11409457194) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597579) (lf 3359055) (lf 1597579) (lf 1597579)) (node (lf 10805780625) (lf 1080987068958376032) (lf 10805780625) (lf 10805780625)) (node (lf 133605092909203) (lf 8043744299713359953998) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040911055) (lf 7231889363602151653384) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 3539313) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 117657945423896) (lf 59926403915789) (lf 59926403915789)) (node (lf 136904298930391) (lf 1004418175020449804) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872528070710259515496) (lf 945832893736435724) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 87970662170760) (lf 1008895936929988632) (lf 87970662170760) (lf 87970662170760)) (node (lf 2072763) (lf 11677319208) (lf 2072763) (lf 2072763)) (node (lf 1153045214564909216) (lf 122606687518758) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2023615) (lf 6174670884) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 963872585778118714) (lf 10537361555) (lf 10537361555)) (node (lf 58829979639883) (lf 136351119769646) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860028456) (lf 909835982755938374) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3440927) (lf 15838576690) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221568645) (lf 3473751) (lf 13221568645) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 774698303698042896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51133264076869) (lf 8855446081551400173658) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153054011731837160) (lf 7748515291257270468616) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9887652997285959254020) (lf 3539325) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 96218744414351) (lf 9298167903037351002136) (lf 96218744414351) (lf 96218744414351)) (node (lf 67626206978123) (lf 107758515421204) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615707) (lf 655380) (lf 8389615707) (lf 8389615707))) (node (node (lf 83418980732527781374738436) (lf 1008913529384468508) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516155) (lf 15033172008) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 13288333382) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 765703201487142950) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127537679366701088780) (lf 1135012670153392192) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15906463885) (lf 123157785346106) (lf 15906463885) (lf 15906463885)) (node (lf 16846266603) (lf 122609640030288) (lf 16846266603) (lf 16846266603)) (node (lf 3375405) (lf 127556637229126) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355835527) (lf 3342685) (lf 13355835527) (lf 13355835527)) (node (lf 1035923583015338118) (lf 123154966773776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14497259716) (lf 9127583752) (lf 14497259716) (lf 14497259716)) (node (lf 68727597867123) (lf 76971182817292) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154255887) (lf 138549404860483) (lf 3154255887) (lf 3154255887)) (node (lf 65424633159703) (lf 105563585773596) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332555816989) (lf 122606955348004) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019293) (lf 129749620588564) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14429642899) (lf 864785697394393132) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 102266124582956) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 778332) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 909818391979180070) (lf 3326211) (lf 3326211))) (node (node (lf 778263) (lf 16644333688) (lf 778263) (lf 778263)) (node (lf 100949364644900102929432590) (lf 116562057658446) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314408036) (lf 1062972122102333528) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 14093615186) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 111056849076298) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 981902379597906006) (lf 2214830097) (lf 2214830097)) (node (lf 63227757748243) (lf 136354072559706) (lf 63227757748243) (lf 63227757748243)) (node (lf 7449960527) (lf 74772964868104) (lf 7449960527) (lf 7449960527))) (node (node (lf 83572078723204) (lf 3195245) (lf 83572078723204) (lf 83572078723204)) (node (lf 96218878664843) (lf 94568200896536) (lf 96218878664843) (lf 96218878664843)) (node (lf 48934106603545) (lf 122604942032908) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130743) (lf 108861046964236) (lf 16712130743) (lf 16712130743))) (node (node (lf 44532435656713) (lf 774708756306296856) (lf 44532435656713) (lf 44532435656713)) (node (lf 11585104751532957909018) (lf 8855446047466539712540) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827031) (lf 11140587558) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 14496235556) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 119307817394313) (lf 927841589735833654) (lf 119307817394313) (lf 119307817394313)) (node (lf 12027664488512300269574) (lf 9298140892434703007788) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911015) (lf 129749620613170) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 93464663031850) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (node (lf 15101075617) (lf 1135030259721961539) (lf 15101075617) (lf 15101075617)) (node (lf 8929206032956583854226) (lf 8265105231896812109908) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1974385) (lf 765686709618032648) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 3342709) (lf 11476885643) (lf 11476885643)) (node (lf 1351139264859242508) (lf 136349643374616) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 123709622493337) (lf 1044912086343999500) (lf 123709622493337) (lf 123709622493337)) (node (lf 13872528070710125199448) (lf 76973599326220) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 1812111379) (lf 1134996726496591896) (lf 1812111379) (lf 1812111379)) (node (lf 1581229) (lf 963870381587218472) (lf 1581229) (lf 1581229)) (node (lf 876647) (lf 891817740988891178) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 115454895603748) (lf 2105473) (lf 2105473))) (node (node (lf 12550627475) (lf 1080966176089964602) (lf 12550627475) (lf 12550627475)) (node (lf 12175328513094792527882) (lf 7822257256844736544822) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1117024664621465828) (lf 1044943972181205062) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178789) (lf 13153992772) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3211609) (lf 1006706695) (lf 1006706695)) (node (lf 30239724216359) (lf 1008885487810969616) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933972254741) (lf 122606687084582) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753663525096) (lf 8707754990291166740488) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10537246859) (lf 3441023) (lf 10537246859) (lf 10537246859)) (node (lf 855780147877691534) (lf 864776894657396764) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 104576584825608357357895706) (lf 122609103093780) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 15570108436) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182981046451145187332) (lf 94568939094056) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1564859) (lf 1080977167783411752) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 14966931530) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 108862791794726) (lf 17248952545) (lf 17248952545))) (node (node (lf 10478164982626875768844) (lf 14228414548) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 129755929673868) (lf 113262583201856) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040943787) (lf 129757338239056) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 118760812511306) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 8043735258429244735504) (lf 57727112241189) (lf 57727112241189)) (node (lf 48934106488855) (lf 1004410478170505224) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936103172250681428) (lf 9395535884) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5301723143) (lf 89619861667856) (lf 5301723143) (lf 5301723143)) (node (lf 16577388711) (lf 116558702215196) (lf 16577388711) (lf 16577388711)) (node (lf 68725987057749) (lf 1826852) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020102025499227619420) (lf 91264834125860) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 7896026202252887867526) (lf 954870334929666092) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1630403) (lf 9150449846254446313516) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 15570108511) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 972868786762481702) (lf 3293449) (lf 3293449))) (node (node (lf 1319063) (lf 16912449603) (lf 1319063) (lf 1319063)) (node (lf 1071978770998051014) (lf 131955220676686) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13429788193594314358828) (lf 129749620613212) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3506491) (lf 127557845188696) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 7785381968) (lf 1335429)) (node (lf 4362346521) (lf 1117010368419266646) (lf 4362346521) (lf 4362346521)) (node (lf 120410953392339) (lf 138553498501216) (lf 120410953392339) (lf 120410953392339)) (node (lf 7449731119) (lf 74772159692808) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885787659) (lf 3342701) (lf 2885787659) (lf 2885787659)) (node (lf 8633913991695816810658) (lf 9297933715856727310360) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 66526963769429) (lf 1004396184787566604) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781943) (lf 118756651761676) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035389081661512728584) (lf 864780748853870616) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 16845856923) (lf 11543085096) (lf 16845856923) (lf 16845856923)) (node (lf 70925010313305) (lf 1004410480183771174) (lf 70925010313305) (lf 70925010313305)) (node (lf 2105567) (lf 950308) (lf 2105567) (lf 2105567))) (node (node (lf 1269787) (lf 981891933365026870) (lf 1269787) (lf 1269787)) (node (lf 118211393151111) (lf 7822257252446690033710) (lf 118211393151111) (lf 118211393151111)) (node (lf 9076870068535266164902) (lf 1004418178778546244) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490073) (lf 1062942977796309034) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (node (lf 319523) (lf 83572547584016) (lf 319523) (lf 319523)) (node (lf 48933972369477) (lf 9298140914424935563348) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129722695761) (lf 111059801817096) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 15906218125) (lf 8855392002071987912728) (lf 15906218125) (lf 15906218125)) (node (lf 1008925627905638552) (lf 14965571604) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141303956185305) (lf 6174310420) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5570453523) (lf 864780749122306076) (lf 5570453523) (lf 5570453523)) (node (lf 16980123821) (lf 1008908577555300392) (lf 16980123821) (lf 16980123821)) (node (lf 1892581) (lf 1044928579018416170) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 129749620588580) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698373275) (lf 12886237248) (lf 14698373275) (lf 14698373275)) (node (lf 15772278987) (lf 117659958689846) (lf 15772278987) (lf 15772278987)) (node (lf 136355549880548) (lf 122609103142986) (lf 136355549880548) (lf 136355549880548)) (node (lf 3309861) (lf 127556503011396) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3391835) (lf 4764852231) (lf 4764852231)) (node (lf 56628540137479) (lf 100065222246416) (lf 56628540137479) (lf 56628540137479)) (node (lf 64327672045589) (lf 860264503768612872) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852679219) (lf 8560235080896750436360) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940485) (lf 89620667195420) (lf 9731940485) (lf 9731940485)) (node (lf 8781505959233624260750) (lf 1134992876326158364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407855771) (lf 118753631862804) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 972885277557686292) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 1335336) (lf 3691192343) (lf 3691192343)) (node (lf 175926223028256) (lf 1135023662652096552) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876069) (lf 1826896) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 11140825126) (lf 3162371) (lf 3162371))) (node (node (lf 270363) (lf 14631067738) (lf 270363) (lf 270363)) (node (lf 1695823) (lf 123158187999296) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 122609640112210) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506479) (lf 13556940874) (lf 3506479) (lf 3506479)))) (node (node (node (lf 22541129293829) (lf 3539297) (lf 22541129293829) (lf 22541129293829)) (node (lf 1333122667058085896) (lf 7084252369413516525592) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 103367511432038939215151126) (lf 909801897895477256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 972854491231846412) (lf 2023543) (lf 2023543))) (node (node (lf 11745239183) (lf 864780748316999696) (lf 11745239183) (lf 11745239183)) (node (lf 2039991) (lf 131951865233436) (lf 2039991) (lf 2039991)) (node (lf 12839492374438441861204) (lf 122609103093796) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599021) (lf 11408850980) (lf 16980599021) (lf 16980599021))) (node (node (lf 18143619751945) (lf 1008913530458210348) (lf 18143619751945) (lf 18143619751945)) (node (lf 1459221260487139394) (lf 117659287601196) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449944167) (lf 15839518828) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 108863060230186) (lf 3244301) (lf 3244301))) (node (node (lf 1269911) (lf 963883583041880142) (lf 1269911) (lf 1269911)) (node (lf 8781650092016033906830) (lf 119860995244116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177957) (lf 630578715964833800) (lf 16175177957) (lf 16175177957)) (node (lf 3408193) (lf 15838576732) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 1335431) (lf 1335431)) (node (lf 6510092321) (lf 1008926176385433690) (lf 6510092321) (lf 6510092321)) (node (lf 120410819158163) (lf 8043735292514105196622) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194319) (lf 91268592222216) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033385995) (lf 3408241) (lf 5033385995) (lf 5033385995)) (node (lf 1417261) (lf 8265006119719660945432) (lf 1417261) (lf 1417261)) (node (lf 12691900407449987498068) (lf 909804096918732812) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66528440295513) (lf 9396191244) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 720655664502898824) (lf 927848735823216664) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12953542813) (lf 1008900880973791272) (lf 12953542813) (lf 12953542813)) (node (lf 106390194929471083827036192) (lf 1004418176765280294) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056415) (lf 1062958370958917668) (lf 2056415) (lf 2056415))) (node (node (lf 3959644179) (lf 12483584058) (lf 3959644179) (lf 3959644179)) (node (lf 1035941177349128326) (lf 117659421818926) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196226605860044900) (lf 1044942872669577284) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490077) (lf 14093533234) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3277139) (lf 2483200005) (lf 2483200005)) (node (lf 1400995) (lf 7084252365015470014480) (lf 1400995) (lf 1400995)) (node (lf 51132995624981) (lf 9150666041026793046100) (lf 51132995624981) (lf 51132995624981)) (node (lf 13577380161132323209296) (lf 9127559176) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142112669538808283150) (lf 9150566928849641881624) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1117015867454554264) (lf 1564692) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 1153058410315186392) (lf 409620) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 46730922074131) (lf 963877533110681628) (lf 46730922074131) (lf 46730922074131)) (node (lf 2072733) (lf 13825065000) (lf 2072733) (lf 2072733)) (node (lf 1876131) (lf 13154902084) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 129750157590564) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129237069837) (lf 981890282822516800) (lf 51129237069837) (lf 51129237069837)) (node (lf 129207314800843) (lf 105565599039546) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 111057050501194) (lf 7315742795) (lf 7315742795)) (node (lf 3326247) (lf 13288210502) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134560903) (lf 3178845) (lf 10134560903) (lf 10134560903)) (node (lf 100617059360903) (lf 113259361976336) (lf 100617059360903) (lf 100617059360903)) (node (lf 118761551708356) (lf 1004393985495842824) (lf 118761551708356) (lf 118761551708356)) (node (lf 7718199347) (lf 1044909888126124040) (lf 7718199347) (lf 7718199347))) (node (node (lf 11610988677) (lf 105564055560256) (lf 11610988677) (lf 11610988677)) (node (lf 1499191) (lf 8264916049926136627228) (lf 1499191) (lf 1499191)) (node (lf 1126021967331803290) (lf 129749620613140) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846119099) (lf 972892974139195412) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893319) (lf 123156241842216) (lf 10268893319) (lf 10268893319)) (node (lf 1441222253865320480) (lf 95669054717996) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7047258149) (lf 14496235583) (lf 7047258149) (lf 7047258149)) (node (lf 3260675) (lf 7453367402570055188518) (lf 3260675) (lf 3260675))) (node (node (lf 221207) (lf 16107044899) (lf 221207) (lf 221207)) (node (lf 44535523106831) (lf 8043735284817523802176) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727060930661) (lf 122609640308818) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309875) (lf 15570108496) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740061023700435124228) (lf 3260771) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 25841543503883) (lf 9150287705672744402968) (lf 25841543503883) (lf 25841543503883)) (node (lf 9076798002144061571270) (lf 1004421473286946824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147447) (lf 91268860657676) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 954852740864573456) (lf 11745222791) (lf 11745222791)) (node (lf 1581209) (lf 8043708243428550230044) (lf 1581209) (lf 1581209)) (node (lf 12839492374438441811996) (lf 122610042732580) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1056887) (lf 93464662720548) (lf 1056887) (lf 1056887))) (node (node (lf 10330573015638421454868) (lf 1135001675037114412) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11953940565910645915652) (lf 136350985551916) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798663) (lf 122608700391474) (lf 7986798663) (lf 7986798663)) (node (lf 3375377) (lf 118758665027626) (lf 3375377) (lf 3375377))) (node (node (lf 1237135) (lf 1080977171206242382) (lf 1237135) (lf 1237135)) (node (lf 62128917192721) (lf 138552693194836) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177901) (lf 7231754255613330292744) (lf 16175177901) (lf 16175177901)) (node (lf 3522881) (lf 15838642284) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p35673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x449e30f903289c3143427044dd8a1a137226dc50d09b5137e28684de8a47142c29145218a161482292c50b0a49400e1b79002a2430dcc8905113847e444a2a9c553224d41ee287907a8bd708f42f5516b8c4219328b4c13105b6439c0a65167824e0194133516582fe458e4378795916e1e528b0c27d1ded0b4e13182690b1e0b4a8afcf170dd63c428aec2cf01fe03dc04447a58f4a07aa8adc04106f9456687e837c8f8322dc3e0513182c644c40ca484990ea21223f2c8b70fc9455e83082daa2ab18843235153844e049a8a8c67106fa453e40588aca29b04c4899514b8f1e22b2166c72d059a0822801c06d0b2a0e8a76fc0ff01f600b21bec36506f93b5e28187430a3510e676b843908a2113476a4ed79dbe11142208ed69dbf3b7c22c9002a29313c4895514786a603dc8325145833607228a1c1b501e608228a0c56d0b6544fe39d849709e244dc109887703921e8640087a0a257087c895451f8a06147a1c3c047070d44f62c585b29573126c24b848d157144ee30e861b0aa944e643788b5916e22d289bc503042613c428d50198b1616ba803c12910053ba677490070886406289ac7130e361bea899c3650082052c87e837ca263143c81a91230d2a1212897cce31bbe110c6d2512d9f763b4c2218feaa257140c3a1851b216e0d72894c3710baa1552893c545004209a2892d11f224512e6287850b0971448e0308268a24314342878428a23f164c2c7872c85b708ec16d442d86e610b288ec88b0edf21a43b7511b86de16241cf51199f963f5c1ec8fe2a0b308f42c582648f9f41643e7511781ce0b1288ac5810cb20b8c29a825b0ed2220a889c5d501660a6a16ac35305a944462ae85a2a21f0b44886c6290c4a15521bcc36506f1442e11c809705192a5624a8493182928e653f8a39017e2a52882c1630905411e1b485c3208e4412884c03d06fd441e0f681f70329441611c80a105190dfe2b1837e901721a44055103826600fc222907d220341d40a5478f90d21e3a87fc3650386420c85790fd901a1e463f98790a1f71c7c3888524a1f315042a186e0a06b165481a50f7892e146a3a9c7530a4943d6306834b01ce0b0a44fc8c3118a227a879c0f7024943c630685e30c790d6e39b835aa1df140c39f83ff0a3943b61b2856306f543ae3e187aea1d3195c228813102960b6c873c1290f15439686387450e59438e11690c28a4f1d4c29350e18d661ae439650df82f211440a547db81420a2a094c8bd0fb5048e09481f10245437676081791f65149e285822f0a4d436e07c8120a01b436c2b485652019436e78d85611e394366782826d1e990ba61a482e88edb1db4402435f868a0d7a86bc03706f53e2611c823b1f1143563fa90d391961f3a868c1f3040a0482867c179219b3ac41368ebaa19721b43cdc8c50f35432682c8826a18f1b443678554a18b08ac861c0f7024d43067858f5304da38e2133c23d04cd40d611e9034a17f09b479550bd83c2045285dc60d0c7d42e6306824f05890fce288810307e542de3fe887390ea21ca85ac34906bf087c1af50b38d9a069418750b18a1a0d3c36f872ca12714d484985eca15f1164098814ca15b157c12450ab8b06016c1c950a9a04a429e03f90a58f621db645f876ca147188432550a182e2020284fc6d50e59427644887b2a137179c2998672a13308d413982488f27210c4658792a12f1bac2f650958a6a424e44688bd10f1424637584570ce5421e11a803b210d1e362df85e88ec320243b0878d0299423e1898208a11b201c448c8b11121422e0e9811d01c542263b088ab0ce5421e153824a9037206c45e8802a10b206c45e87ae848f00f411c82a10ad6091a841c567008211641bf50818c861904396507f888a04cc0a6507d8ad2092a83dc69902da120a83cc21303d6146c3d188cb10d541de0a690758f6a41ce44d878ca0e3031c40d88bd0ee541be0e180c8a0db056433e906b83061ab4834c79710ea22e2833c61f0c95419631082d48fc70d240ab867f05d61ade35687e3119622ca358c6d309b9024e05380e28123024c00880908c9f142c29345ef8d621adc39645eb8b160bb403482688a5717bc29585ea8c93192438a864ea0c716fc2f650618fb622f445443f38c560fca82fc35305a54176288862b07ed412e035802c800f001c001904a8f7f14441f947698ed21efa40bc869102d416e387863f11924166465889c901f22f440d47598eb2203a82bc80f117a221277cc5c10b7e3be23e1c8bd0f854156408881ca0931704824505382c6082241fc761107d41460038001209f15ec1c848878b461d6e3ad8886a09b168c298866c8fbb1d843ee48118eb62042825c5bf075d412644685eca08f0ebc3b287c4a08b206c45e888c90471ccc31f42cf86a60b3a3b2c76510451eee45e87baa0870db41c3504190e21e164518784a07f088c06981d4a07b059c0b5802c82cb05a40b2802ca077057c0ae802ca073039c08b50378c9615b4326503580da09a2819c50d076a0fca818c7e7119623021aec34506b940be05f8110a05b3a0c1538f84a05739bc78a82a51ded40a61538e9e9577126424b848b1575409e38b871506de0dc41fb5025846a091a811c7190e2e4086032806904113b8621b84471dc137de80f8df7006200d47304df7a03e381c01d8df6a03f00cc01c803f1bf1) (ReplayFast.packedGroup 6 0x56c23c46858bfe1922145c6c903360d1c27987350426140c435886d0fce1e6c4558311061e07240e586f10dde42b404b85c10cae04c42f4888d0f8604a443c828b05b61a1430a887ea4530ffc8e151c18c164702913c3a507a14896073922386ba475408a522181ea049a90fc60d243b4764453863ca43706dc26f52198f42231a742c2a71d09485e0d286cd06213a1e74382a71f2948561368110a427072c8c58114a42309ec15c520f83e207fc0ca520d80c2099a905c297052a444c2f880cf07a148261518f40a40f460c28e50bda17a072a902c58b04cd480e8ea835ca40305640c151ff844a14928fec58907dd465630f80f90c9a40dc8ca83f4a3f706b426f51f9882e13628fbc1f9024147d60ce84ed099f1b1c26751f3876a137a8f8c565054e421c8f7d09d0bd9472610991c8a3db08840ea51eb876a0fca8d5c6c92072183413e889d21a61f9c8d582c2a3d3064c04851e7914a18fa8f2c3b523c706dc36f84dea3c3050c0e451df8e4612128eec0db0249476e188827b20bd476610891d78e820d728eac7870ff9474e07b905ea3a30d7415787cd0ff5473e3a1835ca39b180437d51cb83863b3a8e4d0ef238f432c0e551c581ee467a8e1c74306ba42dc28e51c181d20f928dfc0f9224d46f6450863ea377066c0e5514fa29e19d28dcc0db07a946de36984dea36b1bf41ae51b386ba229e3ff88a6a36308b429251afa346147a3cbc7970ff946b63758e42a357078418851a9a2ea02328d3c19d0d8e102c26651a58a3a468e43988a4a343209c3bf519f8c42417a8cec62b20bd466e11484af0c9d466630b82c4a32f15bc8cac5890b65464e21c912ca32338f4719844d1c89463e08b918da26218fa8c5c7850f39462641f8808a30f1b1c2665185913e1bc28c1c6f1230322ac436517fa1de45f68208116a2f709c4789517981b207528bbc80b0f5545d602e805f041145ce3b187aaa2e307ac4415143822a18f4898c789114d449630f83f4a22f006c04451158ace4542887c0cf0059440e30f8644a1ff03a408b50f79e0a159c78b50f18e6a43a6279851aa1bf110476050d78bfe428a85ac62105a142be18887f110ed42b637785610de10b361a982cca0f3140c83c504d8ab64132169c23d05a5425e11e9130a12308dc88a508b86a6443a83ec23d224941be11d90e8a0db1254836504f8066437a823c73b21ed40e639990f0a05f00e483748d58ac24242469c561212d2346107902e919f14348a148cd8142411a465c34b222d1d4e285875286b70d141ad48c5846a440a1bfc36506fd230e1b290d6917f010487f47db8b861f6a45ec7510c9522de1b3904e916300fc83e48a3846a42b243ac743216921a6022908a90b701048574245846a0912161c34b05850a3611c828c851708e414543b386d20eca400c21b20711476281851c871b0d9c1c6439386ce0e4a175c34905d5096e11b825a84b308dc12c425d846e0972162c34b05890afe1a582be875f0da41d742c186960b02124c2350491092e11a824a85bb08ec16e4359868a0d621abc34506ad0dee1b2837a86ef0d941bb441386d6104a1c7c367071d0e461b3839088230dac20844cb8a0a132a267c505099d0f9628483e48f4f20043d347ff90021ffa3f8c8010fe11f6640087d88f1320043c441eb90ea07aa3cfc8750f3d20a643a88288fe721d442d478790ea1e1a3cbc8750f2d003e3f9800e8f731fcc3dc477d8fe61df23b8c7f30ee11f863f987e08ec721a43b1486590d2219241ac86910691dee434877a908321a442048a1914622823eac8a30fa91f3645187cc908b22dc42248ab918a230a42bc8c510ad1fa646287e88f9323143e4487f919621fa3b3c8cb0ecd215646588549087232c42148279196209a3f3c8cb0fcd226e44d88aa90c7226c43148539136214a430c8b110c120c64588830903f22c440f477791621dda30cc8bf0c31213e45f884e905f22fc4174879917a21e23abc8bd0ead20e645e88388e1f234438748c991aa1c3a44cc8cd0e1d220e469870e9103233c387487f91921c3a30cc8990c3114d643f853490fb21f429a487b90f614d243cc8790a691eb644185348f57220429a41eb8f5607aa3d4c7a903d51e9e3d681ea8f471e9c0f547678f4607aa007c767001d1d8e3b1800e8ebf1d7c007475d8eba003a3abc757001d0c3e1a3830e86230d1c18844d18a0a1342266c505099911ce283847288ef141c23b44758a0e11d223cc50708f10fa628483e887cf14241f343ad86d20eb21d8c36907610eae1b483aa882b0dac20a451b8a06146a770c44f1dc13b5e10f8ed6870f0db41c346b18a1a1ac2891c23d224544162879104a25308fc89450ef843a43ba1afc74306bd45be11590f2a1070d9484150878aca421a8b6c2250c9d42ce1a390b2a1570d9c855506586a64192168c35305a10b5e1a982d687ef14441fb4295847e0a5214cc23f05310a5e11f829689b3143426c43c186e20f021f8c51107e10fbe28883ee87eb14441fa42f186a20bc2214c37308510c661a7831884d308f41344265847a0992135c23d04d50a6e11f829a88630dcc218442b86e610aa131c23d04c50e861b783a0890f143c24344858a1e1212241c50f09050a7611f829c87470dbc1d1439f86de0e7a1cdc36f07350e761b7839c885f0dcc217447f8a1e11fa240c50f0901)) (q (ReplayFast.packedGroup 6 0x6ec3718342a7831edc3bd80c6a77f0f240ea47e38e621f8a908c0b724214ef612293bb8eee030a9dcc7d911914ede1a7835327594ed61a7835324c54ece8a5814aa763025c06347778eee1eca9d7c56f20854eb60538294a757052c83a88a2a75315ec9d3c05507254e9601f814b20ea09229d1c57b22214e8623d858907414e7e32f813708254e7612586712737226c3da53998cae19c29cbc56f070d4e561a883532727018413153918c1a18f29aac49526a94e3e1a386c910fd4e363a0938b8436488a9c4c7ff11914e1e9c3938917da0ff4533538987fe0fe452f538794d22fbc1fd8c12a70b08fc11e82d0a7071b2437852b7805a3b7c95b53818e9e46c29bfc22902c6193c9bec71309094dee116874f0c9d4de60f887bea6ef1e2c0a5528181e24a029bac1630329191e3918646a6e702048528248a6e3014c01b808126df1db41bc504b841204e4825536d836e1b7c26e52d78e6a4b5a9b5c0f301ea00b28b6c74d22d94da60d481a726cf021c042802ca6cb08a49b1c7490a494d860cd86c9061d4d7e1178752a6bb1cd4272851ca6b71d343275359843a0fec94a53578d0e056c175532784fa499a992c0f7264a4c9c862535582b219f423b53538fca1faa9a8c4f316ad4d3e2b5837ca69b13cc0e5532585e645bc05380f706360cbc922829b0a824c929a5c4ed09d630f29a4cc1526274c4c60c534787f22bda8e3c213033a139c8e3851aa517084c94550af8336084c93486c9215d4d160ab93438cfe0baa9a0ce9b054e3c4a99fcaab152b2a54601532ba6562aba56ec4e509e62b7299ed33d0922303c2728c1ca67b2bc42798c08a6634cc45a1533b9e1e3fc41538e96a67305b42434a8189ca2a0299bc6c7240d4cd610c8182a0533c5c8148ffea6674cc4603849d154d4cc62488493155d458e33e86a88277055c8b14139827604e4104532f882e11fa996c49917f94cae24b8aa4a653004c00d808ea2c71cec10c849d22c54c9e82f82cf0c520bcc8915325a2464312991c34f03560822990ca6b18320ff45f8531f895e410a98ec1ad0776137a98dc0dd07060f5298cc7110db21b7481b855495972b2c2728abea62f13bc24c912aa62b492c970802ca6270fe45f8531181b2048a8e7c21f0fea473a987c62b02060fd2985ca6b26163062986c2a119d5485e13e9216a6170ffc60a530986224c0c1ae530784fa1b340d291cf260b0c44981c7e90fed4c0605392ff8b960a6297ec60d04fa0ab43e387cd21a61fec16181db23ad4bee86a82c2a5f3305453583fb17e14bde10d90f50e82434c3fa835ca57302fc737528b83361b3427383112572072a2dbc87f251516d62da85370b6d42f610787870f3e42f297ac0e9041e0fec979d2692083410408a47a98f520452978c04501c54bbe20b8482a5db1e8c3ca817aa5d7014c12d510f8c56443a974c2cf03fe0bc2973c5d305354b960ef8310a5c71b1c37852e1834e075296fc15903d54b66277821925b14b760b68484a5b7058c24252d989324b5e28d91810ddd4b561c1804aa5a710c423252078e6a481a968cedf05a94b3696684170e361372967c37306e2136a887c10305a905760fb815f02ba47b4925910ea59b105c26d8483077a40f2965c3f322264672964c3bd036a137a960c3b525814b1e399820f0bc602fc8a152c582b61a1c8b852c3836208228d0d1a1022d4b063888715257f137c95ec1f90f7d4aee90c81caa5731e7c3f752b7851e417a95ac19d09994ace0fc84de8ecb1d6c43d43e587ce0f942bd876507614ac620b907aa55f165403683a0a55b105c1d0519d82064672955c77d10194aa614680530ec61f12953c75b10094a9624c8ed6a547036486d52a183f2049a94fc7950ff20d728f9c6d323e54a763cd81caa387087c8e1521b81e60492729c299052a175490d4e218926056428f8475108a21ba70bce531c2e09bc710529b80f2045a94cc35d03964a5e3cf87fca52b03a408a5239a4720df2949c0e922854a463a491fea1af1d3c86b47dd8c3e49723afc15502a60b6c3ee875ea51f069c0d4802ca51b055c0c147a98f0a1ea2945c89d0c7949f630680e71056209c3c487d9113a49f2944c60d01ce21ac43890d30f0a228493ed0f524fa0452943c77d112d4a1639b9222a5071a4439652818c2e0f9293fc617058549f6152863ca4f7168c93cc75b0f6149de3fe88730a3d1d963b287aaa4eb018c0455273882e137438d8482a4e31d5c3d7824aa4df039c3069142a4db083c1459268a4d7039c08a526989e61cd428e50bb90e222843c2886b21a6039c30690bb119609c408b526783361b2418852658e9e1492931c5cb052d414e2879052a4c31d3c8ff525f8e6e496a92ec7510c99496e1ae86f124b322ac3fb525784fa0c4292ad127076a040407e84db083e00b2929c881108a11e23bac0c70b461d6c3ba52518da6493e0d691f2a35f46bc31e524d8bb20f4a8b1c51f22c6060a925c0dd03a9460e39f918321dd49261d283e4a46f02fc91b521d8e824872923c7492361491616782d50c4a0a6a921c6d323f149062b5923f808648f61bb923b849248e63dc880ca46f039c13e811521ea48d6869877ea46708a4327523186ba48be3cb8182a45b03c41f340d589e603528e4c6df09c1035610983ff017e43bc8e4887103c21e1408a40cb81aa032c016522b8d0e) (q (ReplayFast.packedGroup 6 0x1bb2560c50f0a1a14441cd839d0a82006c1e04abd84da4dc2559c14b1543452c3394a7f8a1a2afc273833f14fd28ee285850d14f607d40fe851109ca2b2c559873b03aa02dc06c833114762a841fd821d01d2488a53dca7b158e2af42798ac0958f139c2768ac69bff37fc406527f81e249fa427c84f10094bee078861725f546f63a0860b04360ff48de835ca8a71cfc1ff90ef2347468c31f54518e820d628ded1bd0ff5513e8528082952b1a6c285850f093a2a52949c80d0ee24a4aa26c061011d4a4e94993faa8970b7c16d5293900a1d6c406877110061d642bd8c71247a01542d0807f0c160854949544980c60e729a3c4e51605496e39b86c724b544e628184ef0cd6411c89c86a895034d1c5764a7b94f62a0453e509f8e8e427a873c1310cae052c87382dca88f4a9c2d051f783da47daa22c74d2361510e184829a84b3016c12c5441854e22c2a1fc53308294f6684380990b7e4f62a1ed0730ef150ee38e84d8908321043ef46478e96191c35f54398d46127aa1bc6d309b150d614c854104cd49e62ac8c9324f24092a19c10d019150c615c8323053950be04c80c2a67312fc99c874b0e594f0e0c8818b04114ce625f868d096d4bae04c9238a47b15ec02a8390a47316fc1d74c618af63182885c41527c622da880c5c1054a442a828c57d25d5362e0a58671082605c46c54dff8f22052a6c5c4690d3612ea5cbd101210d2e5634c933896c700ec01a8dfe850b010c9a74283993233ac69f856b00860a0c2198c57172a32fc2338b97050a362c6da8b62972f35e409882b718ae195c5cb826f04da35b46da8c64972b10cc6b98b950ad6010c91c905104950a0e1418d3ea2e715a432b82491a670b6c09487ae972f00fc2b48b9704910a0e6758283193131ae1ad87670fe90a0e1418cbf08b235e25d7c21125310a0e1418b951a512e5e1a7834d0f6e1ed43c7889b029a4f0c3394b9585624eda141c2831a752d8e635826d24790a162b58d32850732fc6bc81310ad6010c1b28c57046e0d3c1a98657247222c4124829f16c6094c12a824f172e0a0c142917296c70d3c1a88353175e2e5413e8b62a85304dca14542d8ad6010c125542b8ad64f5602193d4a853197c20a5427a7c2220aa12c56b00860deaa11c5c10bd950863ff88baa83f226c449541385ba50463f087aca817085c1ae53f58e7a1aa445d93e78ffe0d729efc73d06b94f362618414a78f195c9e3528584364a129e3c2db279a1f7a9b9c7570f1542a6338914b029937462e085e89b9b014c13693729b6b0d441a681930d7a0c1a699c04318ae09bc91c88a29a5f19443384d11854e409263cc09909860ec2638c57b00aa168403f83fd072131b684e85e898c30154a114c5799d6504c2af8c5718e231b463083c5283e31e481287b30f6222443ad8d11192636d46e690630dd63742688cc712842318668893df18f231846a24c79a82633ac688827318f13186a098c6118da315c675855f204a1ec43ad8d53192715ec31b85a098c335cc64c8d11272a31b462b8ceb2826157c1a7835318ca09cc9f390250f6e1dec9fb80c318c20254a054c6198da315c67594130abe34449ef8c931a5e3184699805504e604348544c6d98da31c2828c2a31a51321603f911d0b4131d62bd805507b21d641c84c6d86ea33ac6888c8518da4142638cc7118ea3264642cd11053e4f7467582a11a5131d662b8ceb2826157c1258c5719d6504c2af87b710160dec69f4c719a7e31c462b8c7498f34e546324c7599d6504c2af93c719d6504c2af824a98e334449ca8c571a7e344414f93dd19d6504c2af93df06f6200c40793f518e231841518c85078e31d463c80a10b860f641d753f5901a1ee462b8ceb282609cc45150519a220a7c9ee8ceb19260a8ca084c6d87920f149fa941098af33ac01a803b0086344462b9395284a0f246364c579a224e5467580350076010ca098d1127be31b462b8c71190a0f1463c905118e950969ca8c56a8470f641c8505187b2001c82a9050a8430f246b9541f9a224f7c6a2541d8af61682a0dc0c7250e418aa0cc3d90b861dcca0bc80f075d505682a83ae8f8b1f143bd93b0a82735b4688835106a64162a08cd11053e4f7469f8d731a520f241508c98a81f48ec1bd540d806e0df43b6807ea817172c14e5409a78e4092a03c459226520568448814a7bb0d3c1a88353052e4f7414a54058ede4fea3d1c7e50f45500e09b8756a0d341a40bf5401a7221f3c46553ff9012195c44d8670a7fb11648a653a380864e8c12453fb80aa02029d1c7b10eb64e8a9fcc0a705394fde04b80c2a7eb1c841a7872b06a20d4c14f93f50a82175c135801b05294fd61a78353053e0a8c14b8d28a7e70d3c1a993f18baa02cc14e53ef806a228a9f6d39b11a94fae45488d48ecb1d942d153e98b860eba9f3c10d1aa54f96099865508254f2e2ad93caa7c720fc40a527b8abe49ec45150a5a14a40929f0c50901e207aa9d5c13127554f2e32b93ca8ec71d8c3db53df86a20d4c2ca806d04d54f762a0801b04d54f6e2b2824b213a418a9ecc7af0f6e1ecc407877b11220ebc06183fd0bd14f262b5804327914f5e94b81c8a78302649e053d5a472092a1c6c57b07194f4e23d93d180c60e829e7c0a10b860ec29e6c80b06f94f2e35184510ce14f2612593c78f6e4f16405837aa787) (ReplayFast.packedGroup 6 0x427e1a7909ea88308d4a2054af807a0df2649c55919254f861a593e0a697139c9a5532d893a4cb2914c21d2451469e27591a6a08f140c82350b9869642e2828c27120a12d8e0218b62a6ff12a49bf54ad84220d6a934c21324d144261b291088ea708ac3a948b1846a22c2980c2b5260152ae256916c9a4b03e489243e187c23492a54c1ed03f20492a53c55d11854f562b5845527a9349e2228d26a94b159c1be54a3a48a0a52952c4e325494b7634c92dca94316142c3872ca30713cc8c15139892e44e2174c67f05d1527e20b9498a93b1924a4dc3c9024529966058a6507f62faaa4cc1ad09b9525e1128522a92308840ca548f8e461c74332913aa9130f041e5548780d60e72a37c1f703de0752a33c5cd078151862c6839ea8a7019c104544b9fb6510e71e810d1d2d50fe1ab90d51195503e11180f504114f3617b8264a78b04c4682407b84da429403d539b98ae09b463252c38a2203e41044c45842e05fa492c4e70a35248e49189250aa928d6108821b042e28d2562c69b267d28a6430883c942b28542498a2895772aec5628abb091e3112311c6230aa94a8e1da9299a58214940f681f109be49e638e87bea083039c1ff904121dd494e1098743253148ee07483fd0c160f9a8eec0a70535476e38a871d0df5471e3a286bea2af089c46793670a1a4b0a8a8c22d024944be11591dca1d7088c95150998c16514a83bc19703f2476a6d5c19d1b5537fe10981c89be308741fd935c9b57084c0e54d93842246ea693c03f28dd348e32b82da9a43142c2868c0b15e613cc6084d1f82664f3268dc1330262361a68bc1c30132030268acbf509262fe2682c03f20ee0922648c2a724f1313e64781c31a09210e42188b289731cec8e343e19986349c68a8d931922345c6f8855d06fa202444d8c4f1a3e42641f08d210caa44cc3388171097134566488c4f08c931e6261943f18f132466278d1f1a4631cc0fa81fd0b323474a078d1b078a32440ea81c30e521c5c2858511078637fc57a40ef8a16143c07783030969313e6c983e11a42518c68b855d1be2518c68b850f1a2a42642858d270cae36ac89943e1989e345c1f08cc2989f313c661509982623452627cdf10aba364c1be88091136313a6f8c04319c9313e68a8cc32796349a1f0c4890e2e142c28781f503fa1c9428685991a460f8468d83c5192207540e18af115ea2bcc24886bf29050f866398c4f1a46349c24487170e4a166435186bf07c1375e098865722ae4f2a3edc235116243ac3ed4d939bae350c6f8803f0abe375c219850f0a1a11648978d27085644846c9812b003a150c328909905b60b7c1345099a78a1f7a6f8cdd719e611646864dd79be210cc29d91211bad37c684c8dd7a2a237c42228dd6a2a3115c21f8ddea13310cc287850d0a3210aa6d9c457089637a26d6c10d018136ae0b8946722a136560bc8aa49a33143c288948689731a6c25c4c738a1e14446a490031a25317e00890429477111433846a1825208ec43c82dd0b72510a2cdc171011d0f8e2bd857d0aea28ec6d5859b07c6523c68c8abf18be1a846614abf8326011ca2646a18af615f46d98a3b1b56166c1f18abf0af215dc29485310a1e14042868033291242643d787b70f6a20e43c7889b0d42365463946a182661114209814b082a19c433981590d421b1c929459b8af615f4661859b08b236ca2cdc57b0afa36cc66180410b365222629c04106fa200c094813105b64d148994abf8a1e14446299003189d166e294853122a20df42cd923a94ff4e6c1244a3ba89615ec2be8db30d46122439285990e2e1afc2ba94610a1a2afc2858ac51b5a29fc51d5461840607d40ca82f528c2448c68c544b998615ec2be8db30d46524429485310ce222a4094857502f2317ca308d191b02448c098944aa92b00fc0a554939122179aa48c57b0afa36cc2248dac9b53010c8a84c738a1e144468f90031b51317e287851118e6400c62f548f8a1e14441cd53ef84e64fbaa44c50f0a225222a3fc3c919e551b60538298a81f130ca3f4ca18086503a64bcc9728aa3282626cdc309863772615cc4d28da30aa953c6370a2a304a888d2a7222119b6375866c9a5b51546964d39854e0a8469c548d826e0b72a38c3d928e151dea3b8804a917172c14d54898afa15eca43cce5200633d2a42c19309795206a40948395f2139c60a54818a1a303aa3fc50d0a220f645f554638a1e14346cac45b28c5146600a90428a2f0f646e943e38a1e14442be857b1a2e400c6ca43e18a16143c280850d0a222fc460a8c0f180e0f8c1f085190a2e1324263846f08da45c26d5c50f0a2234848018daa9b67143c2888d27200636caa3ec571208536b628785110afa15ec69190031b5951ee2e58606a49b02dc92654798abe00ec12554778eb6167a3b0c76106f151d660683f917d5220645a8880a8e70fe4602547180b6160c1c8546f8caa2a8483f546d87f2306aa35c75d103e4baaa34c6570ce5519e34d84bca0e341c41d8546589861bac60854638856448400a853b2085518628785112891517e8448808a8bb0fe4619545b818e1de4839814ea8b3152421854578a1614345848c3709ce30f2a2ac50d0a22488e05985d50781452e839880906f137fe3228a80959701046ff9082958f006c07140ef8a16143c25b40ed81da03bc3ab46eda4b2)))) (q (q (ReplayFast.packedGroup 6 0x50848b14a3f842e083451f55e3843e147aaf0c67f2b994aee2b592baabbf011404555dd83da1492ad9c6412b6542968528080a65b05c4995932d09362fe2a46c6572919576e10895cc97cb1cc45f25165a2ca2aaaaecc22d2baf03e409255d5893a276aae9c5470a9a18b2ab3c36f2acd57462c683a2aacf0dc4ab395cf81f20fc2ae6c73d1585572e07a806eab93106c2414a77843e084c10c8a76ab8f126c24a8bf4ab8b2a94553848d155d570e27384f117ed570696e9332ab6315bcaab55758b1a0e6a08fc1ef023d4cfe29b95b0a6674ccc99f510582b2055c5db4aebaa924412562c1ef2ae92a7e54f820d15d52ae655c932b158956fe11f82b8ab7b1cf43a08c18ab772f4c5ed848d17a156e62488b9eab6f036c09155b589222f4aad9c56d2aad56c629c862ca993158ca6444218e3a1c8c2a78665084200b2ab3c5452acd56be39587292b5b02940518208ab570124071508f8e561ca4ac99539211d56a6033839eab4f173c14c54e1a9825382ad2c4df1689568e0578208ab43122496d959f9832124460252a183da4a82996d32d1829567620c84bcab3707e418c5599847e26fca7a899caae307bcab85031a0624e0aacbc49b2af956560a882f0a19713cc865934cab27173c14b559190921ff2a82c14309d65412834d0690d5945961fc8aa2a27f45940ef8143227d4ba611f823d25d1563e3918373221a08f4178558d89322a3aac5c4ad26f556264b589690aa9561e2c285b0ab0b007c1cf5583843a0fec28f558184220d6ca109554aaff150c2a4862caa0b0834a82835caafb050c10b84f506b654163fc87fd0f2a1e7ca82557b83de120aabcc409108a4d52abbc71d0e2a55b2abac1ff024d55ce06c94a903a955c60ff8124aadf1064241556d8bf61beaab5c5fb0c9155a60fb86b0aacf152c3165565873e2e52ab1c22301f2558606c8124aabf10741da84d8aabb1714303555b8b9e51b2a82d50502fd55669c786c911821bbaaabc5850b59188e31386228d5f129435755558e6219ac3545553aa92155237fc6ff0ff1526620e9498aaa32dfc547849b16e95536251954caa9f1c7439184190cc9553620c954b890611fc0b5839eaa930dcc1b7847eaa8f124c5bb497d96f60fe45b94911921e24442aa497b92f625f42aa497792ea25dc2aa5545808a023a37fc68702b61c7439188450dfd459624c82190286459489b554380d60bc2aa0c6cd034a1332a9fc23f047a531a882d03d09091bfe23b84090cc91abe20c91048d571abc37f86aaaa7b06b40ea553b8cd61bba082c10504114a2e13e928aaa331214a8c847eaa7302ac14c553783ee121a90cd219039154d60ac94f8965f22d48b186a90cfe2cbaa99c7e90f4954be25e952f097d54c622d8486aa5f105c5ca5167a41a459a96cc219227219ac38292d8aa5b050c0c2552b8f0e1fbaa94c5f70c9105b60b682f0aa4f08bc9b1552582b611daa6ad4d52489432e865851aaa47018c1f855218e6a13bc28d551f83da1372a8ecc1909362feaa8dc4f3225554660b3842e85d3055c174551789be13640d8842caa2b19f423c55138e7e147aa88c15702fd543e1fc9276aa1b010c1be511d80aa4474a0e550b81ae0592a84c49d17b5513e01a944ea0d719fc0ab906aaa0f12fc20b84bca813010c12452bb80865022713c0350086389a12cc58304b11ade35b935690af215c3fb508587f22c7a3bbc03b27ee1ddc81241d9833a4aec97141cf8d7a16d20e6d085076106160e681d7039d06060c281d9030154160ef81c8aa071a6c2da55018262413aa7fc459285553f61cf80ff059d52ee3b6806d2975534687994d0a9f701a413454d1a9a20492a7cc217246153de1c08572a9cf0294a734c4b80be121a564c2ff01212ade55b8ac9187e126462554f5836e0c623b6c06d04cd020e3b68082a9cb01a4a7254f3955a306424e8c12a9ab03eca6a4ac386ba50843564ab7a9e62b0c24b8ab6a9e7127424d8c38a9e3519c1e554d983f25364167532ba65a4caa61dc76b00fd2b165628c3aa9df127425c54ed8cfe055c8b854eb8bd60822a74c06100be0bc2563c011158d539e0e880e2a9bf537ca6354e585da09a2a71c495240153860c98187090949de10f9276a9bf0c4c92254dd8fca4d5a88bc013222d503602a940ca9b700cc70a4817845a193a3dec7bd102e42aaa6cc313015e4912a6bc3130535534e10b94d2a9ab029c16754d3893a49da08fc1ff023d534607c862ca4ef1d0c93b835ea23b447403f54cf8046038aa66c1390861032633f86ac818b032400180c4a99300dca6454cb80c6446aa64c07f0eda230a440c8810d59531e07b82cea98b088c0935373a6e60532a61c04108b2195c88a54c180c60e7aa5fc12905b952f632b813105b952ee3159460a88f511c1bd45a18afa1682a5cc14d001a031aa5bc1311a4522ce45986a8a96b0b2414b407b806a01ea5cbc03b172d4ade9c292b6a6331c7498c543f843650fa648c03b192119b62b0866ca96700f41bd51398e6244e2a19c03128654cde2729336a75700fc9d554018c1a50029d1c55d27454d069a08ffaa69b084c9a652d98e6a4b620aec1ef02b9487e3a0921ea44b086c912507da72a41f255dc44d29492496109892495732ae455d5041843a41026d5c4e71b55344601d8d10a96300fc1244d1f887e347a8adc55d22b5) (ReplayFast.packedGroup 6 0x203440487b9113650b433a94de95b72b6c76054df9f0e0a8474f4adb9eea3a3415081c315b54e8e9d18ed308a63b029d1c45708aa3eea86dd24721b546967858fdf04de3d4a86dc4b9008a064c047805f00c20ccc86d82f701b612e41998045011e018402f91a500c602dc24485d900e20c9c19f8a77078e573c8d9960d22ca0d5c3fc87f70f2a1f240c195ff220a055c540914909462ed28d7cf571fea3c447e28fb504de4e8a8d2c4b9023a56bc395811b0e52537c10450db8e463aae17883069cef39dc75550bf9cea3e42597c73d06ba2cbc3fc5085845a436a7cac58f04c93bee39f91a50c793a165a58b47235e125c5a0497d92fa2df273ace7505463a1273ace75054a3bea7b5cb6923862dea79acb3923862d1a77ec55f00aa429a589d02b054640b2541ce871ff504ee5898b1f150604ec5914e879c8609cc78a4b9782622e5a73bce871dfa0a9473b4e559ed642fc72a4b19a10a2c62755cf951d560a8479a5679967e2d1c1fc8b48acef03dc090560fac1e475ab3ac21f2ce959ceb39830314ee46cab39d65b0c12590cb3992772ceb084c5735165a2ca2ab28d9c6092366596ab39c6092c16590ab07c8a72c1d4fa605093e8a29f39bc75881c31e213a067378f051e063ac478b88bf1e2112e625c81229cf739ec1368e809c07453c1bd4dfb9bf609bc7014e6d9cf609c473656719e5e3adc2228f38acdf159c79e566da85638cab35c5691ffd3cee2b1855d1e7540262af85650ad64022b34c58f04cd43de7ff84591da1396628a84f69c9b15f4723c26f24f5384601b91149c1b43dc2b4856b1f75382e7238e0b1c1a11047084e479c8e11642218e589c8f39342228e46ac7b09b4b1e56678c6e390ab32c2a31d79598e7bf82a31fe159867f984591d95597e7dd8fb308a23b02b1cd17b1c8258e4709517bacbe45ec775565f84e609b47ac540d9e0e50347825657a25a111422c8fb0ac7309cc1378e1eac33195433955d590360eba97ece431c264a2e1518e249ed309b4b1c4d9397f62f9c1fc8bf895372aac5478a9d15362a649838aa8978b38f47aa8ae584da3c3a4e7cfe105463dea25cc4b923b524662ce8c148dff3da44e789db09322462316c555074200b4213932c897317ec2e285d9016e1c74b2a8327067a0cfc8ee92470c02033406b83c72542137c19986092cae2f14316960d0972454c07b965d06062b9410f964289730cccb06872314ee12e48e382f709120d5c57287fd2a7e531c439879f0aa6443437f8a810e86586237fc6290e462bd46c98c0b0dfe13acaa68bf88973182439193492baa46bcb218a81097251d25e2cac525421cac31592c304162b945738bd716d22e645df928b17a92b961ab87fd0fea1fdc3cf87e70f922b94aff8dab178a2de460692fd174159765938b3916922c5c97e8b32acaf38e47858fdf04e6595a8d9d60b23662f5ab2dcc1324ee2f62adad5b517b5596671e8fef04e23d52affcb7b2bfe0ab28d9c7412c3e46ccb07565796722d2490e8ad0acab16142b685b0ac0f304cb038bd8aca709cc8535651891a300ab27c307172a12f2a5dcfb728563c4a316c58d297618b2b26cac52542049c96195a880f7014c03d462da98e18b2b25ce3d1e1e09cc7f756499806123c555564796962d1c2488b42ac8b05b41834eef979e2bb45f88bb304221674af04e179dde385aaead5d52bc91bfe4ed8bd718262ee4601910d0dfe475aa87cb3916922cfca878b46ac872f5c60a8c132c862bd28d7cb4b16722d2459f8b470e7a087c8d75643842259062ce9600ac7f2d2c5a3849d15093da64ed89cf136e452449c4f2996962d0424b8b469ddf3ca413882731ddd3ca6794826d1ed158f602990a69d0f0a8c743563980a658e2b1dc5bf1ef158e62b290a7806a429c1244083918600dc041563780aa014c7b156358082116488a563380aa014c7a751ef854e47ba9dec09705424ef2b18c03f1c153d967b483d91ec958be2b1900cac5b3c2c1538e92ac573c4c7c182a31ff558a67ba82a31e0929f678382a31eed29de53e8a76ac4f434c93f562583362ebaa98c4bf2a6212f254fc19d03362f123f6c7ed0faa49fa53bca77153d1aae39e86ab06b9588e33e95ccab8f09f493f55c5ab8a571c5fe848f180d588610f82171555364e57a8d93178d587e10b821114f137fe0ce84e71bfd58365eb960d17b158767498f0b1fba3f8c7638fd90ad2070c693561b83863b2ab0cc92528e957564f395d51231585e74b8fef1e1e3dfc2af8776a65b1c743918664a6574cac9968aaaac2b3ecc95d8f0eac2712149995611826245cab07c7410c79437e86f8ec882fb085c0be560d87f22f3a8d7c3f9235d582e39f91aeac1300ec93d560795ee45245fd56058e8218eab01c3b507e158063a0863b114e475aa85c0cd2a151dde1508776abff2e8c13e8bc6abfb2f1c605921717452b965798ae515c2485c56c44738cfa11caafdcaf5093a29e2afccb7b093a2a3a53eca77042e084453e55f7897e106c25e55f58d8e067427684ccabe706bc18c5219a4321bc2af8c0db22a1579624495e4aaa71abc2529552abdf07dc0ff80b5207557b60d691eca5af19ac24b84ef25ad57ae1fd8bce8d57508435555e98bfe56fa12dc05b04b5579e1fd8b9aa3c313d48f050e98e6212748745031a062499a5f2c73d17c957965759332a2c7)) (q (ReplayFast.packedGroup 6 0x18c991829d067616d4b1c968520560f0ca448b4096475a8c11285250e2a1efc1db83b907ea4abc29184af0912409c948935f0aa64544148814f24c20e842a3858903aa06ac0d3829d005a0cecb4683d5008e58e417a902b164a2c6c58a8a47165e2c8ab51c2250aa607e40ea569d844a0752b42cb812d0a2de4b4e8b74ad430f44a3e83ccad3f4abc16a862b2ae90a46148871523fd408e5b48b7f16fa2c5c529902316e50a46112855303aa0a4488381a9035607e482f969f0676444c14d85390b964c7c1e9569f844a154c0ea81f920be0b540d481ab00220cec17a829b0a8209a2b4ec4e91ff10a461128291095e148ab4cd385005a3b7c03082d48523089414881930c9d0a462a9822503aa07e40d481ad03561c5416a905f0a461c542549699255e0acc14883f507820f42b4dc23d05ad5a66889829b0b9614e41c383d2ad2f005c00f808cad2b086cb07569386e20db41e9406780ce0e72b48c21b06b94ee6284834b0c2e4ee41625075a0ea0512b47cfdd1d8e10fc7ec568b94c2297c5358a6d0cd64462b42cb7f16ea19ac5c056618436480c088565f86e20db42a5853d0c0e0f2aac2d68707dd3db67b696612cbd25ae2a3958492d325a44b5802c8aa708942a98522ad03150cad45489a7463ed47fc84591d9946b65f38bfd14c22fec5e88b41204716748de4553832649849af80d9044a149439784b3091212a49489681095e0bd42a98b4b14962d0459c8b2f8cd6086c5974553844a0bd4930935f01b20384292872f0966122425492912d021c542da84af019e03742859639047a4abc2a991ad003a408c03281ab035a0fd4215948904ca417c88996850a72172c98f83caa9134a4407080cf01ba498429b85412d1a4c7ca4451adac720bd407080dd235a5a2c13483cb2d1b14dc2a08606ad17410c29b940785ea09a28d6d639047a033c06e817106e20f141e3802d025638348d68a83280e3ff41398f16a80f1bac7da94071d9946b672291ad1c7d5a26046805d00c60fd2b43c3a100ce1efab42d03b053651b40d59323027a3b7ab41c06301195a065ee8c1b14da2d3460e8c090436167433e8ac283b3083c05f81d8acff171c303567d8e3a1c4432553098b5616a486341d784fa1d0430681d70586076c0f0930883af1f4486987e90fea0c440eb91d6acf749fc94088290fad59ce114814f89664d6a0a4c74b0c9900160a78005029159762c485b0acaf15b42a085c721c216ba8e5d1cb1d35581e1b79606acab0b24ad756519d36593e1508f82a2af40ec8ab4d278ad2349a983c21f260d3cee2b58f3aac5f1764b174be58e762f9251fc215147d55be348956ea45b185c91654b58b9e52d255dc037157534462b28d10a9331b5ca4c54138da647ea357c6910d5d1db62ca876ca63b1b6c98e504b86de412a966c23b2825495696792cc8ebf055c3af51afa59e4952625c06318953cae79591af182a122c60356438c825952b20c59d2c37304c60684e715ed581e2c68554abab1cec28d55a18bce42368468376942b179c417888e942350942e180a107b2575225cc4b923b524ae00a801d011d249e4938a151255249ead08927092a2842ad0c49d0922248a25cc5fb097140b67d583d91f5940ae8158b13205a0a8474e556780c6023a8d9c26f1eb512e625c91daa35f3cac24b9650a17f16142b785b09e572fe45fe849117e93a8e73a90bf1d460a847954f6dacbe3a16226844f1da525de2aa891112ee124c4b84a9b84ee1dde3e087f88973181419984b88c5b005c00f808e89733a1431586010b8a559c1939593097256bc31380f9067e491c3918a9b2caa471c2ec872b0c121ddc7b68227010e061c0428125258602dc1e380a5032e573c316965d234a590c4db89390a2a494a7b6c7232c8a4cca3bbc1071efe3fbc7aa85d91fe63c3c2b4826f0eee5972742c7230972587454d91b325b60bfc19f92472caa471c2ec8e850c121c8cb2396432b4256d410f91af2c1d3a1654d84b923663a1423383c90e3a1c5439482f520fa1c8c17f833f248e59548e385d90c12543cb3996431eda2a04b0d8e969ddf0fe44f04e85a3660bd43918a9b05fe0cfc9239655238e17643048e852c0e59ccb2183f91ddd46ce19f8333236558760319460a367491c3918a9b2caa471c18384b90bb253a40479461008e4b74233933314ee18247429607236658348d7d641269144b60c3820896b32d6c5ac849515113db67b6901a97bf3c3c7f7826f1ea92ba65f08ae909ce2f7a86dd11307993db67b6826f1e652b6e7fa8ff91fda3e8c6eb8ecc953712e40c990db091201c43718723067e0ccc54d8571008e410c047845b248e0f0c031805f29d229dcae784872c9e587254dc4b921b644b4923872303260cccad78ca105ee1a6c19f8a77067a0c9cb2a84890bb201c41e683eb235e46cc56d84a32c9e0ed454d910503061e543fc835715ce2f5c2738bd4ac9f4594b0691052bff060c3cb835687d716341f594c0ab5f0184b34512d8b8a0c9c19e84b903264ca414d8333248e180489694c6ab1f1c74391848729bf07dc26e512d8c5218aca6081930e3a1ca438a907d29ca0bdcb2784bf097a553cac74ca1ac8a12f2590c56b19412c6658c8b209c07159c02084591c05437eb2b90df22593a0674d826f1cfd2b6e70686e3064e0cfcac991af1d024e8c56d804306fa) (q (ReplayFast.packedGroup 6 0x104441d883d105e207c64d88610e1a31da613cc9b070e141c613870d1b7231dc430882d0eb24ea46c68da6984f0e1c410881d10c620bc4308c81070e141428184f903863162430c5090a06341a1d6c5050a06116c1d6883d082232946ea8db919a61c340e1882110c613e21d6c5090a0a141c281881f10c2327c1d683b3012a325415992ff29160fcc8f18c290942309a430c861103e14142818d6e9b1b11ec5fa4d378a1214148ee946d23c60fcc5f548518092410a426cd751af6141428183c9078634dc21980c5109a21444078861193635be3868dbf09f2070c6664d37801235ec28485031a6e11246568dbf0e1a20744178403021a0e1c6404d37801235ec2848503018a2134428880f1062100c64d870d021a0e1c63b4d2b8e9a1482684c8311025341e08684029037156c40d82b51a0e0dec401880f076634aa683c04319d933ee41784009037156c64d803d0e1a206c1bd43b38a12141405085c30765320e0c9808e90cf16fcb6e90450bcd0e3e31b85090a06100441b87b927dd078e417881c8013078c1c7800889f71a3435f438f8ade15c427d86490c6e0e3a27dc5711ae90e3e28485050a062fbc60992a3181903162838503287100260f18d7b19f615bc6838caf007615c46f982a70a1214142838503070a34240dd8ded0dd613ec42f88670eb21df40639433018a00246418107071e5a0c6d74d09995e14242828ded07a2342457683b515e534260e18cdc99f7078c2b78d070ae237cc2ab8d7b0a1214142818049078a37b46e086eb2dba208440e880f10c620bc44684fb0806418c0dd8107053e0a8c0498d3683c7078c6a0484f8a12140c31b84011066218c0f48457198d078e6bd884f03c5337e23d8cc107960ed462d4cdb8a12140cb6a484f8aae14242828503190e200c40688050eb2203c3dc882f071a100442783a5075a0eac0018095014214cc6768cdf19b6351a66fc29f2859336e2ab9189093e356c6b1853908f633048f1829b1a6a114c590859d2229330628285071801321ea12837708a6340a427cd470aae127c6a68d63190e3304797884f19f5330602191891ab5321e282850708f6316c1da8c0098b714242838be8909f104441f880906ed127e2838503089a1a8c1bb884f093d1c3628485052dad078e6bd81e31ade15b438685571186321c62d804321d91c36386878388a6116466d470d9012218c6ba81e91acd078e0f18d7a851b14145fb41e383c6200ca129083196909762298de083c7078c67641e98a0a140cb6f41e399be5b3c1468043284a20343dc880910c6226c3c887bb00e2155c386850503c607740f485031a1204443c1877f0f021f043f290d30f3636341618d8f0bc62c8466084591c0613dc33981cb0a62195c0a6800505d2002c12e82769b1f509440687b9116233026c6c2a328593426a208cc099bf01c438681e90e063424b679425051a20343c887b91b1a15b466f88b10c7622943c388d110b6363a6c6cd09284a20343dc879100e2337438681e90e0622c431d88a50f0e234442d8d8ca31311048c44d099a12341a8c4c37d2312104628285070caa1042684c56d1a115b96284850308065a8c1bb4a298a0a141c32a843d2dca28a420856e58a0a140c375843d09ed5b8e054802cadc308b404556df8dd613dab6ec5090a0a16fc1d556db80fe1dc441b438d8a12141c1c656d9808e0232b6bc09907595b5631b8400ada7140c2848becada31d3c29056cf8a12140ca1296a308055ade219942a851b142428196b6813b1f0c04e828d033e1d5a32fc65f05b50ec62df83b0ad9b13cc91456cbab264fc43df56c986a21a3c39656c580da5b12b63c2290a4540862d585a90aa909ae810826aad8b16541cf56c38d2a1212973c31525cd5ae631090652d720b42b60c5410a7216ca9cec56927395afe568807914f141b610a807920d953aea759064ad7b006c07d826920c9198633186610e595aee348872d0cc6121a797c45308823cba75bc45308b23adab5cc0fb05355adea1296a3080156a688d85892b5201b483256b58b1609a2b51c831100d458e39e916306b9557e10780bf0395466636b955ea2171d2c851479781e2466232dc617049e232a262c743043e0d743fc88b50cfa1ab43fe88730a3e5a8c0ac87970cfa1d0c10f8503068a0fe431a912b06ba1fe43fa8795108a21fc622951526aa196c262813300aa442ab59c56d0b595ac634586890aa95abe30583fd0c79480e10d9202ad5b086c07487410c160ff48c756ab8cfa125435656a9860616d2b53c68d09461afa901d203022d5a963a7864ca66b01e43cbd3350f2e0d7ab51c1590cfa1cf41ae87f90f2a211445a8c4526aa1114354551582b21254a8a568b8f2e475a811c73f204546b63a286faa04708741ff851e964702dc14145538d1a1212148c049275d053e112814f0952148a0a7c5532d4645441488225029e4984591833b03aa0cc419281a9052a46b48159022a35b0a442a9833b044a07540d49261067e069c0d6833116465a8c8a8814f2d1a0e6cb4296a50ae2148c2d6931f095e011c21582f504ca58e48d6968f2d162d241fe8b3ead4b154c1128b2303aa06b40d483cd2d0b17241e050278b221cb2597d4a10b592c9688381d49647154cb518291044a053c930850b2546149494885230e2a12bc1fa87bf255e0ee41db8b2302be) (ReplayFast.packedGroup 6 0x1a640b64d9da222529a3e2c7c52201103e02a836b0eb21d5c20793a89b3316acb584d8f8a8614ec2d64d8d84d24164032905e9af750143db4d75891a1ab2089d1d502251e8e0ab87a305d135be30f839707e9359e14a80fd2d95358e15093c89ab7114ca574257825208dc32b813110f21d5c12b8d229a9b1ff441483fd0c1603a492480e907fa1ff43fd878711420454b5780b71a8f17641e84d418a1e4a0a69bc5430a7616ca69ac0f71a0f088cab04d03816e4d3267dc41726d9337e3a785ff0c95076e1fe960e836303dcaf841198362107c26d41138226076c08c4cdd8692055c3d34cdb88961124769420183e608040ca4cd78e6e06742768bae99a703a48d0923a999b47640cd9304998f5b1496e4cc19f2a41643264caf8d9209f465781e103ca0c449a982ea996b0a5405595a2995f09f436482bf0fa61f443f287e925ca0baa656c60d0e7e408c1ff91a299531cfc81183ff251132961079236990f15946434c9f8b3a09da64dc1810cbf085c94f4137826e197a64ac3cd2d0a0f52646c55d2cdd321e01d82a727b116be2a3853f0b5d32062a085390b5931f611f969a98ef0d4c3a786210e59319e3a5864a98b708e404b875698b3143c288883c98870f243254c298e521c5c3254c27900e22446e84a7f8ad229fcb0c4ac38e521c5c3264a2982661114433c655082921863b681032d89214e81190b723ad213e27592b48c530d4c314872c909b44ec326483d8b120e6a40dc0452dc51c2e116852289c31bbc92c93de877f0f1408f43b3876a4afa146d2a317ed09761da83ca83bb4f9c46340c58b124f42004c1dd077e148400481dd051a0efc3858713103613846bd850904ba2f9a004c1dd051a0efc38587131036138406280091af6142482180110a4607bc242911b07662f9a40dc83d25dd1c2e284850717d213861df92a305190ece6f1845119b9097612e844d0765097612e8d98877f142428183bf17d9108e1dd84d8877f0a340ee80090a0613841b9881b0846276c311870b072a1b5c2aa83bf257d1c2e31183ef07ea0efc0ff96c30aa9138614683b50e160a321d6c1f703fe49e4270428d875a141c282828d180120ee9ad868d2af50a3641d81dd051a120c41ec1ef0a4520ee0ee87130a410e3e3a48520851b0eb40ee800910760e3c29085230e261c540f783730a1214142838c0117d6275c20c84850f7e0e54146438f875a07746bd85050a421d343a4838e907707740f88522851b0edc2aa41dd83ba1414281828d18151a461f783f10e4607fc243428d8d220a3438681dd1076141c281847b180520ee348828d0e15206e283850318051c361f783f10e3a4aca385c4d909b61c7495e46918a12140c0ee8bec893f06dc8e443ed8e9a14921c6c7490e1507760ee8cc1051a4a6462d81dd9af6129c0ee8009018a0a341c6849f07da1c3428486908e1b1efc1f781f1072a14943a785ac893f35ec00480c5051a129c0ee83ed2aae56cc3178d4d1aea158443386eb1acd0e36280936307da07c424f870d071a1efa386c5090a0a2faa385d5dd236d1a463488bf08daf1b5c36d855483bb031424484a1094e4d7c0ee47038c3e1efa0eecbfd0e1607743818ac317a110469e892a0851b141c284828d076a2fa414683b50a12104438684a717e11c362848503051a0ed45f64411851a0ed40628d7b0a121c346f6841107da2f9a208c0c50866105c2088dd88e1b0a341da870d2da51e0e3a3956c8e1b0a341da850909422f9c28080090d36127c6bd85090d2319ac5f9449fa6c61d2436981f32ada2cba146c4890a0a330424f83ad094212a41468aa9018a35ec282838f181e4a4457981430e1607740f3870320d10a36250828c882303146bd8a29082237cc41f83c3078e20246cf8caf0ace52ba27cc0f907e9127e66085050a06129c60543ed9bda115c66e43ad8a0a140c605438f97ee30443358c0e871b187caab41e98b0e1a442aa40c5818a0eb41c686371af6142428181e9071e10cc22d8dd5082233ec41d438f875a07a41c68009093d07a61c686371af6142428183ed071e1004419886303d2115c65a43ed801235ec1f6843308ae0e1c62c43ed9af6156c1c686370dd607a44318865112622b484d43ad9af60e341d68d9d1af60e341d6884e818b35ec1c683ad0c6e002428485031ac610044198853018a10cc22483ed093f0e1c640838f1a050fb606283b388a2331a1d6c55b19b620bc4028c86871b35ec1d683b31b420e342298dee871b156c6d0849f1bca0ddc401875910720e342088db119be376a1d9c3ad07da35041e38d4d0a12140c6bd855b0f060ddc402882f080218bc40488631006203c004850510360eac1d985b91a6e181c69a86e309ed0fb61d683cd09f20eb46bd855b0e1a20f41bb88030eb20e346a38d7b1936156cb72810d18ce156c1bb8803107210446ad8c5107d920f61d68d4087db018c28285010a0e140c23d93d32892150c1da83ed185a310c2188139095e0054b70470d8f06350227ccd63075a35ec2ad849f1a810eb600485050a0621346ba83c907860eb46548de11b761c34410881d10c620bc4308c7d070e10cc27c81c319ad0eb66bd83ad107a20b44078c270e1a32b422b8c8c984f36fc22b8ccc907b00241d68433070e35ec41e8457191a218462c483d995a218464043ad801235ec1d68387184e))))) (q (q (q (ReplayFast.packedGroup 6 0x72e4ee892d13a227a40d8836d06e619ac2778ee883633b544f840279daa27c4496802709ea2742013d177125a009c49081b104224b3a0d8c0270362247c8bb892d13e626444f487310396261401581e70c16183c30993e7125a45dc505802b11c627a439886c9033610d41b18877118e146c37790ad2706281c333887d2702224448094470bd1079e39886c9068e23243ff94ac83971b240cd834706da0dc430b88c911321e8445581cb249a4e0a0d8c02722ee26444f487310d92066c1a3892d06c64f444cb8a27130a2404505820f01ce18342a781e7119255643d087d90fe219a40e5914521ea0b149b08097007204b4144825726ed009e8bb899113d21cc4364819b068e24b41069303004e06c44c2854b13e6153c4cb80e71201153e21a836f06e20dcc83c8a0725461a441f789ad0c1245c22a5c5090a9d06c64969303041a10d49e8802b13e644aca568509140e1ff40f581b12ac1009e8bb899113d21cc4364819b06120d1c49680270a960a6c4b7918f130a4f4401589f3295a511c28487f5120221fc07b9305238a282a8c7d303041a066c99387ef0f3e4f84aaf89f3132e24028bbc36d06e6437a85bc21723ad3b5676a90b6932327a4496836f06e6264276ac36d06e20f3476a83caa16f42dc4ee515b925a274285bc92d13a20cfc49d8435066645244dc4ee1881654924c8c67d0cfe2642247c36f06e619f433f848e9db30ffc31e4ed78e6a3b5c8c092e29dab009c00c9291248e18140714e6d897236ea70dc55d22b615ec8bb4ca991f60fec1ff89cb144e27925cac749233528ae39d8924942f1cf4a0548158ab6205445b4a13843a32a2507c1591889283639a9691216e560a502c0f722a526b62838505141d24fe9c0893e932f0dbc1b895ce927f0db41b883cd01b6597a496c36d06e61192494c5130979248ea158e1a8a9f185ca13448f941e2e544cb443586da0dcc2448435280a123c2a7845d1419153e2478489086a50149ec892c891f12241b78373086a12040f795490e26193ca0293d906da24a4515849b08ba55ea21ac54f091210d42478e6d13b9123e247966313a9153e4ea848b091259ba247c3730912463a0edc60b03b510d6244854f0a7a152c2a295dd091e248c509843522da26b450b849b140910d6244836d06e61174247893f0a96151429e854f12460db41b98a0502863b8476c84351da9123e24489ad091d5776aee89d4acdf26b44e8566393d212344e855dd8926246a496c499125928365068920aba30fbc9c34e7b86de0dc41fc83ff1cf557263a0863eab47089c879448f9236123c4e8557b941a281aab0c0e9120124b624b892caaaf0c044dc53d7a7ae5a42a84c26d1c61529e108819d0391512636387370ddd50161b783732809511e05f8baea87350e47875441acc63c3aa1ccf7f05423a5aa19c1fd0e5950262b59408a5eb17fc2d852cf85fe26e294dd45f06ed49c611a803b013249c28c7c36d08bd432e39a90caa31713b49e74e7b9396573c47d4e6d8e9a48ca572ce3d004214f42a2895b1e1e2b941398f551fde09a417b913c84b7160c12d4b138bb22c4a513c36f06e24d4a50fc4b923a500ae01593251371280610a929a93fb1ce407483fd0c1616748c749f785de09a248fc36f06e6140c283850913fa247c4fb84a9280927661b883731342127c4ec49a59cda09cc73d4947a31636aa015c8fb13720cc40154943a05625a2015c9b9005602dc013801901c624ec9af8947128626924d6c36d06e611724d2c33713e1250e9e88a01063a250c4d249478562251a4d2c20f143e46ec4d692f51349287e107879d0f361e144369269252a27f2500c36d06e20f2c2ff8a01144e0ff44fe4a0187f60ffc500402b92760cccb4993d1143e4d7c2ff802b0042009c00c89f112d2272c4ee80bf25e9287e19996930a7a152c1978606928f0dc41b992cf09b207e438e905e85170a2c9344943928613b42798a1e9287251c2728942a80b058c24053d98d1a55229e9c68d094e55229e8c62b06de0dc408183f6a78f09f497253538c3e0fba998c1ad259d4c161b783710c12182c1fb89f2a5cb4d6491a927e941b127424992e5141a1a34502530386de0dcc0ab815913214b9624484932a92281282ec10320b926464c88b9514094afe81a910ea0ef1b2483b52bd82624f1a95ac22126454acea848a9ca53f4c0ca565299889e50aa941d6a3080949e6330842ea4b3192c32692498b12450291bd51b15a1481e23d8464a3ab40ac58b51c987f22cfa8d1c4a90a4d455e0439156a34313cc1099206a3130c5c370515981620f02888c5910d1a4f4284dc4d308c941a630f961ca01308b49ad45c78b8a171c3964a3daa3628f2082d5ad02092a1e24b8a869e771c443324f2f8b8a172c8e94a87950e12745aa4f1b893a546a1b0d2e706c21cb276dc5230a4207c438a905e9be71a34ae44defa0123cec78d85591e3137b61db87be8f27056424981830f2611d25acd33116b11a3e34782f09bcb1a342414de39db611448054de18e9621326eac5cb1ba9376e2ae857d288d376638987230c993756a45829701560b526e0cfdb1fbe1a8c7f14dbf8c3e57426ddc0f705a936e607c87029b6317ec3254daf8426139c28e42b58b960ad48ee489f895e5b1a31dc89f0c75369e0b094fa9b4345640024d9f962e294c03c8a8e82db) (ReplayFast.packedGroup 6 0x260a6f9c4a31be53d863a195e29ebf4e6c6754d6f820235ba6adc5671ab53bf63a890a29de3086c8eb4c778a1631da41dc4a7107519a605386689aab00246aa4dc98012372276fc01905760c3476f4eed869253b2210c55108411d7e11d875e9dd300ec9de4ee1841a478276ac5cf211d39ee39d913e9cbf150caa64e578a865592725c2731df9382e10690e89bf71cf40644d4d847e247a4e7c9cf1e15247e48f8f7a99530a84749497b8662259a4bbc019047a05b44b889750aa214fc2a6854712ee12444bd4c8d8bf640aa63ecef71e8209b40468e2498d703e43df4c4980f204424ebc01f047a005cb1c819301111f5611485248e1f1d242a880290a42149425384ad03da275c21686b085cb1f5c3ea81eb05ca1c3a572c35f21aa0b1252ec99d033624da4f2c503061a0d2c11e874306be1ff43fa81eb13ca21fa3e7c60d0e7e43d43e78ed8946b09f44cf4a27926e13cc4e04a25938223dc1fd89ba941f28942798a0e944b25042728944941f13b450e47638ec64fba505c6c10d8e1b24acc4a078fea434c3fe834b01ce086c46582e703d5263639b9691295a23b2187c30f131a0c424f9c26d13e338944f4c2f5011125ee181897a8c770c344e189bf0c1a18ea4f2c6772b29277628392de8c771ccc31d49d9807a4ec24eac21124bd18ee31d92e293a30bfc04449cb926a02fc47a49a18a7e151c2d8498d8512424248dc0b71235249e2a8853f0a9a08f42a3816d05ea0bdc49349818e7e182c8c69358925b11b4481430d930224b4186953f131a27541fd89cb12110c364d08981061a54fc477430d861a041c4d08981047a08fc85a89530a7e00942a6823f002e0cc4197833301c6253c49fc60720550c36496821d0a06260449f823d047e1d0c4e889d906be35349c282cf0e46182407292e9061a263a4ecc9cb13c127464c0892d13a208f411f9385216a0b3c38e959b135d275649f823d047e42d44ff49d18e86087449f91c306be35344d1837113f213941938a02925b24b44d0895e861b0d2411e823f0e82086c7ce8f7b1ea60c2c171c30d05c20b8c8b849cb847a08fc85a49a1930208f411f90b5134126e624b9520935b19dc17849a58e6e5a424d0c981127e54fc4d089a5131a24241fd89fe934b14fc2a3823d0b6246924d0c9812a7e24b449f823d047e005c4fd8a25120e26348608f0b1ea64694038915d04de16bc18296ad1381265e4e08917092626f24c6c92d130224fc4cb898d120d265e4968981127e0ffc1fe89fa932348a48e1898d87f223f24c2c4f32385229eb0288a728a1256e00b802501c6154429f854d0a8e23e449c89572b1202fc4ad4983895a14824b7c0bf19ad256e11e89a51bf637e20edc21b03b524fe081862b18f924ee2a8853f0a9a151cac4492d93024e1411e823f059e24860f887150a49247e74982a11e15246e2ec95be920313b4a2448fb816e56fa0bdc21500f205ea1b8c1b706e1032e00c822711f602149b380cb243523ee00c812322a603d406546f58e6e0d62379c6f50dfa1bca475c56b2c79238e2c5912290f711ec957487581f2049a3f8c4a30aa51f4eb5588432a291e862498a0e8ddf305c57a84ed18151b762be855f04de168a362c56b19191a467658cdb1d991a2e13793aa8a9f22c401f90748a8b1c8c38a86be8a7b1a2c2cb44b380321b6436e9020888313ac27a84f1189110d630f814886e7084c108820f14b90dc611f86df06310dbe108820f11ed0db627986f080572d445698b3b2a362d5a013ca3506ad006600c802706e2555a010c2172d16311200cc36f004e00841b6854506e6256c4ee84ad13a200ac00c827104e60bdc1348eed1de2110477a4019886a05c400c8021011e0db41b98e0a80570dbc01384ad13a210d40b880190042023c29e8545005618bc2d8836d06e612cc72b8e4b0882397a259c95b086a05c400c8021011e14f42a2802b0c5e16c436280270a8a58e487193cc886b10d448d836f004e12cc4ee443592364b3c1b8c02b1cf61a421b7c43515ca008400c8371011d01d61ff926e805727942a7895b00ea0084377854504d200ac013836f131a23ec69291471396260c0788617049e0b143e990d30fca1fd49ab887513aa4f4c4ee402b804215141348027003200ac4dc898d13060c14127808f1c3d153e03a80272aae10d400c8021020e0234572802706da0dcc2a789dd095a382c4e84691886a49da03ac07506e30c0c01340758d2210d40388ae500421bbc2a28269004e0dbc35e89e512b6246c4c6914700ea260c1278f4f0dde26344f291471306093c1b78d2513960dc43f88f650aba1e823f8c36d06e23d7c1ec8f608f43093c013869b0af6167c44287970eb21f4ca6e83928ddf0bdc01346c591f601e44ad46a98ff60d5a348c8fb12b601e448d466985624b9a309c6871dc1153e47d821b086a32a43a1851f0a9621c44e5878527a220044c1454b81d20fec8be958289c302fc13e8e82891f0d140ce8c6a86c71cd428d402786c6009c4d04363864e27c4247915b09d20d8a247d15b13d219ac1b683731dd10d8e01389d884af1b14361887a83cf102c23b81df230d072e33f86a8836312e43254027925a274476a81cb004e24fc0a7933113d206c40f3935f1371079e36481e70436085c47541e78cd61cc421a835d09c21fe427488b5091e5552013c0271275)) (q (ReplayFast.packedGroup 6 0x96c0d0819f001e25d44a2857f84fa1fb4993400f861a08cc007827d1262236c936400f861a42bc93f800f0fad096e0638909061a23b447e890711e2084c0cd827d2cf649fc1d287d70fa221cc41493e10fd248b492b86fd0d821b3428e851f120a13c423784d911fe105c48141a1818e242418681a113f625d44a2827d041e02fc93f923524d5068618680e7004a031c00b80e31212068412d893d137625b43a192e884b70c3412d893112ce1d0c93b835f238648944bb87fd0fea139c05e89630f0e20a486983291001096e186827d25ca49fc05f90d3239e24da0d0c30d0666067c4a6899912fd067e186823f127a13844b640c786620682007c30d0c2e1b2439a821d0a06039c1a588730f0e20a46f8958326b243fc940922d0062015400780c708da23243ec825a818f42ac1c9857f2771003e1b48099061a08cc40c88130efa003c40f80c7033e4f3c3f6925683432784484830d034223f448388f70a12185c3a1927706be470c3fe87f510524a0491683a505ca242c27784e511fe24140d6837109b623d420b892d271d0b96186832d0682504c47a88f1260e24120d0c30d05ca1da40d08a2d13f60cb41a089ab12ea09f4b3d927f074a1f44a0987e9242e28720d0c30d047e1d0c91280b70342280c1a08c8d12d906861868743244a0d7c3fe8787100200c43fa90d31052470c93b8617250248b493f879701320684263825b8652096a0d0c05506d20d7c3ff8743043a140c18680e7069608cc464846d21562064409800f103e4f3c0d089e5140e262a3b4c30d1376271c1968341133a259c13e967b24fe0e943e894130fd2485c4df42e585ca276c3b489b685fb08f40b689bd132e124417e89c48ed31cd4186823d24ee0d7c8e192250ffa1fd427280b70f0e20a4869880104b627e44c781ad23da05b448e849313e9096e038830d047a4a04916927f0f2e4f3c41287692182096a172c30d05ca27044fd87372d221fd4869865b12bd0b96186873505ca49dc1af91c3244a1ff43fa84e50f0e20a4869880100622724194d281245a49fc3cb865b279e209440e877110224fec24990aa85cb087418689bb05ca2674194837112ce26fc9ae933710d621c4869878524fe0a949ac42e5861a185c5058735043a140c073834b047a08fc4a9824f0cb63d047a5830b05c9266605f93c692134d9c75189ff26d228c44848949041e0c3485e8a2106e226bc364819b1332270c1978979017e495ca95926a933324244a4820f061a185c284834b047a1cdc4c687fd0fea4f8443f81510cee281c1788998a17b24244a4820f061a039c0ce86c709da42f44e1873719ae497c97480b70bb256fc4bc50bd861a0cbc18d8979135e02fc92b90bd0fdd4da6751890926ce252410789ff061a0cf44bc80bf24d61dfc869927f04fa0c9c4d74ea3a6ce4da419e830d004a08fc00b80e30bf63a8c478893112da083ca93896707a20e94940882b0ffe0d5a9b4c23d26d25a5c86088eea6d34d9c4ad823d2d2e4da4860830d01ce25844a99285016e57a29b4d697004a005c071823d047e3dec7858e9321820a844a7495b865e0c04b4b921b12b54d9e93089e0a66346ac47a5319a35626aa98ac8d303294c260d69178a60b15b4303530380d6514a0ecc4ed03b14ba605f938aa5af088c06c918f03a9175605985d5053145e61119178a5a3040401652cf83ca060a966c21d25ad4ade2728b44a523105cab492eea51f06748c38857295949be3b683f32d89493603196d8a2ff0ffc10e917e882b04cc20a521b8a8e14fc2d950278a8e162c2c487bd80de00b22d3c4a10c9e07bc97745a58f7a096a294c5a70a5216922c6c58d204d37860d691af076a03741e64019803237828abc01922ad478600c92d09b3300646cc481b8032206a36bc0190dad07a600c81e8909b0064426519b80325a628c7c019251d463600c9308a2fb0064b585021803240828bbc0192a1545c600c95ee8c470064311515b8032523a89dc01926cd443600c9368a1cb006495b50c780324daa845c019262941be00c910ca07b006498c415d8032057281dc019227540be00c908a9d6f00648724dd78032431a0b2c01902c9234e00c903a912f006481e402d803200b22aac0190aa914ae375852a8ef340bc37587790efa226c44b86730a66234a641c59b086608f4b1c853f19060e1c7824c839e2e3adc2cdc59b22b608f475d459b847a58e400f80170b36320c5ef459b847a58e4186801f002e45c41278dd7007e09bc7d28ffd0b3641ba6ebcf131e06375c78b5171861a08f411f8eeb1eb23d2c7a08f5d007e195c09893cb0d4634cc454827d297d45767c1826f1e81456e758826f1d9d45161958341126944fe01f8d338cae4e7251fc1310cae34ca50cc32f11ed279e199897e93bb0c341a5823d067a0cec197899b136625344858a3f138e05b40cd80e706ae28644ee87fc925f244419e899b05ea24ba488c5510a7e15342a3896305ea24424e9c9e713b612444e94eef93923bbc4ed50e9861a09f44c3913f064a0dc418d8933132a43a44c4513f930e0c9c4cd48e58262195c96648d791ae237c66b88e4a1d308442768cd7054a496a871c2172bfd435638e864ca197088cab9508f83f650ca347c23d0d1d41e610990caa0eb1834ae44e5f8da61bea429c21f10a51a263448e5e9caf106472b4f658e9a) (q (ReplayFast.packedGroup 6 0xc34306873f114a18fc2ac85990b821f5c1628503069600941198017053e0a9415180e307ca39c4641865d2122220a17ec30d140626ec19b8339064225b449e8ca513450b9610e830d01ce1e1c08a82e5140626ec19b833912da02fc49e42e5843a039c3c38115022e1cfc439851d2046140c1a591c124760264172846f091607ac0df84fd10be203c1d893cf0f9d0b96073860d05ca227486990f5058a4f3c82a90aa85cb18349c8863f076241549d441a180ea242c0d0833311ed096e20b8480834301d448588fd018e0c34007860d13220d7c10f960f0ffa1fd43fd882921a62284940927f20ea0e942ac82e511da068427388f5279e09f4407904880eb003c063873f0a060c34306834b00ea23f412d899124ee0d7c10f960f09de139437384890ffa1fd447f890510fe20a433b922d071211b4997890284b70c3447b831d11da49a443888a1207228644784075801e031c39f830d0c1a18bc073821d063e142431e8efb2c1601d499b88a5113a13bc3c3882921a6045c01882fd04b628042cd90b90b5e0bec182891285fb144c18689bb05fa0ca44c4425b818e0874007873f061a0c7c284807501ce183431e88a50f0e045c018889d21a620a405b8efb09e64cdcb0586e30c5e14fc2a6823f04b6181c8158513061a0cac4bb832912c5096e10e873f061a142403a80e70c1a18f44528787022e00c444e90d310523bec27993372c1650042898503053e0cd412d832b271e48ec194846d0b49142628485e30bb20c342799041016e087439f9269217656fc4a745098bc60c3430680e70e7e0cac28491e7061a039c306821d0a121f5c16290f50bb6177c2f1873f0a0617f44158789022e0454138805311b216022fec30d01ce183428487d7058a43d42ed85df0bc61cfc281834b0466470491d83690142016c2fe82710b024d64820877f09ca1b9c43f83e50d061a042d245fd861a1f5c87a91c101420da4073860d058a15f42cc85db0bbe1cfc281834b046645fc27784e50dce166c9e783e51106207433c88868b031fbc186834b046600c413887c527621b243b98883013a0c3a284c5db0bc60874439878710524d7408b81150062470404c9070865724f44dd833512d9067e2ef85e30c1a0874073873f0a060d2c3fe87f510e61e1c86990230a3a045c08a90f5058a1b9c0188271012e15f40cf887e863f0c34007860d018e039c39f850306965b34b4a938d132249dc1af8ae50bc6177c37387fd0fea1fec43f878721a622842c0880121ea41d40188271012e067e34f8774818f0c7c195830d033e039c00780c70c1a142449b894d2d2a4e342ec85e3016e56fc498450986760c7c195830d033e039c007862f0a7e153411f8607127640ac05b938d136d0c7e19580c7001e14241868a2d128a0cd418f931912e91426195800f018e142418f8335001e149c317830d0a7e151c2d889d712c2253c8d589508a130cbc317853f004a153411f801701c624fc498432b818e0cac19c89388657067c06389390dc60c34073800f0c1a00a400f8025047e005c1a087692d2a4e342ec80b71285067e063800f061a23b447e8907033e242c19c832d06821da447a88f104fa075cb3d86c10d9a0e948fd8904833f067c18ec30d066a0c7c99888f0833f0c3430688f7067623c42f1960f029e085c47440c7861a003c30680c7063a23f448388f5065623c42fe890b0e66067c0cd830d01e2142411e836f11ee0d743fe87f527c2434c9c78151058a19dc17382f111e517f619e88f08657066c186860d235609f4485927f0e921f4486987e9113a0c4437e86c10c7a176437d431d801e031c18e820f061a039c19581150efe434c87a830d146a24ea195c029003e009400b80bf12d10c7619789b7001e0c34073860d2d2a246c9c640c7818e0c7419589ec863b00a400f8025002e25a400780c703420c3407380bf271a0c9c18d89c6834306ec1868025047e005c485832b0642038c47888f71626487a063c371001e068419180c683430c34007860d01ce4b1c191893a818f1ccc186890511e21b1c27685e3230a40e2007c90913c2031c00781a1063a0c8c4d5431d84b60c74197832313390c768e184f309ce0c744d989a90e8e17f472f431d86e20cac511425b926a45141b8831d129a24dc50791c28343068400780c713c224243c087ed12720874186825b102202fc935878510e21fec934835f138e267436a959884b7139c12d91c312cd1fb618680e712ea26ac4a289c125d21cbc39b8a2d0daa55b23c0c1a1001e031c484830d0fda25d44d58945017e0dc4190820f24d628745168781033a283c40cc79b2abd1fb601280c7002e038c0d0800f047e08743f68931126a0dc41908941129a2c4c99b47ed843a0c343f68811017e49ac3c2887124d2206419989b290330dc41908a22902325941b889728fdb096c18d896484b7087418680bf128e49aa0d0c00f018e2424476890711ea0dc448284e70636470c47b400f818e2424186834b001e068447688fd120e084c0cd819f0a1203c447b927706be470c3fe84f309ce13c441481eb1216241447f9281245a11bc36983a523f2240a0d0c00f065e0684007829f018e27843f688110bfe096a408c233126e237c93689c68fdb0cf4007425b861a1d0c47d9224834324244ed419f86aa2862007c025018e005c0718909061a) (ReplayFast.packedGroup 6 0xcec19b8957061a039c00083d7069608cc11e819b00b60ca446f82e3016e0bf48dd92130f321e743cd80090fce21543c287a524ce4d840888135050e014403c80770eba245c40f82f527d226248fa824f137e0ed47a842fd944e13b495189be85c7016cadf85d9065e0ca4505895705c2000400f823d002e17fc4e1918313824a8c4df84ed0c7616642ce9639138a0c0c044405b85c20cbc19d833712ae14fc2a382e32b7e176402d86c924be13d497a859a80b70b8cadf82e10512000402d85ff14610b8e0cd82e1065e0cec19b830d0512000405b82b705fa016c518861f0c92419c66f85990e5e1d2c5168baf244a28cc28a95e105c50bf605b819b12ae0c3417080e7069608cc39b898d250a2ebc3fe87f5001213d43cf87870fce1d9c0e2811124ce4d8409a803300a201e4143814b0f1623843ab42e18512242c1708a1906460cec39b898d11ea23b43fe87f704221e7c455830f0bb256fc05b82fd23750b86170828912160c34012823f002e23c413e88f506e20c9418d890511da038c47b86c709da2c4c4ea42e192ae007c11e823f002e0b82144c33d0512255c186801f047a08fc00b8327067e24c449a827d1e823bdc127826d13e224ca144c1bb067a0ccc193836f0512066c52e88f506721e14354428992ae0c3400f823d047e005c19e8327051223c447a827d05c33d0477b89f305c10a26371833d06660c9c1958787004a06ec00b80e312ae0c3400f823d047e039c19c84e107460a24775824f122205c403c82bf8112384a144c33d0dc60c7c3fa90d3061a039c11e83a7057e232c144860d23e225e42fd8f5a874f0c340738787069608f4127826d1222258c08b816d00124b7c4b843a39cde485473f4339861a039c01281bb002e038c4ab823d12ca272c95c88d104da39fa195c30d0ffa0ce4073831f06560d5c4ce431f86ae0c7a19cc7fd0fde0c3447888f711ea46d492b433584fa039c3eb87fd06690cde10d820f126d0cd616187012d210cae186827d0fae1fbc161870724ad0b8e191829f13ba24ba02dc19b04360c34073834b047a18343a091d90ffa1fd486987e7119643d402d8a230a0a42cc36681eb05c621fc0a889ad1335016e186860d254628b41ff805b24510ca6197833d138d0c7e4f38966863b0cec4bd42fd800213cc17e430f8d9200041b6938305fb241c27692a312090b9e0fc81f103a90b9605f92f280b7016cb4a42e1861a23bc12788f283431d1c6d8419f8ee64ec2063c4952a6901d64878079129d016e18687fb114241d44f684f3033d003e276928e8003000400789e0800301d40638327067a0cfc4e4893b133e26dc47c800107f6086c186805b04fa1bf439e927f0fa21fa492b921703362514387894a818f01d447c8001018e0c9419d81a11406271c4d9897f07f6086c02d8a2d0e5e47fa0d0c9c924c2000447c83fb144a25d44d5821b0e6e016a063c075061a23e4073800100120d2c0638323034224f44d18a031376083c4d2819b0ffa07ac3cf815105c217fc66f95bf1a0627ea170c9a50fea1cdc186823d0e461824178938f140e263a0d0c9ed11f20c3406389b7131a1fd486985ff0c92486c4ab82f70cb6262a063c8f9000200a400f8025002e038c4b480c706860dc449c80250a9a0f0418680e70012007c11e8547047e083c05f8e831d1639fc74883d91d1e0e8c0b690e9049e0b844a98961091e2572063c34306e225b449e8a03137625bc4fc40758662256a02dc30d04fa4bec1ae400f800223e41fe89c880030c341a5800f0c1a031c281873f00ea0684073821d00b60004b4a938d06be2b943fe87f50ff61e1c86988a1100243d483a803100a6170415285590afa09c42f6888d112a223c3e187bb0ede1dec3ad910120a202049d885a303360b8c3d1405b843a039c39f85030c1a20ac413927d0fb21e2444e90f5058a045c08a93910c7e014c01885c10ab209c42f6888d112a1f0c3dd876f0ef6440482880812762066c66e4001801e01d40d082fd018e0874186873f0a0618348e0923b00b60c7c0008efb2c16131c264831c80030c3419483a707520da40738233000243bc8bf9041213221ac01880550ab215ec42a85ed21262234365809d081e1332000c30d0652087427384c709c61324000935905ca1e14438951280030da410e830d01ce1cfc281860d0696000465695130a96156443590bb0062015486987e710fe1f1418782c480030e2439f8503061a18341a5823d0912000431f905b114a227433b846d27c2434c0a882e7058900062cc85590af6166c831888d112a223c3ac877b0eb64ec42d1800109220e4a194c3a9043a039c39f860d21ea4b943eb90d310e61e1c44e8daf022e4e4431f80310ab2506a18fc0c703420874007873f0a060c3411f8a132512147426384e309920b9405b8e75063b12241c4830d0c1a0d2c11e94010c7a16dc452867708da4f840a882e785ce0bc4242899285cb087418680e70e7e140c306834b26b226043d4877f0b3211bc869887f0b360b1417385a480b70684007807505fa4704063821d061a039c39f860d05ca1f5c45290f5058a4e4431f857d0b32156402d93cf063e208440e8a1325120a8c431875b0a3a320c27e84970b45016e18680e70c1a1f5c162923b00b643d48e080a10e7e22949c8863f0ab20da418e831fa84641149e7431d8376)))) (q (q (ReplayFast.packedGroup 6 0x30845c38471050e0e8a238c2070a1607d465180bf0747049453843378bb2081c28581f50a222c1457e8b0709920494521430b81de0c2c27094568617142c28684410616138c2748b10861714342858441161a13bc58541d781de142c28681d706160c7419b844109e217ec62343378a1a2bca18ec4e309d213ac58885fb161d0c2e0eb850b0a1a0c2c27584f118150c2e0eb830b01de142c18e83f915e90c76285850d0a222c042718afe8617374c22b83a283af1764077850b0a1a144427094570bf611c40eb8b0515fa2c1c1fc860b06160ccc57441d781de1384a2b85fb0bb2142c286851103ae139c1098c1f066e30cc305960f15d21cfc286850f185a0c7445288730a3e124c2488ab5060a30d218ec50d0a22307c305873f0c79075e2ec80ef09c2515c28585fb187218145c3850d1862131c288850b1842182c394820706660c9c5f08bcd03ae48746668bab07b209ec18e447181de1384a2b85fb0c0a1ca4103850b0a1e1404286851118aa13345c38333064e2c146108c31185e30e45f08bcd033a182c8ec87410d9a33343fe87f503ae09ec3f9887f17561344238831c89c303bc285850d09c24d1c58244e18a16143427984ed1861133628695c301de2bba264c60b07f21cfc8e090c91db111be40793ce874f03a430585e322850e8e1d383a2881f00fc72343718ace36a2077c0ef06e10e9e671843d08a63354a318cc886e30dc46d98ce30747112466c4371874e0dc46618d7d037605c4002878f115a41cc40481fd03ea07541d1908311aa103c6cd846d8792379a207c50b0a1e3caa1d3ccc30e2e1c9435f869b03760de422583a7081e343401f814d20e62024236934f1b4911b638b87250d7e07f40fa81d501ba4eba207c3a7089607f40fa81d503760e8c1d4814d209e010401f8c5d272e33ca1d4d0730f1e202445690830ce219b42b4947f1a150e9e287850d025610ac68d43a38ca2195432b91211b0d0de66f48cff1b12115c2b4803f0262195c8544371866206ec285850f157237a466c8cff1b12115c01f8131029a1e2c094830705be348a1b7cd5d19de327426182a11a5a353a1a5c4531b2d0ce627784e3171d0cde286851128ba307a19ac335066e515469c8d0b054a339a19bcc4d054e0caa19accb1191e329c15184c3192d0cae67b84c319f90ca6a999256863f006c046431d85ae0c3e1268c728617087cb0742fd8ab6157c68642e3892e44da170c59d114d0b663439524858b06b48d783831bc10afe2f885f70aa90a2628684b90e8a1b4c37d872d0be618048be40898026006c0578089031a44b2143c3fb07fa30e2140c281150e2d5424c8a8a85032a245ad849b16a109d61a687510cc109463b692dc84872fc424e8aa284832fb4119cbe909262a8a09ac5850ade55d41cf956f18bd01d615881d30125016e0208378804b159c22986eb28be0dfa00bc809100a226c3ad904c8003255c18682e1051208f402d8001065e0c8c19d89b311ba267449a8737295a1fd48698017130e093c7a58eeb11963d7475d85690c2a18444724017847a05b417a82f7134e24544d88159092a01e4a7c400180b601d400b800106360bfc48a401792ae007c11e823f002e31f2000c00112ae0c34170801f047a005c01280b705423bac12790e91a9a0bd408682be804b0004121830d050201d402d8289026a090411980248487255c186801f047a005c7a58f03049e54244f490e8804b01d4000805b12ae0c34012823d002e398c07183251d76245412782f521d1090603a805b12ae009400b8241064a038c74f4241861a08f448a82f5130e093c7ae42338262255c1868025046608f400b865705ba1f7c3f0878f0486038c0dd8145000a090422b8f10848739bc73f824304a21eb209ac8dd11ce0dc419288d680eb000402d8957061a0b8400f823d047e005c0b88079011238947188e131c3e0a0412182a3054209447218dfd1c8a38241e388e506d238da000c05b061a0b84073828900020f5c11f88db12fe2594408832506361414498833712ce335c276819d0e6e263424780b9017a4f5c3fe87f70fe622ac8fa91871202233422286551ee61d7c873405b861a0b841448025047e005c184805b026a06ec1a180e309c209d417f807484eb0c344ab813500b6005c0dd828906120d0c00f823d04ea093c4e88e1e84eb08fc18682e1026a009402d80170376038c270828906120d0c1798962826b016c4ab830d05c2007c11e823f002e04d413a828704fa3d04712824f01120bd417f8988850f0c74498427592ae0b8402d8135061a039c10d8275016e04443c287870ff60cd44d2831e826b0c3411f8079026a093c1369161122104d6186823d047e3d047a58eeb04fa04d213ac05b061a007c11e823f002e09d47a08f4b1dd6387c13e808902e204d609a891084eb016c4ab830d003e08fc00b824f04ea3bdc709827d011205c4488427592ae0c3412782e10436016c144801f047e005c1ab87fd0fea1f9c13a80891c4a38c413e830b074d09d6184835506860c340b882f51222485caf6899480b7255c18682e101ce0a2414f832f06760cdc02d894d126e26343fc87fd0fea1f043c390d304ea044405b95bf0bb217fc4a4860d2c020b142cc826f190509d6186823d22f601e42cc890d05ea24cc12782751e9604d67ae8ebb05b2153a02dc2e1065e) (q (ReplayFast.packedGroup 6 0x9fc3ab41fd901e20e463c41f5a296052a0ebc2a32845070623583b127c64e7a077caa915561394558409581de0c3c04a40ef840e025411e80ef03821b8c0eb8241070607d403096d925ae0e8a0fac6e30406142c28781f503fa065499983a31bd20754375846c848303bc103846683af081c077846703821b8c10381d706de33620ebc1c101de025410387170e4a1afc17b88e304a60bf42c58269003a143428784610862194419581f506061a6c37185112006142c0fe83a3048207540eb83790a2e37121bcc0ef08661bac67081310752413a17ecc8b0dd63222129c1c10dc607d40fe83c903aa0e8a0e0c207012a03bc38f87170e4a119c1c081c10df617ec12991c704ab162c2d84253840e03bc23387170e3e070437d83c9067e17ec1c080950a16143c286913d1ae2094cb2396412901094e12a8d7105fa330c10380ef0866142c2868d8919560f8409881c32c8234120e0c0ef040e119c1c0838304aa0254219825306f244f40e08d711bd236241a58131115a22bc3c787b9292a4fbc0b8944d18fd0de610382530a16143c181836f182e0a1c558436f8d36081c1bc81bb074509561f18cf3040e02541268d0d1a320dbc68586eb04a90dbe1e1836f19f109561f18cf3012a081c67f8cb701de33c40988d0d04aa0e0c38f87170df6342c0e088d5060622b4a26878f209e31721f1c20701de0dd4233432b8a1e1434288801b003a51641e04207812a03bc285850f0a1a081c55f8061032612f449584650862150c17b8268840f131c07787290e3e1c5c285850d0a220f8c22d8cc3040e0f141e486450df60e8c06c93871ba6371c6db94651b9d081e38f82070e2e142c0fa81fd0a2207541d186fb0bf604849c38dd31b8e328c0e1871f0e2e14341d186e30df62bcc69383c306550f8e1f184c7198634f46b8855d1afa03bc21983771012226c40687910cae216c33981bb0dc60e8a1f1c4c7012a09346398c6f00aa33cc6b88273006a0f8c285850f114649ec3db869b0ede428425e44c7812a03bc287850d0d7a131c2c5913d1a6e15bc2328431003a501a270d483181d13360208da0899301043b043b188d642aa1d1c50b0a1a1bbc69084e709ca2bea19bc03b2739025604a833701de119c1d18d1319de31a413680ef08663834677923f1a850e8e0c984c686df142c2888cf719fe0f6419ac51517d9025604a83c307920cd40fa81fd0a2207541b78cb719f233dc62784c886df07f404a83c903ea07541e183350a220dbc6718dd31b8a1334659436f812a03bc1e481f5040e0e8c0908335066e10cc285850d0a2215a4270845b098e05c41d88a6519860dbc4628d5c89c30f240fa8207024207f40ea84e118fe13f463d44e183fa03bc1e481f503aa0f0c21984e109fa328c6688d1d1b0a070c13693c489fb142c2868511270e14542fd86ee89c307f40fa81d50a22372c66c8cab1b7a13360e184c987b22bb2263c50b0a1e11c635e84bc8763371c63d8cd11a3a04cc13693a48747025419b83a307610f8666c8cab03860de21d8c3c9040e07d40928090874703bc1e482070a1e07d428681930606118469b8431024a0074b6c43359a92316419b4095866a025419b8c59199500361d8800d10cd0d2e2b49468866b33bc04a80ef08660cd41a583a30ad23324a8683e10cae33121f0c56928bd0e8e04a8ce28697025467180950dd6338219acce101de0d9c11a87170e3e1bec28685650696116c6718cb919aa1bac2c18655182233542618ccf28aa0f1419a8cba86971c5c38f86fb19c61bac129c25319b10cd619a85c12125094e2858c170a2a33420e0cc1d0a1e0704124c491181107062858c16812b02546868ce51a16158411b86eb038209541248cf728aa339c5608cf506ce160c3d5909310160a948418c8f078a33ca124cd0d04aa08dc68582530491095632b8cf084a7143c28885750b060e6c67a424986d20704686856110f24faa0e0c5bf0b8233dca2a8ce6812b02542b285691be902566be833701de10cc285850f012a1024099865508c2119435e84bd02e22314a4a878b0f1e20e44568d1f082a23546e183c506690256689803f066e03bc219850b0a1e143404a846708ca0d2c35e84bd04da34dc0b88193086231bc0958aca812b1c5c38f86fb066e03bc21982491aee1bac04a86750d3630a42da40959a7a00fc45787b904960a8c14f88ad0f1e22a409486eb04da08d407784330262195ca5b814d292a095412981c107c21d5c04a83a287c3142c287836714361e4c51743a38a1a144443c86a10b7216fc1e08d30849303bc01f843304921ed444d83a30dd637746c8845b0262195c6f393a5152a19c21d1c0ef086619cc32b8d3c869703bc219923f049236946d18d7f0f6a1bac32b9088866f0f846be83371ae20bf4077843319de350c137923e866f35c438f871715860cdc1e486fb0a1614446ab8d770c6e1bac61543379ae20bf4077843319de32741378cc3038634140988d3c86171bbc56884f316990a1e2498c0883af360c6c283d91b0103be185871f0e2e143c28685110df6075cb4283c3004610ac07782871bbe10ec6d24287887a0d2a077c7170e3e0c2c37d81d70a220f1c1d285d90bf6081c28581f50a1a03bc6188c1f186613240928a6e81df03bc38b871f06161bec2fd860503ae0e9428883c7066e081c28581f509ce) (ReplayFast.packedGroup 6 0x3fda11bd1db046e1e2c88c8b72918f16cc2c28587117a3aaa462c6bd0b6a4e0425e48af8a8250c2452c3fb16f5227608380db22a20f442ff96430e3d221e2b494b08f3301842c587988a57344484e852a91073d949c3487d819a00b242fc68d2a95216e1b3836b1f8107362df81cc90572f3c1fe8bd8837f06fc0488193037e4e5c048889f105520fe2c2864a8d6f19fc35b482b837e532c065805f0f023b1c765883f29963b0c65f8091003a300c5f6846b07b23b2476283031a6e063421884d50a3911c614c885f2d8106fe238870b01960214a65805f0f0220ac0df84710e160f141e4885b1d8e032c02e80611042006ca65856f10be3b2c7618eb11d7a3b347688ec50a2a0a8c1ec8b8288e3032ca65805f0f02073c042938108e121c625c8342837f032c02e8ec72996017c3c0808522a2049411590cb037d219e2d482870a1a0d0a120c61b0481217e97f82992b4e150463385b090574ccc76548258bfe2094a18874b1055216e06d80cb00ba57c489790cb010a532c02f87811d8e06fe0388ec31cc632f453b800908e23b2c41f8aab18062bd45f6815907be4bb40df8ecc907f14547664781a72e15bc3f887810b66116c2c384869057186c3254825ad8216d42ff94309043419485f82d4903b2d0c5a384931509204644f865b8e160242182c65b2996032c02f8781060a3f6c0658085266620446048c0315e213cc8e1830117a520464088493156229e42798fdc90232bd460b8fe31d8e3f740e186eb1d260f247f0430581223f6c5318a6d1482299c279849114d60c148e18a5a8cb7532c065805f0f02196a400c29f248a0a5448f83c9139d196e865809100be088402e865b00c2006c19d8303248a0a547bd8f0b1aa63f6c28e81d119521e923f6c1fb003a007c00d8327051206e23f1c5d1078113f60fd80cb00be0174a6593970f02118427e84d789ae423a3f0ca5917820fec5e347d195360d723e2c7c50f9e1f443eb87290fbf292c1fd8b3e8faf295c1fd8bb28e53093c39447d1abce29523e7d5eb14b51f165a38a6717722fb45d18bd7049e185ca1f47c394da2fcc1fd8c168f5b02640e1803928b51eaea1e800488ef195c23b47a38b7e0da42b08655212a1e323c9c6d303711e2e2b487930f163b3489f8fa28f273b4489f8fa68f171bac295941f0ce90a1e1a784b30a1107f609981c3007207f43c5814c846f3c5c78a8f111e1e1bac5c98287152d003678b8f091e2a3bac7888f0d046e003229ac65508ef1584375887d10f2224445485e708ee19b2006c5610b7e0da4261865510fa14d440f883f00190ef61de84da8747145437742a59dfe39e41528f368197011c04796a90f32162c2a38541008e023cb6c9147074617fc06d80cb004650c21d1d6d9008e023c0c9937b0f32161ca6592db05fe0bd42c591470b524e5c2a392d70b0a1504113879303421e8c0fc80f3023654e41d190c68f4b2dfc5bb849116f50e8e230841f07820d0c1e883190bb21b041d18fed0f4a1ea637886ee8f4b2fcc7ed8fc307b23f3a378c4f309ca2bca1d1d6470f4a4cf41d187350de2231c3ff835f2b690e8e60e83a31ead1e965eb8af5182e1bbc4ea47a3824a0334230813900591e760d981af00591e4e38c82050f251e66023808f06061c3a3c9cc4302491c962b78789008e1c923c4c61f2b0d1e06b6185530e1d14a63ad85288eeb148c29081ef26f91da6110910d0412046c0ea4761a0ce1d7e1e38db88d6f093c35b416186a20584104475d844e03dc104472d80f208549178ef08e5309dc3bb835e8e4b13e4b44471f9692292c5a384f923911c5e89485cb079d108e20b84228e1f15bc2d947078ada5972280c4f50a011bce33584f50de51c06034806504110b7622c803f294a202444d8803025204c432b86e706961f8c16d41bd84e6490202bc567007a195c1b3813108b2420c12986cb100620241069115037a04a444d94b705ba19cc0ab86c90e621bc481888ab18b6015c3d246e78ad64532365c45910b643f4a5243a986a60d441d48c568d53187c3df83f32a711a862c588e30c8640f42aa86930a1118463108751069a08ac07b86a10c221932350d1c50c421d441a68313015e0d84a45829b22aa1accb60469f815e0822341cf171ffa09cc72242758bfe46e204ac09504e919de04a93028b1b02542c64089812a0222082c0950209171e04a85c68cc3025493c465b812a4ad21b0c09506c117be04a85ee8c7f02549e1463d812a32d2314c0950c5118ee04a96ba8c2b02545974611812a53aa2fec0952b5917b604a866084d7025413545b7812a46a22d2c0952cad160604a96c88a9f0254a07454d812a52822a5c095213d14fe04a93388a5f0254825451f812a4c8a09cc0950271147604a9174859b02541664517812a447a288c09520f9143e04a90e08a1b025475b450b812a4202284c0950e59082604a82088a031cc4a9d44fd812a1984a6644fb87b20154b6d8404873f0254981839e898f1d3425384fa891704bc0de814c812b02546b443af8a5e0eba23bc62f2a0511b69559082881b00f488a43e3881a1a0423b43e180c248121d8d3bb28f10ea65dc824f17450e8e24895b9049e2eda1bcc17904a50dbe01a927a865759242458499154d0c3e5e9849315390bf60868e4a84ff00d46e642538ace4ff2120c5f10c95081e35e913c8407))) (q (ReplayFast.packedGroup 6 0x2a7492d8ab0935b34a49868c989357010475849a9886614fc7b6496988d23ecc7dd8f9908f625a47d849a79d160a9c7d349a38aca59aa237c1f703fe059c0b5838308dd267eaa581ff0f7d26762a69140933707fc2f582d4933302bca6b499785365ae42c596bc932b1a6499949938e9e48ca4c8c3190685263e057829a915f106c240436d9c161cec8c0836c81a7088c0e880d30a9e22ba485ca9d15ce242c5eb8bdb083e53bc5ea4361869a029caad8360931b2cdc3648b5c931351b429c8470930f44ec863915293031ce4356456b8ace15acb178f3e92f717b423146158ada5accb4686f90dee18524bcd46d139d25de00f83ce92e703cc8454971897e541c67d86b1068525be8ed850c92db1624b614969a91a2596420939e92c71b6418c48d5a0c22352476d5f7027918f6476863c92c34bfc47793b501e608224afd17d0d7d06260c4911692bb171c30349498ba625224adc0450152206c44b81390905254e36f94f492a3171c370494fa5fe172ca9c8088929b18042f988f49297033406c802d2be60d0a23ec093014e0c9414a416f803605ba04ac751069a0c6c17f84bf097a119420b809508f9252618a8296928f0ee43df49458e2243524a1d3090dc1250633b83a0927f1c041314821897a208249ec22303a924ee38d82f084d7145c13549378cfe5602499d3dd03e224ca49ad517085124cea9c854104d524c60328268925f44d48e3492d8cee0e7248ed64716722d3491b8b4692372ce448bd277168d245615d830d06a603dc111914704121c04134816501a655c2489c62105760c341a9874b22fa1422488c4892b81243628b826892172a745ed8bd717ba4b645e8490988ca57dc01649079a821a542aa490589ca3b5a481c21d259a1c1489c48ff88ae3a8247ed59d0a7d23ee06e804a88fb11f4370850891f3444c1e948f7a4460f2a47ac6970d2615522e8c5d10a1123ce24d955491e33754168416f804605ba29ac5f30a6923be18980af291523b61898208861f0c3c5eb48e98dee1be428448e78d6a1aec28446258c4a0c9414d48e589725572470c1f3040a049a46fc127040a593246ec5d5079d0536550814c91b7225ca4348d9a926222246bcbf92b862bba468c0bf15cd233616f94b6918b164c4fb45358a6a181a457c269231e059410448a58ac64a0c461489d8612522a42dcd09080914a655d86a30a52201241fc0f7023a0184aa29123233606bc0b04535a2fa143200bc6a3089a005c55d44d5831a061c2fe446b8456049221dc0530afa32120c7c227024906260c4818f041100662fb85f12042006221bc1f903da0494052861f2542192400f83cb28ce532c26a958f270218841f0955b008a341c31781fb107e10dc21d86bd0a6910de21b8f7b1f023df42358f76886f22747da8ff71fce10dc42d489d913a111c42d8fe11f923fa4235c51508d62e2a42dc5c110b522767d78fab0a2a2e2c2358fb090b7158c84685e888773f947bf8f0f1fda3fc47d9843b0ad6309ca864535ab1e1c8c90d91572bca216c25e8fe51efe3fb47e18ff11f663d547f9843b047217042c18534907f06dc9c0864909720d0c17f8301118a2086999944090030174a9147c59bae1bea3ccc6d70fc51e067848f111e1a07f4737451fac5a3f820dfc1bf0f6d13f696d87a488ef07cc102812488df02d40164335914a294a182c0d107a202cc15c42798dae136211bc7130e46192a0dfc0390f1e1deca5c40cb9fba3f343d68e92803f032c11b81bf0ade1e6402e801f01b6208400d8825115e16c20dfc3c32996032c02f8781003a15bc3cc8237010a017400f912f118a4e5c0df84610bfe16c42a1843123c616d400d8821219618142fa829d09821a6caf88a77020e0a7c219859900e213f4182889d2c1a0d5c3fc87c104f211bc7fc9119066911be89f88b11ee63e6c23787ae846f007c04882370bfe5aa211bd1e9272e118428f8d3701221e64065805f0ade16cc00e805d1042532c3c08237078a10c48f182f52d824fe42da8585117a15d444f84330b3201c43e28fdd1f9a3f847c48fe31f3a0da42df84768a3f0c0c04844fd9fe63c3c89f8fa0846f063418183d1003616ccb6085b50b0a0f0432587190a3a1354230401f846e02440c69397113e15bc3cc80cb00ba006ca65805f0f02011c00f83c901c6147c27e8801270e2334325872b107d2336048818d0e3220fea73851c89fb47a452988a509fa1ae43d28fda89fb024418185b3107e16d200fd397046e02448f4856f0f32032c02e8821003611c4a65805f0f02007400f88cd123e13f452948cda72e032c3cc805d104208dc048889f0b3201c417a8ac90f8913f644f88a51aa63f6c3d284fd08c122964528b72846f532c065805f0f02021446287990196017c042805d046e049411581f3272e007c00d94cb0f0200742b7846109fa16cc331c3070b0e0bc227ec6b30d7213f42d882410aaa107433183c10a160f4227ec5430b52153421884d30da659fc1e8423781960214a65805f0f0200749cb856f078a047446282370b6a16c485f86b30d72150c23084fd08621474463c72109bd08de9cb94cb0196017c3c08085118a20441e283c9003e432c083856f0f320174410801b08e210cc31788c70d361d2c32584612076476c20e823706090e8e53e8fc8846f476c11b944107461e2e7888f810546) (q (ReplayFast.packedGroup 6 0x1e00386488b034824775404d8abe00d4026454b82ca234c183443b84e210ea27dc63d030e27a2238d3292bc90faea2688f68737021488682418f3a0d0a026c2732239001e14f8977000e1a6c2d5910b009a09042a5861b0c3e556ca30957512d63c5400896070ca21a2482196291d6258d478b4241809a3c54026800722160a7c4bb862f04820f142ea882084830134003910b053e25dc31781070a96556c7838f091dee078c4e7404d800e442c4bb8107009a11c43b68241078a152c1f584fa848311c400385ab0b521d2c6dc911b073625ac008858120861a2412090208b0311c46dc94cb000e442c3b6804d020e13ea2a5cc67000d11c6026858108e21e646928007221616a43a5829f12ee18bc0838fc91f0a192c06c80cd03c63f541e2946709f627542a54799800e1d2c14f8977023a046c6b987cb0c9511c6003910b0b560a7c4bb80a708e116067f0804d800e442c4bb81070b021d2c833911b00360134008896b0b520e6ca65876d054616ac3a5829f0c962624712861b2c0e3d04344826d208653247ba4581800e442c2d585a90e960a7c4bb8d25107e216c45e80a90baa08f44ea90590f32160495080d912a70c6443848bd820e0a7c4bb883f10b60f148a385d512d20a7c8a385d52515216e151883f0aca001c2d4874b053e25dc31781072cfa4a84325910b2ab60e8c4e78f790b7e0f6406c8069130e3d0437189d5132120fe003874b053e25dc08e811b0c961cac3e5c43701a5152e4a9887089f73ee44de8e4283c70f6420281e327d105a63ae916681433d547e18fcf00d351c41ec885a800f25dc3178d3724361f2c8e280690092465c2b7877101b20f149c085b3227a40ec2c388bd000e05a40508f011de63c7c2e18f228143152c066810709f627fcae5802d02563f5401a82352c6e0da405087570ed620b403f840504da0f647b144fb806a3d247c58f8d04da13ea2a5cf851c46393c2e18e5082d3405472a8f91164e2b445a3827d09e62ccc2a58b4c800f486c69b80690ade40ec45e913d12ee4e048cb8d25078a03643b887cb0c5e041c0038ef9107e3bdc77583a302d23c224ffc0cd11a645dc1834007854615944ff8f691e8e3d0c7a280550b7e0f640038bcf17e22bb44c38f1b17d927fe7168e291c5e38ac2df83d915da261c2798bec93ab08ac8b348a581e2185c572406980d2229478a45c38b8605a24c3ca15080925c64a98342914b01a43e5862f10433bdc4ee85c11e2e1e2c2b184530dd656820b4c0a107b25054a3840d38a3a08240c3954480d305a43e591c5240a0194034801d003600443b68d25049a315c82c858b114a01c490d96c1053e25dc9509167130e034c115822d10424b744b883ca82d322940b487cb020e27744dec8eb1eb522963e591c5114a0f8497e48a58f964bf445282ff12ee22f43e5829f13aa0474aa284370a3922964bb8237008a486c45282f511ef4ca4466c16505e122963e5829f12ee59f4022921b060e02144de4169907e1f2c8e2921b2d8225dc31782a3119a23dc4ff858b20b21db490281691a4a004400d801d00ca093462b876d053e041c4ee92a10746459c4c380d3114a08ac116882107b24b747bc897192e20f024ffc62f12ee5b0490d87cb238a20fc46688f7020e25a61518f4113ba014c13694c891ef1f2c97e48cd8546041c08d83e113aa3d044ee804321da200c4028759105e101c202851307ae532c1d1947121563de423480a90782455c410483f939e1f2eb60829f12ee18bc08380a728da477431091470b1644f441f85570ade27fc3e588f71c263c14452803707ae56a446647cb92ee029c31091470b1620fc07b9153049a59f49c0829f276e09ec05b8fb91c863ffc15687cb1f4e1f9432b89a91da2314c70848f792ee5b0414f946d23ba451c89e856f13fe029c310858b107e03dc8a9967d06124e049db862f020e280401a88cd2b524abc1eb88a51f763e644d48ec112d205e487348cda43625dcb60829f28da47748a3913d0ade03dc05386210b1620fc85191530e264e0469280d72bca233425e84bf19f623da466c9772d820a7ca3691dd228e44f42b78efd014e18842c5883f01ee454c7d98ff321da200c7d08307025223347654a0192ee5b0414f946d23ba451c89e856f01ee029c310858b107e454c77e8e331c8a010c87688031c620c1c09488cd1c1127fe4bb80a70c42451c2c5883f01ee454c126967d27020a7c9db85991e163ebc7f18e391f3a195c76389a91c22094c0bc82dc8ee31dc400f49fb80c6551241fc045107d27e62e9829680af22fc02b4837a66625b42d946b78e7a1ada3b8d1970e49001e1ec8405105a20dc4078771000e01f24fbc5d30a1125de14f81232ae240ac4bb874b0b56442c32584711daa089c994497792ee0a7c81589f5228e098438783d492ef0a7c091902b11c6451c2ea8db912ed27d609196c1053254e40c7932893e72ce48718a8493e332646b982a719d527a604793290a3a0c4c14a49e7998e05b24f2c4a526e92776b148fb893af384c7198e090dce38c24eacd291ae60a8c67549d1815e0a6c14c81af0c42466a207c57d081d272e3c08eb0935b0a7c9da89ac938f4ccca1c49c5a20a438a4e1c747138355dc32549bf9e1e2c847d949bd929606c63a381b0937752a42fd89b3a19626424d8d32b097e50e24d7ca7714f6) (ReplayFast.packedGroup 6 0x1d862ad843a8de3137c377c6ef0de22bec2738c108dbf2d345a384f315a104861168120888323d4178436d83f6231a18ec31d0f522ba436f8b0906da2c0a18ec31d08821d843d441fd887e07f2457d35115a505960fb80b502c905be0b78208814303c49dc400781420c0400347cd89e62bba04acef71e0e078c78440199eae3f747c08fd10b863f12003c00706060282003c019012a02843a5916b000d153e06c822321a2047c8fb81210a9e25ca36fd34b2a3630da003c0070bf60a7c4a286de8ec313bc586401980e20254050874b22d6001c2fd869b0bb20a7c45f83c901b24c044b893811bb2193417b95af0d7e5224244862d115e00643b08651094622f488290e30f9a2ec247bc7e724ad22fe05080950e9645ac00385fb053e251432694a92652569c49e8990917b3aec7a696351eb91f364f9824f17311d865528bd1176a09ae0ab90e2814309ac17f80a08d2f13c42778ad6814309ac05080950d2e2b14950829f000e17ec06c8343069e4e041e38db901ae17c411382090eba03d4a9c89450ec11ea63d4831d08822c2a3d4cc3d06da30c234bc0a1024515467c782a11e4d0c2e39e962484d74e04050826b012a0bcca4e830a86db1394276831d16090c2e050826b000e17c42fd85d9053e15442a185470d2e0c2c178859504c224441b686df82464a8406c930113210db63608663064a1b7c53b88af0f522f5c5ed8bdd06da2b9a3d4c3570ffa21cc3e687a924bd1f3660b8c1d182228ac57d466392860d0a2a8c0a104d6001c2fd829f0cc608fc11e80290aa205b409180d912e210c423286fe8cc7028413580070bee17c42fd85d9053e23d4185855505e2048c05b80d9019a035c53b83430db21994950831904f64c04156825f0f9a00b43fd835712150c2e8bb811e84d74e0400385fb01420254083949d128a048c95088e1078e036426f83070ea208ac862826b2c720c2c331463b8c765b0c2aa48af935e2aa2433c0472acd216e8d884bc907f1a542cb482182ce22ba210c6c52535058601f961081430254003829f0bf61084022811d023603340508085104208f49ca88d302c2082447782d2904302140039381078e36e402289450bf60a7c8a3930105fe1d864a5830d05ea276c4ab898b139226dc238c24f1149028621080cd023604740228095014208f40309395005a04e4238925d0c4256ba238c0cd005a001c06c85fb053e0d0c0d789ff02790286003842127020f1c04a9529020e1d8492e80451bb218bc316954520d240ec02f8471014212fc20cc4bd0832121a3b0c421008a02546ec862d07d60c1a210c29f2ae2001c3b08227295226b43ae8961012a54a42108820906f0bd449f4421831e03cc11395d7010e02146ec925d032618749bd943929c2274c7958421207520be0c9937a90430a7cab880070ec2089ca5489ad0eba258404a894513751d863b080472ae202546ec892b0c5a5134863846b1d551e6674f8f1705423e1a3b0d571012a37643b087990c4256bc17847998ec20b7c3169571000e26b404a8dd9128a17c42fd95292d4a0bc43cc80f91a4a558c8938595255e155433289a910f6106456d8bf726962bba3ccc0950ec23764ab882f12d4a0b7c99494a9128a001cb628911079a5a1426e95071d2e2b6c7d98ecb1f4222fc7f947618c5a24ac99480952a520a7c31781070ec2188481d95a7060e247c3e5846b0d8a431c017837b100a20bc20385131362553c25e89c68ec30254347d25d060d058604382f9073605821f0c08720a60bfc1cd43179d0239ba04ac0070bb20a7c31781070ada190c3208095062e048c9508ac5078e03642fd85f10ec20f849c084fb047e08f4186896b0d1e0c6436089db12ae262c49c89ed2342093c3ce4317812a001c32086430ada0a7c18b879901b217c41f084fb060618b227dd17d050d0f861808342862f025418080950606001c2f884772952025432086430ada0a7c316917d127a219a04ac31705fe001c18b822b07c21e6427d812701ea43149028ac5078e190c320856d020e0f242f8938101291e767a88f4f03c63d0204ac62f24b2025441b80a089f7046c0038643069a08ac14f83c7236217c432092590ee2011490d944d2282184427d858708e202543b4cfc31fb63d547bf85c31f9d198e7da8e3f1e2223ac7ab431787c2001c14f8799062e1da49508ac511c2454c07a875d01ae0f2490281710c82190c083921b24b2431c0958e0d2912198c4eb91332c6643648538f048ed3089c022811b24360e6c06c80cd0686234c1a78208862f0f8406c83168d43436471946639c123ac4b1e8eba862f1e641f08317000e2b142b69141227a198a18bc29f0686001c3218045023a0c5a050c0a11fb50c5e1a7808f2282147418b854c87c30f8417f8821053e001cab883e122de08ac4b0879902461dc418d86a121f21d4c4d8909b07991a868a0800687c31e6423b957102461a848e283e10f3a208438d8eab24361da2410c0070c8611dc4ce479d800e048c3b887990d421f2c8e283e1123e190c32092591a4a11dcab8829f0c5e041c1a1899d12761b7c1838171031e021c90d80f3218e5a1409581931eda3834899879c8f973a3478282a11ee91e767628ec303c63af2350d5710d42001c14f82231a6a2582350c0070ada172c11f812308ee190414f83430d42451c4fa47998bf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1a1b7c27306dd123e108848e92d3085c4b44933858e24ca472c00711c9236e4b588da8d970104365448b8072122a0ebc56503ad072e39e81ca80b7115402d4725a70a4782211c97f205d084e10990f0877b1b6c211401f8e4a007a0dac1b507791d761a9875c85c71cec17142bf8d2a0afa4c3c3fd238123be15988ee82cf059c6f946958d2a00024bfd53f0001145e12685168a0f141c9624975841e4f5a282c36924e1123e282848e92d31834b07409d847202724b3c00729a1131624a84c48b8b088459245a58b8a16920dfc4c91e0a3a340df824a899350ac26481311e05256e7588ebd0542398a4a1c7cb16423a04150915c92733c147dc82a71d19241e7588ed1054e398a0fac04103e921067838f091dd63c2c2e18ef6811302ac04447719eda259a342cfbb1f323c1489f8ec088e32d445ab907915a50c7e009831e831f551449581b90a39001e00382f7031d09d6a148841026d001e003868508e21dc413a800691fb048c15c9329053923b625e8e57097d238e2f68482917f1224b0948758dbe3cd23c6d42f250e1e32417d3291256023c25e851d1896541c0dc46ed82c61bb496d4825a6665794376c7270c750f8660b8af517ae4a7c1f044378e6e1bb21f0caf524ce2f1a0c7c471000e036c21b83e111c6451c0c780f3104a001a1d4c3a9168d208644b84828f53105c26d475f96722e641278bb0815f02bc14e47298cfa35d235bce3f1eae09b47884695800e036caf44611865e0c1a27dc1390cc110de00384372b6d11c6adb8006886f4ca41f088e3228e001c06d882487c31a14003439ba236532c9104339920e1422100d18d0a1d034e17a8262818b0f142324007800e2c5c10080c501a60ce42c585eb02d3093462b8227254205a219cc0d305ea451c06982ff018a034c1138875000e4e044c3420184020bd4069420181a603145028201049a315c0698227018a4a8449f4201818a58e20d0c6211f29031606284b90342031606980c5030e0bd49ca80d3010e021413482630a8247144e8875c818b034c41780d305fe034c19c839b0402031417a83e0818b034c0c98227010a03140c3896d29c2450411b43e1800e16648a386b68403001c069819306720e6c1138085018a080488d921b010e26a43d28821218e0f82062d21b01f236e469295d7018a4654389871912b50e6e19c80d3000e0e6c391861d0c3e064ca70843726f61e9221bc19317bd0e6e21b925d073510de38c864c8737034c0c996a50672001c5ef89a90f4a10dc0c98187010e089c2a386950906106c863839b041110de06982270672001c0c98bdf0f4a10dc6ec94e0886f575c3af864886730c0c069431d8e02099a0d8ceb104de3aea069c1b12702034c27d899d063a187c310861d08e20d4409192a1158a0ce411589d5073e17f45e2963912e654bc32094f0867313ec069899d0246001c30840d3a7020c7431084712b5e0d4419c811d0236034c3948641086d0ce618e862109f656bc394864112d10c7627d8471000e0c742cc893902464a8456280d9019a035c9c082f3133a486c3d4914704be00b409e88ed06724b744a14339933a001cb6292af237e106c19c47a988e213ec18e8939158a048c17987a92cfa033406c92a1131226423d4d21b2d8215b489e8440867323f43d48339117d24e618e893900c213ec3b889752a8a0f524bac31d1272162c27d9140927311c43168939046e25d402283ea92eb13ec49c831d12d31dc41ea49679f6650ac7874939863a11c427d862d2d8215b447a893929d2551249cc4710c5a13ecb6088f5122b55c4178431d89f6267418e96a5000e4974091861197022dec5b4951b01b22b6218ec4712d4a19244a28dd924ba001c308831d26520fac022957129520bc413092ff132252a481f490f812e25a247ec7a9225622fa394c4fb133a11c45ef816d09790c7699484fb133a001cb52925d0c2219343978dd9128a1924038847106a20b7c1f58047008a55c4a5482f1241a245415f866511fa0c744f38b7716d22a3c0638b7e863b5a9431791bf08ce0c7456d461192ce25fc487859b262e25d20fdc1ad03f513ee17b847189f611c40038b690456184419989b1063603c65bf8b6116e62d7c5c08b670cfe1cc4078824f0d924ee227dc471000e0c045b4447188e206c62fd81b088e30d5418390cb000e0d54238937b2b16122449c447188e21d2c11e8cc1238a18848858f2f22d640dc27d899688e3001c8a389bb08e21af42cc83551eaa3c3c136872888e3451c3a580070c9a187c23849bb86aa001c24489af0e96261c6dc9067136f0f0c23349b1abae34944fd8874935f2dd4ac68b7a93532dd45bd849716fd25460ac923083f707ec84781ab12a11bb6376835c92872dfc4a1867d16ed1ade5bf8b6916be2d8435b8b76933b001c244937b1295262e39e8358835f06bc89d498796d211c65af8b6116f611c45b94977951e551c5bd44fd891213f24b9c4bd0d3254c24b4c03b076125865b48b6104d62a3a120d18f0481252eafc8b7e8e532da458b8b5f16f61ca45b0494396d22dfcaed8ad8927b0934132851798ae145a100c72704023584a6584fc92771db42c49543074124e65c08a8f16d22b64485d57d16e9231e51f824a86732b7419c8b88917f2e4c5498b91170e565c56f425184a205b23d4cb6d16de2a345b892d916d5) (ReplayFast.packedGroup 6 0x24e4841880911364e644d38f02837f4ca431680f106020bdc34d80c100e237bc2b981bf0912258434d902b120e40a44f8893925ce116484188e71012569c44d8d2f20dd06fe7b681bf04a21a14a1589bd066d09467b68907205224e4b1a853104a1103e7fd8ed11e2a103c7ad446b8e361c4435f440d8c6e0ec68d98f14862b4cec48384512051094648389390082241c81489390aba445470186570bc63e9a0b0c1431d9d04ee74b8ff11fde3f0c7ed8bdf19223c3a078c0910c5a24ac0788047218e058423580910c5a0c52078d329136216d423680c10ae603c415c94310a92150438b40f182c202440839329136216d423680c104a20bcc199831b121e40ac09d8433097e57640788b1684a30c1c04882df020e26c42da88dd027610cc86f84bb08f610341d8416184a2011c048862d1256431ca2689b10b6a4544235830705be26ec0b042518122041c99489b10b6a11b40608f6d0276243c16f82511392119cae2490f860e0c6c3088294827740ac09d48c79e263f7c74d8c871fa5194e2ea902a881b40ac5018915081a0d949e48ef71e063c547588f070472170432b86cb04a6050c70d446d81224c941838653008e11b2329c92b265225fc8cd872307d511b606083d4881b38347dd8f051f32231c76043b1a682275a13cc41d04f104eea5d846d1d1a3dd404b83b0818310340608571070d03060488107018204ec34d86530d7a0a7c1598f6d08da2672329c90f01220304083829f0566194ca44846c92cf2a0457a48178e9a12b440b440d886604ec17b8091020e030414f869b056611b43428867003e1032236d42b1cde3c5c77b8eb1007a11b49fb490f82760bdc04880c10566198a206c107053e0acc33183c313a221042e38e7f121e3d0219bc3371cde3c5c2068f04866f4f2474683371f7522f666d869108a23fe23afcf531f7e3e740e08fd88b8f15f4137840f24f614f601d8e628a6b3aec7ae913f1e9514464d688e888ef3d5c7fa826f1e21030609d80c1136215b4b2e801f012218b499495870b6211dc27c968d05123252060c0910276511409d82f7012211dc994862d1362171c25c85111b764bfc060857110ce14f429a40c1897236ec18082f708ee041c34d80c11c1a1a6c8e39111132a281438f45c782760c0404894a91362171c2b8967f28f626ca2e3c13b05ee26c4b46912306024ca42ec8071117a12242e392ff221e53043af89f3150a055c596475f9aaa265a2e3c9b12d1a024423b813b117a1ad435d85c7060252a43af871d12ce088c4c8475f82760bdc8918091298e0c0423b81070d36030647386c10ca638346aa8a0301822652329ce8d1e0a3dd42a58ee8818328044b58e6f19d23bdc775803d2966025c3af857d101a20143be875b27ee03042cf898923b218d431c8653271122f609d82f713625a348918091265215146dd92ff1179275629d8606917b383434d89d513b62a145a384991179276e7068a048a231d1403088c5224616549c985110d7e4c3c36a86d3157e0f3464a91130cc6445a45ec1bf117a168c445880b06ee3a34b048f04932f152c4ed8a07132e39ba503ce8104de3d3c75d8f5d1a1e015c7a54a0597be152c7b681bf06ee202444d89f504de3c5c9cc8f0293eb3aec7ae93cb1e95152e4fa8fb6837f3c4c7db8ffd1f4a195c1b8413b936216d40df832f037e02443a981bf01220ccc4d8968d264a0bcc9c9822b069a176403894a92ae204946aa851d258603cc97f813b2982023c023854b12f9280e78b8f871d3e358c7dd4a019d363c4cb2789d6932b247c3aa49738c460fd248ac91512873a3401c8ec0922b4f2432d47559e164f247d7465b807a39ba09dc91f234a04ea2a5c9430f96256c6748e6f1e2e3c1c02b8f028993134c1e6431592564ca41838867008e152c863915112e506fe0df80910cb60c1c0b6885b0e2624520dfc30706a2024432d89b105de2afc4ca8315053e180c80c944d005e52240df89d6862b2afc18382ef06a226c4b46920d1e5e03dc30391510a761d54264831501ee454455f8307233a4ca4a978c94899301841d09207097d0ec67468ec11e0a00e41d841bf89924f242af8e8d1d823ed40e181be899339bc7588f051e22070c26449ff90824f247d58fad1e9a3ebc2e18f7493f707bc17849f59e9a09bc78249e78d963c0a4edcfa51f6e3b3c6b58e9b1f8e015c7fe49d79f6e4f2478940c78e7a031a4ead4390ee1198e9ca8061272603dc169465b936216d432d866293a33f1c7ac8fdf1f06170c7e9492782621412331c663060e249c2fa860313a2011c31688f507d5274618382df139338344e44927924e198a4ddc8671221249e9998307124e180c2fa88f505664b74b228251233a5b12331c663060e0b7c4d88091020e058417789d1097226ea0b0cbdf1e1e3fcc7d081611d9527463aa835105be171c30385570ae227267878ff31f423b2c7d98f6d007e4af2331c091060e249c1a88663138f25344cac4b911d1198e183899513621d5418383510b8e181c999853b060e0d4496e964504a2271c18ad6550a120c5433149c7a3a64674b0e49bd9e2e195c78149bb86a20c9c47482ef17be3754b0b49b1800e024245ec5310afa22f22aec55d28ee0df24cec7cb0d09265e6748f031e0e3ac402b8f1693131f2c4a196351d6125ae4a193c886c30ac41b042878e96)) (q (ReplayFast.packedGroup 6 0x1a7e055869e9367524c3d949b1802a533a4d3c0dd019e234a468c8d114b526763df84d702020e824cbce131c4a0a846fe49959c723c2c7ef81bd1f5d26265908e6e92ff29245278a3d14a125b69db89f723b91f3e3e78bd682cb07fc0b2496b962a49dc58f496196962a1424a8b4292872d145688b3919ae2d32471c96d0aaa07a4471492b8aca31b412549158ade44f2392c6210e4918ee5308bf907f62f9a195c32b0c75243eb43883c8f7b02d48b887bc91fb292c59c8b3f03b62d22473ca4b017e2b4246ec5d30dc1231e5a485e3169922fe5a08a8509362d2a18ec51706391f7e11696768af31f7c5a344798af211e2447d66d1c2521f61fa81012409216e06b887c905f15bc80c48258c56040c16b47ed94ce02fc57a479da482384a3bcc51515551d4e2c58d8c8e2f2a145a38499168107d600581f48dbb15bc12a46999c86384c1538dfc80fb00dc03e4675955a178c558466f8bc6305a296c6750a5a19ba31ec57d1b3918b638092048b2740d4a7d8552890341ec81a847f0902164ca7d45d78ade59722aec0f72a71135e31183ee8997444c1f944b7ac021c24ae6440d8a9227521f6cbdb0b3a2f62170cbe717fa2d045fd8bd10c160b82034c06907410fae5ee8bd709ca2f52140c40b001d096e27184ef1821063e3108007000217c415f88f504c2165a08ec66b086d023e6df864480d343e42c6405f833a132a00cc01919d6023caa280630122354c62b872b06a20d3408e8007020e0c1c591801f07da35b4137871e8033023c0488069023a0fb4180808f0122036c034818f0d6a1aec00c8489011e5514031801f0122047428e805f0236001c022944d00e20f141f8950f04b6128c243838709ae536499f425ba34a58348b282f71389063e047809101b6023caa2806300be01a42a98019003e0f2434d8091023a14740838045289a0f142ae8977103a4694a6c89e9081a58ac420826f0f390066047809100d2006408e83ec8033023c04880db00d20c04034818f0d7a063c047809102365514031806901b2096c25b84330d361a14047809100d2036404795450122047428e8063008a5134a6c89e90fda00644b886ef0f15096e2448007094652245fc8bd117f62bbc93b912b07f2570cb018be6831f023caa2806300be01a42a980711eda119c5fc8bd117ea2a94249815921c501a61f5825b26be023c04880db00d2023c048811d2a8a017c0319329097e116ca98871b06620c6c1e284d9031d01a604783c90122001c2da811d2a8a017c031811b020e0114a2693290c5a0f14034932b117e0e04389871b0e464c94412863d0bad096e048808f01b602441f5875307d6096c0489325066612fc25e808f008a4ca4a268007023a551403180d90b6a18b400c94f7063620bc0c787130e361c8c1de833880330f1c980801913a2210436f826f0a9646947a08f4f14223d4212dc08f008a5134048954500c6017c00385b507d60ccc992811d0a3a036412d8197016e1a642ea87791eda119c1404699811e0114a268091000e5514031811d0b6a041c034932b086627a438b425b878e4c0400c87690dde4cac12d933287d71b741838091011e011431683eb0e261a6442d46dd8122001c04795450b6a018c0838045289a1b741e483c50e1601a4488830680d33f6c7aa8fef1f863fc47e7863700d11b76048808f023a148c047954500c6024400385b5008a513418389110db91a163428251285626aa2c0c5811eb51036206962a84d709ac7ed46bf8c6e3b422e3c1d303a20822238cfdb0b8e3fba140c6bf050210348d24281850211c23bcd62b13ad1c5e4ff884113a2277492083b104de160236ecbdf137d1afe6208ab7160e41e461c44fb962e2dfc2ce8b7c89af135c27d4653a3963fd22e8d1312d5d17362e685d08c7734545524629853e194a2f4c3371285171e31b8ff0859b18a4a7282cc8b3f09bc7ae45739a663d2a2aecfdb1f9e3d547f78f0f1f8651c482b86dc8a6b34cc7ce42519c1a0942236d1df0c75030602180c0848b50b40608244881f4afc98743e1a33a444c82e43378086196a105c5410a7216c209dd0051dca116480e40f189e213bc57d40c1807600fc732408f818203c4180808f053e0cf419d813b0d7a1a6c2368abf06460244adf892b008e431c8a8810709120ae413d829f1362103c1f0820b08660e1c29c88fd221e0cdc8d28874866f58348a489668417082c7898ecf1ffa44fc7d2420b84160cdc788446d9bde522434282512856196a128c68528560df478b93ff1e0504ee04780c105720c8c14f80f10d360944433801f008e1514994892b289a466c14e93f10b7204ea19bc559041639bc75887791e2d082e2e38534827704ec135840f118e18dc105426b9d8e3c2c7f18f9d08a244fa105c5590bd2224c447889b0eb627d42be859e837f478c1a1408f9362030407882f70602024499481bf10ce007c023808f289a18b449590c7041601c4135848912c10c4e76384571fc509ae047805f012251342a9900912ee04ea105c69b00e240ac4f8934125ce528c189851d041608b428f83370912239cad3910f2c1a103c8b2863704d62eea19bc51f205609ec9a0869b0a8a36ec27c960d081e0d5c31b87f5174a589c5f741bf81e21a6c06081bf0d7a09467068f6d04a21a14a158e6f1e2a3c5c78193ff2211094670689072052) (q (ReplayFast.packedGroup 6 0x37aa48cd6471232304a270ca2509c128b65a284e715a128962488af109ce30024f8c1ff027a283a4f3ce311c12094c72249e1aa7226424e4d6511e252626011841b1041253e78992411f6d252e7dd92411e2d24ce3a5893292632624746479d8f3a38ca2a9c5531e0a3b049e28f988aa749042a98f1685a3467c49882d0926736fc32649278326006234bc6971f751aee35d8ff891a3132421846979d823e64b088f048aa749044f38eb085fb1a5c4688b5c816b02d42a9429d8bfe015a0b7c2fd1fb902be14e80af015605ba040c71d09bd002e3b7800b010124866128a7307fa30fa1d3c733074d126e39e849a917b109caa942c58d2a0b1241fc9ad13e120be0fc89328597173c16547818002001c4f041699b4e05a227ec4fd12951cae9da894e8c4b1894ad343a787fa0e9a283c3490a0d126e24d95048d773ed476686cb1f451a4638a9378816b07dc0ff80b48beb39ac75784451d4d0b2e16595388a6b41bc82f44278e262722189c3ef12420fc2169c2050e561efa0b2c7bf07e2189c1d040cb9002022a034c0cb0d36015c2b8829f0bb20bdc4e883c30792181419d81650d7a1aec15983231bee0c4c3c084ad094e149482181f103e60044169963911fa4a8c03483f086273c2c7f181fd0a69059602b83c301961a6c14f8d2b02ca09ac85f87072ba1059602b80cb1a560cec2fa860507920f0c4e883030d3600042b8829f0a8a0944135938708461efcb1c8313020228b440e838308c220fc21340d395ea2bc42498a788197015c0b280d30326063429183c9078605c414f80cb270e2004b6c42e180c25b62069c0570d2216d424482b30c0a0f241e1816502e215c414f85d905ea0cec065882f113e4c7c00882e101a658e449b42e1881e0b3c5438a8105fa115c170482f819616d43c0d38708462892348c60502ca015c1e483c30ae20a7c2da82510b8a5b1c907800114e24e1c21187bf2c720c4c3118a2d0d5e591a189d65914a1094645e86911fe6115c7f641fd86263f72065cec71fc63f7422b80ca82cb000402b857107860f242fa8019060e0b7c47a82b31bee07f4178964502ca0e0c2da95c5097629ba0fec01900ae0f246fb830705be0f0c14f85d9105e108c9378927150e2a0417e932104a2115c53782e108b61e0445887af025252dc7cf8e8b03fa3e6a211c3f30eda108a3d6ca0f0c461efa128c4570d4609447e98e9b02f21eb217ece991fea3c4471f82fd1f89249e71c8fbf00aa249a543cffd1e2e3f2c72282fd1d3d249e7ef8ec71fc63f347498f0b1f3a156c4934a819c12398c7678ec305fa3ac2537cf0f1fde38f41398a6e94fb3e1c7ae8fcb0b863f5a53dc6550cae3e7a538cdc104d529be7f98ecb1e1e58447d04a5d9c4a3a0c0868f7a8fb7403c7938f8f202e1f6c76e4a599c7e043474c4a579fce3b342228ff894a3512c4bf4a4f9c6a0f6471b42519c8a1a8c720405780ae0944502d6a90031094602b801903260a7c15b82b304a10b1e50286c51e3a156c78c4139a72a098c163813921c928fe20f813c884f15542138947805a283c4a345e99f6e3b3c7fe82531f4909467b687710bd2280c4cf82510d4628fa496d2c3125927fe25e950713fd267e758942b1d810dee3a691fe859f467416740ffad3e03fc081839c859f0b3cb62853729f9015e1bd81cf06f615b414f85d9056e1c1c12a899f00ae293686e8e3294933c5c7ae826d1c89290e25092d283d307a496d4a1da576384a4cfce0d00ae25a67828e3304fe3d3216ad20f05a901be037802c86f70cbc1bd46978d2e22ba241c99f0905248e167876c8eab248c724437b856e048c302875506f60adc14f8a1d2ce6053c2ec82f5113e5b1c24489372c7228c43b6805686f70adc09182b3056e0a7c2ec8a1d1bee290c706837b101a1df402b93c90eda39bc77b8e132c7225a49fb4a43946238cc7468a4b12d304344b4495f895a257a50ec60305660adc14f85d9233a0b3c47e8a3100af28749e48e6f19d233b47818eb100ae3c1a51fcf1329fe3eda4afc74d12bd28f69e48a30946b2ff45a0859d17f525a65428b39169225a45934a33806e010470349f393e62ffa518cf051f6e09cc7194a1d9e2e4f247dd4755856e048c3aa442387e20fbc0809668859f4674b6284232d020b3a31ecfaf1fbe38e431e8f528eab0a7c19e833b0eaa0f341da8a1c8eab4e1c3aa4a1d8dde286c50e4a2f9c1238cc71886cb1c8928b65ab8b5116a6293459d96cd15a5289e7858fdf04e638e2512d639142221d2511d6391421288676f905e943b3c4495d8fb494373c447fa82731c7d2866398906c942b306c60b83f917e528465258b4907fe2d1a050c24f0141283e07e92d09417188c41fc395107d281e57c848d15e1225e17d82f9097d02d605a8896940b1b142b4855f201528065368c1b07fa2fca4ffd53709b527de5ff8aef09da2fda4fad5912a2922be4578b5093e713945fb49e9954a2d0403c8a608e471c4c39149db835a136a396c1570e591c8e38d87230671275670e8f3d04e23bd24e8c3030031272638d87230e4e0ce24e2d30f206a20924dec2f500311e4e13285170daa093462b826504c624fc28b801b003a1e4a4ddc01b2915239e57a83fb15d9234627a8ad485cb087417247ed91a2470c3f648d391ce2c5a037c8d300dd24de59c8b4b165a2d3456889371681) (ReplayFast.packedGroup 6 0xca481085ed08c10ca61e183c90ada44f4b238f2b0d6e0e0c7959333241e441c2e286ef23c604646ea87bc83e7354c32181f30c9e35841d485151ac908062c4856d0b6617fc35986430c820ca410083c9152e0f0c2f68483121d0ca62c482be840316242b685b30c82001c00085ff0d660a1c321854909020a5c10083291ebe2c5c5998b2704fa34a2194c5490c82001c00086b3050e190c2b6850f0bda238c36086d7107605448c9845d17f22f0c5ce8a6116ea2fdc281821d034a0ca2100c6410c8612042c4856d0b66001c00085ff0d660a1c48783c7152e08042f6893b232611745ff8bb517862e745ba8b4117ea093c3438cae952f20fc7af8b1689030d4c54b80ff0bda12023e9c655026641cc44d9619029619c439887d2959700cc1398a7e959326f48914ac3821a23aa560c061157f01140464abb80c202320fac6bd228101f60fa807c89ab135488b401fa49a007a55cc04529ce0c7c43485b6956f1c04b5a48ed91da592a089c1131de12ad65989277166d1a9e39e86a68223086c0884aa780a609b45124aa5a3ba2a922a9d4890aa52a964cc81d4945700ec9e08a2a95434b9c1658508953740842354a97a21e56a254acf032a123d2a415c82b14b52a4e0729126951b05c400c4a8b8066156c0a6c65702620532544c217092a458a539cc1322562f62538c019024529be0418019024d196e04184ba8b4b169498240c18182196a528c083003125e6159947a915f25e428f42fd85fa22ba194c34701ce0ca2046c01901060232516cbdf2c29169e20b85a70c9e1c6ca8f4a2b80764092512c0352149287653580bf15f127c65be8a5307fe2dea4f0cbe707fa29824e9c015003a02324e2cfa51c6209cc78149ad83f227c20edcaf714822bb40ed8ae693533ac476782731c1122f61ca88bc85df0bbc132496b88ce52244b4cbfb17a22f9c0ed8a6092af39bc6fe82731d35253e6cf9191111d24666cf84fb1c8123865a28b4109d62b42462c70111892366afd8af8903743dc7dc47e38e263cea3cec5d305311d862b880568ebf1c14aaa475d97b22bdc6068cd718350db6163836c89973f7c7858e391c963efa1b6c94f0f3a50349208e4b1f550c3634691c6844f00cc3b041258ac215647fe40878b8258ea042ce5f0fc61bea041c08301b20214003875d107e5aa418184fb1ad9021600396a9061a020c0c380850236171a042c30d0326020c181833b0106525c0438085044e05c4003812501ee236426589a909f63fba186c30d06d91d7619d808286db206c041430d81b2020a0d7d68f0ebd020e48c808282731c14353408391c20db40c382f501060aec07b875d061a06bc09c95a301070bd4181836d01060214003939304a22d045ce8a35176a093c7ac413982725352470c36d010e021411388e1070e51f406d853921e60494079943086db089c041836c925b15948f78d109233001cb5448e1810602140b88007060623662f48f6d1469233e607859d181920dea4d80568107064cadb80828f4b2b4457c859d15ed132ea3e9043205614e4a9c416989962712041c19306060bfc00385b5044e233c95090c311c205c40838169058e20dc3d29639010628720b4c12301ae089c467812701f24a8486188e10912001c46c931f09f614dc720816922f62c5a46cc8d9106e58e246ccb1912d5233e17f80070b6a4a8411390c311c205c408382f5127e58e446c82c7119e25a246cc12301ae4a8411390c3024e23649b1931f236214e438889e091b3048c113812701f2430c0428007020e0f2442885370a724cfc0b488df2a7258e438f89ce919f2c840418e12918f156431b88d9192515ae2b5900c890f109c243481ba3ee47b2042c2f501091e967828e3300f63d3236dc8c7162d01f601b936f00f9021636d8085023603e407b820503fe07e41138007032a122425782ff2d5224fcb1c950e810b02148a9819308cd1c6627392528db7048c0c9808508cd0b5e95782d7104a55d22b3c56728bd1a2e5168b468cc72bd46098c0b17ae2f1c3668ccc810b021406c8085295247b22cdc9a31e2a156478944ffa6da444c14d86db09b113865159474810b001c04296a905ea0bfc22d8193031612bc2528489044e041c270804922a607e410280f501ee03e409e892d04c6431cb1c95d30e3e246a270c0850326048a20dc1c309fd0216113808506db483c0934085800e5aa423081870866021420d836d083f166c4ab436d82e20db404390c7083e44ea1b6c36d18ad107e11390530bfa52a21b6cceb1a7632fc3458d6c810b001cb5482f5060611840c3843302e21c2c04286e3067a0c9c1b68663083e08f44e984e08cc71c643908d610df61e941e489ac883f10cc0b88007119e107c09c84e19fde3d547878fa10d163b2a20fc4e112323ff47898fa514a23b3a1b6c43302e20db4b238ee31e66406c9d5900086db11dc09cd3932246198c3ae8541131d021600396a905fe0c0c230808502720d3c6b083432c8e274c51286ef06da107c1e193f310360ae209cc0072d520bd417f8303030e10cc09c8a6f0b361b7a537c18708c20c0c17f82f5000e5aa409c88cf0ddd04e62308fed13a6021c04282272c8e29bc09c847694df591c120875d04c611da528c34b026222b43c794948273448c2c781390cc5233e113841f119e44ea0d7c1b3035d289662b8d0104de)))) (q (q (ReplayFast.packedGroup 6 0x243a162c1ad0f02494492783b525460b1460d871d0e42276c08c8c130dda1cd433a8409082e1b645348c0507ee08741c4852f04423884556452f8f02492c29780cf03a91bb60d690cb270e493c1da871d023240cc36cc1f12496283a33ac3b518d5193e250870a86c7086424c8362874f0a5c14d899b0d3d0766003857881ab2c5c10783a70e662c5c59f80d503b22d1c2e5d2a316890e7639c8733183908fe9b2863d0db24d7c30085cb047e0e7447a8306873b0e7433a46158b964c0414c85978baa193a1cec7490c7a18541ce93b50a120c9c30085cb047e0a5c343906f08b64cb21ced35f0c02172c11f871b0e3a1b546eb82972226522c15a83f300363d94250839d0b2e098418345f58bea1bb4769843f1d511bb621e84571cd11b86b3886e11d7210fc79846e1887a115c75a46158c7a4ed430a86d9895a19d619382b5856a444ca45864f80265a8231ec38f0a4e0b24a3d85710c7a4a8c2ec896a8c7b51ec290872f0a4608942b882c90bb2119c1288a6117ee2dd45ff81d915dd0b2631e808300320acc9da823f059251ec47286f70df2271c193948b1baa006c48642c9859215c42b681231eda4c041e3899507e6119c6c942c9859218f6116832b0ce90b2631e86d90cea0b241a980830b9608fc300864f11d11b6631e8e6d0ce918f615985cb260a51ec2b8863d1fea3ed47889425101a1ee452893ef1c7d18f6a3d85710c7a1a1e15a90da8c7b18f437791e3078e027a33ad3010cea0acca3d85d50ae20f3233ac605064e498a327c42722fa12f231ec5cb056626648bc45c584f633320fac58903e9164631483ce8aa351cc5f4453f9c8204347ef450b8aa23a8204fc08314e1022e04586270f7e07fc0f883ef072a16242ca8195013e4d6c2858e17103a3f6a285c6270f7e07c404f935b01160fbc1ca83990b1216546358933144513262228aca896712cc39d873d17ad12ce60a874317b50b4e01780e31bed04be5eb83ff17b1027e045862707de16242ca96390116189c3df81f103fe06541f78395013e148c5ac409f8116189c3df81f103fe065407283ef072a16242ca83891b923fbc7658fcf1abe3c3c7aa8e3d007e0da411a8053150a2d0c5a5817702e6545442587a7013e04bc3b1408b8c4e0fbc1cc8c6b2db2132416986270f7e03f4635808b00ae12ca247cbf717fe2f442478aee89674bc41e6408b8116189c1f783950732162449942d38c4e0fbc1cc8c6b099212cc04583950b22162416989330a8214dc47480570c0d132631383ef073231ac55f83ef249a0f3a045c62707de0e541cc85890b2a31ac1f9808b0a16132455f9485249a14fca1c8a2c8a7f119c795450b8c4e0fbc63587bf01fa0e641f985410a1650c42ff96d900ad142e31383ef07322afa281c5150c6e2c3a045c62707de0e6463585370116140c55f83ce8a07140c29b862718d60fbc1cc808b0539140e29b862718d60fbc1cc808b0f7e03f428183cc81170e1c023889f0115140eaef814f25e1132631385410baa54e43df44b38792151c023918f23da49d2241d639162d073604c8d11039a16fc1538a2b09da24b2240c0990062043416b8c3a83eb07d4050445f8c3e14fa1d7d43913921a8c3cc42d7901e1d6402a83d9075e0e42033d2af104a019c16b445d8476500a21cce170c790fc67888e99054e3fda1b8c083000e19d4547432b81ee29ba194c0ab15410c7e0418001134d0b2e05582cb0f3a143a177c3ef05960fc2100cbad187a31045098a7483f7195c351844d06e107ce38d87130a2e0bba0d7c655147503061998306814317fc0d78007014202444e981f30be20ea438d85fb0652190c320856d000225ec15f80c10b121bb4468845e835f02844e88007014202444e981f30be20ea42fd83290c8619042b680011a6e4964376842d06561c6c060831f23262dd4973943881830c7c048804525e202340fd82210a3902860f985f1075217ec32186410ada001c000820101820afc810858b035e0f1c9a996d108ba028499586ed0655028600393532da2117400090210d8210e4050445d978a15e47ed40a1ada24d4c00380012666591c86086b70a2a30546018c1717da1cc433e845d0dde478cb5c82f5174602845dc445d82ba524221cc71b25ba07a4997830706361b820d7c0c1057e162c00380010be24084194820103e60ea438d86430c8206bc858843908ce1172236ca6b14c61244533445daa320caa21cd44b08d90cae79589932b8906be15f858b000e17c42fd86410dc23754b5c84c908ba464c23f40c183e617c41d486411a6e1b64060832b11e103060f985f107521b644fc8d370d36190432185ed0ca2150c1948201000e4f34181894f018234ac1e393530ed2464c22e863b035d030650187cb0872030488a447f97862dd45308b9d04fa2972194d6d106510ea6321856d000e0004285854d1b3216ca194c5ff000e007c1e48329289615b41d4913d08db2f1452543a9800e007c10083c9065207cc32080010a1e12cc1e1935307520cae17b832a8753512c5e28dd5148e15e448f432bad6a26ec3a94329800e007c0f986430c8215b400085fb0be2080419492dd03d211b439185eb08fe17b4810932b2c7e0c1c99786b706621bba194c007003e17fc10085fb0c82000419483a906060caa1d4c1f30c82190c00380010be2007c2ff85fb0402) (ReplayFast.packedGroup 6 0x8a4932800880b3187c29793528013020c44f8009234601645fd823d13c100260a7889f15de4d9444f8bff113e0024a568bd080130a0c02c889f001206bc146889f025906be44f8bfa80131fdc45587fd0fe61e7c3fa9673010600240ce86c709da133cafa955f074a0fcc4908731025a28245f18c23068a24041ed92e310fe19ec3d1412d8106278202cc2832ce64d940a7889f01062ffc5ce8aef17fa27345fd80e70c1a083c39889e107fa4a8c4fb8bf7033a1b1c1548bd1091e476466b925b12ea1ff43fa80bd025a1fcc86984cf119601640d742a9ace62ff439891a317ea141c17c8bb48507227c0418a60847b03fc987423582623e72101c655088a04cc6c541e389f61e9405f88d30ec6287208dce9b0a7e194c52040f58cea0ed4a1d40f3800e25f203ecfdf0af63efa026c1a3000e01f414f804d0aba03dc1658c8080fb013408d80b700fa3c2c78a8f130c6e03cc07b80f5053e078c13d80f9000e0aa43e38b292c4e2d3a03ec07f046a03cc07b811b01ea0a7c02681e30aba16e42ea827b1aaa03e4003810700fa318c7218e411c7238dc31b8369040638c470f8b29169e15f42d0927f07b6221444588890fb221e441a88910cba196420385e70e6a232203fc5650abe3fea03ec29f009a15742a081f100fe08f403e805306563d6a03ec07d00fd08f614f811b020e08f4101963d1ea508f631b80f301ee03d414f81e3000e2d22101c55d0a8207c4195407f81e603dc08d80f5053e01340f1855d0a8207c403f805306563d620f1d4352c7101fe08390a680fb041cb29404d823603dc08380b7139e4bf403e962b05061db41d1805503c600d4139855f009a01fc31c86370ed64a4c3ac8c611faa50941e289dc83c7046c97e80f705061db41d1805506ce08f44e7807d2c56001c0838f151dee18dc2ac823903c63c241e280d713ba431c01b88c3174a04ac10188028507046c97e89cf00fa58ac083858105063c5431b8559087600cc7584283820e157cb1e407d8346046c97e89cf01f203dc0f881f9020e18b42c0805300fa0e6c1d183c5108200d4136807f0ed61d64a388f7905463f5203ec1a302364bf407b81f103f218b42c080f501f203cc0ff8007020e277401b80d700fa23aca208f150d7a446c8768c810b5e0e8c4208803218e160c1e08759274e11a451f865a80fb068c07b81f103f218b4083828302f2113c03e42839d6223ac75d42598cbe31120d7c369013251aa0d1cd7919d632fc01f8c570ad2068c6b6826f11461ed444d8d3b0cae06bc12c8670835f32fc0d7825988ae35920d7c69b197e315c67581a31ada09bc69d81310ad20d441a685772749068e69d8ceb197e109c44387b511361edc3c787af107204a43dd8c57057a35846da8c6500a616642b4803f18a204c432b94b7050635642228a7f065210549cf907f035e4e9439881a30fa6083441d80eb04b10a0e62b82bd1ac236d4632805319d632fc21388870f5e0a0c2b78569007e0d3c1a9845b0522410c64c883f002214149d08d4b1a8a4fc41b38c5b1a510af66758cbf0ad20d441a68451057a35b421388870f6a226c69d813127324e9434d857782e20c1a213c283003e3d7a15ecceb197e00fc62b826f11461ed444d93cb1a750a0e14180b7197e34fc675883f27aa35920a2c131028908ee2138820813711641b28657006604c411d86cb04a6420cb1a856702ee05e440187310252026ca5b94bd033620ea064c5610cae00cc2b390832c6a1ba43728803101a20143c880c881db010422c856681931b2c129820d025252f40cd94b70cae04c411d845900820d9482780c90622170443c809b107615dc776409b809e026c3ab40c98cfe0d240ab8131047601041b287eb0fde1fa43f288b503d6226462980c901da15dc31885bb057a186244ac45102f200cc22e489386062ac2138c2711bb5219632b91689077337445d80c8904b08449ef47bd82921e7635e80a08acf159ca524769ad7e29023b1c59d14d11d8605085b48ea705c4494472f80c60232395c2ed127d1bf64678b4482731bf409c42d185a2382400f872e85a31d4c65f8ecd0e563b3c866823d0b1644f412a86b30d7a02844b78ed11da6094437582d108c22ffa168c6bd0e96162c11e93cd05ee1884168850f0bda174c54d472b8e563ac23a9c56f0e5f3ac43958ece8a57108c9c34481a1464f320fdc055090106f6765852b1d82113475881fb037a3822295ceb10a561cae139826f1c123aec29dc047157514ae7668ed30ae23b44758853b1d8a0f147638e63120e18dc295453b9d9a1cac76183810ae23b4476986eb1d6214ec2ab85370b3216fc76386490c6e179c44a889310ca226c3978ec9087a2fea397ced30e5e00741d08ebf08f609441a5472f9d9a10b4217847b09823b2c1288e588e5715c47688ed30dd63ac43958e6319223b1a395c3c51d8e3b142df88c683f73ac400c81931d9607ec75f400b807e221c9d2800b0f6d1176098865715650dae164872a86570cac8b3432986d611720e6c5650399081610283288e4f1c9c4624693802a2622332c6930cc909e62a182788e471e7472947218e92397a1b1c4ef06c51bb63a790668b4f12842d3401f94a2007a2fcc5f90ec10b2600382c88a6b09a42a1823d0a6e14d413146d98c4626720c7c5f7031d1446288902a84f314ec13c452f8b12)) (q (ReplayFast.packedGroup 6 0x419f83330e921b8c290852503de0c9c2bb82f70afa397c37d913523b61f1436086d101220bc448c8261115e252428892fd2c5621443b482b708b6157454f80270c6e1fd45d288f7179115f62bb82f70e9214940f785210aae15cc19e9247000217cc1e4894d0122246411f851113921c741788a350b1e116c33285548aef155c2b982f70b6915ce92380010e9217ecab591350f8a14942c589fa8abb3b447f48f1515963ffa2acd3ef006a35ea2abc601067a15bca9487490df61b548ed8e5f070a0e0429c85570a6e0cfc19992470dc607344d88ac723ba11dc510826701122d044708a56839b1b042ac81cd05a20224170868308ae286a0e6d1d525ce444c0118477039915662ac8b1b16a62cd45698b3b0b8a40aa2acc2d101120b846fb89570d06286c0e1814d1389073652b843f0dc217d476881cd1d8910fe52b843f08ae3faa0d1c1a30e550e9e0d183a688bf068c22f4189834606222a6c1a30d3d152e0d185a48753068c1d4451d83462ae2287c1a3156d14360d189c6815f068c057431d83460c72284c1a312b9141e0d185c68a0b068c2e64503834623a219cc1a30671136e0d1894089ab068c49f44cd83461c021cfc1a3073d0a260d18288891f068c33b447f83461632082c1a3020911de0d1866088e7068c2f7444b834618fa21dc1a30bf9109e0d185ec882b068c96143ed834615321edc1a30a390ec60d1850c8737068c2844209834608221b4c19d0e310d9e3a787d486a729845ba80bf15dd0d46977841729bd0d3632480070e96419c1a687cf069f1af4290434d93a20d343a5910b2cfa2ce471c8079153a0bd449e8bb117322ce41278f52869b001c52d406380c62afa194c1a32afe17b217cc2f916f90c5e8ee88f885f302fc57b42ef842e4a3215bc3ed16710ad60d1850e8567043401983c305663c9463a877285670f0c7928d171e710a361069510845f1ef489e412d90da1e6c43587e7025a46ea07dc1a30ea2419407d8aa0837f0e2423941b183f2136a0d7c4a30d1a4bba096d21124cd016e02d8e43045e06c202dc05b0bfe2dd42fd8bff000e298471f812d15de27dc05f84f31bfa2fe41e3935f037d04b671f80071c7249845fc863b0a2a139430f8e3d17ee40cc1da91fb13b61c3408093a11289016e71c8bfb00b637f40918a6113c20ffc5fc92a3025a38dc1e18e3f035e015c19282b5259611fa0d7caef13ee02fc3028b74825b016c1d283cd074a38e45fd805b024629844f083ff17f24a8c5fb8dfd28fa00547048e3f0626070c2618aef1c76525c23d842a80b70f247198e3f025a203c401805b1c1104b60d783c71c6e38fc5ff812d01b20b24577918b1c4904b61e4828d078e38dc5fd8e3914c2278409683f327d21854712428d853e223a117c1af17fe38e4721828d17f6178c1178b7517f256dc07089e11c7e4a8c4fb428d8c5e390c70985650c920a447198285100e22441468e25014e08dcb3e888f053e0acc5fc86ed18ee0f2c3919222856719241488007035e2ffc71c85130e6a18ec833875117a229840d78bff016e2694b3087fd03c21e7c9a68a2e845f0ffc2f18a6101b62dd20d8cdfd1c260a9c5ba81b106762bba0d7c1af067e2bba0d7ce39016e0acc9238a61045e0a0c0d7422fa6c608bc5e8924714c20a0c5fd8741067a598419380e725962e72159c1a3037602dc5fc82b3000e4a845628d9323e64b0c5fb88d7045606749298bd085672fe4530863b07fe2fec2fd874720cd06c671f8dfd03863822044c08904de0acc789962b036258e400c819317be0adc94c854a856f09bc04482b32c5658e400c8193056e469404186492d8e27c215bd639008e09bc3978fc7056602247c18f5905720f147e985c323490ace044826f1f063d64b1c82b31f6e011c3978fc7234a170c1e18fd2856758e400c808308ee0acc0d182b715710ace36296390032064c5ef81b1089e09bc789803f06fa20343be80891f060c5c4e491cb13b109beb1c801904de05c40d882b3062e0be42a582c708ee070c266426f85f206c41598317007202241779639003205c423b81c304de40ac3d593b084df0acc18b81b108ee070cb1c80470e5e02241778097007246941e18841054209bc9d88f4f28323d4217cc1b12c7200640c982f917bd0ace0d896390032064c5ef82b305f3112c23b42ef9e8209bc77b42b3834658e400c808309aa06c40b882b30a960b1c89984cd026206ec978829f28563c0a159c1a32c72006404184d503262f7c0c682b3037656ac15b91a50a460ec432492a708ed0ace0d196390032020c26a819317be063415995ab056e469429183b10c92140c23b42b3834658e400c8083008a06340e885b68113068cb1c8019010602241588ab88113068cb1c801903262f7c0d882ef08a2020c0448171062e00e417c83291f4a0acc44e90e686530be478983172c7200640c98bdf03620bbc228817106523fea17cc1b1062e00e4b1c801903262f7c177845102e21a8c2ad834d07620be4781939902624eca1a6c1a305de06c418b80392c7200640b8819317be114404180890566522c18490e71e0609bc7a54329972e3e9217cc26f054e15ca177cf170b3e3ff20d8c1b11d9d06f676781bd1da50b2e98785d505dd0af630f930f10f90aa63518ed2851b0a8c6e842838e9e17ec4e041af97ce04b61fe8bfa8013) (q (ReplayFast.packedGroup 6 0x34cc7184279a7da221a135ca6d14ce296ca8d8a4083b3187cb44410f83861bac44d907310c619b40a3841b0d361d4a006c00d01a30a441e280490ade1e241f78c6b0f7e14bc8cb800101a10036006810f07920f140ec826b0b6a18bc7ee8fcd1e163f8476385bf0b1909ae1a6800d05220f2417541d985223d941a6800d04d6076413c426b869a0f2415a86690d7a1a6c4e7826a869b003414883c90ade161485f85b3000e1a5481d8f650af21a241808303069a207448b42eb84f2001c325874f0af109e62eb85b51eca220c083871e81a3059c507408b8ade56c48fe85ac801b003400f90c1079215bc2c5913d0dba1d2c240400d803e0a442b783c5001a0cf4070808b227a16d42d985850b0e036c00080d10792012466f86b72cfa2334308855708b6441c378408b852215bc7b2869b001a036c00080e107920cf400f83c50d721af404585a921464f34325903b04f2024e37786b6801b007c14883c9078a00347b28093000e033436e90bf0bae0ad463592e7072225f2049c291001a1af423082f70d721a6c2b783c500920004049808b0b520bac2c996b50342007415a84270dae10c2175c2911eca1af435c83c9078a0bac325408b8ade16c404585a485d7007c2b790bf0f1201ac2ba4093814e4b9c04986250569003602481652d820034049832523b900362b783c5232e0fbc0b2913d003e0a441e4800d05d615d619a8391a5fa16041368840801b15bc2d985850aea0f148cb83ef0b6a059489e801f052210cc1e4845b001a192c3a7833525fa09b42c042ebada23d942da410f9da617147f183c505d6043c35e8303150a05e47f9410f8b3205942da91971696292c9a9810f0af24d7cb688b3909121aaa175cf170b8e3b4c2e2801f1fc60a441e282eb24de2922175c56f07de3f2c13685650ade01541758f650d7a0c0c2e683d92022404c0bc877885d744f47b383d9227a16d42d98f710c5e15d417588130721173635e8303154605e403c8f6f14be001c36e45c787923ffa1f7c78907dd171600f8e44826f259409b45bb9e2e50ac7dd41c19dd63c340e08f0682930524050910a8a77006402d41498c4205221d5c53b01110bae2df8831103e224420083ab09ca179a127c24f11961c24175426584ca022201ec03d006e010c6fc40fb81f642d22dcd35f270d16be31a838681ab2d245a68a4b15a2234c06a400b8ab609cc00545a591064c8229fc69b0c5e16d42ce85af0b3a14fc0448fdf07fa169229fc59d020e024429f8e9a8b6f16742d045a58b4a2a8a2d7c0790b4116961e384228b430064720459f881e098a2cdc535011104d67b6868480d7001c000903b0c3e446c03581348b1f0684347458d8aca221c37589b28b07001c00089468afb2f9435645779ffe0a8c7c345738f6a14cc844455d806a58c22abc4d90ddd149601f88870f6e1e3c3d7883914fe28a4276907e8a33445c02295df29ce21a41ed450b814e4bc2266c8e71481131e28b82668923001c000903a890713ec4f88fde8137355404d44499aaa2202064cd55019110fe6aa938e83d735540f544399aaa1d9a215cd550f4d0e366aa88c8870f355443f434f869e26ac782434f808600fc760405b93d2016a1a5c3d30653444c81540f381e60cd218cc3730fda470c5ee8a5b24d20b9443681e1253909f600386ef04fa305c5338af517ae2dec05f873727160394074912717d909f6377800704fa13cc5c08a6d17ba02fc3a1938b01ca03a48938bf284fb59d407886ef000e2bec56c8a4115ce1cd41ad92770ffa1e1c13e8319022e01c419483030ed10ca605b84890002287446c849115e2441c96a92548633001c52080e501d2449c576427d800e29049ac938b15262bb2138cc1714ce2bd45eb8b7b0e6e4ba40f0944681e303c460b8af509ea2fe2078c0f10f9a2ffa082c1a3099a0412052c3c9014906262838342814b001c3ce81490a8a47a42ff86212ab6251421a869b014a02242418b27031209f4599831903da49942bc8438831318bc7c18f751e82389477b8e2704e102963ce85ff02921884003861d29ca59a40328507158d028e05180a503110aee2d387130e220d42159c1ad2d390a0e3758449069509be90783f483b7086cae641cd881257d20b7c59904dd0136026812682cb001c2da411b8b6a0222013c11b004e053652b843f1d9210f4769411b867a009c2198557067e1d24923814d07860f242fd8521071a0e1c0e6842b08ee129cad9816503c6046a0b2c749029a17ec1e1838d004e10cc0e6842f0a4210ac23d831306520aec19e8557070e0cfc1e487d5047e491c23b84a72b661764199816f050605940ed42839502399a0b2c16502862ab455183fd146d05be3a4814d0a420f0c1c68027086607342158477094e56cc23d8557070e0f24709816f1cc1073601384330aae14620b7c3c9004e05bc73c84571cf905be01384330aae0e1c1e4816f1e7a3cb41598f2082df115c0b7416582ca23fc752416582ca2b640e187da82cb0a8428584571f25053601384330aae1d2472f91db0a3211da013d365050655ac19e8557067e0ccc3a492470dc6009c7b28851064e053472f86fb23b6166c0e6414d8e92009c7b285572086004414184c70a4a07c4ab59247066617641e1816512d103060a68fa4804f009c060428385061d241a785b4804f155c2b9833d248e) (ReplayFast.packedGroup 6 0x2d3403c8171020e024471e40fd982e541c07a8a6d0a8e0fec5f983b50362449a07ac00701ea285205dc0bb03762f7460b835f0fea1f9c3fe87f30ff222d43f2879529a6127421981710e761a6c07e8bbd05de055c0e58dfb05d22a2c12c40fda1960b7c19d8b81097a11a42198bdd182e29b442983fb18362fcc08c8c11064a2f2c0d286cd260e42cc5d4813707e60e9426840bb81760cec5c040bb83761a6c0b88c17093a2f7489580dd08660d7c3fc88b50fca1e5439d80fd01762ef417781cb1bf62a2c17440bb837610cc4f589ef13da26f45a6854f14da01e499a8e1903ca054c0aa803f2cc202ec9b940fd982e44ac0b889ed193631143d0807102ae30242a78bbd256203bc53640dd97fe03c421980fd14da307460b8ab117ba0d7c24e87f90ffa211443980dd254a304207ecbff182e307455880fd10ee1ffc1af80f717b903f61118c1704321cec24b851b09c60364a9e8c1081bb1cec4f690232b06306c5f99127076a07c408080fd0e1a276ca9e838901ba545401684251811049e17f937f2ce6020c0938a6d17ba302460e8afb0e7a12340ce84eb288e2e040ad8c1b23b21fe4422861305ea2ef20add673183a2f741a2808314da086c86b8ba927be039c3fa843905ea056c5de4127a6fe59cc041843309d2164cadd8a070502298c603866b024d164e2c98ae715f22bc433582f515c6184c42181ca8b27020c2c991a70b5a21745ed8a6b0ffe26922d6d1a710b221143098855118219ac48082f51761164e5e98c07042219ac08a458b8eda0af22c4d1330d41160e00380010d660a1a2bbc2912d8115a631b8c188abf161c8a044a38106001ca79422782ae37ec0e582ef268a089c622422f8ada190411744438946110a2aecb4712c20aec5a24553a95a215c8fa455191964aa416143f78d422a5452489e704a64332152c2a507ee0a8c1538e888a8f2f745368c1710a6306a292c4bf0096242228fc5771e2d0b3639382cc887b10f4292451d8c3e160a0d1c1f7034510462a384108087010c2ae402980521a4a15dc4a105751436706855289c3006448c44df89c23d8226cc34f0d2d0c76521846685bb0b74a6142cd859a0c7226ad59f1825104629b8a0a86a3294428e411980020ed496091990c3e1c3408c85370b12213206fc001270e0ed438680df0a6e0e041e583cd0c06046438e924f09b22b1c9564119876a40ccac281f90f51037e1da81192332188c3d683b307061b5c1e583cd01be5a32062c0c506a20ed433a80f50e1a1c7431384170822137a1a8c0070a26294450a84f32622259a062c6d30f06144c28f8083097219d48b28a510666583426a869b1dde0d7c3fc88450a1a1c4c06283510aa24d5429ec40908c1031604186d32a0e1374a1b80c523ed143604186fb0a1a0c1a28fc6d300024e1c96091990766473431144d5897219d4777828926910b963df871d23f5071e172926903c22064436417f90de21b43ca879b02fe077c0e344cb81ee0cc4199832f01222d242da8919169a178c06a448ba95a4a5c770420d90e6084c93487f30f3e08346ff819d23ea05d41ee81ea809b013409144438d1a4a42215c4230111104e05395aa87ef3ab41508f9687b74e1c01b42918b9e174c15a423594221f742bc403d807a2d8c70a80311ce508ae1db83f6840f081c01c8eb0840f00fc29e4039807239ba0fecc1722562f720eecc0918062fa45068a6282ef2ffc5e88aef19ae2fda0b9d2052cd21912093c21b0229046e00d801110d22944a7383da822b1cdc0ee944881ef2944115812701ee03e40fc8007006e4d7cb3c830105e6135408d410f8eda3e541fa40ef81de2d1c95b8b4c81df01e4077407d94a24e1a01bcfe31d8e00dc7ed807d1f5e045471c8179021d045600c817100fa3ebc763810f84a63e7203ecf9d1e1615a476380371fb61144098807d20e61e3c3da88ad110e22c49cc93cb0d363f7c00f800d0ade430428f80a1203101f67638f0b006e3f6c228904f292a2a3471c400b82f21144005403783fa3b1c4938e39046a01f401b8f0b021e3ebc92090c11fc6081c4938e391fc203247ce410f82e2116c148812313d101f64938e39046a05dc0b98037081235447ef8f0b021e104c8398fbf00fa4fbc265836f0f5e1d649d4923d26aa03a4423884b0f0a10ac245811488273e7401b847b1fbe249c11a81711e16043c2af889b132a116c25d869b27323f8a11ac9271c7200cc0879073046a052a087cfe31e1620243da89271c7200cc4438a2721821af448a94a51f5d00de7f18927006e3c2c0878ec7110e289c86086bd1229043e01b8fd90caa110c4938433132a3f744938e391e163ebc01a9409004a43041038fe0806f3f6432a844308661ebc3da8839006e3b1c7ee81331a3e104c7e68469124e38e401983c507863a4c0878fe0806f1edc40584430866249c71c8faf006e5292221cfd9124e38e47f18f0b006a15a476384430f5e1edc3da88390f1e226c10144439d8e3c2c7f18927110e289c86086bd122a110a103c56d040d110e7d78fd90886249c71c84890b323f8c32a8f0b248209b470882dd1f3914ae044852b144d161632885668aeb19e436186670e620e1c4594557808628ca297c041007e536a240c22113c911ce0b184a524e50fb687c83ec883703c435b439188e60fb42d9434d8e8a397a175ce131c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x27c406586831ab620343be83b50c021bbc0dd83eb007a12242ec85470dea1fdc3e480fb1c260aac04b8dac81f7026c9c383b5035202844f88a11078601848f480cb0c02286c37783c712ae0264192868681970f0c1e3803d0b92026c00086070dc602243418a311436114c37c86f70a2e16142aa40a18352026c2b680a1270e073c06583c300c1028604d80010be207d4050822f0f3a0ea4493855f009612f425f964501f6252402b83c9078611bca9841b7812212fc995964a835317e404d829d0bfe0f0c9c38a110846032c044409b800e020c04d8019106d026e04f80d9013e0f2404d80f701060064164800703525a342a58971078e31ac0db822d006e1bbc50d9678836f020c00c810729120cac46f963906d906a604f83c90136020c00c92470df21bdc28181a92542020c00c82c9000e0b3402b8ac5006e58e420a967883530f2404180190592001c0f8805720be00dc0f99639046a59e204dc09f01b2020c00c92a101ee1c74164895280c30a740d481b70136284404480611462592c50d8515088e119c5fc4061a70e01844de859e8137011c865809f14a202dc1e3809b25422ce45689679168e31ac1b4871d2b4906de385829d071e5a34a4b81a90bb20354044809b1592525c14e89571462592c742846706a5026e04480470bb202dc1e3809b2c96286c28a81b70e16525c1c7863d158e5a3476d8266836f0224211926f0a5625f4b068c1317da020c3a0860b2c4247444538273149d06a614e854b00ae1c1c1c782c905964e1a04dc019124e2afc0c68a5115820f1c4008523011215e401b406f85be26f45438a81296e271202bd64300de082c2da8057260a1bdc15a406f8142249c0fa8037045e15b404d85ff00de0f1c77b8e251e820fbc13681b6813702844938037045e026c2ff806e81373a0c77b8e251eea2b0c7a0406f8142249c03786430ada590c1c8822f0f3a001c2cc86f7013606a46cf8b7f1702223c3358e448137028449381f5006e08bc2cc856d078e0fbc4208a7d036e1a8404d8e1f1c6a170c71b409ba19a026c54a41b7964240b459f41a99c1a265c3e587991186256c406809b0f723c0c7458a95048d02664cb82a1024600dc52e80990f962b0c5258f4104e63e0c2b6822f04a9026601b82a107863de404c81a91f0606dc7bb83d905ae07ec416826d080a3d0431786dc836f07d42eb41a984e6292a0d3c4c91d2906861fe90fe82bb18cc372838c821f129c69540b1967e292c1fe8b4880ef33043a5858e80df17fc025406d881e043a025c5fb02ba06a403b80b1078617240fc806f05fe020c00083c1034e0f1c30f804b07ea09040368089034105760ae81a980ee01bc17f81b70685069e3ce96c11a6e46241d4415d8606020c17f806f06ce01dc0cb9107091207e4381815d01e61bbc25987cf04d644aca238af482bb09f41388f6b0632470c573407782ba069c0d482ff00de020c0b8808906860bd418183090d06271481a8a27128a37644c8882f0596112c97c964b25b61a8c2368f2b1c823b3c219807721cd06a63a782290112251416641a780de0bfc0d0c08315a22ce45a688d319ae2d141b388750af21b7c5a3912722561224907415d80de0bfc041879d0432157c1178643089608141a1897106120574469894282bb05c45248a9507ee0f241688df70d6e115c873406f838e17fc041800102ba07e488381a9034e077447d806f03ba07e417a81a107ea06b42f8915903a20f320eec1ab0be2263c0d681f90bf617641e18703029e0bfc18184b30912020c01b919f14ca1f3c19a83590fea1f9c3e189052bf9057611093bf038e020c17f82210bfe17ec0ae920f091200dc0a785d902e2075405b80a5078e12cc9a994890f9e0cd42bc863b25f20d6424087f90fee077445a87c90cfa15f4157859904e6279c518415d81060884000815d0411071e0fa85ff04420bfc132848f038e24cc2559374838f0bfc2ff81f504ca25142fb85f10442020c0008259057e0e7c0e384db0c3e483c23d87e3067109962fb85f10bf6053c2ec9107035606b44c784891246022459c8b4d168e24145a24259806e07d40a780830002150c2ca80890af210441cc8259220e463c25a838311f509662ca81f5011206ec8f683c90a19071e3818209078e51ba087c26300ca043a065c70707dd011e18080470ea20284326861f01ee45ac2ff80370a4e0cd497c80cb078e17540d8c0a1075d032e02380a101ee071a023c0f70a4e0bfc1ed80cb0786022c02381b08197096429380f701960f6c3008001078e071c6c7924909ad096629380f70196181401b89f106421a1c12c855f2b66144212cc0f701960c8412c40cb8662032a12cc29d0a4e0964343891f075e4c2a065c2ff05020a741e180f70a4e00642da852b0995011e02380ca82b709940ad428184325a3407b85270bb20f6c17980d504cb103c132425981ee120a11ac3c718d5088e5578a37150a14fc55641c78a4e071c215815a838f0bfc0e342198142152a0e3c52705e60c043b0815b07b6163c04441b18a56056a020c791008205147d18455000906967b6846700b5056e11a8036828313cc0e34137828242b43c64119842e27d49ef40f5acce390206ec11914da03dc08c8a6d182e2f74a698c17000e306c5ee849d02e21a6c0fe84c501ba302405d86ef082e03d208ccc17093a) (ReplayFast.packedGroup 6 0x408212cc4590191095e00890a2848f16641124017802e178c294424180220f5211fc01f204d08ee008864a836b08ec0d68489047e49cca4f841703de1c6c0da924b11b64cba11fd0cb091257b41599333002208eca4c931d00020f6c810864684770ed417382e4846b1b24280422fa21e0f6a112c0110c91088e15e85b48433473436c420b94ce297c4528a548413083c10d8ae6840b1224acf8417047507ee01b800700fa56da0fbc19b03d504ee09d8e851bc507d63378b7a83e7304c24c8a7283bb5b048cb848683a7001c4d041cb88b612ea0e4c5650495071e4c587f9116a072a07ec5b1029216ca06ec0110e96160c88140bb82e21a6c06e8c17091212fc8959277017603f437741b78d5e22f43118dec8367004481541b18ebe14020d4c55d117d0696b6082968347010c125418f8da64b220c4c6a728424f7a0bbc2152529050600882f31dfa416209fd6651d6104de483869902f24cea082c1f903e243ec26e40fb8436084452240d58a5e3aca059c9ad12e502b695086b080af085402b40a59a56465c3ba40a1a13a092a04dc4890e5902662e881a0812b2ebc0f0966100e24dd202ac795108a22d4025c11929c60154025409180da0222037c141051501a63638737042e0674276855319ae00f409b81c880c3004415c405781ce3122025c737068a5aaca8a8a890cfa156ca0e857b0cce22143ad875910f2095c45b860f071900f62a995f50986496a008c04b0c0a01a404d80010022012c2f98601007a018411f802700ae257c04a4069813600f4008804b06660184048823f004e015c2f986010e921b8c000830705be25349b181ef05e21bdc1a794890a2e01dc2aa894b0b0a1362030c04b26ca0042025c069007a1034008804b006e227c00487d52d8e1c442549489029a0f0c49a404b809601a401e806100221d3404d806f0d6a14242b88095a91214ea037c521002101867b28010809700f42da809b0122012c034806f060e138416f80610ae20f24a3d8df70f32256c111853b08ae04fc7d18a1b22e63c42030c09b00de012c01e80370b6a02440308489044614ec04a86831462114c50d409596722d34abe850c80df4d7c0084069807a004404d8068809700f4008809b009601a69af80688097026c219803d0b6a0244008935f006e0c1c03783c9078e01842508077169602c40258389062501de1a782c705be1a0c518837d138a200c09494b7135101be04d803d0b6a004401b840d012200042ec806f12ae035449880b1044a4b842b883c307061eb2037c011013600f49af830705be16d4270843301221764037897911de18f42b8969d0912078c06a85a11e263b3c7fe8fa51f6e09b416e406f9bee02643cc895b1e06453c432404b96722a1408c8b42808f0d4c0bb403d8bfe004493085fb0e9e4d7c93281ed007a08bc4a2916b098e006c97f8990807b00449af85ff24c217ec1a1801124ca07c483281ef03da1d3c3ea96d126be17dc2f885ff0136000401e86bd095a029442689630b2e4bfa01ec441060d004601b80a1007a012c3a8916b013604142bc80a10112011c0d485d5007a012c3a881050136004407d83c70be20284b62807700de0f0400d96690c9901be17d92f92a5e06c2025c09b020a15e402584330022024402383c7078600f40508095058e28c44ab8089295e5b1403b900700dd0256023803d012a02b4059919e812b026c0828579009600440488047007a17dc2f880a103520f040c48095083a134c15f8913097a0c1c99982612cb102560d480a1007a011c0088105013615e42f88095078106262f883c1082e025627f82cf0129041604d80110122011c1e383c3007a000430f83b9020a1ef425e8d6f0a49041602383c30136004404881a48097026c0088091008e0f0c01e80a1009604140adcf6d00b504164a2845e8097026c0088091008e0f0c05085791462286c34184530c75004602383c3007a02840d4809b009647a40ad89d1031200447b6863a8023012c04d91e90786187cb448011020a3ca44df4189807a011c04d81a9009647a44db415b807a06a44de804a81f7011c01e80a10352026c19a8b170c3e03ec0259689002226f4082c59f011103ee30f83c30136367c326809b01221d2c0db8a312d6e384a065c7d71771011e01e80a10352026c0658579011249bc023809500960b8456083cc812b17dc2f889451226022404d80910b1e24440c7825f11d9011e050809b019615e4044926f007a37642fb8001012a0bfc3a8804700ee213417682fb0832225a04ac0a10136032c2bc8089007a17c40d480fb012a0daca9c829725fe012c0d982310346082204ac0fb0142026c0658579011249bc0d48335007a37642fd862f012a2b0456380a50096286c13189110dde27fcb2540fb8196026c050857903520cd401e80fb011218bc04d8105012a0c94905410583a6041204ac08924de026c1e682e112ae265c04c810d012903ee0dd808924de17ec04d81f703f206ac0c483cd05a20b8480f8a87138a012c50d845710ca0b7c03b40cb814200f46ec85f10bf606a430f84230e061aa421a925d03f2040406581f103f207540ff8abf00963aaa065c945132100f6050809b270e2844215809b142206a405083c300c247a40658537007a4e1c179815a807b06a4050809b14220f0c03091e914620f1c4ab8a1b270e)) (q (ReplayFast.packedGroup 6 0x12c5fd806915ee0c0417f8c191cf62ab2034c0f714d20154609804b17f60cfc60d83011206306202ac05506022f64034814f155a085c19f8c1b06b61fe43f288450f2a012c5fd89d105ee2d245dd815700fa45b424486bd094e0bbc602935705b20934136844513a901f60a78aad188a12248b6406980aa0c045ec804b17f62bdc10883570ff21e5418182f716922ab45dd814302ae0a340bd8489201229a202acc190022012c5fd935f17b256f402a833f064e1c8419e8af7181a2a7c5be84eb0936511c556808314d1015660c935f17b2262c3fb88ab00962fec60d805506760c8c57b82351791015660c804b17f6306c3358fa91da604c49af8bd913161fe445a89df13c62df402a8325029e2f2455686c92a3a085c4798437038e19ec33c85dd0bca504416d40559832012c5fd8c1b0cd63b4c9af8bd913161fdc45587f9116a56f457b814309ea1bcc0d88501155a0dc4244848d027208a453481e3012a3012025c06905fe012c606807d15ee01a402a8c13155a020405b94ef06023062040c08114d2012c03e80552c36031417c8e98818b0cbc034408181ee01a203ec33100d3020402580690eba02dc03e406980aa304c0258c0d183613940348a6917b21d0cb48912b0ffa12243f9832508c22f24204954080fb0154609804b181a306c2728bd9043e2bdc2a9807d24b5020619f806914d201546098bd90e86012c6068af72c360674a2380e480d32f6402a8c13009630340418aad02162bdcb0d806918360da489584890946124c6028011061a02dc037ca51023e1fc42eb83d480ab020460d8749236229a4290806f1832015457b935f17b2020460d8b95104a1fe445a88450f2a1fd45568211009630340ce95bd068a10cc24484a1180a0564544811929c60f8cb55843900e603a440a4081a6be2f6402a8af70096303403494ad155a1ff425787f30a7a57d202ac055219629a202ac06f18324d7c5ec814f155a0cfc60d89df13c6015460284a1292d015610b805527bd01be25694ab2ce6149c5568bd900de01a460d406f895a009c233404b80de0aec602804b18360ccc3698027172a020400891ac81032ab45ec8c19142e1fe4abc84648097012c0408af7041e01bc9518bef01d210cc0628bd9068a1cdcb4887fd0fea1e1c0638229095e00249c590ff05f201c41918bc9033610e40a88194818f02040628bd900d22ab2062d35f00dd0206025806f0576301419f814f2956306c1988c190e622ab410a89df13c62f64b488055818e1fe43ff807900a901be025810707b6031460d87810096304c04089df13c60b148f28af700de2f22062c0c506662f62072c33d16f903163c0804b1826020493b80c501ca306c1da9437082e301426a8493021b0c0c55640e5818a012c609821d0e860d743fe88730f02020493482c515ed03160258c13043a1d0c1ae87fd0f0e21cc3c0808124ee2fbc9ac80b7018a306c93481b515ed031619f8c13009608743a1835d0ffa1e1c5f79359016e1e04040927705f218140c783d5069a0f441c0838307760812040c10701ca4e1a025ca6901022f640258c1b248e0312040ca5125420ccc0858c1b013e02045f78af714a243145d280db16fa15fc18d8bc881030ed40408674821729443c0854e809729a40418aad006e29443c0854f0095031601b8c1302160ccc0628a728217020c5568c130946124c2218c0481cb041c8cc83b52582037c38694370da611fc20b821880d300dc025c2170e6e1b8c1aa835d0ffa1e7c4398af700d21d7405f8bfb0096304c705821309e64d3460c8489092606148dd81e1180a05e45e481af082e118cb30849f14d229441df40bf89ea54b2025caf700d2335c1aa86e30eba085c39b835d0fea1f9c3fc88b50fca21143ca87ff13be278c21982bb180a3d9460c80c700964d5424a80790812089c9b6827526c22f22034c2170e6e0d743fe87f315ee02dc0348c0d23ea00f403ec3a51a8d01a603480b7042e1cdc1ae87f90f2a2bdc0858bef00fa29a408680bf183234ac7b2810f09122fec602814302b205f205fcaf72b2e031c5fd82bb180901f626085130fea434c3fe88290ff221140838a5102421f7ca22840701ca04145d28c19105a102430b927f0f2e1d644079355279e42ac1f44069816e085c39b835d0fee22ac3fe887315ee304c98b8e0b04262fec60c8493180a02fc0348c0d035e042c03e811f270d02fe10b873706ba1ff44398af70426124c6028e0b18324c5c5fd80b7068a02fc5348a510216047c5f781af041a3032085c2170e6e0d743fe87f310e62bdc0ba80b7021602fc5348a51023e421460993171c16084c5fd8c190912124c60281af1bca07346064175842e1cdc371835506ba1ff43cf8af70eba4a8c60984f3237647945e4410b87ae085c39b835d0ffa1fcc57b810b18261004951882d181a203c8fa92eb0079042e10b873706ba1fdc45587fd10e62bdc98b8e0b04262fec60c8489092630143468069181a0ed49778417075901a643982130fe61e7c10b8345033a37fc0348175021607aa14ecf5b1eba1bac7ab428b9ff63ff43758ff48503481c233427d833646ec0e2814309ed09e600883d084d709ac7fb427184f214cc2c6426b887a3fa2133cf131e2e3c5478786a30ad109961e28c6a84c71a6c726425b84b627ca130c7471cbd097e00380010522) (q (ReplayFast.packedGroup 6 0x19f42d796aa813f020c865961e80df178c007870b091212dca2887ff0bc60d14014800f102e1ccc01b863500de1b1c21b869d071901be00386fc80cf003c11680f7002229440374029801e08b407b801114a200a406d806700df01345b44067801e00a406c80db00ce02dc951870b0912193c40b87330106041cb0f94510ff21fec3ca8845114201bc5578bf116fe301c0ac92010c164744b02836f1c9611e2037c00f0052036c327822d00222944037804d16ed01be007802901b651443fc88b50e16122440b822d00222944003867d1302013427d406781b2036c007870b0912193c40b80f7006e020c31b85e316d22ddc5bf961f2c4500a6327870b102e0044528808302420f540e581048043491c007c0f7002200dc041800700524594b0682170e82475c3fe887300420fe40078a1521962bb4033823317d224942628beb069a4d22033c037000e003c50a90cb15da03dcb068a510106019c1219313226e137c6c984170159019e01b80071dde003c50a80f72c1a020c8b28067051201bc5f592a517cd01be3a28011000e01bcb534067800e00dc07b960d1dde02dc06c8aed06d20a245f5400f800e00dc07b960d010645947778a5106c6364c8658aed2a361224121823302ce003c08f816b10b5003e6f281af0812003c5f54021800e00dc014802103f625f2010ca51024600dc0148067000e432c4b38bed01ee58340419165042e475c3fa90d30ffa00846018159053e00dc1938bc72b8e03145d183dd07be03fc50f91131f79008601b802900ce008407b829f2196001c5f6960d0106459410b91d70fea434c1938bc72b8e2e8c50f827b23ba0ef4331402181ee00dc01480672196001c4b3960d0106459410b91d70ffa1e7c5fc8143013e02dca9681c509d6077c0cb8c0b004246dc24483c51ed9019e0148007006e03dcb06808322ca085c8eb87fd0fe61fdc3e4829f03ea001c01b80f72c1a285414f808322ca085c8658967007a302c04f80b7055a09ec4b8402994a2048c07b8a51010600a40e990eb0dfe10cc20f402981f22944a6280670e7e03dc0698ae701b600a4273810b17a900a601480f701062a745738a77016e146c437886b10da05fc42288550f36050c8dd8bd1177e033427c95cf01ca12e41d28bd523ea07f2066c0f701062a7405b838901ae03345e940d7aa2a48ac5ed82f71761033607b8ae719f636ac5ea402981ee033406b8083153a1224959830f09321a345758bd100520432069c0db01a6042e33a80f723ca21c2069c06706be1ff443980110106042c5798a79254a2bbc069912b0dde043c8ed84f8821f019c06980cd01ae0d7c3fc88450712043c093847b09720994232412781062bc425e922b05ee2b8a087c389010629e41af87f9108a043c57881590a7a11d2087c011072e00b489a802881a7033406b80830912236408780d28217033406b835f0ffa1e7c05b808306d22aa4085952d22562fdc244849d0926303c600810f8d1a00a4575810d872e216a085ca51000e1bbcae184b909f231ac1e2868b08ca119c0e7887b2c71019e05b80f7002229440418aab17ae036c8758217216e2dec57a87fd0fea1e7c3f3810b1816335c0ce8c17038a050c25c8bf909f231ac1e283b705020c9c18b80672bf9042e1eb8037020e100c419886316f603dc52890eb15ea2f5c0418aab042e13048f58ba323ca2f1c993827c81cb03e4b0140cfa3ba173c4b640c7969a2b4427a8b40818b0d1c0fb40bd850a20343c8924100223ffc7d38131292a05c400c8e431d0e09b40bc82dc8147294405180e2817715041d0822a812b18dc025408f8022270a03ec0cf046210ea02fd6c104460f0202bc05714d90166008906680af004400380570e9600dc02c967300bd016601b80570e960044003805900bf419c3e14059969a2ac403c805724c23d9457d8bff0286326c2448d2a80af086c1ae87f90ffa1e544398057183a2d3410d807d15f6017c604805906ce2ac403c94e280b300dc00880070f86449c1da810100b24d4c960808e80fb00dc008800724c21f0c960906680bf00dc60e8b4d00be01f4558874f2da2169c03c8bff0912050c0c0405f800e0d9c60b87c305c6449c5ff81f908e5015e10d835506ba1ff43f98873183a18bc3c080071822015c60b807d012a07f48e19047091209243e18bff02c635bc05d8afb017a187c137920f036e1c0c1c0805e817b004400396d9157e0f3c02fc3a500be102423140bb8176524204acc1100ae01f460b825b0dde025424080bb8022001c01b931b03b21f0a04ac057182e307460482490cfa091c0ed4057a4c22bec0ce80370e9e144c10d835d0fea434c3fe87870ff2211460e83450022428c5d480e703d6015c0048993091212a4604840b037e049a02bc9ef13d62d343178ab100ae055c0a9815902aa02f405c8bbd18121d5c41684010f2e09340b64081abce2e8a03ec355183a02ec558406996d20c946b382a480ab087410a820917ae053c54e404b80962fec0088055182601a45ec835f043e1ff4439807d15ee020460c84971372411cb2d8c1b09c60d041968c0d16fa4c74928818f05364e1c04180d9097e39da040c07d15ee0154609806917b20d7c3fe887300962fec181833f155a0d8c60d407d80aa304c0348bd906be1ff4439804b17f613c417181f3021a3062034c0551826) (ReplayFast.packedGroup 6 0x81c0328429086601aa032c00f016a0e0ca8c401d801e27442d585a900c61d2c34d8011223620f400e868d019a0e6c08580f700ca109c21788dd0866081c035c2b920560bac18180f880cb20f42d486bd10bd018e3a5805880bb0174112874f001e0904387861d04750176b6886bd0449003e007801900ba064c4c9405d801e249c02e8037044a007c035405d801e0114046805d00c5017e158946c801f0894006800e808f0bd402d400f801e0bd41128047001e0d9c17f80910d7a122401b8599011e016c036805f01e21adc49b405f8c3e0bfc11280910356011c35e808f094a0ecc049891c80b704140b281812bc2032a007c225008e1af424480370b32023c00783070ea20c6c11d80590c124d7c06581b5035e06041a4867f0d921cc4224400f844a011c02d85eb00ca003c03e86bd097e00441e584652a0e21ec02f400f85be07540d58043002215ac3a7926118ee05cc08e829f05625224007802080cb0504112405b83aa089402386bd05e60bc465081ef24c9015e0508bdd17b62f4c50c8a9c808f0194310805b00ca074411280570bd6023c040926f2d8a21841e283b5233a141c7b682b108ce011a040c065044a015c01b82bd044a052448a806b9eda07da032c057044a5b440a08057044a48142f580650a0e41642c5824d006e1664047811f035e0594082873706ae1f443fa90d30362020403c879705ea2a8a02dc74f0475015e02b81d10a4e1d4401b8225011e00440ea823b00b20d8408f81af1492016c1e2806b0d6e0a7442086eb04da390a02dc11f14922f14350844d03ed015eb688037044a023c05b801100ae037408f8b39168e020c06880590d722d2c481805b04ba2b4466b8b4480b701a4233805a81bb089400680dd00d2119c0ad40dd844a00347b681f5011e00dc008834303ee0374b6081dd221e223ca3692fc83ef119c09041dd94921a8454a90cd03ba094a0fac29f0ee2267c52486a1152a0de4447405797ba305c3a1805683e71d2c17b893c833f2df45b983fd00dd066600f83aa82d31bac22b8168813b02740cf80e7033606642a841eb89ce48a20f4c0f3006d078ea5a81952b2507860478303067e0ccc05e833d064e12243a286bd05ee077c3c980890272246a0efc185032a40d41f040af817a02ba02dc01900b5028e02280a281bb187c06e406b8ade01aa02ac21b00a90756008823683a3004477e41ab802259f20aac5b502a905b6158816c832f09cc2ac41698aca421c2b991f081230bd403496a9029e00dc0c28091027103fe07f83e080c7018c892406980d20892059c31f292101a6192814f002208840dd817106760bd4181833f2d8201a40b48aa503a20d44006850f01664e8c286802102622a520b4c0690376089400686ba80d30bfc00881df00d20fc47b5406983be0bfc11081d503560c0c25982f52bda00440f0819702ca05a40344197832e00441ac80570ffa1fcc91384ce83c300441f88b7883bf0bfc11081d503560c0c25995ed00220fac1ac80570fea077c27283d106522de20efc7e716f657f45e3862120ed0416082967515e904be09780a081ab035476741dda19e2f120edd30f2cf102ce2b594890a1a1624010400f911e16ec026800f0dd602ca0eccab103a72d3403c809e839b0a7c1a540d58d7e00da021c557008603520e5cecf05523b2a0e3cfb121be4f920e2c24b0f6622449ed94231ef104b601f802881930044b3a912b2baa2cf4567812d166102ce3aa8fb501923e8a000c0010165001e003882a82b7001c0ad407d800e01f202bc00700ad06fe00384cc836f00040ee41b5800e1f820d8c007041506be00387c2832b001c11740fb800e03ea065c007019502c600380b0808f001c02340df800e037a0c2c00707b5060600392f882ff001c209417d800e142a0bdc0070b4905d6003851882db001c23e405b800e016a0b5c0070b71059e00389f082cb001c3e74161800e0b4a0acc007040102d600080b482ab001c2704153800207a20a8c007140104e60038a10824f001c4d84123800e25fa090c0070c75047e0038578823b001c563410f800e23f2086c0071105042e0008286820f000498a4075800e01d2082c00706e503e60038d9e81ef000436b40e580024082071c00122b5036e0038a6481b3001c97840d780024952069c0071471033600083b0818b001c07140bd800e08c2016c001005902b60038a468143001c52d409f800e29b2041c007149501be0038a5280cf001c52a4001800e0002026c0111e2a02f47dc400f801e00a47828f1701923c0a007cf811ee6003c7c34029854602840eb40219d7a3ac476882a3133d003e32b88d5296d001e003804b01ee003c865870b288a00a40108c1d15f62f748ec87f9116a020c3a08ab102ca2d342ce96ab181212840b08bfe8053019c0148083013e02b403780c5009a242c54740c581ee00440418a9d17a213d40a18ee6809b003c116801114a20132056c00f288a027c03380f70052020c5738aef15b22be4b0f85e30cd6047438293f4813f019c014800f045a0044528808309124d6c026955080df019c014802101ee178c1b8890b16d1019e52895b680532944adb8029001e205c033809f23ae1ff43f9806f16fe303c86585e3007a2be2037c067013e475c3fc88b50fea0d14014800f0c9e1ccc01b808300de2de45478b770d8e)))) (q (q (ReplayFast.packedGroup 6 0x30249bf8397072a0bd40268269007d03ce0118892814b03cc011c04b02e22d340ec80a505ee027c025802317ba3bc43fe8787042a05c40ec81a117e62d343fa90d30ff21f945de8157049e103c5d440a5983a004c2db4023804612240788527182d008e0e9802300960c041ce809f042a012c18082f3169a30745de859d20d5008e00881d3013e08540788c1700962f743a08ef11936254404d87f90ffa30243ca878705de060c5de81e5022202dc4de802309420f5472e80a50c6e396a011cbff0286008c57d40f385fe2ac2078c09f00960ffc01b409b842e0d743fc8795259e480a011c09b029e0064009802281370cfc19882f7029e012c5ee8b4d013e2ef4558809b22d9008e0088005006e008c0788e411f6e3b3c00880051f4a09647fe40f18022001401b804b0c6e0072072ce091c7e384c0b48dfc81c71a6c70140df9c8a38248418e32800300040cf40dd8002078a06dc00103bd0336000812e819700040ed40078002001a064c0010db5012e000804a818300040ca40b5800203ea058c00117f502be00080b0812b00045a440938002037a047c001140902360008b7c8117000426540878002022a040c0010bad01f6000816680eb00040ac406b80021b72034c00102a9018e0008a3480c3000415b405f800213ea02ec0010271016e000810e809b0004b544049800242fa023c0010b6100d674b8e9b1bfa39bc0058e9e8047000404a401d9e26000c74d8ffd0022001476781691fe9000e1e28011000a0494001801d00463c4c7fe8fd31fea390401a8ecf27b6115c14f962b02fe06ec06040238002008c01b4003924e000a01fc089169900a629186910a41000e001801d8022001400e828a80070044002803700920f1401f83d7024a011c2e0802903ae04b4001888d282e3b12024c001012a3c4a023c049078a00fc1f98011000a05b400e8f82807f0004024804d208600dc008817b021a05ac00781cb04ce525c01385230a4200fc388804680b300040a8404783da00dc1e2804900ea264414f8011000a021c09281c51256011c145404d8002094401b83c50092004400281250a720e040de8bfb008e3c4c145803f00523e0c03a805f0a460fcc0c24047802200ce31b8004805700040e7402380220254002401d8002025401b4013800216d2007c001030900160028ed110360132002cfff001e3c540028a831da2390c0198ffb11461ed444d87b70f1e1ebc41c801d032e3f2403f800b1fe2008c1018fe910f6004a011ced1001e390c019843308b6052c0998fe8803b003c78a8005150601fc7fd8ed11c8600cc0b881791fe2228c3d787b70f6a1ec401b875910721e3c3b7889b0eb631c47e48fff003a116c135401d800a01fc7fd8ed1001e390c01982031fd221ec23d8f5b04c612ea002c0011da2003c721800502f2073c7f840059fee00047688fff08ae15bc0078e4304aa3d6c13688870f6e1e3c00281c3001a3a72009cf151c863d6c4d1827e801f006400789271fe1003e0078fb902e23b442278f150dce3e9a007c199003e3fec0c983031fe23ffc3518b4a800301f400e8001122a0892000c08d003a018c02c830700fa0004310906505aa07e40ff8013001e0e0c22d813d0e49004e3a38256801f000400e806300b20c1c046862105aa1224034805d001e00440098b4b05fa00ac1f88ff9162e19ac19180c916b9004e000801d00c60164183808d0c420b54244910f00d201740b7805b006d000600e806300b20c1c03e805d0002004c00a8383070a018425a818b044a00740318059060e01a403e800f00225b0469b81b7286210bc14c808112e1000600e807d008e008c030806b044a465c03e801d00ba34dc2b793af08b600dc000811e80d701f4244801d00c60164183806900ba05bc0448d370ade465c9d7845b006e000402d4061811a01f400e805d001e004411296c10e1e465c2c39431053240ac27e8bc5162d011e046805900ba0074031830700d204140b8807d001e011c28e802d00c20894b608d370ade465c9d7849102a637dc219803702ca047c0c081ab04762f1452482d1152a4b243a390e70862036c37781af037e01ac18581c1190e496a030c01d00c60164183805d001e00440c581910a9a018481581e8808f023c112807d091200740318059060e057c00d806900ba1664387823f0202011c01b408f803a018c02c830702be006c046807d044a1c3c907823e811b01f400f8224810300441304059865e003c02c81b30636444c007827880b31d4402c832f00ba07a203ec00f048101ae06d81650aa606fa031c06b05ea26f4179801d00ba004431781d52c8a4ccc25e8bc51e1e3fc47f98ecb04e2018a035c00f044a007448a824080c72d1c8958b38803b0c043a5801d00c61932032d1ad03c211aa031c01d00c601742a2848900ca047c48d4065803a1c7431081f301110076031801d0c36017401b811f0b561244310871d001e274400886bd03e6038c5e28a4900ca0b44228812107a2107431483c1060a03ca032c69b001e00442c88134803b1af42d585a901fa018c00e885f00ba0194007858306060bdc030833b052202ba032c5ab0b5203f40078011056a2524815814d08c22dd200ec01d0e96109c072800f00221acc28283d2803b16ac3a5842701ca007400789d10b521a6c00886b30d7a0ad412f850501ee) (q (ReplayFast.packedGroup 6 0x9459c80a100f22a72012c025005a0dec573402d809600040118733014201544da8025005a0d9401785630bb600c427684f517aa2f441bb92a30576200c0038bcf17a6182c0d08cd307161dfc43c88270d02261c21f83a523c62efa018c0252ce600c45e88019153a050c70740319eca0092017c00100461ccc050805501322f3cb3992a3153a3d945ea8bd10d8e13b40ce8143243100965ed80610026012c59c8039005e0dd40188025102204ec5e840258032053c57380010046012c39c8061091212bc2548bd117a619ac27a867d0d4a22e442487f3004a00d201cc0610026390201ad2a317a900c6050805517b627f45e7402d805e012c018802d03e200dc00880f5010201241fa8006806300bc719402d805a4d6a017c9d11672066403080131f6d00b64938001167238fc01784a1005900be000802317a213a427a8bd515ce000c5b480e1056500b625784ad00c2015a013c0af150a2cfc0bb8082804b19f424681e6804306b493981ef2496035a00dc69d070d005e074860b0e82086c1a287fd0fea1fec3c38829114206841f396af00e615ec2ef85db0eca168c3618885070e1d643408392802b232c029809700620272005c00300d10006008802707960f54054838f00020cfc19e8127018a00bc00584690942009c3a486e323b615ac23b8003291200942dd400b867a0ccc9b181f1004e0f2c1ea833f0152049c9b280010e92476c37d80850d9e0fd400194890d0a0c741c48b6b170a04645484001867a00dc95180010007004401a800303260054008800b000a005c02c8309120e10cc0b88df721ce40a200bc00b0006005425780112056003c252829f01ba03fc01c8297003602ac05d40158016005400889072052115c1f840158162002c00181710022001448385e100b2064c6fb80212051002e00b800f0016029c001829f002a040c887862b047a0fd40b1887b0a0e049c01f84ff005900fe4cc844a805b0a4c0dc844a802b0a7c0088005005a005405885e3002e002c0018489275a0c9c03a40158006002c14f84a5002e003c11e946d0a92029c01c800d08ca4794218801502d900e607f8294805b0034a444017801a52240048036801705c414f8011000a04fc00689dd0a3e420c40680030016116402081bb01461e2c37580ec8017004428f8003001612c4009400b8022001409f800d13ba116405885e301c6004a001c00b002e000c7b6800b002e000c1a78011000a05c40168f051d8215942338fbb00423e62016c29f002e06340c3800b008a046c21d802d025603140dd8011000a05c41ba8563069e0df440688090f22226c0a38eb11d963b3476982831d7d005e005800d00720a7c0058011000a483c059811d28824bf428f89dd1eda005cb15817105ea00fc9b896b50b0100fe00281710a6a16048668abd04b23c0a00bc599002e01dc2cd4039801602cc14f8011000a05c4053817f02c258bc7b680390b3203c401f865708ce02c401085e308423b0201cc171001602cc14f817f009a17a2001c01f0005008605885e308b9002e008800500421b8c0088005267640a42b080631272002c3519341003e1a6402c8895120d002e0058011000a40a42b081710dc6241c18a852d115a01643c7813108ba525401c406380220014814933b089a0cdc2b0837d1012226c371946900b33c0c1538e8a806b001400580218046178c025400b864e0ccc0058011067e0a7c8ed800d205640a401380bd00420194008934107e2241c22b803500c500862bb83a68017004404f833f053e0044a448327004219a48ee817d235a002c78b8fbb24825b04341400b80220a7c1938021226a033c3a493ad01b60cfc010829f006a05f40218011064e47742a485390a82444c33491ad275a0014a4480b10bc2049c08e86e3074211a4012842f08f646dca6c913d007e195c2b38f051d8238cc7d9800b1f6d00fe0528f98804b009453d8672804b22a4456883910160df40e38ec08043004414f833f006a049c0108005069e58a43c5851f004a194432a842d007d008614f833f006a52240938011000a11a4010834f2c521e2c28f837f004a200c29886510caa1d6401f80f7085e063c06c4021853e0cfc01a9489024e0044002834f2c521e2c28f8021004a194432a803f085e11ec0c7944101b2365497e403f9e1a0a8c7be4035802200142199135064e00fc2348059006a034c07996290f16147c2ab837f004a200c2988759050203de97e93a7074503ce14f80cf275a1d2414080db87c2003a069c0350022027e19381cc806b00d4006c00d000500d6008803f00b20c9c2198005067e1b8c14f902b20521a644839113013e007406d845b125e00d499d81370d46034a06dc9cb054e069a04fc32723b644d414f80db013e465c4cd83e1090a128400740db864e0a7c8d682f7004e036c4a4409f853e069202cc327053e0164013800f10ce0f840ba9329052a06ca02cc011064e0a7c0ba81cc807f00fc02c809f001a119a04fc00308cd00fe01f809e81e31a0c4a540ed81da195c052cf03138a490202cc03f00b2027e0f084bc80b300fc0088327053e4cec0079333205603fc4fc91ac807f00443a486fb0da21b3c3908327067e0a7c01383172056049c18e4023806e004400280f3183a02945ee809f00963bc43fc88b50e8203c460b80231562016431b80090e52) (ReplayFast.packedGroup 5 0x1d348ff8ad1150a000400380290036020c5a68095042e475c00a869b0042005c0578b41254600945a24017800e005c95183f3074a154c5a240178ff622840038017012900860148f650035005e4aa8959002e2cfa00ac019010600a400d8a850002008c0078095000e085c8eb87f521a643d43fe8ad10fe61d34001802d0b82260c04a80e7042e475c3fe878712b21fd486990f504721e7c30680c71682122c05f80b7002a296408b401b8106006c19d800a80372b4400d8b4b150a001c010959716810086000802280370004011802916962a140038095216e1fe445a8741003646f4b558b3f16864a8c25080211689006e04a8a85000e085c0148b4b216e1ff43f9802d0bbe176c4ac895510521e1c2898741068a18dc318801b168a06a4951809b0aea009c59f810901720f9200dc7f711561fd41a286c700362402016c00700b600f42e54029800200a45a3809501060ffc43a40298676004400080c90009000619f8001002202541998003000e00a419e87451cbe2c7c56c8b1d03d602b2014c333150a2d2c0038003012a00a424e8853067a02b2014c00300020cf458f40218aa60e940144017802e00ba007c021065e003a010c00316bd003e0338b27004201e454c8303000e003c5d1800117522c9c01080791532053c57094ad0ffe086c0258741068a004c5d380890b3a1db49bf8011173e001433e803702ba0622010c00f174600045d480070436012c0108ae1295a1ff43c387f303422e6c9518ba1006e13b401291f519ae496c31b8009173a0e9405b85d90b423d9404383d48043000c19d8b5e801f012c0038003001e019cb66802d16bd003e003800f173a2b8419f835f0ffa019c5d4887309de43ba007c0070866019c007885300422b82007c00700ce0ffc4c28513001e004442991c309ce2ea45d0834d076a2e9c92195b8805f182c4114025a95a1ff43f9879f09ea1b1c08a94a7088a213a00fc01f005634ac009401f803e000c03e8036803f004c2b780250d720cf4181804706460cec1f6801f1eca024c01b401f80d6007c017841b0e2d00be0158d2a805b0cf4011402580960094015801f0b320204003802d216e1fec450802f010646f459f80d1261e2c9ca219074805f007c035802b178900b6009801f00d600ac5e283031509009618080128017024400540218042000c19d808c80430084001833b00dd00860488007004a00b41ff84890a26008408980b70032000c19d8df72bf20baa010c0072386144c010833f01dd00b6289809100060cec4bb40258122144c001833b135d001e00380cd006d001e0128303006e00940098b39000e022417a806c804b))) (q (ReplayFast.packedGroup 4 0x9cc00c40018002002c00b80e1065e0c8c17a83030ad6000c0048043001e409200bc00b0002000c19d832f06460bd418182450ad6003e3db880b000e00040b8809500060024a2880df0ff21fd43f280208017003400f800100120ae413d833d06760cbc19182f51bee01fc003800b051e003c00b80250452041c1c182511681009681a80cb006d005e000800905aa1c5491980c0801f000418182f50912005c81a800f000e025409180cb10a62ad456a898d1999005e244800106060bd4060800f895e24da005c27b001e4fc400190250f6e1dec3d7880f012a1834000817100124bdc00a87f521a60b0c160927f002e03ac03d800a80432a9c1a28b4b144a513c027805104364d0c21c8b2b03362b3200ec00901ca391200cc01f0039005e07380eb0185002e70292391c0100260058019012a023c008819308e2025406a803700ba002401984511ff9002e005808f0111002e005824d0032064c010800700060664038833b1eda1dc400b85bb0d461a12005c0210006023400c818d0326001c03882f50606002c56c91d90ff21f043f28025009a0222012c08d049a425c64f8b8d26ae2d92010c2ff0031006e84387b70f1e1ebc094803b297a05140cd831124ce16f48f8401784ee1ddc00ac35728a202d2000c0010602022a000c0290036) (q (ReplayFast.packedGroup 3 0x3e4000c33d00460044002800122bd00260008f12800f384c000c011000a159400180090002007c0d187b70f1e202c00c80de800300040018009147a00340028007003e00ac00180091eda50ac4cf8f991d1a29345cb4007800600246fb8005000207243db880b000e005c13980de800f002c000c003162e000419780070676000c00489a3002a1fd43f3800f001a068c3db878f1016037c1398017003300ac3b88f6d2856267c2dd95011f31003e002800300120ae413d800f00323db4a15899f0b7629347cc801b1d1900660008003134600246fb824b0f6e202c06f82730056005e00189d6801f0004005c005003a) (ReplayFast.packedGroup 1 0x20014009400180060024000800580062744003830300090006000805e800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35673 : (runProg 6 (evenMask 217) (s35673,get4 s35673 0) p35673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6237 := (m.poolC false [18, 23] [30] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h84 h88 h90 h92 h94 h100 h102 h104 h110
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1325 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u122 := (R u94 (R u92 (R u90 Z1327 90) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35673 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R (R Z7623 u89 89) u110 110),(R u1 Z3 1)⟩,⟨(R u79 Z752 79),Z4640,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5774 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u102 Z2796 102),Z6723,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z165 u36 36),Z3773,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1027,Z4920,Z1027,Z1027⟩,⟨Z2237,(R Z6015 u110 110),Z2237,Z2237⟩,⟨(R u63 Z3030 63),Z6929,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4024,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5168,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2401,(R (R Z6218 u82 82) u110 110),Z2401,Z2401⟩,⟨(R u63 Z3234 63),(R Z7200 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4330 u36 36) u100 100),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u102 Z1755 102),(R (R Z5381 u36 36) u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2609 49),(R Z6416 u89 89),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3393,(R (R (R Z7407 u24 24) u88 88) u110 110),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3666,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z785 79),Z4698,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2119,Z5819,Z2119,Z2119⟩,⟨(R u127 Z2841 127),(R Z6772 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3829,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1082,Z5011,Z1082,Z1082⟩,⟨Z2269,Z6072,Z2269,Z2269⟩,⟨Z3082,(R (R Z7018 u104 104) u110 110),Z3082,Z3082⟩⟩,⟨⟨(R Z401 u104 104),Z4096,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u94 Z1530 94),(R Z5205 u84 84),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6276,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u127 Z3256 127),(R (R Z7264 u82 82) u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4476 u36 36) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1815 u100 100),(R (R Z5468 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2670 u36 36),Z6563,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3458,(R (R (R Z7496 u24 24) u88 88) u89 89),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3704,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z876,(R (R Z4758 u36 36) u100 100),Z876,Z876⟩,⟨Z2144,Z5851,Z2144,Z2144⟩,⟨Z2886,(R (R Z6803 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R Z269 u38 38),Z3873,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1151 u24 24),Z5050,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2295,(R (R (R Z6115 u24 24) u74 74) u88 88),Z2295,Z2295⟩,⟨Z3124,(R (R (R Z7085 u24 24) u74 74) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z470,Z4170,Z470,Z470⟩,⟨(R u94 Z1546 94),(R (R (R Z5270 u36 36) u84 84) u100 100),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2530 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R (R Z7293 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z684,Z4538,Z684,Z684⟩,⟨Z1923,(R (R Z5664 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u49 Z2707 49),Z6619,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3510,(R (R Z7533 u24 24) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3745,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z961,(R (R Z4861 u36 36) u100 100),Z961,Z961⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),Z5970,(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨(R u113 Z2952 113),(R (R Z6884 u74 74) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z3935 u36 36) u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1355,(R (R Z5092 u36 36) u100 100),Z1355,Z1355⟩,⟨Z2347,(R Z6164 u74 74),Z2347,Z2347⟩,⟨Z3175,(R (R Z7159 u74 74) u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z544 79),(R Z4250 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 (R u92 Z1645 92) 94),(R (R Z5342 u36 36) u100 100),(R u94 (R u92 Z1645 92) 94),(R u94 (R u92 Z1645 92) 94)⟩,⟨(R u49 Z2546 49),(R (R Z6382 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,(R Z7355 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4578 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1989,Z5734,Z1989,Z1989⟩,⟨Z2766,(R Z6675 u110 110),Z2766,Z2766⟩,⟨Z3561,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3637,Z7766,(R u1 Z8 1)⟩,⟨(R u79 Z757 79),Z4661,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2083,(R (R Z5778 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2806,(R (R (R Z6734 u24 24) u74 74) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R Z188 u84 84),Z3795,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1038,(R Z4933 u84 84),Z1038,Z1038⟩,⟨Z2242,Z6024,Z2242,Z2242⟩,⟨(R u127 Z3045 127),(R Z6942 u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z354,Z4038,Z354,Z354⟩,⟨Z1447,Z5177,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6227 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z600,Z4426,Z600,Z600⟩,⟨Z1765,Z5402,Z1765,Z1765⟩,⟨(R u113 Z2623 113),(R Z6432 u89 89),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,(R (R Z7416 u89 89) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z791 79),Z4714,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2130,Z5828,Z2130,Z2130⟩,⟨(R u127 Z2850 127),Z6784,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3842,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5016 u36 36) u100 100),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2275,Z6083,Z2275,Z2275⟩,⟨(R Z3094 u28 28),(R Z7026 u122 122),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4108,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u94 Z1534 94),(R Z5219 u84 84),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u49 Z2509 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R (R Z7275 u82 82) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4494,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1886,(R (R Z5472 u36 36) u100 100),Z1886,Z1886⟩,⟨Z2678,Z6580,Z2678,Z2678⟩,⟨Z3464,(R (R (R (R Z7500 u24 24) u88 88) u89 89) u122 122),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z888 u26 26),(R Z4773 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2148,Z5865,Z2148,Z2148⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6844 u110 110),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R Z273 u38 38),Z3880,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1168,Z5054,Z1168,Z1168⟩,⟨Z2304,(R Z6132 u74 74),Z2304,Z2304⟩,⟨(R u63 Z3128 63),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4178,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3293 127),Z7305,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4558 u36 36) u100 100),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u102 Z1969 102),(R (R Z5669 u36 36) u100 100),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2732 113),(R Z6635 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3528,(R (R Z7537 u24 24) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z967 u84 84),(R (R Z4865 u36 36) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2189,(R (R Z5976 u24 24) u88 88),Z2189,Z2189⟩,⟨Z2976,(R Z6895 u74 74),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z309 15),Z3974,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1364 u28 28),Z5141,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2354,(R (R (R Z6177 u24 24) u82 82) u88 88),Z2354,Z2354⟩,⟨Z3188,(R (R (R Z7169 u74 74) u110 110) u122 122),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4274 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5363 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3328,(R Z7380 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4584 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2003,(R (R Z5762 u36 36) u100 100),Z2003,Z2003⟩,⟨(R Z2776 u38 38),(R Z6688 u122 122),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3591,(R (R Z7555 u24 24) u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R Z7811 u122 122),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),Z4678,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2104,(R (R Z5782 u36 36) u100 100),Z2104,Z2104⟩,⟨(R u63 Z2821 63),(R (R Z6747 u74 74) u122 122),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3813,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1053,Z4945,Z1053,Z1053⟩,⟨Z2248,Z6040,Z2248,Z2248⟩,⟨(R u127 Z3056 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4060,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1471 u30 30),Z5189,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6238 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u92 Z610 92),Z4444,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R Z1788 u36 36),Z5413,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2634 113),(R Z6444 u89 89),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,(R Z7472 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z810,Z4726,Z810,Z810⟩,⟨Z2135,Z5843,Z2135,Z2135⟩,⟨Z2860,(R (R (R Z6793 u24 24) u88 88) u89 89),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z238 65),Z3854,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 Z1110 94),(R (R Z5020 u36 36) u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2284,Z6096,Z2284,Z2284⟩,⟨Z3105,(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z414 1),Z4126,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5247 u84 84),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2515 49),Z6320,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R (R Z7282 u82 82) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4506,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1896 u38 38),(R (R Z5598 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6595,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3489,(R (R Z7525 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3727,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z924,(R Z4783 u84 84),Z924,Z924⟩,⟨Z2152,(R (R Z5899 u24 24) u88 88),Z2152,Z2152⟩,⟨Z2912,Z6861,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z283 102),Z3884,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1177 u88 88),(R (R (R Z5063 u36 36) u84 84) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2321,(R (R Z6144 u74 74) u104 104),Z2321,Z2321⟩,⟨(R u127 Z3152 127),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,(R Z4206 u84 84),Z512,Z512⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5294 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3299 127),(R (R Z7312 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4564 u36 36) u100 100),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R Z5710 u36 36) u100 100),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u113 Z2743 113),(R (R Z6650 u104 104) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3538,(R (R (R Z7542 u24 24) u88 88) u110 110),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z141,Z3761,Z141,Z141⟩,⟨Z980,Z4885,Z980,Z980⟩,⟨Z2203,Z5994,Z2203,Z2203⟩,⟨(R Z2989 u26 26),(R (R Z6904 u82 82) u89 89),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),Z3986,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1393 u89 89),(R (R Z5151 u36 36) u100 100),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2361,(R (R Z6184 u82 82) u89 89),Z2361,Z2361⟩,⟨(R Z3201 u30 30),(R Z7182 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z565,Z4290,Z565,Z565⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5372,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2573 113),(R (R Z6392 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3359,(R (R Z7394 u110 110) u122 122),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4588 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2025 u104 104),(R (R Z5766 u36 36) u100 100),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u102 Z2782 102),(R (R Z6700 u110 110) u122 122),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3596,(R (R Z7559 u24 24) u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R (R Z7839 u110 110) u122 122),(R u65 Z23 65)⟩,⟨(R u15 Z765 15),Z4690,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2112,(R (R Z5786 u36 36) u100 100),Z2112,Z2112⟩,⟨Z2829,(R Z6759 u82 82),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z201 1),Z3820,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1072,(R (R Z4956 u36 36) u100 100),Z1072,Z1072⟩,⟨Z2255,(R (R Z6046 u24 24) u88 88),Z2255,Z2255⟩,⟨(R u127 Z3063 127),(R (R (R Z6955 u24 24) u88 88) u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4082 u36 36) u100 100),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1499 u89 89),(R Z5200 u84 84),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2467,Z6260,Z2467,Z2467⟩,⟨(R u127 Z3252 127),(R Z7254 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4458,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1810,(R (R Z5454 u36 36) u100 100),Z1810,Z1810⟩,⟨Z2647,Z6551,Z2647,Z2647⟩,⟨Z3451,(R (R (R Z7491 u24 24) u88 88) u89 89),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3697,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4749,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2139,Z5847,Z2139,Z2139⟩,⟨Z2876,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2876,Z2876⟩⟩,⟨⟨Z249,Z3863,Z249,Z249⟩,⟨(R (R Z1125 u82 82) u88 88),Z5043,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2291,(R Z6108 u74 74),Z2291,Z2291⟩,⟨(R u92 Z3115 92),(R (R (R Z7052 u74 74) u82 82) u122 122),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4150 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1542 94),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2526 113),Z6344,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7289 u82 82) u110 110) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z669,(R (R Z4516 u36 36) u100 100),Z669,Z669⟩,⟨(R u102 Z1901 102),(R (R Z5613 u36 36) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2700,Z6607,Z2700,Z2700⟩,⟨Z3496,(R (R Z7529 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3737,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z940,(R (R Z4839 u36 36) u100 100),Z940,Z940⟩,⟨Z2156,(R Z5959 u74 74),Z2156,Z2156⟩,⟨(R u49 Z2927 49),(R Z6873 u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z288 102),(R Z3907 u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1247,(R (R Z5078 u36 36) u100 100),Z1247,Z1247⟩,⟨(R Z2342 u110 110),(R Z6152 u74 74),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3163 127),(R (R Z7133 u74 74) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4215 u36 36) u84 84) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R Z5299 u84 84),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2542 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,(R (R Z7317 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4572 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1978,(R (R Z5714 u36 36) u100 100),Z1978,Z1978⟩,⟨Z2753,Z6663,Z2753,Z2753⟩,⟨Z3543,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z158,Z3765,Z158,Z158⟩,⟨(R (R Z996 u24 24) u28 28),(R (R Z4911 u36 36) u100 100),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z2214,(R Z6002 u104 104),Z2214,Z2214⟩,⟨(R u63 Z3019 63),(R (R Z6913 u82 82) u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4010 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 Z1426 92),(R (R Z5155 u36 36) u100 100),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R Z2370 u38 38),(R (R Z6208 u82 82) u104 104),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u94 Z3218 94),(R Z7194 u82 82),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z580,Z4302,Z580,Z580⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5377 u36 36) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2596 49),(R (R (R Z6398 u24 24) u88 88) u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3376,(R (R Z7403 u24 24) u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z748 79),Z4630,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2038,(R (R Z5770 u36 36) u100 100),Z2038,Z2038⟩,⟨Z2792,(R Z6714 u82 82),Z2792,Z2792⟩,⟨Z3616,(R (R (R (R Z7563 u24 24) u88 88) u110 110) u122 122),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,Z7754,(R u1 Z4 1)⟩,⟨(R u79 Z753 79),Z4646,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5775 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u102 Z2798 102),Z6728,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z167 u36 36),Z3774,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1031,(R Z4921 u84 84),Z1031,Z1031⟩,⟨Z2238,Z6019,Z2238,Z2238⟩,⟨(R u63 Z3031 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4026,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z5173,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6219 u82 82) u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),(R (R (R (R Z7202 u24 24) u82 82) u88 88) u89 89),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z590 u28 28),(R (R Z4332 u36 36) u100 100),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u102 Z1756 102),Z5393,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2610 49),(R Z6420 u89 89),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3394,(R (R Z7408 u24 24) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3668,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),Z4706,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2121,Z5820,Z2121,Z2121⟩,⟨(R u127 Z2846 127),Z6777,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1083,(R (R Z5013 u36 36) u100 100),Z1083,Z1083⟩,⟨Z2271,(R Z6076 u104 104),Z2271,Z2271⟩,⟨Z3085,(R Z7020 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4098,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u94 (R u90 Z1531 90) 94),(R Z5206 u84 84),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z6280 u110 110),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u127 Z3257 127),(R Z7270 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4482,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1817,(R (R Z5469 u36 36) u100 100),Z1817,Z1817⟩,⟨(R Z2671 u36 36),Z6564,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3460,(R (R (R (R Z7497 u24 24) u88 88) u89 89) u110 110),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z877,Z4761,Z877,Z877⟩,⟨Z2145,Z5853,Z2145,Z2145⟩,⟨Z2896,(R (R Z6804 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R Z270 u38 38),Z3874,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1153 u24 24),Z5051,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2300,(R (R (R Z6116 u24 24) u74 74) u88 88),Z2300,Z2300⟩,⟨(R u63 Z3125 63),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z472,Z4172,Z472,Z472⟩,⟨(R u94 Z1550 94),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2531 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),Z7298,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z689,Z4542,Z689,Z689⟩,⟨(R u102 Z1956 102),(R (R Z5665 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2719 49),Z6624,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3517,(R (R Z7534 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3746,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z964 u84 84),(R (R Z4862 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2186 u74 74) u122 122),(R (R Z5973 u24 24) u88 88),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u113 Z2955 113),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z294,Z3946,Z294,Z294⟩,⟨Z1356,(R (R Z5117 u36 36) u100 100),Z1356,Z1356⟩,⟨Z2349,(R (R Z6168 u74 74) u122 122),Z2349,Z2349⟩,⟨Z3177,(R (R Z7163 u74 74) u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z545 79),Z4262,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1659,Z5345,Z1659,Z1659⟩,⟨(R u49 Z2547 49),(R (R Z6383 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,Z7368,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4579 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1990,Z5735,Z1990,Z1990⟩,⟨Z2768,Z6679,Z2768,Z2768⟩,⟨Z3572,(R (R (R (R Z7551 u24 24) u88 88) u104 104) u122 122),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R Z7767 u122 122),(R u1 Z9 1)⟩,⟨Z758,Z4664,Z758,Z758⟩,⟨Z2084,(R (R Z5779 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u63 Z2814 63),(R Z6738 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z189 u100 100),Z3799,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1046,(R Z4935 u84 84),Z1046,Z1046⟩,⟨Z2243,(R Z6028 u122 122),Z2243,Z2243⟩,⟨(R u127 Z3049 127),(R (R (R Z6946 u24 24) u88 88) u89 89),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z357,Z4046,Z357,Z357⟩,⟨Z1464,Z5183,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6228 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3242 63),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u92 Z601 92),(R (R Z4430 u36 36) u100 100),(R u92 Z601 92),(R u92 Z601 92)⟩,⟨Z1782,Z5404,Z1782,Z1782⟩,⟨(R u113 Z2624 113),(R Z6438 u89 89),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3412,Z7459,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z792 79),Z4716,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2131,Z5836,Z2131,Z2131⟩,⟨(R u127 Z2852 127),Z6785,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z5017 u36 36) u100 100),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2278,Z6084,Z2278,Z2278⟩,⟨(R Z3095 u28 28),Z7029,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z406,Z4114,Z406,Z406⟩,⟨(R u94 Z1535 94),(R Z5235 u84 84),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u49 Z2510 49),(R (R Z6295 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),(R (R Z7276 u82 82) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4498,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1892 u38 38),Z5490,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2684,Z6584,Z2684,Z2684⟩,⟨Z3465,(R (R Z7522 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3724,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R Z889 u26 26),(R (R (R Z4774 u36 36) u84 84) u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2149,Z5869,Z2149,Z2149⟩,⟨(R (R Z2909 u88 88) u104 104),Z6845,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z276,Z3881,Z276,Z276⟩,⟨Z1171,Z5056,Z1171,Z1171⟩,⟨Z2317,(R Z6136 u74 74),Z2317,Z2317⟩,⟨(R u63 Z3136 63),(R (R (R Z7090 u24 24) u74 74) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4182,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3295 127),(R (R (R Z7307 u24 24) u88 88) u89 89),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4560 u36 36) u100 100),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R Z5671 u36 36) u100 100),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u113 Z2733 113),(R Z6636 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3530,(R (R (R Z7538 u24 24) u88 88) u122 122),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z969,(R (R Z4866 u36 36) u100 100),Z969,Z969⟩,⟨Z2191,(R Z5978 u89 89),Z2191,Z2191⟩,⟨Z2977,(R (R Z6897 u74 74) u110 110),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z314 15),Z3976,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1366 u28 28),Z5144,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2355,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2355,Z2355⟩,⟨Z3194,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4276 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5366,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),(R (R Z6389 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3351,(R Z7381 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4585 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2015,(R (R Z5763 u36 36) u100 100),Z2015,Z2015⟩,⟨(R Z2777 u38 38),(R Z6690 u110 110),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3593,(R (R (R Z7556 u24 24) u88 88) u122 122),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R (R Z7814 u110 110) u122 122),(R u65 Z20 65)⟩,⟨(R u15 Z762 15),Z4680,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2107,(R (R Z5783 u36 36) u100 100),Z2107,Z2107⟩,⟨(R u63 Z2823 63),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3814,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1064,Z4948,Z1064,Z1064⟩,⟨Z2249,Z6042,Z2249,Z2249⟩,⟨(R u127 Z3057 127),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z376 u24 24),Z4070,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u94 Z1481 94),(R Z5195 u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2454,(R (R Z6240 u24 24) u88 88),Z2454,Z2454⟩,⟨(R u127 Z3249 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u92 Z611 92),Z4446,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1789 u36 36),Z5414,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2635 113),(R (R Z6448 u89 89) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3432,(R (R Z7473 u104 104) u122 122),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3692,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,Z4730,Z811,Z811⟩,⟨Z2136,Z5844,Z2136,Z2136⟩,⟨Z2862,(R (R Z6796 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1111 94),Z5035,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2287,(R Z6100 u122 122),Z2287,Z2287⟩,⟨(R u92 Z3106 92),(R (R Z7043 u74 74) u82 82),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u1 Z415 1),Z4138,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R (R Z5248 u36 36) u84 84) u100 100),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2518 49),(R Z6322 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R (R Z7283 u82 82) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4510,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1897,(R (R Z5609 u36 36) u100 100),Z1897,Z1897⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6600 u122 122),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3491,(R (R Z7526 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z925,(R (R Z4789 u36 36) u100 100),Z925,Z925⟩,⟨Z2153,Z5918,Z2153,Z2153⟩,⟨(R u49 Z2914 49),(R Z6866 u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z284,Z3885,Z284,Z284⟩,⟨(R Z1179 u88 88),(R Z5066 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2338,(R Z6147 u74 74),Z2338,Z2338⟩,⟨(R u127 Z3153 127),(R (R (R (R Z7094 u24 24) u74 74) u88 88) u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4210 u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5295 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2539 113),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3300 127),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4566 u36 36) u100 100),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5711 u36 36) u100 100),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u113 Z2744 113),(R (R Z6652 u104 104) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3539,(R (R Z7543 u24 24) u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z146,Z3762,Z146,Z146⟩,⟨Z986,Z4887,Z986,Z986⟩,⟨Z2210,Z5996,Z2210,Z2210⟩,⟨(R Z2990 u26 26),(R Z6907 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z328 79),Z3998,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R (R Z5152 u36 36) u100 100),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2364,(R Z6196 u82 82),Z2364,Z2364⟩,⟨(R Z3202 u30 30),(R Z7186 u82 82),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z567,Z4294,Z567,Z567⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5374 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2593 u82 82) u122 122),(R (R Z6394 u24 24) u88 88),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3372,(R (R (R Z7398 u24 24) u88 88) u89 89),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z745 79),Z4624,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2027 u104 104),(R (R Z5767 u36 36) u100 100),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u102 Z2787 102),Z6703,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3613,(R (R (R Z7560 u24 24) u88 88) u122 122),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R Z7843 u110 110),(R u65 Z24 65)⟩,⟨(R u15 Z766 15),Z4691,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2113,(R (R Z5787 u36 36) u100 100),Z2113,Z2113⟩,⟨(R u127 Z2834 127),(R (R Z6760 u82 82) u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3823,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1074,(R (R Z4992 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2258,(R (R Z6047 u24 24) u88 88),Z2258,Z2258⟩,⟨Z3071,(R (R Z6956 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z380,(R (R Z4084 u36 36) u100 100),Z380,Z380⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z5201 u84 84),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨Z2477,Z6264,Z2477,Z2477⟩,⟨(R u127 Z3253 127),(R Z7255 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4466,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1812 u100 100),(R (R Z5465 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2656,Z6552,Z2656,Z2656⟩,⟨Z3452,(R (R (R Z7493 u24 24) u88 88) u89 89),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3699,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4750,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2141,Z5848,Z2141,Z2141⟩,⟨(R Z2881 u24 24),(R (R Z6800 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z250,Z3864,Z250,Z250⟩,⟨Z1129,Z5045,Z1129,Z1129⟩,⟨(R Z2292 u100 100),(R Z6112 u74 74),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R u92 Z3116 92),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4152 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 (R u90 Z1543 90) 94),(R Z5261 u84 84),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u113 Z2527 113),(R (R (R Z6350 u24 24) u88 88) u89 89),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R Z7290 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z671,Z4522,Z671,Z671⟩,⟨(R u102 Z1905 102),(R (R Z5614 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2701 49),Z6611,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3498,(R (R (R Z7530 u24 24) u88 88) u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z941,(R (R Z4849 u36 36) u100 100),Z941,Z941⟩,⟨Z2164,(R Z5963 u82 82),Z2164,Z2164⟩,⟨(R u49 Z2929 49),Z6875,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3911,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1259 u26 26),Z5081,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2343 u110 110),(R (R Z6155 u74 74) u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3164 127),(R Z7134 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4216 u36 36) u84 84) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5308 u84 84),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u49 Z2543 49),(R (R Z6379 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,(R (R Z7318 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4574 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1980,(R (R Z5715 u36 36) u100 100),Z1980,Z1980⟩,⟨Z2755,Z6667,Z2755,Z2755⟩,⟨Z3553,(R (R (R Z7547 u24 24) u88 88) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z162,Z3767,Z162,Z162⟩,⟨Z1023,Z4916,Z1023,Z1023⟩,⟨Z2217,(R Z6004 u104 104),Z2217,Z2217⟩,⟨(R u63 Z3023 63),(R Z6914 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4012 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 Z1427 92),(R (R Z5156 u36 36) u100 100),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2372 u38 38),(R Z6211 u82 82),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R (R Z3224 u110 110) u122 122),(R (R Z7195 u82 82) u104 104),(R (R Z3224 u110 110) u122 122),(R (R Z3224 u110 110) u122 122)⟩⟩,⟨⟨(R Z586 u28 28),Z4306,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5378 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2597 49),(R (R (R Z6399 u24 24) u88 88) u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z749 79),Z4634,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2039,(R (R Z5771 u36 36) u100 100),Z2039,Z2039⟩,⟨(R u102 Z2793 102),Z6715,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3617,(R (R Z7564 u24 24) u88 88),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,Z7760,(R u1 Z5 1)⟩,⟨(R u79 Z754 79),Z4652,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5776 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u102 Z2799 102),Z6729,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z172,Z3793,Z172,Z172⟩,⟨Z1032,(R (R (R Z4927 u36 36) u84 84) u100 100),Z1032,Z1032⟩,⟨Z2240,Z6022,Z2240,Z2240⟩,⟨(R u63 Z3036 63),(R Z6939 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z349,Z4030,Z349,Z349⟩,⟨(R u92 Z1439 92),Z5174,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6220 u82 82) u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z591 u28 28),Z4344,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R u102 Z1757 102),Z5397,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2621 113),(R (R Z6424 u89 89) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,(R (R Z7409 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z788 79),Z4710,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2122,Z5821,Z2122,Z2122⟩,⟨(R u127 Z2847 127),(R (R Z6779 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3831,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1086,(R (R Z5014 u36 36) u100 100),Z1086,Z1086⟩,⟨Z2272,Z6079,Z2272,Z2272⟩,⟨Z3092,(R (R Z7021 u104 104) u122 122),Z3092,Z3092⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4100,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z5207 u84 84),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6284,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u127 Z3258 127),(R (R Z7271 u82 82) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4484,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1871,(R (R Z5470 u36 36) u100 100),Z1871,Z1871⟩,⟨(R Z2672 u36 36),(R Z6568 u122 122),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3462,(R (R (R Z7498 u24 24) u88 88) u89 89),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z885 u26 26),Z4765,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2146,Z5858,Z2146,Z2146⟩,⟨(R Z2906 u104 104),(R (R (R Z6805 u24 24) u88 88) u122 122),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z271 u38 38),Z3875,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1154 u24 24),Z5052,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2301,(R (R Z6120 u74 74) u89 89),Z2301,Z2301⟩,⟨(R u63 Z3126 63),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4174,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),Z7299,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4546,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u102 Z1957 102),(R (R Z5667 u36 36) u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2727 113),(R Z6628 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3524,(R (R (R Z7535 u24 24) u88 88) u110 110),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3747,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z965 u84 84),(R (R Z4863 u36 36) u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R Z5974 u24 24) u88 88),(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,⟨(R (R Z2961 u89 89) u122 122),(R Z6891 u74 74),(R (R Z2961 u89 89) u122 122),(R (R Z2961 u89 89) u122 122)⟩⟩,⟨⟨Z300,Z3955,Z300,Z300⟩,⟨Z1357,(R (R Z5128 u36 36) u100 100),Z1357,Z1357⟩,⟨Z2351,(R Z6172 u82 82),Z2351,Z2351⟩,⟨Z3182,(R Z7164 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z550 79),Z4266,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5350,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3326,Z7374,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4580 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2001,Z5749,Z2001,Z2001⟩,⟨Z2771,Z6683,Z2771,Z2771⟩,⟨Z3575,(R (R Z7552 u24 24) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R Z7768 u122 122),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),Z4668,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2095,(R (R Z5780 u36 36) u100 100),Z2095,Z2095⟩,⟨(R u63 Z2815 63),(R Z6742 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3810,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1048,Z4941,Z1048,Z1048⟩,⟨Z2245,(R Z6031 u74 74),Z2245,Z2245⟩,⟨(R u127 Z3050 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z366,Z4050,Z366,Z366⟩,⟨Z1465,Z5186,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6232 u82 82) u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3244 63),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u92 Z608 92),(R (R Z4432 u36 36) u100 100),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R Z1786 u36 36),Z5406,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2632 113),(R Z6439 u89 89),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,Z7466,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z793 79),Z4718,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2133,Z5838,Z2133,Z2133⟩,⟨Z2855,(R Z6786 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z233 65),Z3848,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5018 u36 36) u100 100),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2280,(R Z6087 u110 110),Z2280,Z2280⟩,⟨(R Z3096 u28 28),(R Z7032 u110 110),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u1 Z408 1),Z4116,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1536 94),(R (R (R Z5237 u36 36) u84 84) u100 100),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2511 49),(R (R Z6296 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),(R (R (R Z7277 u82 82) u104 104) u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4500,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1893 u38 38),Z5493,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2694 u100 100),(R Z6588 u110 110),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3467,(R (R Z7523 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3725,Z88,Z88⟩,⟨Z917,(R Z4777 u84 84),Z917,Z917⟩,⟨Z2150,Z5870,Z2150,Z2150⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6847 u122 122),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z277 102),Z3882,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1174,(R Z5060 u84 84),Z1174,Z1174⟩,⟨Z2318,(R Z6139 u74 74),Z2318,Z2318⟩,⟨(R u63 Z3140 63),(R (R (R (R Z7091 u24 24) u74 74) u88 88) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4186,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2536 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3296 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4561 u36 36) u100 100),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5689,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u113 Z2738 113),(R (R Z6638 u104 104) u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3531,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z973,(R (R Z4867 u36 36) u100 100),Z973,Z973⟩,⟨Z2197,Z5990,Z2197,Z2197⟩,⟨Z2986,(R Z6901 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z315 15),Z3978,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u92 Z1375 92),(R (R Z5149 u36 36) u100 100),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2358,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2358,Z2358⟩,⟨(R Z3199 u30 30),(R Z7178 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z557 79),Z4282,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5369,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2568 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,(R Z7388 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4586 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2016,(R (R Z5764 u36 36) u100 100),Z2016,Z2016⟩,⟨(R Z2778 u38 38),(R Z6691 u110 110),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3594,(R (R (R Z7557 u24 24) u88 88) u110 110),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R (R Z7828 u104 104) u110 110),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),Z4686,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2108,(R (R Z5784 u36 36) u100 100),Z2108,Z2108⟩,⟨(R u63 Z2824 63),(R Z6754 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z194,Z3816,Z194,Z194⟩,⟨Z1070,Z4950,Z1070,Z1070⟩,⟨Z2252,Z6043,Z2252,Z2252⟩,⟨(R u127 Z3061 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4074,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u94 Z1482 94),(R Z5197 u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2465,(R Z6244 u89 89),Z2465,Z2465⟩,⟨(R u127 Z3250 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z613 u74 74),Z4450,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1808,Z5436,Z1808,Z1808⟩,⟨(R u113 Z2636 113),Z6536,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3434,Z7481,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3694,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4733,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2137,Z5845,Z2137,Z2137⟩,⟨Z2865,(R (R Z6797 u24 24) u88 88),Z2865,Z2865⟩⟩,⟨⟨Z244,Z3860,Z244,Z244⟩,⟨Z1112,Z5037,Z1112,Z1112⟩,⟨(R Z2289 u100 100),(R (R Z6103 u74 74) u82 82),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u92 Z3107 92),(R (R Z7047 u74 74) u82 82),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u1 Z420 1),Z4142,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u94 Z1540 94),(R Z5251 u84 84),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u49 Z2524 49),(R Z6335 u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R Z7285 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4513 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1899 102),(R (R Z5610 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6602 u104 104),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3493,(R (R (R Z7527 u24 24) u88 88) u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z926,(R (R Z4803 u36 36) u100 100),Z926,Z926⟩,⟨Z2154,Z5922,Z2154,Z2154⟩,⟨(R u49 Z2920 49),(R Z6867 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z285,Z3886,Z285,Z285⟩,⟨(R Z1180 u88 88),(R Z5069 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2339,(R Z6148 u74 74),Z2339,Z2339⟩,⟨(R u127 Z3154 127),(R Z7131 u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4213 u36 36) u84 84) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1606,(R Z5296 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2540 113),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3316,(R (R Z7315 u24 24) u88 88),Z3316,Z3316⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R (R Z4568 u36 36) u100 100),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R Z5712 u36 36) u100 100),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u113 Z2745 113),(R Z6659 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3540,(R (R Z7544 u24 24) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z149,Z3763,Z149,Z149⟩,⟨(R (R Z992 u24 24) u28 28),Z4888,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2211,Z5998,Z2211,Z2211⟩,⟨(R Z2991 u26 26),(R (R Z6910 u82 82) u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z331 79),Z4002,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R (R Z5153 u36 36) u100 100),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2367,(R Z6200 u82 82),Z2367,Z2367⟩,⟨(R Z3203 u30 30),(R (R Z7187 u82 82) u122 122),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z569,Z4298,Z569,Z569⟩,⟨Z1712,(R (R Z5375 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2594,(R (R Z6395 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3373,(R (R Z7401 u24 24) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z746 79),Z4626,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2028 u104 104),(R (R Z5768 u36 36) u100 100),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u102 Z2789 102),(R Z6712 u122 122),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3614,(R (R (R Z7561 u24 24) u88 88) u110 110),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,(R Z7847 u122 122),(R u65 Z25 65)⟩,⟨(R u15 Z767 15),Z4694,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2115,(R (R Z5788 u36 36) u100 100),Z2115,Z2115⟩,⟨(R u127 Z2837 127),(R (R Z6763 u82 82) u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3826,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1075,(R (R Z5002 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2261,(R (R Z6048 u24 24) u88 88),Z2261,Z2261⟩,⟨Z3073,(R (R Z6957 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨Z390,Z4090,Z390,Z390⟩,⟨(R u94 Z1528 94),(R Z5203 u84 84),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2478,(R Z6268 u104 104),Z2478,Z2478⟩,⟨(R u127 Z3254 127),(R (R Z7256 u82 82) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4470,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1813 u100 100),(R (R Z5466 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,(R Z6555 u110 110),Z2665,Z2665⟩,⟨Z3455,(R (R (R (R Z7494 u24 24) u88 88) u89 89) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3701,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4751 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2142,Z5849,Z2142,Z2142⟩,⟨(R Z2883 u24 24),(R (R Z6801 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z258,Z3866,Z258,Z258⟩,⟨Z1148,Z5047,Z1148,Z1148⟩,⟨(R Z2293 u100 100),(R (R (R Z6113 u24 24) u74 74) u88 88),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u92 Z3117 92),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4158,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R Z5267 u84 84),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u113 Z2528 113),(R (R (R Z6352 u24 24) u88 88) u89 89),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),(R (R Z7291 u82 82) u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z676,Z4530,Z676,Z676⟩,⟨(R u102 Z1906 102),(R (R Z5616 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2705 49),Z6612,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3505,(R (R Z7531 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z943,Z4855,Z943,Z943⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5964 u82 82),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u49 Z2930 49),Z6876,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3927,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1260 u26 26),Z5083,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2344 u110 110),(R Z6159 u74 74),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3165 127),(R (R (R Z7154 u74 74) u104 104) u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4234 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5309 u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2544 49),(R (R Z6380 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,(R (R (R Z7319 u24 24) u88 88) u122 122),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4576 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1981,(R (R Z5716 u36 36) u100 100),Z1981,Z1981⟩,⟨Z2762,Z6668,Z2762,Z2762⟩,⟨Z3559,(R (R (R (R Z7548 u24 24) u88 88) u104 104) u110 110),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3769,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1025,Z4917,Z1025,Z1025⟩,⟨Z2218,Z6011,Z2218,Z2218⟩,⟨(R u63 Z3024 63),(R (R Z6916 u82 82) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4018,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u92 Z1430 92),Z5165,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R Z2373 u38 38),(R Z6212 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3232 63),(R Z7197 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z587,Z4308,Z587,Z587⟩,⟨(R Z1736 u36 36),(R (R Z5379 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2598 49),(R (R (R Z6400 u24 24) u88 88) u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,(R (R Z7405 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z750 79),Z4636,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2040,(R (R Z5772 u36 36) u100 100),Z2040,Z2040⟩,⟨Z2794,(R (R Z6717 u24 24) u88 88),Z2794,Z2794⟩,⟨Z3618,(R (R (R Z7565 u24 24) u88 88) u122 122),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3635,(R (R Z7765 u110 110) u122 122),(R u1 Z7 1)⟩,⟨(R u79 Z755 79),Z4660,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5777 u36 36) u100 100),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2801,(R (R Z6731 u74 74) u82 82),Z2801,Z2801⟩⟩,⟨⟨Z178,Z3794,Z178,Z178⟩,⟨Z1037,(R Z4930 u84 84),Z1037,Z1037⟩,⟨Z2241,Z6023,Z2241,Z2241⟩,⟨(R u63 Z3037 63),Z6941,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z353,Z4034,Z353,Z353⟩,⟨(R u92 (R Z1445 u84 84) 92),Z5175,(R u92 (R Z1445 u84 84) 92),(R u92 (R Z1445 u84 84) 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6223 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u92 Z599 92),Z4422,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1762 u100 100),Z5399,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2622 113),(R Z6428 u89 89),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,(R (R (R Z7410 u24 24) u88 88) u122 122),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3680,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z789 79),Z4712,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2125,Z5823,Z2125,Z2125⟩,⟨(R u127 Z2849 127),Z6783,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3832,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,(R (R Z5015 u36 36) u100 100),Z1095,Z1095⟩,⟨Z2274,Z6080,Z2274,Z2274⟩,⟨(R Z3093 u28 28),(R Z7023 u110 110),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4106,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R Z2505 u104 104),(R Z6292 u122 122),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3259 127),(R (R (R Z7274 u82 82) u104 104) u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4490,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1885,(R (R Z5471 u36 36) u100 100),Z1885,Z1885⟩,⟨(R Z2673 u36 36),Z6571,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3463,(R (R (R Z7499 u24 24) u88 88) u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3721,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z887,(R Z4768 u84 84),Z887,Z887⟩,⟨Z2147,Z5863,Z2147,Z2147⟩,⟨(R Z2907 u88 88),Z6842,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z272 u38 38),Z3879,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1167,Z5053,Z1167,Z1167⟩,⟨Z2303,(R Z6131 u74 74),Z2303,Z2303⟩,⟨(R u63 Z3127 63),(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z481,Z4176,Z481,Z481⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5273 u36 36) u84 84) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3292 127),(R Z7300 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z693,Z4550,Z693,Z693⟩,⟨(R u102 Z1960 102),(R (R Z5668 u36 36) u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2731 113),(R Z6632 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3527,(R (R Z7536 u24 24) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3749,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z966 u84 84),(R (R Z4864 u36 36) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R Z5975 u24 24) u88 88),(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,⟨Z2966,(R (R Z6894 u74 74) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z308 15),Z3971,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1361,(R (R Z5138 u36 36) u100 100),Z1361,Z1361⟩,⟨Z2352,(R Z6176 u82 82),Z2352,Z2352⟩,⟨Z3185,(R (R Z7168 u74 74) u110 110),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z551 79),Z4270,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5353 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,(R Z7376 u122 122),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4582 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2002,(R (R Z5761 u36 36) u100 100),Z2002,Z2002⟩,⟨(R Z2774 u38 38),Z6684,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3589,(R (R (R Z7553 u24 24) u88 88) u110 110),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R (R Z7799 u104 104) u110 110),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z4676,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2099,(R (R Z5781 u36 36) u100 100),Z2099,Z2099⟩,⟨(R u63 Z2820 63),(R (R Z6744 u74 74) u110 110),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3811,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1052,(R (R Z4942 u36 36) u100 100),Z1052,Z1052⟩,⟨Z2246,(R Z6036 u82 82),Z2246,Z2246⟩,⟨(R u127 Z3051 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z371,Z4058,Z371,Z371⟩,⟨(R Z1470 u30 30),Z5187,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6237 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z609,Z4438,Z609,Z609⟩,⟨(R Z1787 u36 36),Z5411,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2633 113),(R Z6443 u89 89),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,(R (R Z7470 u104 104) u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z35,Z35⟩,⟨(R u79 Z794 79),Z4719,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2134,Z5839,Z2134,Z2134⟩,⟨Z2859,(R Z6789 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z237 65),Z3849,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5019 u36 36) u100 100),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2281,Z6091,Z2281,Z2281⟩,⟨(R Z3097 u28 28),(R (R Z7033 u110 110) u122 122),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u1 Z411 1),Z4118,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 (R u90 Z1537 90) 94),(R Z5241 u84 84),(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u49 Z2514 49),Z6314,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,(R (R Z7279 u82 82) u110 110),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z656 79),Z4502,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1894 u38 38),Z5591,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2695 u84 84),Z6591,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3488,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3726,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z922,(R Z4780 u84 84),Z922,Z922⟩,⟨Z2151,Z5890,Z2151,Z2151⟩,⟨(R (R Z2911 u88 88) u104 104),Z6854,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z282 102),Z3883,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1176 u88 88),(R Z5062 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2319,(R Z6140 u74 74),Z2319,Z2319⟩,⟨(R u127 Z3151 127),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4190 u84 84),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5289 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3298 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4562 u36 36) u100 100),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z5709 u36 36) u100 100),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2739 113),(R Z6648 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,(R (R Z7541 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z139,Z3760,Z139,Z139⟩,⟨Z974,Z4884,Z974,Z974⟩,⟨Z2198,Z5992,Z2198,Z2198⟩,⟨(R Z2988 u26 26),(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3982 u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u92 Z1376 92),(R (R Z5150 u36 36) u100 100),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2360,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2360,Z2360⟩,⟨(R Z3200 u30 30),(R (R Z7181 u82 82) u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z562,Z4288,Z562,Z562⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5371,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3357,(R Z7391 u122 122),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4587 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2024 u104 104),(R (R Z5765 u36 36) u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2779 u38 38),(R Z6695 u110 110),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3595,(R (R Z7558 u24 24) u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R (R (R Z7829 u104 104) u110 110) u122 122),(R u65 Z22 65)⟩,⟨(R u15 Z764 15),Z4688,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2110,(R (R Z5785 u36 36) u100 100),Z2110,Z2110⟩,⟨(R u63 Z2826 63),(R (R Z6757 u82 82) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3817,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1071,Z4951,Z1071,Z1071⟩,⟨Z2254,Z6044,Z2254,Z2254⟩,⟨(R u127 Z3062 127),(R (R Z6954 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4078,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u94 Z1483 94),(R (R (R Z5198 u36 36) u84 84) u100 100),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2466,Z6256,Z2466,Z2466⟩,⟨(R u127 Z3251 127),(R (R (R (R Z7214 u24 24) u82 82) u88 88) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z618,Z4452,Z618,Z618⟩,⟨Z1809,Z5447,Z1809,Z1809⟩,⟨Z2645,Z6548,Z2645,Z2645⟩,⟨Z3437,(R Z7484 u110 110),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4741 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2138,Z5846,Z2138,Z2138⟩,⟨Z2871,(R (R Z6798 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨(R u94 Z1122 94),Z5039,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R Z2290 u100 100),(R (R Z6104 u74 74) u82 82),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3114,(R (R (R Z7049 u74 74) u82 82) u110 110),Z3114,Z3114⟩⟩,⟨⟨(R u1 Z426 1),Z4146,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1541 94),(R Z5254 u84 84),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u113 Z2525 113),Z6339,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R (R Z7288 u82 82) u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4514 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1900 102),(R (R Z5611 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6604 u104 104),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3495,(R (R Z7528 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z937,(R (R Z4828 u36 36) u100 100),Z937,Z937⟩,⟨Z2155,Z5954,Z2155,Z2155⟩,⟨(R u49 Z2921 49),Z6871,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3903,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1181,(R Z5072 u84 84),Z1181,Z1181⟩,⟨Z2340,(R Z6151 u74 74),Z2340,Z2340⟩,⟨(R u127 Z3162 127),(R Z7132 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4214 u36 36) u84 84) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z5297 u84 84),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨Z2541,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2541,Z2541⟩,⟨Z3317,(R (R (R Z7316 u24 24) u88 88) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4570 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1977,(R (R Z5713 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2750,(R Z6660 u110 110),Z2750,Z2750⟩,⟨Z3542,(R (R (R Z7545 u24 24) u88 88) u122 122),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z153,Z3764,Z153,Z153⟩,⟨(R (R Z995 u24 24) u28 28),Z4910,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2212,Z5999,Z2212,Z2212⟩,⟨Z3018,(R Z6912 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z334 79),Z4006,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z5154 u36 36) u100 100),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R Z2369 u38 38),(R Z6204 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u94 Z3212 94),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z576,Z4300,Z576,Z576⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5376 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2595 49),(R (R Z6396 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3375,(R (R Z7402 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z747 79),Z4628,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2029,(R (R Z5769 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u102 Z2791 102),(R Z6713 u74 74),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3615,(R (R (R Z7562 u24 24) u88 88) u110 110),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z768 15),Z4696,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2116,Z5818,Z2116,Z2116⟩,⟨(R u127 Z2840 127),(R (R Z6765 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3827,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1076,Z5008,Z1076,Z1076⟩,⟨(R Z2263 u36 36),Z6071,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3079,(R (R (R Z6958 u24 24) u88 88) u122 122),Z3079,Z3079⟩⟩,⟨⟨(R Z400 u88 88),Z4092,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u94 Z1529 94),(R Z5204 u84 84),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2479,Z6272,Z2479,Z2479⟩,⟨(R u127 Z3255 127),(R Z7263 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4474 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1814 u100 100),(R (R Z5467 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2668 u36 36),Z6559,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3456,(R (R (R Z7495 u24 24) u88 88) u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3703,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4757,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2143,Z5850,Z2143,Z2143⟩,⟨(R Z2884 u24 24),(R (R (R Z6802 u24 24) u88 88) u110 110),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z261,Z3868,Z261,Z261⟩,⟨(R Z1150 u24 24),Z5049,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2294 u100 100),(R (R (R Z6114 u24 24) u74 74) u88 88),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R Z3118 u122 122),(R (R (R (R Z7082 u24 24) u74 74) u88 88) u89 89),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z463,Z4168,Z463,Z463⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2529 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),(R (R Z7292 u82 82) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z680,Z4534,Z680,Z680⟩,⟨Z1911,(R (R Z5653 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u49 Z2706 49),(R Z6615 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3506,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3742,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z960,(R (R Z4860 u36 36) u100 100),Z960,Z960⟩,⟨(R (R Z2184 u74 74) u110 110),Z5968,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R u49 Z2932 49),(R Z6882 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3931,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1341,Z5084,Z1341,Z1341⟩,⟨(R Z2345 u110 110),(R Z6163 u74 74),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3166 127),(R Z7158 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4238 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z5317 u36 36) u100 100),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2545 49),(R (R Z6381 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3323,Z7354,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4577 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1984,Z5733,Z1984,Z1984⟩,⟨Z2764,(R Z6672 u122 122),Z2764,Z2764⟩,⟨Z3560,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3771,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1026,Z4919,Z1026,Z1026⟩,⟨Z2236,Z6012,Z2236,Z2236⟩,⟨(R u63 Z3025 63),(R (R Z6918 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4022,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z5167,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R Z2374 u38 38),(R Z6216 u82 82),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3233 63),(R (R Z7198 u82 82) u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z588 u28 28),Z4310,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R Z1737 u38 38),(R (R Z5380 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2608 49),(R Z6412 u89 89),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3392,(R (R Z7406 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z751 79),Z4638,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2050,(R (R Z5773 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u102 Z2795 102),Z6721,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3619,(R (R (R Z7566 u24 24) u88 88) u122 122),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35673 ok35673)
