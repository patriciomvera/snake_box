import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s31351 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 14093713490) (lf 57349)) (node (lf 30239724199943) (lf 1008918473160097816) (lf 30239724199943) (lf 30239724199943)) (node (lf 102158438002440724053245970) (lf 105015306240008) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194349) (lf 9932423188) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624254603) (lf 3457393) (lf 13624254603) (lf 13624254603)) (node (lf 1387172460931350548) (lf 1080949679992766492) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 48934106505241) (lf 13154115652) (lf 48934106505241) (lf 48934106505241)) (node (lf 13872528070710259515480) (lf 846774590507466788) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14161436819) (lf 16107462768) (lf 14161436819) (lf 14161436819)) (node (lf 11806492703664705601568) (lf 136353267253326) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 778327) (lf 972858889278226440) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 13556596774) (lf 2105595) (lf 2105595))) (node (node (lf 103914386186381) (lf 864770298930003984) (lf 103914386186381) (lf 103914386186381)) (node (lf 13490503876) (lf 9298276011418640646208) (lf 13490503876) (lf 13490503876)) (node (lf 66528037642313) (lf 666609716838957068) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326229) (lf 882808888037507132) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597575) (lf 3162451) (lf 115455700992082) (lf 1597575)) (node (lf 1053944578863022218) (lf 1135030259721961496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327672045651) (lf 1062972117002059788) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 7231970434992514236436) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887797112474236461060) (lf 3187075) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 33539064487979) (lf 136351119769646) (lf 33539064487979) (lf 33539064487979)) (node (lf 136903762043081) (lf 1004418179181199434) (lf 136903762043081) (lf 136903762043081)) (node (lf 8255332443) (lf 972885277557686308) (lf 8255332443) (lf 8255332443))) (node (node (lf 1677910035) (lf 918844286085726280) (lf 1677910035) (lf 1677910035)) (node (lf 46734412161093) (lf 131956428636256) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564909216) (lf 11408850952) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067577) (lf 7231970447087142141994) (lf 8658067577) (lf 8658067577))) (node (node (lf 221199) (lf 918820090991050776) (lf 221199) (lf 221199)) (node (lf 129207314784459) (lf 9150593976835685220424) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726059) (lf 76971988271116) (lf 15906726059) (lf 15906726059)) (node (lf 3178789) (lf 972880879779774524) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3178845) (lf 4630683653) (lf 4630683653)) (node (lf 16174817455) (lf 136349911810076) (lf 16174817455) (lf 16174817455)) (node (lf 102762974726248130400632852) (lf 1826852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982863588) (lf 891794097059708948) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301985295) (lf 10939924496) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150619963546) (lf 136351925076026) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003407790235) (lf 15838576735) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732019293) (lf 15838576676) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10330573011789929414664) (lf 1135026963804553306) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 47834057990151) (lf 1008906378532257846) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925283) (lf 13153894408) (lf 1925283) (lf 1925283)) (node (lf 17249018049) (lf 7969840214434912895026) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826971) (lf 15033171992) (lf 1826971) (lf 1826971)) (node (lf 59928551661581) (lf 9298167931624653324364) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314358860) (lf 9002893890470824935436) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3359023) (lf 7969939303522319876164) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40133315338245) (lf 3342691) (lf 40133315338245) (lf 40133315338245)) (node (lf 1089971177395601554) (lf 8265042150715703230492) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804116164807) (lf 909832140035276850) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 9002983966861419020308) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956877) (lf 1134996726765027356) (lf 9731956877) (lf 9731956877)) (node (lf 139101174472861) (lf 123158724870216) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725987057749) (lf 801717702841434120) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224653501) (lf 972875381952888870) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550627467) (lf 7379400270195359711248) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 8265060184905422045248) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676933) (lf 115454895603720) (lf 15906676933) (lf 15906676933)) (node (lf 3178761) (lf 11946229810) (lf 3178761) (lf 3178761))) (node (node (lf 6510092321) (lf 927847081589604376) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879339913230) (lf 1080987063388209236) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449731119) (lf 1098955282677825548) (lf 7449731119) (lf 7449731119)) (node (lf 3522875) (lf 118760544075846) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548871) (lf 3342663) (lf 14496366680) (lf 548871)) (node (lf 10847144912192639614982) (lf 117653516222488) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 133605092909203) (lf 778248) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679251) (lf 1062930883167961108) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624369291) (lf 3539315) (lf 13624369291) (lf 13624369291)) (node (lf 65424633159703) (lf 8265105201110486532124) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332377) (lf 122608700588100) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905775554777) (lf 97863514603556) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1946361877) (lf 16912769148) (lf 1946361877) (lf 1946361877)) (node (lf 17248559293) (lf 15033172052) (lf 17248559293) (lf 17248559293)) (node (lf 1827031) (lf 1098959680723648520) (lf 1827031) (lf 1827031)) (node (lf 2105535) (lf 753702) (lf 2105535) (lf 2105535))) (node (node (lf 103914386137229) (lf 918813494458548240) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663051) (lf 8265060189303468556360) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004680) (lf 801717702841630732) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490073) (lf 891816087292264508) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3424597) (lf 1062968266563747928) (lf 1335443)) (node (lf 61026049810471) (lf 95667980976156) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135158293) (lf 12819005460) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 846758100785922068) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321394720901) (lf 3391869) (lf 86321394720901) (lf 86321394720901)) (node (lf 94905178124558541550665754) (lf 113261912113206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136354006221000) (lf 14093639762) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980599027) (lf 1098986069003108388) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691175955) (lf 1080976071694614604) (lf 3691175955) (lf 3691175955)) (node (lf 97926681115943859833552900) (lf 138554572243056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 11945787400) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 7748515309948968140842) (lf 8658034801) (lf 8658034801))) (node (node (lf 516119) (lf 1080949679992307736) (lf 516119) (lf 516119)) (node (lf 8634004080183119200394) (lf 963882476215369804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 97865930522636) (lf 16846250155) (lf 16846250155)) (node (lf 3309861) (lf 1098981670956793916) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 131954281660560) (lf 837755298235498524) (lf 131954281660560) (lf 131954281660560)) (node (lf 48934106587207) (lf 129757338239012) (lf 48934106587207) (lf 48934106587207)) (node (lf 138554908754148) (lf 9932865556) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13892722831) (lf 1597464) (lf 13892722831) (lf 13892722831)) (node (lf 35738222026781) (lf 12885590080) (lf 35738222026781) (lf 35738222026781)) (node (lf 1126021967331803290) (lf 16376389748) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727329366077) (lf 118754235842596) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1946378259) (lf 702640708586242064) (lf 1946378259) (lf 1946378259)) (node (lf 98531217821732469624815622) (lf 8265006138411358617658) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 1062957271447273480) (lf 1876069) (lf 1876069)) (node (lf 9482761497348356702400) (lf 107764085456946) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1826959) (lf 864791188308672536) (lf 1826959) (lf 1826959)) (node (lf 130305886871693) (lf 1117005965339295822) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 9396092940) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375413) (lf 9002956971651933814852) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205143286557491204) (lf 3260777) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4094058517) (lf 918820091528314908) (lf 4094058517) (lf 4094058517)) (node (lf 9076798002144061571222) (lf 1004421476105519154) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 1062930883168501780) (lf 16577880247) (lf 16577880247))) (node (node (lf 1812111379) (lf 12886237248) (lf 1812111379) (lf 1812111379)) (node (lf 138551351550108) (lf 113263388508236) (lf 138551351550108) (lf 138551351550108)) (node (lf 68725987057693) (lf 972854491231649800) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975676) (lf 972880879511109670) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 33537051025421) (lf 105562780467216) (lf 33537051025421) (lf 33537051025421)) (node (lf 40136939708425) (lf 981890277923520576) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 1098997064119549960) (lf 7449944167) (lf 7449944167)) (node (lf 3326217) (lf 972875383026942002) (lf 3326217) (lf 3326217))) (node (node (lf 12953329809) (lf 1008911876090232856) (lf 12953329809) (lf 12953329809)) (node (lf 131405532684431) (lf 8265123247394833252438) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194287) (lf 846758097832935444) (lf 16175194287) (lf 16175194287)) (node (lf 3440961) (lf 134153707094086) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 15838576732) (lf 1106053)) (node (lf 10994736874783047434250) (lf 138546787287064) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1089988771729391762) (lf 860268902083624972) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255332435) (lf 765693307493105684) (lf 8255332435) (lf 8255332435))) (node (node (lf 15944059559947) (lf 3342709) (lf 15944059559947) (lf 15944059559947)) (node (lf 16577388723) (lf 9150666010240467468316) (lf 16577388723) (lf 16577388723)) (node (lf 66526963769417) (lf 13288333382) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018101) (lf 891816085010481188) (lf 17249018101) (lf 17249018101))) (node (node (lf 83418980732527781374738436) (lf 927843788759089210) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 581699) (lf 119861129461846) (lf 581699) (lf 581699)) (node (lf 12987084341976450695256) (lf 108856349065224) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2056383) (lf 1098993765584617510) (lf 2056383) (lf 2056383))) (node (node (lf 846764701413228684) (lf 8265069165716397735952) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 99740291233317385855918146) (lf 981894675970031688) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449976939) (lf 76971988254732) (lf 7449976939) (lf 7449976939)) (node (lf 3473693) (lf 115461338054716) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3473751) (lf 9003074076237361938520) (lf 872488965)) (node (lf 16040452267) (lf 109961632350236) (lf 16040452267) (lf 16040452267)) (node (lf 64327403610181) (lf 105013293318164) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306159701) (lf 7748515297854340235284) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 702640716170477700) (lf 3539325) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 138001394393267) (lf 131953610063926) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398278219) (lf 14967046232) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 108858631045156) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 119852807913507) (lf 12282159239) (lf 12282159239)) (node (lf 125907840311429) (lf 9150593962542034059310) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892581) (lf 1098976173398310920) (lf 1892581) (lf 1892581)) (node (lf 8657969217) (lf 9002920928561263624234) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319067) (lf 12482723864) (lf 1319067) (lf 1319067)) (node (lf 51132458688581) (lf 1117004865827668044) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722712141) (lf 7231970430594467725324) (lf 62129722712141) (lf 62129722712141)) (node (lf 3227943) (lf 111063828348996) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 2617319431) (lf 2617319431)) (node (lf 7717969971) (lf 7896071240443822080028) (lf 7717969971) (lf 7717969971)) (node (lf 103367511432038939215151126) (lf 860285396771553322) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147495) (lf 7969939277134040809492) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892706439) (lf 10469269532) (lf 13892706439) (lf 13892706439)) (node (lf 68723570860061) (lf 131954281152576) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555816989) (lf 1099000918718709842) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419772) (lf 129749620686884) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107127827) (lf 864770297587499024) (lf 6107127827) (lf 6107127827)) (node (lf 127008023060679) (lf 1135009369000935482) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 13556596744) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 9002893911361545863218) (lf 3219847) (lf 3219847))) (node (node (lf 2214830097) (lf 981884780365135896) (lf 2214830097) (lf 2214830097)) (node (lf 1062962225558880396) (lf 981902372551442516) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1135039063399416036) (lf 9002956940865608237068) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359031) (lf 9002983993249698086980) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1812045835) (lf 3195245) (lf 1812045835) (lf 1812045835)) (node (lf 7852154901) (lf 9298077833243826683932) (lf 7852154901) (lf 7852154901)) (node (lf 53332287348821) (lf 1099000916571226162) (lf 53332287348821) (lf 53332287348821)) (node (lf 9150697582724241866934) (lf 103358119854116) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10134659219) (lf 13690830883) (lf 10134659219) (lf 10134659219)) (node (lf 516143) (lf 123158993305676) (lf 516143) (lf 516143)) (node (lf 68725718491165) (lf 81366410756104) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056891) (lf 891820483057057830) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569877) (lf 9664364560) (lf 51131384569877) (lf 51131384569877)) (node (lf 57730333745221) (lf 1135012667535818816) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 666609713080860684) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 1098976173398753330) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 109956800512024) (lf 1335331) (lf 1335331)) (node (lf 1071978770998018190) (lf 9298276023513268551766) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911023) (lf 945837291111481364) (lf 16040911023) (lf 16040911023)) (node (lf 3547567) (lf 13556744266) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 134156257230956) (lf 1597573)) (node (lf 129204361715851) (lf 1008926169741606936) (lf 129204361715851) (lf 129204361715851)) (node (lf 48933972369477) (lf 12818939916) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 7969795161945964691476) (lf 16577896691) (lf 16577896691))) (node (node (lf 81000833945388945089052676) (lf 3424633) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 2039991) (lf 112161863598126) (lf 2039991) (lf 2039991)) (node (lf 103972048137830297584173128) (lf 1099000917913403462) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2056315) (lf 103361072824356) (lf 2056315) (lf 2056315))) (node (node (lf 10000416900) (lf 981890282822516800) (lf 10000416900) (lf 10000416900)) (node (lf 1630403) (lf 123159932829786) (lf 1630403) (lf 1630403)) (node (lf 12987084341976450662432) (lf 129749620129800) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1958111) (lf 134148203970598) (lf 1958111) (lf 1958111))) (node (node (lf 270359) (lf 10469212184) (lf 270359) (lf 270359)) (node (lf 99740291233317385788735498) (lf 1135017065582329928) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 801717702841647116) (lf 7181262891) (lf 7181262891)) (node (lf 3440927) (lf 129754989428796) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1409392645) (lf 1409392645)) (node (lf 1581231) (lf 117658213859356) (lf 1581231) (lf 1581231)) (node (lf 51132995510293) (lf 122609103093796) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566549) (lf 8707745989688981749780) (lf 8389566549) (lf 8389566549))) (node (node (lf 918820095555379332) (lf 3473791) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 138001260109979) (lf 112162668904506) (lf 138001260109979) (lf 138001260109979)) (node (lf 104576584825608357357961242) (lf 852031) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 14093533220) (lf 16846119099) (lf 16846119099))) (node (node (lf 48929945346069) (lf 138549404860500) (lf 48929945346069) (lf 48929945346069)) (node (lf 1026930679425286276) (lf 900819986669961270) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925351) (lf 972880879511109640) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 134151828045866) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826977) (lf 13825064984) (lf 1826977) (lf 1826977)) (node (lf 51132458688525) (lf 9298122895628379537484) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314408036) (lf 107761535320076) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195179) (lf 13154091076) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 13355901063) (lf 13355901063)) (node (lf 133603213631667) (lf 7527172387765978988572) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441748119) (lf 860290894866645042) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896951) (lf 9002956945263654748180) (lf 7986896951) (lf 7986896951))) (node (node (lf 9346855575561) (lf 864780749122306076) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107741) (lf 113263120072776) (lf 8389107741) (lf 8389107741)) (node (lf 68725718605901) (lf 134153237332060) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067245757) (lf 1098971775351734310) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550643867) (lf 1008885487810838544) (lf 12550643867) (lf 12550643867)) (node (lf 8486466157489772093634) (lf 8265042170506912530496) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852564549) (lf 851976) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 9002920932959310135346) (lf 3326211) (lf 3326211))) (node (node (lf 4362346521) (lf 1008908577555300376) (lf 4362346521) (lf 4362346521)) (node (lf 1695823) (lf 1008926169741606996) (lf 1695823) (lf 1695823)) (node (lf 1135039063399366860) (lf 9002983962463372509196) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3359035) (lf 1098986069003403332) (lf 3359035) (lf 3359035)))) (node (node (node (lf 5033517067) (lf 3342701) (lf 5033517067) (lf 5033517067)) (node (lf 7852040213) (lf 8265069172313467502620) (lf 7852040213) (lf 7852040213)) (node (lf 53332287348809) (lf 105015977771068) (lf 53332287348809) (lf 53332287348809)) (node (lf 70926621122649) (lf 134148203528228) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12013723795) (lf 1335380) (lf 12013723795) (lf 12013723795)) (node (lf 1564847) (lf 13825114190) (lf 1564847) (lf 1564847)) (node (lf 105181121517887267174711324) (lf 882786895388639240) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1007727) (lf 1062957271447273510) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736280084) (lf 136349106503696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12101532535098123534404) (lf 8265123235300205346880) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66528037642343) (lf 7231790286609372577804) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457297) (lf 107764756545596) (lf 3457297) (lf 3457297))) (node (node (lf 417827) (lf 1117002666804314136) (lf 417827) (lf 417827)) (node (lf 50033618214931) (lf 1826879) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129856946281) (lf 1098959680723779604) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260741) (lf 972888576361168970) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 129756465823826) (lf 90117)) (node (lf 10846928735012479320070) (lf 1117004865827602456) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 102158438020455122562727954) (lf 122607492284424) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952557) (lf 945837291111497748) (lf 17248952557) (lf 17248952557))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 1116978477548601372) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 14966882372) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872496543863466164312) (lf 882803388063301668) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7748434236364146507923) (lf 16107044931) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11806492703664705601568) (lf 138552290541646) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 778319) (lf 81370034634760) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 1098989367538040870) (lf 2105591) (lf 2105591))) (node (node (lf 88521223348365) (lf 8265006115321614434320) (lf 88521223348365) (lf 88521223348365)) (node (lf 118760746303684) (lf 918844280784126024) (lf 118760746303684) (lf 118760746303684)) (node (lf 108807751488355205487820872) (lf 666609717644263436) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375385) (lf 8707746011679214305340) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1204363) (lf 3227987) (lf 1098993765584699474) (lf 1204363)) (node (lf 8633913991695749628042) (lf 1117024657037197336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995624981) (lf 860285395295158292) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880243) (lf 103364025614356) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720907) (lf 3219847) (lf 86321394720907) (lf 86321394720907)) (node (lf 33539064422427) (lf 105565330604086) (lf 33539064422427) (lf 33539064422427)) (node (lf 136904298930377) (lf 122609103241290) (lf 136904298930377) (lf 136904298930377)) (node (lf 8255332411) (lf 107758314094628) (lf 8255332411) (lf 8255332411))) (node (node (lf 1677910023) (lf 109956800512035) (lf 1677910023) (lf 1677910023)) (node (lf 97926681115943860034904130) (lf 136354475212896) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843877) (lf 1098971775351734280) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 103365502009386) (lf 8658067569) (lf 8658067569))) (node (node (lf 516123) (lf 927827290380009496) (lf 516123) (lf 516123)) (node (lf 120410282221707) (lf 9298167929425630068808) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943819) (lf 1098955282677284876) (lf 16040943819) (lf 16040943819)) (node (lf 3195173) (lf 972880880585080892) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3244381) (lf 4630814725) (lf 4630814725)) (node (lf 1581201) (lf 138548935098396) (lf 1581201) (lf 1581201)) (node (lf 102762974708232082422267924) (lf 115455096930340) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1135043461982863588) (lf 111060607123476) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956875) (lf 286744) (lf 9731956875) (lf 9731956875)) (node (lf 9224227823600260169882) (lf 138550948364346) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126021967331868874) (lf 15839518828) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727732019261) (lf 16375513124) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10330573015638421454856) (lf 1117015860944044099) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 98531217821735768226848834) (lf 8265105215404137693238) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990851) (lf 945863679390810120) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 846774593460338738) (lf 17248952545) (lf 17248952545))) (node (node (lf 1237135) (lf 16107044888) (lf 1237135) (lf 1237135)) (node (lf 59929625468941) (lf 9298276018015710412876) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091627) (lf 111060070252556) (lf 139104396091627) (lf 139104396091627)) (node (lf 3457327) (lf 945863680062013508) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40133852274697) (lf 3178857) (lf 40133852274697) (lf 40133852274697)) (node (lf 1089973376418857106) (lf 8855337961075482624028) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 118211661586583) (lf 12819251250) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 81370840530964) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715085) (lf 11678277678) (lf 10805715085) (lf 10805715085)) (node (lf 105565801365660) (lf 131954818023496) (lf 105565801365660) (lf 105565801365660)) (node (lf 53332555767837) (lf 882782497342062600) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527037) (lf 1062947375842476070) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698111115) (lf 702640712344371216) (lf 14698111115) (lf 14698111115)) (node (lf 1646665) (lf 9298077853035035983936) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 1098993765584617480) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 129754318340146) (lf 3211529) (lf 3211529))) (node (node (lf 10805813393) (lf 105558753935384) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717255) (lf 1117015860944044116) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 81366410887188) (lf 16175194347) (lf 16175194347)) (node (lf 3350935) (lf 13288308806) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3490121) (lf 129756868477016) (lf 155659)) (node (lf 1400875) (lf 119852807913496) (lf 1400875) (lf 1400875)) (node (lf 133605361344659) (lf 1826824) (lf 133605361344659) (lf 133605361344659)) (node (lf 7852679219) (lf 1098959680723795988) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 3178869) (lf 13624500363) (lf 13624500363)) (node (lf 11437512784544503578662) (lf 8265123215508996046876) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865737) (lf 1062972120760156228) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130805) (lf 1062947375842476068) (lf 16712130805) (lf 16712130805))) (node (node (lf 46731190542357) (lf 100066497560630) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581217) (lf 16107044948) (lf 1581217) (lf 1581217)) (node (lf 1827023) (lf 97859890610184) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 852006) (lf 2056439) (lf 2056439))) (node (node (lf 6936696433977169445004) (lf 8043699229632225706000) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 50033081294923) (lf 8855355999663247949896) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196226605860044872) (lf 846753699786424332) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3522841) (lf 9002902924058358759484) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597587) (lf 3359063) (lf 1098997064119582808) (lf 1597587)) (node (lf 11142328850567594852366) (lf 100066027552796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133264076869) (lf 9932890132) (lf 51133264076869) (lf 51133264076869)) (node (lf 9224480056519836713138) (lf 9002857866071852417044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112709673787525) (lf 3416479) (lf 112709673787525) (lf 112709673787525)) (node (lf 94905178124558541550600218) (lf 12214501430) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117015867454570696) (lf 14966997074) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980599019) (lf 909835981346619428) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 981897979403911246) (lf 5838921751) (lf 5838921751)) (node (lf 125907840344261) (lf 138555109113976) (lf 125907840344261) (lf 125907840344261)) (node (lf 942187) (lf 972875381952888840) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 882798992432857130) (lf 8658034785) (lf 8658034785))) (node (node (lf 778263) (lf 1116978477548142616) (lf 778263) (lf 778263)) (node (lf 8634058123378647646346) (lf 981896874993287244) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15772246187) (lf 7969795157547918180364) (lf 15772246187) (lf 15772246187)) (node (lf 3326245) (lf 1098981670956892220) (lf 3326245) (lf 3326245)))) (node (node (node (lf 107762072780933) (lf 3375457) (lf 107762072780933) (lf 107762072780933)) (node (lf 1466419) (lf 7379562406379015110684) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 122609103093798) (lf 65426915254343) (lf 65426915254343)) (node (lf 138555110105316) (lf 9932963860) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 11745222795) (lf 102258473984024) (lf 11745222795) (lf 11745222795)) (node (lf 68723839311931) (lf 117660629778496) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555817045) (lf 1004421478253002834) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329235005) (lf 1098997064119549988) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959660571) (lf 9663873040) (lf 3959660571) (lf 3959660571)) (node (lf 118211393167559) (lf 7527172404258653405242) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315726437) (lf 1098986069003108360) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 7969876243231931924530) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140627507527822) (lf 900819985864507416) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 130305886822541) (lf 8265123242996786741326) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 129751768203276) (lf 132507057823949) (lf 132507057823949)) (node (lf 3391797) (lf 972885277826285636) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205143287027277830) (lf 3309929) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7852236851) (lf 7896125283639350624284) (lf 7852236851) (lf 7852236851)) (node (lf 9076798002144061472918) (lf 105015306584114) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 1098959680724336660) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 12885450816) (lf 5570207763) (lf 5570207763)) (node (lf 532543) (lf 13690896460) (lf 532543) (lf 532543)) (node (lf 68725718556749) (lf 76972793364488) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153060609606910140) (lf 103360267517990) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 51129237069837) (lf 109960827043856) (lf 51129237069837) (lf 51129237069837)) (node (lf 57730333745223) (lf 1008911876090396736) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 134148203970568) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 9002983983354093436978) (lf 3178765) (lf 3178765))) (node (node (lf 15100813457) (lf 1080969471201902616) (lf 15100813457) (lf 15100813457)) (node (lf 1071978770998051014) (lf 9150593984532266614870) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943823) (lf 882786895388770324) (lf 16040943823) (lf 16040943823)) (node (lf 3473729) (lf 972886378143219782) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 16375513180) (lf 1138821)) (node (lf 10994736881380117200906) (lf 1008923970718318616) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1089990970752647314) (lf 860285394758287372) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255332403) (lf 6936777493816350752788) (lf 8255332403) (lf 8255332403))) (node (node (lf 42332338626571) (lf 3252619) (lf 42332338626571) (lf 42332338626571)) (node (lf 1107989974220161174) (lf 9298275991627431346204) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287234073) (lf 14966898758) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712114393) (lf 12616957988) (lf 16712114393) (lf 16712114393))) (node (node (lf 85771907383428) (lf 981886984287633466) (lf 85771907383428) (lf 85771907383428)) (node (lf 614467) (lf 123159664394326) (lf 614467) (lf 614467)) (node (lf 12986944728738600517664) (lf 294920) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2023663) (lf 1062968266563715110) (lf 2023663) (lf 2023663))) (node (node (lf 846763051944411276) (lf 981863889644453904) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 99739700883462732043010058) (lf 1008916274136907848) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255283307) (lf 76972793561100) (lf 8255283307) (lf 8255283307)) (node (lf 3490077) (lf 118759872987196) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 129749620686940) (lf 1409359877)) (node (lf 16040452239) (lf 112160655638556) (lf 16040452239) (lf 16040452239)) (node (lf 48933972254741) (lf 1062954525352886292) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867093) (lf 7969876226739257507860) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 918813498284261508) (lf 3359103) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 138001394393259) (lf 136351656640566) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626206978123) (lf 1564764) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 1062958370958917668) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 119857706909780) (lf 14429642887) (lf 14429642887)) (node (lf 1026932878649893058) (lf 9298276001523035996206) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925349) (lf 882808885621522440) (lf 1925349) (lf 1925349)) (node (lf 8657838145) (lf 118758665027626) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319063) (lf 12885426200) (lf 1319063) (lf 1319063)) (node (lf 59928551710789) (lf 1135019264605585484) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930661) (lf 103363488743436) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309863) (lf 7969903274725300846660) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 4764803079) (lf 4764803079)) (node (lf 7718002739) (lf 8043645193033766928412) (lf 7718002739) (lf 7718002739)) (node (lf 103367511432038939215052822) (lf 891806191083634730) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147479) (lf 945837291782946836) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892968591) (lf 10940022812) (lf 13892968591) (lf 13892968591)) (node (lf 4362575901) (lf 136352327729216) (lf 4362575901) (lf 4362575901)) (node (lf 51133398294605) (lf 118760074346584) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672658288700) (lf 134148204068900) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107389979) (lf 79170474541072) (lf 6107389979) (lf 6107389979)) (node (lf 118210990497927) (lf 9298167921729048674362) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852630117) (lf 14093533192) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 108863597101106) (lf 3285391) (lf 3285391))) (node (node (lf 4362346525) (lf 1116992771199516696) (lf 4362346525) (lf 4362346525)) (node (lf 129756131049612) (lf 1008923970718318676) (lf 129756131049612) (lf 129756131049612)) (node (lf 1080994218402152652) (lf 972854491500707852) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3408183) (lf 107759119597636) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2885787659) (lf 3244397) (lf 2885787659) (lf 2885787659)) (node (lf 4093943829) (lf 927827290783072284) (lf 4093943829) (lf 4093943829)) (node (lf 48934106603593) (lf 891816086688284732) (lf 48934106603593) (lf 48934106603593)) (node (lf 2039929) (lf 108856349081636) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 13691543628) (lf 10403094675) (lf 10403094675)) (node (lf 1581247) (lf 131955086458956) (lf 1581247) (lf 1581247)) (node (lf 105181121531399715726983244) (lf 765693303332175880) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1056887) (lf 13153894438) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569869) (lf 117657408552976) (lf 51131384569869) (lf 51131384569869)) (node (lf 48933166948361) (lf 8855401031261475225664) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 666609713215078412) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 9003074055346641010738) (lf 3326221) (lf 3326221))) (node (node (lf 303139) (lf 963880277192015896) (lf 303139) (lf 303139)) (node (lf 1728595) (lf 8855446081551400173658) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 972858889278357524) (lf 16040714415) (lf 16040714415)) (node (lf 3178821) (lf 13556842570) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 972892974407680082) (lf 1138823)) (node (lf 837765199679471754) (lf 1080983764853276696) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327403610195) (lf 9396019212) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846332147) (lf 801722104512135188) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887797105876965343236) (lf 3449251) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 2040001) (lf 11677630510) (lf 2040001) (lf 2040001)) (node (lf 103971162662587912732344344) (lf 13557555274) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389615731) (lf 1098981670956531748) (lf 8389615731) (lf 8389615731))) (node (node (lf 85771907383428) (lf 1008911880586788928) (lf 85771907383428) (lf 85771907383428)) (node (lf 1663171) (lf 131956025983066) (lf 1663171) (lf 1663171)) (node (lf 140752589668568) (lf 134148203511816) (lf 140752589668568) (lf 140752589668568)) (node (lf 1958079) (lf 134148204068902) (lf 1958079) (lf 1958079))) (node (node (lf 270351) (lf 819740897712504856) (lf 270351) (lf 270351)) (node (lf 120410416455883) (lf 8265105225299742343240) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040960235) (lf 846753699786440716) (lf 16040960235) (lf 16040960235)) (node (lf 3473695) (lf 134153036005436) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 2483134469) (lf 2483134469)) (node (lf 1433745) (lf 119857237147676) (lf 1433745) (lf 1433745)) (node (lf 64327672045589) (lf 516132) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676557187077582389332) (lf 9002893894868871446548) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 7010609527555859234970) (lf 12482936890) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 104576584825608357357895706) (lf 1564776) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 14496235556) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 48929945329673) (lf 1008923970718318659) (lf 48929945329673) (lf 48929945329673)) (node (lf 1026932878448541828) (lf 7896107283534492270646) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990887) (lf 103361072824328) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 9002983978956046925866) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269911) (lf 688152) (lf 1269911) (lf 1269911)) (node (lf 59928551710733) (lf 8265123241897275113548) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429734148749317144652) (lf 7748515293456293724172) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3244331) (lf 13154189380) (lf 3244331) (lf 3244331)))) (node (node (node (lf 108861718642823) (lf 3228003) (lf 108861718642823) (lf 108861718642823)) (node (lf 133603213598867) (lf 7600959364060951412764) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804250415303) (lf 846774592856358962) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 972858889547218964) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143082815497) (lf 927831143905607708) (lf 18143082815497) (lf 18143082815497)) (node (lf 106115557187741) (lf 13422461000) (lf 106115557187741) (lf 106115557187741)) (node (lf 51133398229021) (lf 134153237332072) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067180221) (lf 846774590507466790) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698127515) (lf 1134986279256260624) (lf 14698127515) (lf 14698127515)) (node (lf 7896134315035445444742) (lf 9150485886046581620800) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852564517) (lf 15838576648) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 115460666966066) (lf 3350935) (lf 3350935))) (node (node (lf 6509830169) (lf 1080966172666970136) (lf 6509830169) (lf 6509830169)) (node (lf 43435743043599) (lf 1080983764853276756) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 76972794019852) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 9003074065242245660740) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597722763) (lf 3285391) (lf 9597722763) (lf 9597722763)) (node (lf 1387172460931465252) (lf 963856087936303132) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 66526963769431) (lf 1004413780731969604) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077785) (lf 891806189405683748) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161207443) (lf 14362632278) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 117661569302606) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 891794094777597960) (lf 1826911) (lf 1826911)) (node (lf 974959) (lf 1098986069003108390) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280076) (lf 138548129792016) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 119310502125765) (lf 8855419045659984740416) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129454243913) (lf 7305577262904345001996) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490065) (lf 7748515319844572790844) (lf 3490065) (lf 3490065))) (node (node (lf 1400995) (lf 112155823800344) (lf 1400995) (lf 1400995)) (node (lf 63227757748243) (lf 105013292728328) (lf 63227757748243) (lf 63227757748243)) (node (lf 70926084186217) (lf 765693303332323348) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293509) (lf 8707836091368343273546) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 134154512400466) (lf 90119)) (node (lf 10847144912193109418018) (lf 1135019264605519896) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 102158438020456222074355730) (lf 122608163454984) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663541484) (lf 972858889278373908) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624270987) (lf 3506545) (lf 13624270987) (lf 13624270987)) (node (lf 30239992635415) (lf 1134992876326518812) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332425) (lf 1004418178778546244) (lf 53332287332425) (lf 53332287332425)) (node (lf 13872528070710259417176) (lf 11945787428) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1220629) (lf 16644333688) (lf 1220629) (lf 1220629)) (node (lf 1441222253865320480) (lf 14362001492) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1843423) (lf 81370839941128) (lf 1843423) (lf 1843423)) (node (lf 2105583) (lf 14093533222) (lf 2105583) (lf 2105583))) (node (node (lf 103914654638229) (lf 9298023783451228373008) (lf 103914654638229) (lf 103914654638229)) (node (lf 14497161414) (lf 7896125307828606435400) (lf 14497161414) (lf 14497161414)) (node (lf 13282196226605860044900) (lf 76968364376076) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424537) (lf 9002893916859104002108) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3277139) (lf 1098993765584797778) (lf 1335435)) (node (lf 1433647) (lf 1135039055815114776) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 860290892853379092) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 7969840197942238478356) (lf 16846315731) (lf 16846315731))) (node (node (lf 112709673787531) (lf 3244411) (lf 112709673787531) (lf 112709673787531)) (node (lf 67624059232299) (lf 109963377180726) (lf 67624059232299) (lf 67624059232299)) (node (lf 123159866687688) (lf 1062972121162809418) (lf 123159866687688) (lf 123159866687688)) (node (lf 8255135803) (lf 107759119400996) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 1008916274136809539) (lf 3691192343) (lf 3691192343)) (node (lf 97926681079912863791333380) (lf 138553498501216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 846774590507466760) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 7305793452179133595690) (lf 8658067553) (lf 8658067553))) (node (node (lf 778267) (lf 85767544340504) (lf 778267) (lf 778267)) (node (lf 8634058124478226456770) (lf 9298276015816687157320) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943787) (lf 6936777489418304241676) (lf 16040943787) (lf 16040943787)) (node (lf 3227941) (lf 8707836083671761879100) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3277149) (lf 10000375941) (lf 10000375941)) (node (lf 1974465) (lf 7379481341585722294300) (lf 1974465) (lf 1974465)) (node (lf 102762974726248130400518164) (lf 122610042732580) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 138555110105330) (lf 115458653700116) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 9731956871) (lf 1335320) (lf 9731956871) (lf 9731956871)) (node (lf 1548349) (lf 109964048269376) (lf 1548349) (lf 1548349)) (node (lf 999919527894007962) (lf 16376127604) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 70926889558109) (lf 115454895603748) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10330573015638421438472) (lf 1135030262339436640) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 98530627489893313900199942) (lf 9298167919530025418806) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990819) (lf 972885277557686280) (lf 1990819) (lf 1990819)) (node (lf 17248952513) (lf 8707709977384637136946) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564823) (lf 16643981336) (lf 1564823) (lf 1564823)) (node (lf 130305886871749) (lf 981897974504915022) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 118756651761676) (lf 132507057873101) (lf 132507057873101)) (node (lf 3506479) (lf 945863680867319876) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9739988966106397196292) (lf 3211625) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8929061901273685835922) (lf 9150485866255372320796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571270) (lf 11946156082) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 1062930883168403476) (lf 16712130743) (lf 16712130743))) (node (node (lf 87970662170764) (lf 12215148598) (lf 87970662170764) (lf 87970662170764)) (node (lf 138551351550138) (lf 136352864600136) (lf 138551351550138) (lf 138551351550138)) (node (lf 68725987057741) (lf 891789696731021320) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606975724) (lf 882808885621522470) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698373275) (lf 9297861653864642740240) (lf 14698373275) (lf 14698373275)) (node (lf 48933166964805) (lf 927847081992372288) (lf 48933166964805) (lf 48933166964805)) (node (lf 134156258156740) (lf 118754235842568) (lf 134156258156740) (lf 134156258156740)) (node (lf 3227913) (lf 134152364916786) (lf 3227913) (lf 3227913))) (node (node (lf 12953329821) (lf 963875879145439256) (lf 12953329821) (lf 12953329821)) (node (lf 113813078204559) (lf 1135030259721961556) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 765693303332306964) (lf 16175194343) (lf 16175194343)) (node (lf 3375425) (lf 13288407110) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548875) (lf 3162443) (lf 134154915053656) (lf 548875)) (node (lf 58827831894059) (lf 123151745450008) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089990970954113218) (lf 12818645000) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986896979) (lf 93468420816916) (lf 7986896979) (lf 7986896979))) (node (node (lf 7453250302387237781643) (lf 3195253) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512784544503578646) (lf 9298140883638609985564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972287513) (lf 1099000917779185732) (lf 48933972287513) (lf 48933972287513)) (node (lf 16712130777) (lf 1098976173398310948) (lf 16712130777) (lf 16712130777))) (node (node (lf 5704458261) (lf 963870386754863158) (lf 5704458261) (lf 5704458261)) (node (lf 2105537) (lf 16643981396) (lf 2105537) (lf 2105537)) (node (lf 1843297) (lf 103358119837704) (lf 1843297) (lf 1843297)) (node (lf 2056431) (lf 15838576678) (lf 2056431) (lf 2056431))) (node (node (lf 720662262378037388) (lf 927820693713305616) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 58829979639883) (lf 927851480038883400) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860028488) (lf 9395535884) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3375389) (lf 111063291478076) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 1062968266563846232) (lf 7158066364012550996100)) (node (lf 11142328850567594819598) (lf 102265050841116) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672078421) (lf 14966489108) (lf 64327672078421) (lf 64327672078421)) (node (lf 2007157) (lf 7305793440084505690132) (lf 2007157) (lf 2007157))) (node (node (lf 112710479126669) (lf 3441021) (lf 112710479126669) (lf 112710479126669)) (node (lf 103916399648939) (lf 117659958689846) (lf 103916399648939) (lf 103916399648939)) (node (lf 136354476007624) (lf 14497079384) (lf 136354476007624) (lf 136354476007624)) (node (lf 16980599003) (lf 13288128548) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 1008919572671742019) (lf 12282159251) (lf 12282159251)) (node (lf 112713432342661) (lf 864786791604420654) (lf 112713432342661) (lf 112713432342661)) (node (lf 942115) (lf 97863514603528) (lf 942115) (lf 942115)) (node (lf 8658034753) (lf 9002902914162754109482) (lf 8658034753) (lf 8658034753))) (node (node (lf 778255) (lf 11677319192) (lf 778255) (lf 778255)) (node (lf 8634058124478159274122) (lf 1008918473160163404) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234301610) (lf 801717705660317708) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162407) (lf 108864805060676) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (node (lf 3959873587) (lf 7527136358968959959068) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 1564710) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 129752305074196) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 131952334995480) (lf 13892706443) (lf 13892706443)) (node (lf 4094124061) (lf 119859653066816) (lf 4094124061) (lf 4094124061)) (node (lf 53332555817037) (lf 115461539463250) (lf 53332555817037) (lf 53332555817037)) (node (lf 68726792364093) (lf 129749620588580) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107144219) (lf 819734300642705424) (lf 6107144219) (lf 6107144219)) (node (lf 127007486189767) (lf 900822185693216826) (lf 127007486189767) (lf 127007486189767)) (node (lf 7852597349) (lf 13288128520) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 882803390479368242) (lf 3187075) (lf 3187075))) (node (node (lf 1318945) (lf 100061195714584) (lf 1318945) (lf 1318945)) (node (lf 129756131049668) (lf 8855419053356566134862) (lf 129756131049668) (lf 129756131049668)) (node (lf 139104396091597) (lf 134149814779916) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424565) (lf 972885278631592004) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205143287027277828) (lf 3342697) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 3422855189) (lf 8043699236229295472668) (lf 3422855189) (lf 3422855189)) (node (lf 9076798001593970114710) (lf 1062954527366152242) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 9003074038853966594068) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570256915) (lf 13423108168) (lf 5570256915) (lf 5570256915)) (node (lf 516155) (lf 117661435084876) (lf 516155) (lf 516155)) (node (lf 51132995575837) (lf 1098955282677071880) (lf 51132995575837) (lf 51132995575837)) (node (lf 1139548161054703804) (lf 1062952873400696870) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 33537050976269) (lf 112159850332176) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933166964745) (lf 1080969471202066496) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 129749620686856) (lf 7047274535) (lf 7047274535)) (node (lf 3195149) (lf 1062947375842820146) (lf 3195149) (lf 3195149))) (node (node (lf 15101075617) (lf 1135012667535654936) (lf 15101075617) (lf 15101075617)) (node (lf 999912930287337614) (lf 9298167937122211463254) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943791) (lf 909808493555646484) (lf 16040943791) (lf 16040943791)) (node (lf 3506497) (lf 115462277578826) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 15838576744) (lf 1204357)) (node (lf 102816082649227) (lf 1080981565829988376) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 846753702135431180) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 7231925398996240449556) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559941) (lf 3375481) (lf 15944059559941) (lf 15944059559941)) (node (lf 1581239) (lf 100067235512366) (lf 1581239) (lf 1581239)) (node (lf 66526963769369) (lf 108858027245638) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249018073) (lf 972880879511109668) (lf 17249018073) (lf 17249018073))) (node (node (lf 85771907383428) (lf 1135009371618508858) (lf 85771907383428) (lf 85771907383428)) (node (lf 680003) (lf 131955757547606) (lf 680003) (lf 680003)) (node (lf 106390194929471084095537184) (lf 118753161674760) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023647) (lf 1098997064119549990) (lf 2023647) (lf 2023647))) (node (node (lf 846764701413179532) (lf 1008885487811330064) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 99740291179273090748661770) (lf 1080973869248577608) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742795) (lf 1062926485121433612) (lf 7315742795) (lf 7315742795)) (node (lf 3522845) (lf 12617220156) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3178841) (lf 1099008059235991644) (lf 2483101701)) (node (lf 131403384971407) (lf 113260167282716) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610133) (lf 1098983322371915796) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389599349) (lf 882786896999645204) (lf 8389599349) (lf 8389599349))) (node (node (lf 918820095555379338) (lf 3383707) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 102816351084699) (lf 105565599039546) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398212635) (lf 778332) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 13556596772) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 123156241842260) (lf 14429905047) (lf 14429905047)) (node (lf 918844288368394372) (lf 864791189650931766) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990885) (lf 891816085010481160) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 11409260586) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319055) (lf 13422362648) (lf 1319055) (lf 1319055)) (node (lf 42336231399437) (lf 8043744298613848326220) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 7969840193544191967244) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326247) (lf 115461874925636) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 63225878437907) (lf 8265006121918684200988) (lf 63225878437907) (lf 63225878437907)) (node (lf 119311441748167) (lf 11409285162) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 945837292588253204) (lf 8121147447) (lf 8121147447))) (node (node (lf 7600842263877932630150) (lf 10469531676) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8389140541) (lf 138551351017536) (lf 8389140541) (lf 8389140541)) (node (lf 68725718605909) (lf 1099000919121363032) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672121417788) (lf 1099008059235991588) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361555) (lf 963849490866044944) (lf 10537361555) (lf 10537361555)) (node (lf 127007083520135) (lf 7527172407557188288576) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693637) (lf 14496235528) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 9002902918560800620594) (lf 3293443) (lf 3293443))) (node (node (lf 6509830173) (lf 864793387331960856) (lf 6509830173) (lf 6509830173)) (node (lf 1062962225558880396) (lf 1117010363385823316) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1135039063399416012) (lf 972854492306014220) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3424567) (lf 1098986069003305028) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5033271307) (lf 3260781) (lf 5033271307) (lf 5033271307)) (node (lf 7852236837) (lf 7896134290838605381660) (lf 7852236837) (lf 7852236837)) (node (lf 66526426882133) (lf 12819333180) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440393817) (lf 311332) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12013707411) (lf 13690830915) (lf 12013707411) (lf 12013707411)) (node (lf 1564859) (lf 136353133035596) (lf 1564859) (lf 1564859)) (node (lf 105180088500219139439820828) (lf 801722100888010760) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1056863) (lf 945863679390810150) (lf 1056863) (lf 1056863))) (node (node (lf 85835946946058649289785356) (lf 123154966773776) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259970569) (lf 9150548936441364922432) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 6567707499954620760076) (lf 16577781959) (lf 16577781959)) (node (lf 3375377) (lf 7305793462074738245692) (lf 3375377) (lf 3375377))) (node (node (lf 319523) (lf 1008916274136809496) (lf 319523) (lf 319523)) (node (lf 50033618231379) (lf 9298167939321234718810) (lf 50033618231379) (lf 50033618231379)) (node (lf 8855513644349823500462) (lf 81370840072212) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3195205) (lf 129755928952906) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 8707836095766389784658) (lf 1204359)) (node (lf 1053944579064422562) (lf 1080987063388209176) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 48933972369429) (lf 14966423564) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662547) (lf 8707664924895688933396) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887797112474236461066) (lf 3506553) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16644571318) (lf 123156980039726) (lf 16644571318) (lf 16644571318)) (node (lf 123709622509769) (lf 13556768842) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389615707) (lf 13153894436) (lf 8389615707) (lf 8389615707))) (node (node (lf 10470203524) (lf 1116998271643877440) (lf 10470203524) (lf 10470203524)) (node (lf 1728707) (lf 136354072559706) (lf 1728707) (lf 1728707)) (node (lf 123709958062240) (lf 311304) (lf 123709958062240) (lf 123709958062240)) (node (lf 9445859000902036996286) (lf 6936777505910978658346) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778273) (lf 864776894657298456) (lf 778273) (lf 778273)) (node (lf 129206509478091) (lf 9150548940839411433544) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846266603) (lf 882782497342275596) (lf 16846266603) (lf 16846266603)) (node (lf 3490079) (lf 7969939299124273365052) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 4630618117) (lf 4630618117)) (node (lf 1974447) (lf 123155772080156) (lf 1974447) (lf 1974447)) (node (lf 64327135043605) (lf 1564708) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028083) (lf 108861583835156) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154255887) (lf 3539327) (lf 3154255887) (lf 3154255887)) (node (lf 9224227824150620029098) (lf 123157785346106) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407855819) (lf 852063) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 753700) (lf 2072701) (lf 2072701))) (node (node (lf 84628054144109948558278664) (lf 1080981569252753494) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1630279) (lf 8265060179407863906358) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 1098981670956531720) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 7231970451485188653106) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269903) (lf 14362001432) (lf 1269903) (lf 1269903)) (node (lf 59929625468997) (lf 9150566957436944203852) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788193594314408012) (lf 7969876222341210996748) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3309867) (lf 129755526299716) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13745036271623) (lf 3260771) (lf 13745036271623) (lf 13745036271623)) (node (lf 837769598262853778) (lf 900805693018800156) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311441649815) (lf 882810542271004722) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 972858890352525332) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971784716) (lf 1008895937198424092) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 139101174472891) (lf 117661166649416) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718605853) (lf 666609712007053320) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719085) (lf 882803388063301670) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550627475) (lf 85771570872336) (lf 12550627475) (lf 12550627475)) (node (lf 8486430125394151096454) (lf 9298059838636526469184) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 16375513096) (lf 6778560549) (lf 6778560549)) (node (lf 3482023) (lf 118759201898546) (lf 3482023) (lf 3482023))) (node (node (lf 4362346513) (lf 1135009369000722456) (lf 4362346513) (lf 4362346513)) (node (lf 12322920488879339946054) (lf 1117012562409111636) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584211023) (lf 1098955282677727244) (lf 7584211023) (lf 7584211023)) (node (lf 3440955) (lf 111063962566726) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10403029131) (lf 3375473) (lf 10403029131) (lf 10403029131)) (node (lf 1387172460931465236) (lf 981870486714220572) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 53332287348761) (lf 13153894463) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445950943320) (lf 11408850980) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013756563) (lf 14631067738) (lf 12013756563) (lf 12013756563)) (node (lf 1441187619047702560) (lf 123159127523406) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 794719) (lf 9932275720) (lf 794719) (lf 794719)) (node (lf 909407) (lf 13288128550) (lf 909407) (lf 909407))) (node (node (lf 86322065875085) (lf 819734302656217104) (lf 86322065875085) (lf 86322065875085)) (node (lf 118760746303684) (lf 9150566950839874437184) (lf 118760746303684) (lf 118760746303684)) (node (lf 66528037642341) (lf 81373255860236) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522833) (lf 7969876248729490063420) (lf 3522833) (lf 3522833))) (node (node (lf 1466531) (lf 963882476215304216) (lf 1466531) (lf 1466531)) (node (lf 102158438020456222141603906) (lf 12818087944) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1657395039200723052) (lf 801722100888158228) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342661) (lf 118761349382226) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155655) (lf 3293511) (lf 14496268376) (lf 155655)) (node (lf 10847144907794593103878) (lf 113255335444504) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 133605361377491) (lf 1564680) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 81370840088596) (lf 1990771) (lf 1990771))) (node (node (lf 11476885643) (lf 3539313) (lf 11476885643) (lf 11476885643)) (node (lf 65424633258023) (lf 8043744272225569259548) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526963769429) (lf 1004421477313478724) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872528070710125199448) (lf 972875381952888868) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 1946329107) (lf 16644595832) (lf 1946329107) (lf 1946329107)) (node (lf 1581245) (lf 14630469716) (lf 1581245) (lf 1581245)) (node (lf 1827035) (lf 1062930883167813640) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 14496235558) (lf 2105567) (lf 2105567))) (node (node (lf 103914654638221) (lf 900799095949033488) (lf 103914654638221) (lf 103914654638221)) (node (lf 14497161412) (lf 8043699260418551283784) (lf 14497161412) (lf 14497161412)) (node (lf 13282160193960349040712) (lf 765688905285795852) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473689) (lf 108864268189756) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1597579) (lf 3342675) (lf 9003074072938827055186) (lf 1597579)) (node (lf 25841409253391) (lf 1135043453861691416) (lf 25841409253391) (lf 25841409253391)) (node (lf 46734814781461) (lf 882810540257738772) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 846758099980615700) (lf 16846315699) (lf 16846315699))) (node (node (lf 112710479093899) (lf 3375485) (lf 112710479093899) (lf 112710479093899)) (node (lf 67623924949035) (lf 112162400469046) (lf 67623924949035) (lf 67623924949035)) (node (lf 136354476007638) (lf 1099000918181838922) (lf 136354476007638) (lf 136354476007638)) (node (lf 114248065300118170422165562) (lf 1062957271447273508) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 5838675991) (lf 112155823800355) (lf 5838675991) (lf 5838675991)) (node (lf 97926681115941660810297348) (lf 136355548954736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 882803388063301640) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 107763548586026) (lf 8658067521) (lf 8658067521))) (node (node (lf 188431) (lf 1008892084880637976) (lf 188431) (lf 188431)) (node (lf 8043708269824413548682) (lf 927853679062138956) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846250187) (lf 7231925394598193938444) (lf 16846250187) (lf 16846250187)) (node (lf 3260709) (lf 9002983988851651575868) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221601413) (lf 3342685) (lf 13221601413) (lf 13221601413)) (node (lf 1974417) (lf 819740899725983772) (lf 1974417) (lf 1974417)) (node (lf 1761367) (lf 12818645028) (lf 1761367) (lf 1761367)) (node (lf 136355885498596) (lf 118757188632596) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 11745239183) (lf 548888) (lf 11745239183) (lf 11745239183)) (node (lf 4362575931) (lf 112163071557696) (lf 4362575931) (lf 4362575931)) (node (lf 1126021967331868826) (lf 16375513183) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329366109) (lf 1098993765584617508) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 1117024659922944112) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 864793388674187322) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 107758314094600) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248821441) (lf 9002857882564526833714) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564815) (lf 16912449560) (lf 1564815) (lf 1564815)) (node (lf 112713566560397) (lf 1008919572671791182) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639757) (lf 9395994636) (lf 139104127639757) (lf 139104127639757)) (node (lf 3522863) (lf 8707809066472044118084) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9740205138888510980100) (lf 3228009) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4094058533) (lf 9298059818845317169180) (lf 4094058533) (lf 4094058533)) (node (lf 8191327264458147414166) (lf 1004418177570586674) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 1098959680724238356) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 12483584058) (lf 1204243) (lf 1204243)) (node (lf 1135012671898730652) (lf 138551887888456) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 53332555702301) (lf 9395339272) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445872513900345131196) (lf 12616957990) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1286173) (lf 100065222246416) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 963875879145603136) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 1062968266563715080) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 9002956961756329164850) (lf 3293449) (lf 3293449))) (node (node (lf 15100813469) (lf 981890277923356696) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717199) (lf 1135043453861691476) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 801722100888141844) (lf 16175194319) (lf 16175194319)) (node (lf 3408193) (lf 129755660517446) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 852060) (lf 77978150488493595035746308)) (node (lf 10994736881380318601250) (lf 136347495596056) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 981902380672499858) (lf 6980100104) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896947) (lf 7969759133148945661972) (lf 7986896947) (lf 7986896947))) (node (node (lf 1155085) (lf 3277173) (lf 1155085) (lf 1155085)) (node (lf 12282388631) (lf 9298167905236374257692) (lf 12282388631) (lf 12282388631)) (node (lf 66526426865689) (lf 909835982755938374) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303956283609) (lf 882808885621522468) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5704491029) (lf 864793393975787578) (lf 5704491029) (lf 5704491029)) (node (lf 565315) (lf 16912449620) (lf 565315) (lf 565315)) (node (lf 53332555800609) (lf 107756703219720) (lf 53332555800609) (lf 53332555800609)) (node (lf 2056415) (lf 16375513126) (lf 2056415) (lf 2056415))) (node (node (lf 846764701413228692) (lf 8043708236831480463376) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 50033081278475) (lf 963880277192114248) (lf 50033081278475) (lf 50033081278475)) (node (lf 1925227) (lf 972854491231846412) (lf 1925227) (lf 1925227)) (node (lf 3391773) (lf 909830484996472892) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3424599) (lf 1098997064119681112) (lf 1089541)) (node (lf 11745452175) (lf 105563585773596) (lf 11745452175) (lf 11745452175)) (node (lf 51133264076821) (lf 972882532805312532) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727597867123) (lf 107762072190996) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 112710479093893) (lf 3506557) (lf 112710479093893) (lf 112710479093893)) (node (lf 103916399648923) (lf 123157516910646) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 14496292952) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 972886377069330468) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 1135020366734786638) (lf 14429642899) (lf 14429642899)) (node (lf 125907571875973) (lf 981880382318870574) (lf 125907571875973) (lf 125907571875973)) (node (lf 106994141370981130044981282) (lf 1062947375842476040) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 111062083518506) (lf 8657969249) (lf 8657969249))) (node (node (lf 86441664369572614215221262) (lf 12214255640) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1679437) (lf 1080976068271833164) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 801717706465624076) (lf 1941613) (lf 1941613)) (node (lf 3211559) (lf 7969885260326791331908) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543577607) (lf 3440993) (lf 1543577607) (lf 1543577607)) (node (lf 3691405331) (lf 864776895999770652) (lf 3691405331) (lf 3691405331)) (node (lf 103366625961301253300994070) (lf 134155384815654) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8121147507) (lf 134150351650836) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745222791) (lf 136350381572120) (lf 11745222791) (lf 11745222791)) (node (lf 8389107771) (lf 123158187999296) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057755) (lf 122609640112210) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 134148203970596) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959644179) (lf 837748699420622864) (lf 3959644179) (lf 3959644179)) (node (lf 113812943986823) (lf 981886979388637242) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047258181) (lf 972886377069330440) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 8707746006181656166450) (lf 3195139) (lf 3195139))) (node (node (lf 2214830105) (lf 963870381587218456) (lf 2214830105) (lf 2214830105)) (node (lf 112713499443340) (lf 8855446074954330406990) (lf 112713499443340) (lf 112713499443340)) (node (lf 139104127590605) (lf 7969939272735994298380) (lf 139104127590605) (lf 139104127590605)) (node (lf 3506485) (lf 8707836088069808390212) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1138699) (lf 3178861) (lf 1138699) (lf 1138699)) (node (lf 7852154917) (lf 8265060165114212745244) (lf 7852154917) (lf 7852154917)) (node (lf 1777753) (lf 1062972119552196658) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 93461307244580) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 13423370312) (lf 5570453523) (lf 5570453523)) (node (lf 516151) (lf 119860458373196) (lf 516151) (lf 516151)) (node (lf 68725718556701) (lf 81366276538376) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609204256956) (lf 1098981670956531750) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 51129237020685) (lf 113259361976336) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259986953) (lf 1116998268757901376) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 134148204068872) (lf 7986798631) (lf 7986798631)) (node (lf 3244301) (lf 1062947375842918450) (lf 3244301) (lf 3244301))) (node (node (lf 1008911880453062800) (lf 918844280247222296) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1071978770998050958) (lf 9150666042126304673878) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911055) (lf 9932406804) (lf 16040911055) (lf 16040911055)) (node (lf 3522881) (lf 118760812511306) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 16375513192) (lf 1335429)) (node (lf 129205167055019) (lf 1117010363385823256) (lf 129205167055019) (lf 129205167055019)) (node (lf 51133264076883) (lf 1004410478438940684) (lf 51133264076883) (lf 51133264076883)) (node (lf 111830139851395719213236274) (lf 97866467393556) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 42333143965709) (lf 3408249) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711688375) (lf 105564793733166) (lf 16711688375) (lf 16711688375)) (node (lf 66526426767385) (lf 122608834805830) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153058410315284696) (lf 103360267517988) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10470203538) (lf 105564055699520) (lf 10470203538) (lf 10470203538)) (node (lf 1614019) (lf 136353804124246) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450695200) (lf 6979616776) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023615) (lf 129749620588582) (lf 2023615) (lf 2023615))) (node (node (lf 270363) (lf 8265123208911926280208) (lf 270363) (lf 270363)) (node (lf 99740291233316286277107722) (lf 1117002666804412488) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742763) (lf 1098955282677268492) (lf 7315742763) (lf 7315742763)) (node (lf 3359007) (lf 12617318460) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3211609) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260750) (lf 10469670940) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045637) (lf 105015977410596) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131093) (lf 882786897804951572) (lf 8121131093) (lf 8121131093))) (node (node (lf 918820095354028164) (lf 3441023) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 138001260109995) (lf 109963645616186) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608357357961290) (lf 1826908) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846250171) (lf 1062960569982205988) (lf 16846250171) (lf 16846250171))) (node (node (lf 963870385950048390) (lf 131952334995540) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8412634141899923931268) (lf 9298023804341949300790) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 12616957960) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 11409358890) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564833) (lf 13690830872) (lf 1564833) (lf 1564833)) (node (lf 59929625469003) (lf 9150548943038434689100) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824881924623630630988) (lf 9002857861673805905932) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3162411) (lf 118760409858116) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (node (lf 102816619585683) (lf 8855301932278463594524) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415315) (lf 14966669354) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986896983) (lf 8707809040083765051412) (lf 7986896983) (lf 7986896983))) (node (node (lf 1187857) (lf 837759151358033948) (lf 1187857) (lf 1187857)) (node (lf 68723839311901) (lf 112163608428616) (lf 68723839311901) (lf 68723839311901)) (node (lf 51133398294557) (lf 12818645084) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245805) (lf 11408850982) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361547) (lf 981863889643962384) (lf 10537361547) (lf 10537361547)) (node (lf 127008023109831) (lf 900825484228100160) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693605) (lf 753672) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 111062620389426) (lf 3318163) (lf 3318163))) (node (node (lf 2214797329) (lf 102260219002904) (lf 2214797329) (lf 2214797329)) (node (lf 129756131000460) (lf 1135024762163740756) (lf 129756131000460) (lf 129756131000460)) (node (lf 1135037413930598604) (lf 8707836057283482812428) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3522871) (lf 1062957271447568452) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2885902347) (lf 3309933) (lf 2885902347) (lf 2885902347)) (node (lf 7852236821) (lf 8043708243428550230044) (lf 7852236821) (lf 7852236821)) (node (lf 48934106603545) (lf 12617244732) (lf 48934106603545) (lf 48934106603545)) (node (lf 66528440295513) (lf 129749620146212) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161191059) (lf 13825761358) (lf 14161191059) (lf 14161191059)) (node (lf 1564855) (lf 138552156323916) (lf 1564855) (lf 1564855)) (node (lf 105181121531399715726917660) (lf 846758097832804360) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1007735) (lf 972885277557686310) (lf 1007735) (lf 1007735))) (node (node (lf 85837127537679366701088780) (lf 131951059927056) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57730333745161) (lf 9298122889031309770816) (lf 57730333745161) (lf 57730333745161)) (node (lf 135255904018630) (lf 6936642381429482881036) (lf 135255904018630) (lf 135255904018630)) (node (lf 3440913) (lf 7453367414664683094076) (lf 3440913) (lf 3440913))) (node (node (lf 352291) (lf 1080973869248479256) (lf 352291) (lf 352291)) (node (lf 63228026216531) (lf 9150666044325327929434) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974385) (lf 1062930883167944724) (lf 1974385) (lf 1974385)) (node (lf 3227973) (lf 134153975529546) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3539279) (lf 9002984000946279481426) (lf 1335431)) (node (lf 1053937981793255562) (lf 1117015860944044056) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132995625029) (lf 1004418175020449804) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662515) (lf 9002812830075578630164) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887797112474035109892) (lf 3539321) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1531963) (lf 131953073193006) (lf 1531963) (lf 1531963)) (node (lf 136904298930391) (lf 14966931530) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389615675) (lf 945863679390810148) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 1135012670153392192) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 138553095848026) (lf 1613893) (lf 1613893)) (node (lf 140752589668512) (lf 882798990016725000) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105473) (lf 97867943788586) (lf 2105473) (lf 2105473))) (node (node (lf 221207) (lf 900805692213133336) (lf 221207) (lf 221207)) (node (lf 113813212455051) (lf 8265123239698251857992) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906726091) (lf 9395552268) (lf 15906726091) (lf 15906726091)) (node (lf 3522847) (lf 9002956967253887303740) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 2483200005) (lf 2483200005)) (node (lf 12953444497) (lf 131951865233436) (lf 12953444497) (lf 12953444497)) (node (lf 102762974726248130400632900) (lf 778276) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104933028069) (lf 7969885233938512265236) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301739535) (lf 1335363) (lf 5301739535) (lf 5301739535)) (node (lf 9224227824150620029082) (lf 131953878499386) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855771) (lf 1826920) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084845) (lf 852004) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10330573015638421454868) (lf 1008926174237950042) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 47834058006599) (lf 981884780365381686) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 891820483057057800) (lf 1990891) (lf 1990891)) (node (lf 17249018081) (lf 103366038880306) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564827) (lf 14630469656) (lf 1564827) (lf 1564827)) (node (lf 51132458639373) (lf 9150593979034708475980) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788191944845590604) (lf 882782499758440460) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3326251) (lf 134153572876356) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13745036271621) (lf 3309923) (lf 13745036271621) (lf 13745036271621)) (node (lf 1089973376620322978) (lf 8043681221830785957916) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804250415255) (lf 891810589130145842) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130803) (lf 8707836061681529323540) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224996691971784712) (lf 1116982328255512604) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 139100906021021) (lf 119860189937736) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332555767885) (lf 76968229961736) (lf 53332555767885) (lf 53332555767885)) (node (lf 141304224719037) (lf 11945787430) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698111123) (lf 7084252365015470014480) (lf 14698111123) (lf 14698111123)) (node (lf 8486466154191170060422) (lf 918839882737614912) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 972892974139195400) (lf 16443613413) (lf 16443613413)) (node (lf 3383707) (lf 11946131506) (lf 3383707) (lf 3383707))) (node (node (lf 6509830161) (lf 900825483422728216) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339945998) (lf 1135026961187029076) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584210991) (lf 1062926485121990668) (lf 7584210991) (lf 7584210991)) (node (lf 3506491) (lf 115462009143366) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11476770955) (lf 3408241) (lf 11476770955) (lf 11476770955)) (node (lf 1387172460260261908) (lf 1008892084881096732) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 66526426882121) (lf 13154902084) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872528070710259515496) (lf 1098971775351734308) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14161240211) (lf 15033720928) (lf 14161240211) (lf 14161240211)) (node (lf 1441222253865320508) (lf 131955220676686) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 778331) (lf 945837291111350280) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 1098987168514752550) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914386186389) (lf 837748701165731856) (lf 103914386186389) (lf 103914386186389)) (node (lf 118760746303684) (lf 9298167925027583557696) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129454227529) (lf 7969660049559096819724) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293461) (lf 882808887232200764) (lf 3293461) (lf 3293461))) (node (node (lf 1315106069256880132) (lf 981896874993221656) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 102157552558725185994768402) (lf 122606955347976) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657395039200723048) (lf 882786895388786708) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3162439) (lf 14093615186) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p31351 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x141c26450458636411228ec5050a39146e282851a8a3f141428f512b863a44aa88bc1fb222d422e284908aa17307f485c515f8092419a8aec13f1c17213c3c2c89b0f0920ce42a88328fab226c3ea4e039c06382a8adc22f0106087a8acc1630239455e06780cb00590c9e1878326a2ab13f43998514a2a7178c3025151a2a2106c21a84311c6145468a88429084a38ca8a8ce51087a3f0277ac6ad0dd1104618e84109c074544701843d1de9454621484251bfd453e0e982c9029605e28a6c4291f85452e21e84291f8945263958501228e0fd441c883b116a22ac425882d220a066422847958fe21e5289ac1e12269451e0a986a507ea12e28a2c6af0579146627e8518a287123c24384751425178e2f285e30a8d450642788999136226289fc4fd03aa138c28a4b7b96da2dcc1fa8b7aa27b38ec7e8841d1f9144ee7338fd5084e408a89cc7030e161b92208c629082144ce8998a409e231424335835108d5382e7058f11084e3bea89bce2b1f3e109c7c244118202104289ac4fd0e6614548628302a2672b4c1648ac0a263011484242bf85ea0afa3dfc7e30f7d44be07b8412a25b142428284a6a257141c284840ca2530c7407b8410a24f1abc15f50bd8e6e42f2892c31d0821448e034907990d61d9e42487668f8341e43e05121817a08b2307c56f0c1e0a1c88fc52f04121d6c430511d83c60b7c88c42c185ea0b0288dc2f50d5e0b0288cc1590321445e2d5808b044144562a78588a22717c42f685469fd707dc03982129f5f3fac7e6836f1f5d3fae1ba83691fd5444624b8b9aa21f120c23e8481174144361ba854f064d41b6189859920da4422885c03d1ad544260fb8079042535ae2aa83288ff721243fd477f90921dfa6b0c7fd0f031f8c3c04d479ac235ac2128d46a20f043c0bc5105890e1452881c7470a3d1eee39d86ea8ef3077c39784fd0bbe0bc405e829f1096214445a88830f2e1f0445987791102440411680dd01be17f42ff820b0ada014403980310b2e152c10987bd0f762124449875510b61ec4007852f041204a432c81af0dfe051c34c82c0a203177c17880bd045521fe45488ab10fd0c063938300a1ff13f43978516a1fb41c43d050fba1b21cd438e50f98632142c28483608a431d1c29050f795e216d459245218a0a07b429050f581920392879d0f31f7a156480c50f38aa615547df50f182021052146c2ef051943be3b187f4a1870bac86150ed806e0c92875c31900ae034c1b050e981020e9a873c15b02ae0e9a872c5090bb200b40aa81caa1c71f94870c8b50f81437e0db81c701c9437627e851702ee436e426878f91561e3a86cc6ab0d52151a86bc4d115dd02e62d185f4816b02d400980b8a1ab02041d450d1a1aa3ef48688fb0a1ab43541da83b31b9543567fa83c11b85434e35686eaa1a30eec1d98db887df142c06983eea19f02041d550cd9a82356c1e08ce6a197432c7de83bf1b95432e1de83c31b7143266e3901107823ee2863c4fd03c2430c28b90c58fda214e42a8852a187078418250c18d4a054c15450bf85ea1adc85ec5e30e3942ee28382f50d721c7285cc629020209820cac6190a8e19843234193832606c40ca509d8a5e42742df50b78ae201541a450b583fe42ce03390b18f461d8e4518762a15f03d40228189022542b6357871ca1571cdc37250a983fe16f4853c8730f49429641588b50f05428e36383c30b7d42863a687f2a13f14bc84ec86f1142216284dc5950b7542662cb85baa12f0c942df90958fee21ce44988728eaf1fec3ab90938f5207fa406c80d11421fca848c16f013d423e40688a10f41423631386b904c5422e337813508d1422634290878f12215444e411d8d5a131a08bc11d002a045a842c07f016141fe28285208b830c6c83f45bd8b8214942de5083a0d2044a840c595076e16fa83fc5ab01160ea283ec5270b0d41d6089802320d2038c058506981e603c40e547ad8b121bbe83a87ac87df17cc1f74335862e0cd2376c6ed0e021bba824c1fd20911ed628583ee8eb71d6c3da48079092201a3dbd0690f6d41ee37f85ff116641e645a887c8fff2284406433b862e0cea3a6c74d0ffd41de3ff90759142218a839c3cb1d81419e18b9066a0e322843db506f9002203a445c59720dd2096431888b20e11d4e3a9882490cb15ac1a347518ea22192838c5890a5218ea400c75110010ce618b8338a0df21bc2df506d872a205640a87bca0d72034834c8a110dd1ebe45187aea0cf158c19d506580623632831c0f5023520563ab88148f731ebc45187b8a0c30c1c171505f8e521a0282ec8a10f59416e44987baa0b315b42c4505781ee046a82ac85120a7220c3bc45d9825e04cc01645d58bb214cc2ea5051826204b4016475f8d5a056c263475d817a037a181c2eb060512ee2ef872f09fe02f40ef8517109621443af875d10721de444084bb01ba0eec2fe464b81ea0982322c64b0a6a1912827c489090e11c450b504d959a132c567504b877a355a824c0f50c3e0982823c1b303760642822c15702b60eaa821c1b5037a06426a7c36706ea0dc46a741ff83e607fa820cda51b1609bc6db5037808e40da81fc045023540f620c842b1ca540ee81d903d006200d46b8503da07633bc01d8cdca07700cc01c803f19bd40e681c8dd7077e40a281cc3c1077a374a81bc3c70675) (ReplayFast.packedGroup 6 0x39290ccfa71c4a10f47be52178f0a1fa418252158b561ed2909c5330a7e191a908c2470ba9483e386860482ef042c0bb520d90762132905c1e7239548263c987eca40f02fc06e52058bba02fc86352039056212c28c50e581524392900c7c10bf947fe0aa8157005947f60928142a3f70f841b585fea3f3056c0c851f79dea063c8fac61d225147ce829879aa3e321f42fe51ef82b2446a8f6c5191c1605128f5c5630c8d12ee0a986a5097547a6381870b0dd5479e3b98878a3cb1ce435786eaa3c7199c38e51e18716477e2f083de8c47188c38e51dd8bc208aa8edc1e5223147662c491d78ea21e8a8eac7ed10a614628e9c03d013d474616b8300a39f1c4c11b51a385ae468a8e6c70d0581472e3a1851ea393168410e51c78ac60ce28e2c72706061b548e1c88f0fcd47064178452a37f1ce48c851bd80c6037a8ddc09f0b121db63a8876ca3171ab40ad918aa373078c05690f4a36f07848bd5171a2e217f28dac1df00c6124c28c8e0b028546ce3a88870a3630e241ef51af808e0cd28d6c739230d46ae3c28776a353415428c51a7a1c21dd28d2c0c107c1468e0e984e922f546860a48178a33f19740958452a33b17748bc519b817e0f841b785fea33302f48cbc30323020372458d1730bf91e563c2813e8f1b20e43c647918f2a22c20bdc17b0f2203728cac5610665464e0938142a323079c28f518f82b613228c6c1bd01c9462e1cd84c8a313429c2df518783d6147a41fc1650d7213223c5c13d0f1620fa8c2c1d323071cc418151818ef61fb28bfc7330605436e86d817aa2fb214c3e2517b8e660c0c8628516a2f302fc1ef5177910217fa8bac6ad099145ce3f78886a2e345a428c516f8f121fb28b6c3f5097145ae28b916990a6221285ed0bd01bd459e40c8774a29317841164791a0a61e428a3c7530ff144f634e84b8a243223c426510da2c2442e82a80dea20b02b40c6479d8ff61e72881c7bf0f3d43b63ac884aa1bb0d841c050cb8106022c3da50c98eaa1e72430c1af10c1431e06e85fd217b1df444350b58bce1812851c34b08d5425e05f80dea0eb040431482628ef30bd43bc506d808a41d26b5c30f212d12ee26684ba917b194c8a4460f83ea183a45dc1d521b922e601a90b4904b153441248b7a2a244f245ac72b220922ce2a990a291570bac86348a9a1964322452c4ff228d228e1e0910a914300dc886489b8d5642f2449c07920d9220e178912090cb1414881430185d60c0242ac30f1ad5212618790ec907b0c44432430585d60c12115c2f10455083e0fb820e842707dc109421183ee08421ccc31307311fc60ee875c8a2f13f428b434386220d0a1a4c311069108260fa8208840b07d4102420783ea081a101c1f5040508b6178822c872b0c4c1ca428b85de0a2a17fc2eb05fd0bf617582fc864b0c3c1924323861e0c8a194c30f0651100618a8400868b0c441a2434786220d1a1fec31507f9101618a840487ff0c541ff43df8a060f7a25bc4ff096d1e663f887988fdf1fc43f747e18fe21f823ebc7f10fad1f1e3f887c68f171fc43c5477d8fe21df20d7c855035d1e4e42a8792903b215440e480b90aa20f23bdc8550ef51f8e42a880a8f1321543c4400f8fc6003a3d5c7e30f551dce3f187728ed31f8c3b4475590921d523b8c8490ee1220644188809037220c40d47c391061f0a414c89b10511f3644d87cc905f226c417488f915622a241dc8ab10751f6e45587da8f9722ac3e5485d916a21723acc8b50eb120e645a8838905722d44154819916a20623ecc8b50fb11f4645a87d090f721ec447484590f62112353c8930d4d210e44988429023224c408476f91261dba41bc8a3106d216645088588e9722843a548219142208237fc8b90dfd222645e86fe90c322ec37f485f916e1bfa42ec8b30dfd1a9e45286a68c2f222430b452f90ba14ba42dc85b0a5d216642c852e8f3f2184297479d90be14ba0d7c79d035d1e6e3cd81ae8f331e7c0d747978f3206ba3acc797035d003e3ac800e8eab1d54007474f8e9e003a3a5c74b001d45961eb83aaa2c7012419d42a985da0aa2155c2ed055512e627f84b888a31404228444f8a02113a229c50108a50f7628183dc87c3140c1f0439386260e4a1cbc313072d0e46189839088070c54201451589fa1452288c4fd0a21144e27e8512a07b10cc81e515b83f6456a8acc50722b145560f09154a28b0bd48a2411d8a0e0472893c2f5224d4476056911ca25f0c74897516183be43fa861c733218544262cc9108a1cf0c6c87350e9863643a2878c62921e1433e18d90cea11b07f484650c185da430286ac31b21a942de18890b6846f0be411b421b83f6086a10fc1fb043d08760fd821ca06f0c6c81b4337862e0cda261c50709850cce18b8332875b0c6c1d643a786360e9a1d2c31b0749192e0fe864a87db142c1f643eb8a160faa1f8c50b07e10a4e17b8292881b0c7420642c385ea0b0a15ec2f505790aee17a82ba844307ec110425d83fa0972130c1fd04c1105618e8414881f0c74207435f86320d7a236c50908d911ae284846a88d31424234426583fa099212fc1fd04bd098e0fe8262844707ec111436186320d821aec31906b90d6618c835886b70c641ad43a986360ea21d5c31b0755104e18e841288cb142423244678a12119a263c507098d131628384c48993)) (q (ReplayFast.packedGroup 6 0x3622796c6af0dcd36562b692429b0f09e413b826104c636546c58283055a36146c381f50ada01442cb911e9b1309c413c8d889dff3bfc6e64f038ad60dbc2c44eff9dfe40623d7c7af0e9d3bfe6ae85350a6615242988ec301d600bc009801103e607fc3d087a90ffe20843b3826d04e63cb4002805100a63bfc1ae835f07b2111c20083ff0a5612bc1d58f0307760e52796c82120ba1d3401780150026004418a874b00e601d47aa826104c60a0c7ac836f1e5a0d7c223840107fe14a4257820907563c0a796cf2d055a3e2a7accb830126019a7aac01300223d641d583a9095e0f641ff844706be3d5441ec36f10794c7e725901704f23afa87ec59703fe43f47f552a784f2345a93ac3c106493366337927499a70e1c1ac4c9b85be4922636c03b006a338a62ec045263e046a61ac7af0f4530be44f8680984f0bd417992a6984730f46148c2318ba09b46134c23984630f46148c2f182230a41368c1298671d643f24c2f986631b46188437085630d495e8c2e98db0bdc1798439086610f466c92bb19a530ce6318c3304de09b461a4c338aba010c6198c6d18620ec49a44c6da69609b417a82f3254e31b2619cc9b268e4d04619826d18d94d063719340a68f1574021934b269a1ea43fd8329077a30c2077c0ef268d4d362ae804303fd4d2e136855d008631ac1de93498eae0ca29a3c6150805308e6118c74a68b157c3244c23987a30a46115343827601a29a0c55f07924cfe2cf85d6984709cc1338c22a67b1a4c322489f8fde227a99dc29d0ce6162299cc87b10e94cde3968681266b227c999c7ef06094cc63968304a65f0b5c561532d8a664bca995c4b108054ca63ad87fc985330a461e5327a0ba081a992c015004602ca991c01b01654c8600a931f804602da98ec2f505ee4b1298dc2f505ee48ba97bc53525ed30a617a82f7245e30a417a82f704f2097c30f8cc4a5b70f2496d53198b2e22ca98bc4b1072d429e85385baa62b16ec989d2e710f14c4603390790b0d4c3e2ab930d806a07fa958c71b0e124ac2985c56b0b0d4c2604f91e721011ef63de877125814c1e30e912497fb010c01b8bfca60b16648819108a60714e42eb53018faa1e5a418c3752229206e40d8830a5ff1d442c252fd8a6214e42e952fb824e49bc843d087027d1f0695187c111054be62cf90d4a5ef14fc2eb52f580a601a2979c53f0c854bc601e8325243e4b02977c011003a0462976c6e30c914bae2d88858a5d301cc04d52e78f5607fa111c5ab0116088a972d1d70b0d4b8e2cb8858a5c3005419d50b1a16207fa96fc503018206ba96ec8010e9d4b6e2cf90cea5b3158419d52d780ea1ea43b8809e868715ac1a152d580f216641cb52d385a22ad2968c3cb06754b3e30e8640a59b011c19d52cb90e616e219bc3cb066d4b2617a82f9256d4b1e17a82f923914b1630f825ea587479c04f52c180e6027a95fc5971fd54af617b82f325771a4c14e52b985ea0bcc17252b780fe086a95ac67305394ace1b7856b00a60d22958c605255f0be41798248a55b115489452ab8c2a03bc20052a981ee0462953c6e305c94a9630e912ea547177c2fe527d890649f2950c73103ba465a94fc53b06ba4a76204846c8c47189c31151df8182477a91bc1df017e48dc28c529b815a078c0c852998ca6049c0ed813f0f0620ac2299297867a0e0294ac1650d72131a890c725224147b60ed806323d94a4e06180c500594a4639f9284a51f1ce428f5181a3020c12946c14b0d3e0aa2945c1ed10c94a263368292a50f1c942678516a50b079c83f528383d641fa940c7ef2185481e0ef9206a4ff077c28c527d824e194c228527b8f561e7a888c55d064d443e2ee85fca1ef43dc59050db83aa053426890db0a29284e241848f17a527d68878a1f13ea11fc509510fa21e44445f5527396462b8424b89c0a4d349a4507848513f149c693892729aff05c40b98d7ea4f3194c937889d10a620cc28c927783321142938c49324e149d609a846ca4e749cc5ce849513e549ce23d847d13f149c62488479142d49be3298680955b04940938aac81ff05540c540fb81fe03ec0e5526d8b6a2caa81cd0391f9549ae2498489172d49a6248848713e1499e27284e709be2a12932c1d924c70b54180526185ea05640e5525f82b20b0292ec1e3015a031407243a182b60e84264525b80c647f28e0c12b0cba47043f45215843e17ac90a52598be6034c1f8522b825648aa92bc0a7073e0f3a92ac18520d1494e0248118a4a301fc927c5a1043d47be16f91eea2ff07848bf524d82b2449a925c61f0c8d49260f39118a20f053426b9106a3e321748f85247a0aa0372902c72f03be48128f9d1f301b904e60ef84fd01be1dd4829875910a204e428c50ed89fa11f409390ed0a3148e691c815f04b949162af8642a4870144104524180c6050a91cd0b92472097a91fc5a9044148f6131908d0c52131a91dc70b0cd219bc89484c6a473189c263523787be206c4285235849a4302919c24d055148c644285fca45f03d412e522d826a11aa890c51522421b4a915c65d05190e8e1d18163099147ee2ee87750ef6206444291faa4530e6c3808705244f13240de87b4a19301442b690c8a44b01140585223837a1322910c14f0551487e3b987fca343084c02887550f79041e08391a0a43b1d443fa521ba086) (ReplayFast.packedGroup 6 0x1e1405f884f1992324c5fc8c0b0f2e14641a0803101da1b144124715a6a21c1c38a85070d2e249c65584b1082e2f72493c50719aa332c21089268ee732dc1fb8c9f26a24d2c28285090a0e1dcc66a8cd1082e319a3b9ccbf0cf6332c210937c813332dc1fb8cbf26a2320c187854f007a0efc04c87731942329c20f860906521fcc4ff885903e630e24ffc56d18951dce65f854f07f20efc01e841f1eaa20341944099a6a2026465543f9a6a232aa04ccc9f07ee33242958cb707f2320c20f83bf007a32fc2a783290fe62084258840307fa039c3ff80750726325c2cc87f50ea21fe4422887b0ffa1dcc2c7852708de023c4ff863b0d9620c46018c0517fe02641568013044127fe339846f0a0a142425583cf0a0a141c5dd929913fd026631d86c50226059c04c84f50b0702fc0ef8567a352037a1fcccb707ee32fc38387150d2e0fe463d8c8d190e19ec216856709624d4464245678a0e2f721fcc71507ee1c1c34b8cb7197e159c1fc867b19610fe601e854f18924db43fa8751188a0fe22b3ccbf0ace15b46274567997e33541b8803d0a9e31249b687f30ffe329c2b387f50ea21d3418787150e0e1a5c284850707f231a42c1853b18de0c748788c7103f2216462785050a0e42dc1a3847b09060e3450c4c6f8a12142c6698c9898d3335428285090a0e3344633c4b117b211ec5e84c49886e10ac66a4c45807a153c28285070a5215b4627843726da2f745f187f9099e4dda1fcc3f9194e335421593510a0e3344493c4b117b9160e284850726a9159e28485070a56181c7aa935519a10fe601e854f0e1e1c1c2828507086e4db43fc887b07f22f745f184cf09a218ec5f38a830c0e182c30486e905be4e5463343f9886e153c2848507063a43c407b84150c0e14fc29a863b0d7a1b1c2b3826f18de0fe463445678a9e312462283f986e24d4c2c143f7811e30b49cc8ca31cee32241e783b5007a32fc2a7912b199e01d418985090a0e142c9ce8ba917562e9c493832907ee0fe41c687f30e96216402683410acd4e761da912b199e14242838aef07ea2bb273bcca322561c3c9ce939f1956107c73b539f877244ac2838c8509622bba9cec08f079d45a62d085d0994b45a42fe4ca3a256023c6508ca318f60efc20f939f194a0f3c28281b90382141c5d58bad099e13445d9939d14d14e7e8958ca1194631ec20f83bf011e16bc9cdc3d515d54e669cc8c9f196e44ac9cd8caaa73b1b8c0c8539ba6fa105c658537d896214142838bd90a122f44658847d26f94e66047915f07a6327c65b912b273212c46555399811e06e40e0850727324e6c0c88a3aa733141c58385050a0e4e629cdc6e326794e662718b18a1f300ec0ff4c97896203ba2b3c56721f2325a9cbc61f272b03d4131434780aa15c41a352d1808e158496853938a6a0cea9c8d1410d09284e24a8a12a71f059c08b53038a624c0a9c6c3cb22bd4e2e2b09162a7130ed41945387860e0b9a542c5050a0e2a145ef84d117c94e16283850b2707022c2d583aca703187c131537f803602c29bec5050a0e28642388a0aa6f7141c28583a7074a004c9bcc53306754dde43d863aa6eb0ab417249a58a0a141c4d2537380360eb29b8c2ad05c54d260219348a6df0a4c14e536d877e0ca29b5c0f50231465e0ef80bf232d26965058a0d09a226929b4c61f0c91477606091dca6cf0ee40b78a6aa6cb14cc8b14d619ac204429b1c49b106e1fd29b0c7310bba07749afd17706094d76397916126b745a42ff53598e620bfa8bbd1770fd54d5e858806ca6ab03dc20a53538bee17429a8c5090a0e4d42895c61d22554d4607b840ea69f0c74878534b8ce644b29a3c30705394d06283850b262f167c1d241438ca6049c39683050fd21e1441788990286114c1b78684a60b133c53e518d8d720594160511f89fa138431988b52207450434050ad8e6e42b2854d21d0b0d424e0d8918c9f171cfc8c34f5980aa081a7aac07507724c5a3edc7db055133d667a826f04e233ba67accf504f2342a77fc53f04413ade3b890929a3309e468c4eb38d8e42a2755c0490a93152467e4e918e26181273dc30705c939de1f984c309620ee45d54e7389622eaa737c5a10bad36262d085d29b0f15440ff4cf78b3e0ea23adc9fb092a2eb22a4c75b1ab90e2e2d583aa8663475c0ff432f808e01242b1856106620cbc1c58549085233c621190128f7f01d41dd809a81db0c5407680710e95152672784211c910e2e01780150026004498f838b0f7e15246be483d9ae615ee2b68051040d152672685330a9214c46f78e4f03fe1e9443987a103e60c54304883d1c8616541dd88590b7615ec5c1492385be098a41ec60903fe1e84410874d07560ea425783d908060ff4003844706be20f471e482784de385a3dfc3151a0e33bc6848cdd0c1207cc29a854904de09d467a8cf704c60a7c1568cf119e615b42cb9103257d0e2e00a801300223bfc1c5875b84f2344a1c5c5350a92361c1c582790b6309c474244018ad60dbc0298346871714c42a482790c1203ac29a8533062a09dc13082630eb62024413886d0802100c22384af06be0eac3df856b06de014c1a3858712462e0c1c5879f0b623ada3dfc29f1d223acc75582ad077639cc73d89270ada4c123adc2830f7e1d6c6ca829f1cee4afc73882ad1cdd361e30483151b0e))) (q (q (ReplayFast.packedGroup 6 0x4dde9bb8ebea8631274916542f825e104a71fce331c7e0d9c72e537d8046055c9be5355a6aa3efa9bbd3771d3922ee0cf88ba8ec704949d5474f8ec61d3aa16c4c90986057c892542ba2de4bb2a14c65308a5509e4478896a84b1cbc28c5423824a04faa10c72f0a213ebe7b88df49a9f3ebc6a7541f9a263a741ba8ebea83b010c194541ba0d204daa0ccb0f09ca2baa24ac489092a2c329abc03526ad505e1a585f4a82b03f40e546bf8d7e2172a09c16502ba104a993d3270f411f8e3f188849fcf356c80a836f1fcd50463868705281f0b7c375475780861d5a965d2cb0f493d662b88f58a81b38141368ee0a81739741368f68a81303f4935540798de15eaa02d02d1baa0f047e6540381f6104a3abc75711c1500601d8eb725d1027601d8eb70139423e683826d1a5d33d667a8d0904da34c20a2d08f072d05060a2819902814ffe0cf8178a7cf01f49f353918e564e429fec1650585422632a908924b54fee02893c6a7f315b42bd86ef8dde161a9fbccf51a354fd6251829c97c32db49f18be09acb18d49374d4f9aca353c6a2526b855e098a934d26b24d14fce0ed84950caa04943958519109e1e143ea8899275604fc1388680a7e304344c053ef8e4218d434053ed8caa049443053eb8d2615929f4c72b03b6125428c537f80224dfa9f3c18101614f3602293cc840f1ee410348078f66201c85b53e587760f7a9f1c1e127a54f8603e8181016d4f7e0198d0ea7bb457428c53db8b6a2b529ecc33f08a54f5e086813ea7ab04fc0cf8174a7a71ccc8ea917ea7a341e403353cf961e18d458653cd8312044c9e5c0230161105607d8414a72312449c88518a793043451b40a18d2612b204ec0a1000602729e3c03700ce43be8778848a78b450428c4ac3a78a0b541638ac2a78b2ad41678ad4a78701fc05953c18c7218dc59553bf81f209829decc6f00cd4eee0f1818aa15342a419253af912a1a029c2c087043d019601a8064a5f7120c97d527988f649e2876c1db21d945962d191649ad715546b5534b8cce4eba995c1dd27094b8620f92e08d8b154c362414388fe050a88fc721223d47b624991ec8f83177c3e0525b83ae496a8ccc1dd233122f623d88bca2874d2c9954a1fa286287a878c1df21e14e2601e93889993108c66450ad85ea42b29b6c03d26d94b7e17892dea4d7125493551e1818247828bdc1df22f522d627e88b491c31574470529d806a361a636c04318d94a36333929ca3a30b44946491583a64742487c1e723f1228e18788a291430c3c450486583d221923afc5070ebd2386021832491b315ac2b68efc91af236446b89150592238246bc2cb05ae235a46cc90f123e0b4446c53b983fa07ec9dbc2e5276b0ba40ac82c2924f153c49353b380e6165c10853b186e610cc19353af8a8a150c2ec802d06a611aa9d6c1e3243548b6337922ca23f121c88f53ab8caa0a329d4c15b098d4e9e0f3851c880f1ac420353a5837606cc0c6440782b6101c263529f803a04bc94f53a38b460eb29d0c57306b94e7e02b81caa73b12142498a10a7334e6470c82671be54e6613982691d0d4e1617e90e311054df608c818c818b078c06281ca9a7f34fc9be934b06de3eea9bed32b1a8134fe9be932b1a7d4df69a58faca6ef0d9c75653559fd20d9c80b4827904e4d4e13682791ec9209e4138e4e9ee34d4c7b882791c354d4e137826d1cd54d2e1ba83691fc94cae6ac83671a9901968588064a627188c13152ed83b204fa971c1d303ba07644a44ccf88f6333a970c3b10962325c94cc4f91047210c4114f8fa5320ef41d98f8ea5333dfc1db8f76a45326ac0868a8293c748a4087810913c548a64ce810d149d487e4f189e513ce2fac4ce504f9a2a34ac1338d3897d70fd426b8e52943f413c50f904f08ee2faa90ec24d04f9466e2ee80bf0fda1fac3bd881d1102466c06f51a99c923af413c9012a2ab17ac2a35115873648a428f81b1036a132438687b4a1e302f4923916091571ccc45550db817e17741f04e7780fe0882739c7050e1a1b9266ac7350d2d334e2ee935c999f1cac9374ccb881e14d49704cc981d64caa65fc4d11325329e30f864298f7157c2d08c7a994749bc415889499431cac86d4c9987021292649c3c526f5322621d8cc8990f0b7c3744c7b8dc61742638c7f710e616da637d05d0ec131a607a8c67808a046262bc07f043d313e2af92ec98971d5c1934c4983121e5a622c6932259310620f83b11ce530e62af8646866f15840238336980b011c19c4c0383ee152c9714bff827e45bc1814bf98046004c08a4099813231025eec4dd09d22f6250cd21d22291b16363863a81331b1404c8cc29263014445c4099813232fc49883c3196d24c601d89310f521dc4960803b0aa232dc98985970a0a141c2df84dd09d213bc5ec409981324e1462b49ff846e0922498c03b12611c562af86e326d11b1604c9341078a0ebc01d8cbf0aa21b143fe87148d8b00ec3628cbe9263152c0ff492786ea2122412c56d0b0d1e5e18382e88ee71684110471599060c941ba8c0a8d8b154497343f783c21ccc18290c522a90d0690f8324813330b49a88cab07ee32dc04c81c98842332204cc3f7196e026464f84b10ee61c54237808f197e07242828509037213ec283850b17b22f445e28931094a282c1b1837b03b6049c072813f1326) (ReplayFast.packedGroup 6 0x409626d84e717b139ae81284271cd537c66f895091bf137c6212843d1be1548e8008fdf06de354aa90c72925f550860f590f4a667042c7114ca58e5e3294a104b43824a049c5a1516b8e5e45ac2fe5173a2e653d2443c73103b24ccc443551f99b2129aa8ecac511562b82a58cadb13761204582451383aa042c2894abd957a2b3a69cd4b11a71546e06380e4aa3345cc8c154e7a8fe51d20a1c1d9028545ce8b994e6aa2f10742179022aa2b10d4216841b1ca553b6a768ad0aa272b24a88ca3705922aea8acd15919ed358e21b841f1ac54ef602893bcaa1f1584a3a550d8ab23b4aa85c5550a9e3b42684c5510aae15747eb4cffaa1633e467f84251a11542ea85843d084e358aa85cd4b0852350aa84c4271d8d541e74f8deb08523aa2a82c4751735510ea218d20aa0734dc7cb83751ef154061f180b8a9fb10642188d629fb7409c7e78fdb08363f1a813d4fd083210c481354fda062109480e54cd83fa5332a65c6292995505e01f8cf89dfb014c0288efc93f353f4562447388e627e252ad41714a945de3989177230953f651882c9156d2efea7e8bbea9ff0764a7a4a55a96a2952a7eca01091e2eb244fc72d113e0c12a76d4ed147d53eea12858126b553e60f180e4a9ef16042ff54af83d603924fcc9f9295e2e5c23b8b9ca8071c6c38c9402a803394c2128e34a4e71544a005269a4d249caa7ac731060953ce2ae8756a3ab475486151718e5e45c2a78c0ad21264a6a0bbc1cf02ed05d63c98174957b2af451e4bd597aa11f450754efa2e6460aa76c2c9157d2af61648abc9413282450654eba78a0e020b0d14502c2449aa74c1b303860392a5cc38129720e1aa73c7310bf953964da810b15b5505ea5a81d903a6269aa0ad41504c94f162b994168fc31cac23d93c5199d1f4e3e993aa8faf0bb432a824d11121f5c3f094e3a75653860cf82a8a24318cc24384e12241537e2398d4e913f227c34154dd892e496a3edc4970fb5261616c8984a9b7015410447db80c605023e9c7db0fa53c467888546a9b30d2c23647818f0221b2931c6350e42077493194d7913e49baa6ac2731c9d534e0ec81cf12bd534626f8440a99f0d7423654cda82a00b2a65c1010825259616a82d312c953260d8851ea7ab073c08493d4a413067c90450b1a16201a2a63c34f00b553161b3930aa4d71c6c38c87130526072c93594158e361c6407c9414a9873d941338ec2a9833a4c79f826f1f3552fe32386e4a97b11541c054bb8ae60d82a5cc34b094d52de82e8d949d1737dc1388e8aa86f187c13048938542224a914d437245138761378e1c985f194c61754b583c207540ed899ca817502c76454b39fa209bc7a554b1a9620dc41bb8d32a9633e041b98d3a9a733e8c7be83751a7152be2478483171d27e64f889f308ea27e2a56cd551f6e0dd480454aba45a27d2a54c57306b151fe298947ea86f50dc0878a0ea94f390c72683b31c5d49c63e587e693eb49c44fa4b3b824e049459d4a5593d2073c52a5467824e519a620cfef1f6e3ff462090068a8703d42a1547f8a6617d22a1c543252548260e982d328fe48240ba4a9385a60b5454945438a860982a52c5a30751528e03e807b0395528602380b0a93f03f4157825ca93b015c1ae549b8b4a087a881c487220502de0be80b6941311ec504549984c60a4aa4bc10f134d0c7609a831d052533a61ba8ce8a92b123c9ff54938b9a39ca289c48909c6144aa48c11f0525523e2d2821ca91b20cc3f6548b824e194ca345489821204345235469891e51a2a3bc4e328ed521e1699106a90b122424289b4a90723bc4768546a90320743f6401f803e0d72a3fc1d305a60c0aa3dc53b0a7e17d29ffc10b03b20b5c27783010fd21fb43c2879327fd421e0928655210d28b616982c714594e1615e9385057d05860b0821ea8cb1c34389825928b751ec1494c2fa4ca18d4617479189de1e4224ad45b138a1254591545ba8b65194584547d89464a0aa3dc1bb058551e62cd85d0a8ef073c28a884f109a1e143c793ffa7fe04faa3ac59b0ba542ce01a90b3253945562f79154a8e728fc16b8b28a8e31c8431986809caf395c20c8e38a8df1cc4a33546d85b228baa35d1c30605122e2458ae5138a1234586448b8916125c2478ada891726d424589baa8cf0764a335469821a18dc843546782120b4c5ff431d83fa0c743148546a8cb516c24a89ba919323144648546920f24144838546a8c709dc765546184e23a1a8aec48903b6042c8ae913e88ff1a940a984b888e7518423f847316195186582848b162d517e2498b08a8bb3ebc4dd810f1331516e247848713811a1e30e86468d071a1c3798682a8b318cc36951038e5618dc26f9102a8af0ab42d8545589be138457b545385be1b9aa28c3c31b7950be235942f08c9513e041821e974b2e9431b8b98978718dc5e147918da61e440bc544d9132223ca1fc635287d512e3ea828ca207440c2885427a84e1a02843d0870d0151263958518a88f025c51854458046007406a4513a2ba144aa21cf3706ea3c9aa20c1ed251d50ee42c8760a7ef04ac22853c9821204345404faf82124f227b8cf711f5e50ec76945b1904e3b0c2d88dee99eb33d49fb543f8da21bdc340543d99ce37241ba8db8a87709c413c8e88a873201c7ac5437821248a2a1ac72509c21452a19c3f508a1)) (q (ReplayFast.packedGroup 6 0x2f54869818f03224c9e1e495b6a4db124c28c521d8bbe1cbc9ad927ea3af475c6e64bc3aafa18e45e1521783b2485a7c7cf8f1f31475e7df83c1203147462cf83aaa14f506c0e5501d879e554c1eb4fc7ab063d441368e3a9caf153ca864dd187823b0250ec419086237424acd26d164d229e0fd82368faf47fc0c547c98aae429c94647818f02397c7e7842720391e0672b8433083a3f1a3abc1d903ba256233fc5970b7d15a65348bb309d22eb2224d1e725810c0622492b285171c9c18087e9289a1f9a13dc94d049a253a108c6090805081e2ae83730ead06ae03981ab0a4a148c1038210835707fc0cb87a10a4e41c410841a58aa24a748eb8f02832f4c9c0ff414f849a195434f87210c6a538c3e48895114e487413d93ef0cfe1b4c368842f0a96065c3ee91d1055206940a787d70bf215a401f81ff0f521e8c3bf87510222125c2c341978c6a1a7c390824d29c6229c36886d30caa225433f854b0f9248749f7842f08de09ec01f94e1032e0c043ea828b0ec64eac2b681ab02521f5c2fc87812bee2dac1228a1cabef1484acd89ea8f0310bc274849102221e042c34197849a065aa71c7d10fb2538a862d27f218a53d2afac15b114b079c0c7478d89ae441c3c688a4abe7198c23255f18de61bc41fa8451097220ec41655ef85f217c438e55ed8b9a1812aeed5c30ac6147428d81b10e7e4b3c26387010a35058e0b195dcabcf579c30255eb8dc6175aa35d46b0da11fde3fb84f4abd31ac418d84c8abcf1cf439b8640abaf12b4253834b2bad57960f5851cabc70decae355d7abae0fc2af0c33b21a1577e0b286b9057d571e2b1833286370c6c2af95c6a1471c1438190a2abbb057c01655db83c643d2aecc3eb07da1c4caebc1c308d9488e1f583ed0e1a488aa64c739299245d2358c6b10d6a151aaeac5e70f69574e06483f0aba3012419c55cf8e260f8c23655cd893a2e1aae5c01700520452ae4c73f0a35571e2cf854697d3180438e40798a0613fc03c859907312f2e28184ff0a0213f45f4834b1795571639c9282ab871ce428d55c18e7a1812adfc73d2b7b198c34b55bb803a0452adcc04920c556de0408045016556d604080b2ab67127429043938a0613fc1c955ab89fe13f4ad555b182ce415aad7c4ff0a0218241fe482389fe140430484212b5e208c1fe55af89fe13f4363842109e556b600e9124ab571b1c27955a98e9a0d12ad2c07b01021ed21c8c50309fe16541c843438a0614041a1439380ea0e4a8a3d1472b49569e0b784f4ab4b13fc28080eb07fd568e1c995a18ffe2102acfc3cb01693c4618b832b1e2156763a692b2ab371d0c28d55998e8642d2acbc0530689101630a8404ab2b41c403b8213029e1d2aac9c595072d56460188066ab1f2024ac6c7ab2539432e2f390cb249d562e31e863f22a9562617b86650e39422624b90888717022c1c555878e86179c28f81b507e1561600b80250165560eac1827904de385291fc2b3247d560e6f582711d055606311825e974b2e9431c8635172d188631286210e3955fe333871d0c4a11b274fc4211d3d3b162128ec4aafb2ecc31a8bb0aaf715b43775579877e249aabbc61b0c321c72abac1dd29af1cb4a6b8304a2931abc16146cf8d3a135436740c1818245228eac73323a955ce0858477027e429422855718f1e1f9c17e51d583c24752ab7c6610cbe151aab6c305034e1fa43c29240a4b7077490b925aaad7168473b518183ba4602851c34b2146070c1f85181a302037aab4c1270ca61cb418287e90f0a20bc44c92ed24fa10a43405429824e120ca145567893a0d2c1c255498492034c2f99548a483075c920516fa2de53d2ab2c6ad0d521c2c2508cd50c7e50bc1a890d8a4ff1cbc93f53358e564cd466755638e6a1b92ab0c34b24b1557e394927f109e214444c88810cfa557637d85feaab7078c0c655598c7a3352611c18d011e308a036c66308d501ae036800100d5555e39f95558946146aaa9c59f075955461ac94a92a9f15d438e54bf8a6614fca5f554d87a60f3caa5c561067152fe35594beaa930fbc88b8236aa8f0774a8c51cfa39e0a4aaa2c05706b5550e16782d5168d5506905928b049154fe0ee8302aa7b0774398919b060553de39494f6aa77460406e55398ff6238244fc1dd113d3f167e984231f894bce2af92f30ba154de30e840c95772b241638aba9cd739ac7ec401f8a7a007aa9acac505aa2b9aa99c5dd2a3154c62ee88b0aa5f02fc95048ef91da23bc016552d8a6214e42e8550b80920cd23e9c5a7074906662ce85d0832f06640cb87d2a9c31fa43f287d50fb2538414654fb8e5253eaa82c73f20fd22c639888b105fd294e27184cb14a54ec601993b0917b132c45e54d38aba542aa3ec1d729a546962f091a4a53f199c94f528d8aae43e2926c73f28f92f56356918e974304bc94643a18d6a0e825cec2df24992e3e5c79505174211c45ce4a1f8b6e42541914a09943e28245ea8be29413284c504545f9376517c56d5505971e121ca824b8f97262e5c23d8b8eaa5726ec584847d16093f96238848913793eb62d183a4863b0c74845436586ca3eb41b58fba86cb0dc41b28fe4aa5337147f783b51f6d3cce75d8dc51e6649cc8045527869648b2a92c8b722a210cc20c8e58aa132dac52784d116d1210e27987f790861fda6e1c3b11b85) (q (ReplayFast.packedGroup 6 0x2172467c03d25810a1e143829511c90a1e14d85370a8a190c0fe802903f6005c4678df90226595c14348cf92120a6c29b85450c8607f40fd88cf2cae24140a788e6919f07f401480170226387c31a8e1311be233c0848de891c707948fc48a7841a183a430c8e7059a234a143c909059e239a00fc8e3003e08ec460401f803e238c11c88e8803f007c47188a7050e077c399967f236e45fc9e9846f10c223da143c2c7050d236e014801702310a1e471801f050e229e11e8900850f1ccc0ef967f03fa0a1c8db917f27a611bc4308911062e24ac26884cf11b62e7449748618fda2074a97953d2a66443c86d83c3067a0e144904287858a229c473401f803e23fa142c2a7050a0a1c4305435890e50d2999d14905c5466e39b95ec928f17748b942cb8596239a00fc8e30476007a49ec1dd0e62466a49bc8d30592239a46bc1dd29e92336aae84a8803f007c47187470e3e561411e967f120223a446081dd060a443c47b401f91c6561411e9191003e08e446688d705d2229e0fe81fb05760af40de870d114d235eae588d705ce23e446993331189233600b8025016259fc2a280290a824a3cae19633039a06c40da846f093a229c89285db023a0eb41e985af119a24dc8b98916919b23a48b988cd128e55a449e5483a24a047200fd67f003e151429b85410a7a5a0c69f9482ad07005c29b8338ab0b238c479823d2b095a060ee9532ab0b08ecb3f9584abc314dcaf055858a8214dc2e99585004a0ea4af0c0172bc159fe06985f3114d4fb6352815303ae1ca49f6564589fe05340e89644acfb0784a8c567b8d3e47129f7d3ef0519387e0fe8e1f1d350c5e0b28316a7b317b411b433f867e206441583e10df64f62b3cc257058559de00c9093015247fab3ac2e10f75512e15f82bb0b52315a013c1e10bba009a8a9c0190e7a454a347c47d28951a26344868f0e3931c62938c70aa4b0b7c0c751518ada15442c448b7808222da6b0c7130e0a1a5a6a7c04101d622de6b083268633454445b952506310d961b28d4eace70b545384615a00a18547b24d6b8b2e00dc6b54fc38862106c7e1562f885a10ac20b8fc8a6bf135c27784e317e934ee6d98f9502de388a477c1d503a607444c1431783fa07ec35c82c280574b8c17e40278e624d7a010c0211a660dbc7c0402186d20d9c69d4019862e00ac0108027003258bc4775671a126062a8cdd19b29e959be0ec916f25d9221e443964c9ca70fd4729562b8e5e4f72681d62b1a05496e398925aacdb137c45556598cba59622b3c0bf0acd59ae38686e8acd30cfc71e56678c6e55d2877c03721dd599616e824888a30fd4228819f2279598e32a8680acc31c2c374565f83ae421ab2ec4c30362596e380851e8e9f1d3c03450898e521604844565987ea4fda83bd0771e054f760ed93dcacaf0b6cb1f544b824e4bb2885c1df22151f76a2587dcacab10747e15653882e38c2b28c7272301593e19f91a4ac9b1cc42ff47818b6a1e02b25cf9f08323e12b24c41d08663deab23c09721e1591604b91f2ac87070438e56419b9e36f2b1fc15905754d262ae93489cc309d41398e60835700ec0d55315806a155c98a54db8b2a0ecc2dd50efa1de01a22b8c57129b50c667308427203d0c5e18c8317070154962379524ac7b02f4b1dc1df01b9491e0ef92470a2d58e67098e1eac6f077c8b5563587663fc2a7dc5dd22e11e4608786390f21124624894faac67128cae15631837606cc0c75021a042109c731562f86320c5c69f562da0363f2c212902aac57108c20f8cf8ac53179c1f551a7a40e469c8ee4e8784ea3a1ab13d38120ea03f408e56258c4a1032b11c4a12b7d113e0938785105e4bb4211844eac4316d48b54e8d8abe174a6fccdf904ea387a6fcce8d1bf209ac6f34e8d84d209dc74644bd8e3a12f4afe561f9f6e403421e8e46ac3b393c2139004ab07133427384df14f93f1eac18fc6ac3707aca8256198b36167438e4c4b8aba312a18ec3510cde0c72b0bc61d0c9138667308df304de3862b0ad3c9021e26a2b09cf79077e36caa69d55d0202422a753c12f2c11342668494d31d4e152c75252198c7a18fc2a34c4b8086312a4eac9ed059e2752715d2192c2638842188e2aac2710cc21a8f849e5b1cec79656119c7610b471a4dcf943a373c2128dd8ac1f087c10d85a9057d58362ba866306c1582e1b08539075958263318468ac0f1c0c14952f987924be2b02c0750135580e6fa82691d11102618c8351025e11a42048546ac03153c2b690a8865f0cd41978332a893075426885169037077ca2443df8ca6120c09385dd017e0f7c40d845094330dd450c89269f8f3f1c75447bd8f7a4afa1fdc053062a1d343a583fb2565511ea23896aabff022c2d5821eabfb188420953018ac619227a3c3c31ebd384e137827504f2384a70fce1f04da09cc7a34e1f9c56099c70f4fa99f5210f47bf506ba0d6564a3b1c12526021d8aafdc5bf0f6e4422afcc5330a7e1922afbc363066546c621b936ca21f1fb440e85dd017e46c405f87ed0fd61dec44080dd221e023c2d783d2a3c714248f1557d8c460992aaec1350cde0a4aa86d0690231538e5ce82bf0d661922a70c1e3031d51360338c6f24851a1639487e90fd62264440955d0d09506e17781250f314fbe37b82a8a75714c429d8648829f0b3c0a7535b82b6) (ReplayFast.packedGroup 6 0x4ce412282e900c94ce600f82252a814a4e3a39190984706fc0db8c22a20b056c8824fe5aa563f944e0847716254a0602c939ea3871c8c31a86d123864d6293cd0ff0319483e380920ea4ef0564a92510583c64412936d2db0756169c3755219a502215a740ce9b04e23a028fbc1e50e760b840ad91f70ebd0346068802ca243077c890510d83be4432232c465245a199c130520180b600b205bc07d016d47fe0868477024e50ac17e51f988e24f8a8d8c4e52c4142f60eb8063217a53da403c0492551163640385708b171634291858aa2af00cc9a151558ae6553a889c4750ca6132c1fa92771169006600c9218a20f0064af446b180321ac20b1c01902c51f5e00c87d6a1cb006487250ff803247fa87dc0192ac943b600c956ea1c70064ac550d980325332862c01922a9414600c9292a04b006488945e38032178a7e1c01921f5065600c81949e9f006486c4f45803241422ecc0190bb100b600c802c8a8f00642a34f1f89124f5a78ec7e90fca1f543ec93ee9ddb1b1c2de4e57a6324ce43624e1f8c7213843694e13898e40726fcc1bf2c85369625383849b3707741824d25885a3f0a62dc5df2c9930ce1628df8985f07848624c15a772019249bc15d2cf1244e2ac91b0920f157472b475783c21d5a472c65f2ab1237e00c8225003e455a464c721287d150e0fe85428a7b1cac93c42a389da4092142c4352a2d083606894c68403074ca434065850a01941068201054646fc47f88f3048a23a449b91b685470a1415188c1182a244c0a9890703be01940fe81fb1e463cfc46f8ee68547091c142cc1500ca083429e82a3119223a4472828511fe45fc3f287d9185e4a6c0ad923511f930be4808065054623a414288ff22fe1fb442981e111e643fc49bc4df11f123ee7128f4104da3a52464c5410a6e14f410688c9015a174c10081fd23d20a4c46d96309193083401480170232064a151c2430a790196464820d29e20192113cf4f1e8e369a032c5410a6e24dc2fb85d303fa07ec100914511ce232406b820d003e0bc48df88ff09fa1cbc61782a305423b7c7b18e85044e155c694805100ca24c40ed90ed24da23ec42b955d28362392617c1fd03f63c7c1338e7c926f240412388c8925303243da48c9982a0b1c464491384021cdc2e690d311f9232646488e8920f083490588fe9193091429ec1fd03f608048a288e70402083449b873b03ca4d6c00f82f10a8a14dc2a0853d05360a54460890111fa241c46488e5017a177c27f93ec917f46fc2534285841a46fc100420d91a60a14460820d235a0802142c01f05e215140fe85370a8214f405e81d1050a22fc60a814b052a0a6c47289071192093462d8762917f244c4748285029a13fc00f81d1017a0bc445f88c583fa2314472955d1865244e4898c1512522394462c1251189305610081fd03f64514473492991d2052c494801f050a074405e80d7041a08041788025002e02c447e89390b9a23cc04b8c15117d244e474828503a207f4aae8913186630bc28088fa986723ec09388c4922708040fe81fb228a15140148912985f007c05e82f1117d244e0a3814b2906244a49cc73921a524a600f80d7125d218628f81b305251f7e1338dfc854f45fc871822c841b0834142c1fd03f608048a28860841b23fc27e88d303aa07f40fd8201228a239c0a58929003e0bc41068e711d0208a411382a712021cbc14288e5052a1f7a153c1fd03f608048a288e71d020a9c00f8e71044e08a449c88e51866248627e801f05e207f4399917f0fda1f940d7892110b924e600f8227045213f41788d24841b23fc46981d503fa07ec100914511ce052c494820d1dce13f400f82f10a8a14dc2a0853d044e30bc472824311d245fc3f68939035d30be00f822704861f7e0fe955d11f613f400f82f10a8a14dc2a0853d11d245fc3f681af024e2322106c8ff11a607540fe81fb04024514473814b1252007c1068025002e230405887df0bee30bc46f8da5012e23cc2e687c91e89237e00f8229118202f427e82f1054e237c4728d25850a1ccc619c24511d1237e27e801f05e207f4aae88fb048a23a4399917f05321f9446f8904985f17dc00b80250162230446982011b36025c47985cd0f923bb23efc01f118223fc0ea81fd03f608048a288e7029608944808249052a23943ef824d1db51f7e14a88e504021cec397801f0bbe02f427e81fd03f6451447382f10a8a14dc2a0853d050a1f7c49cc12511911f7e39784fd0eb206bc43e87df0bfa0aa42d786990dd524a64948201003e090c12288c111a623fc48091010bbe1cbc3e290e110a621f4a2485fd11fa16bc3ddc6ad0f7524a60fe81fb0402451449488e8926f007c497c225049124ae2ef872f24024402494c9371e4524561238928917f30cc17e48a78fca43843f682f1017a07744418289035d0b2e0f3828685570aa445382aa850f1cfc28f4201850e23a448482cb117e234c48a87e50fb21fb43c981d30402239c18b88fd220e23e245fc28712120b2c47487271256239c17f87e50fb2080634f8727117e07f410088e52aba0a6447d8905118a120c6174201803e07f40f881fb049a3c747408edb1e860aa4692820d04024a7401a95950f4124ae0fe81fb2c7d0b2e47481fd03f60b2c16b82bb02b2234a165c2cb11d1248632694909223132c49c48df8ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x29fa238c5050a0e2f721fccc89185907060098023023106e621b8c848133026434787c709aa11c41fc82c50efa1c6428281b90382142c0c6808f015a25d457e8b2505c22b3ca97919b1641026623883f9020a06249a888170132307a3e3c4710a0a141c58c446b83b211aa238c68f07f2141c27084cb0f8e11c458f82e115991f1e2848507162111c6347847107f20b149f1468f8a0e2c1c3e38b0f0a0a0fe458482c50efa06e40e0850b05c22be456487330d1e063404780ad232e25c2347c3f9058a0b845648505161204142848b0522fe1fa43c2868f13751f1e28284cf16110fe628387c707f2207c43ecb0f099e2c1a40fc4e109962c7a1fcc3f9102f1414284850716262c641fa8b0887f306e40e083f9031d1f1e0dc81c1031e4d443be8191011e4a6c38787070dd616bc1e485cd07961f1c283850b193e320c65584b1083e2f145ed920513251f1e3be81c10372064438787070dd60f2c1e4818f26a214142838c9f190632ac258841f17b11df6282877d0f8e2bc2407c7c517762f0426a8bac9003049c9ee47c78efa141c57784cb15d51f1657784cf15ed1f0686b8a6d099629a23c8c53f0a6a174a3bec77d193e0ec464187910efa327c1dc92d118391df69a0877c8f7b004499147918efa330c1db8c9e8efb141c28590e926f61df464583c3182d1df61de83bf18411dae17a85050e721abc8aa46d58e4a46d2228c8af101622b441784508d8319749fb4485890a123450046a18c062fa233bce8b04f238722d9c5c50b96151a232c5c70b9e43b21a4c18721090c5e83b92b285131194097846683e30d7c69f4001869200043a285b280030d241228349000242d446081f10692019416285af0cee3054172920b0e161a6418b82891236251449f81dd238a135449a42898b5e0a2403282c503be1a8448c891f0e4a133c36a88af10a614542378697123a448448b46a183be019416282fd0fce223c39986a11282387c49946a183be019416282fd0fda214c03282c5250e24448db4677a37e173447488ff11e659b447c45b38e021cdc60a41f180ca0d2412282e905c61cdc2a0802500020c5c0fd81fd229206f485a85e70b9a07c22b7c6ad0dc9159e39185b5254513e63b592c0896b4a743d087a308f741743a88d9505064cea235c12717fd112eaae829c8513151429b864705120d221c7ce5b207a38d21c6c29b04910d2600f822500ca0aae1838248854f02f48864289800201942a2873d189e42d20f8c3ab0f69054608e83ac8003007c0a88791054e2304000816b83be02f439784fd0bbe207c40c87c70efa212c43e9101045a037c06e927f0a2e4a8c2ff805100620f0c2cb854b06ee16fc437887720e241743b38771257e365403492c10296506a000c151054e230447b879103be007c39784fd0bbe467486d816b23c200048b59171096612d42354001803e15bc1c6838f062602f40f8800122c244348788cd3109600c4029854b0ad620e42df909d10de1a84aca83fb0971000600f856f03be134425984b50002481c27c905310a25092000c31303be007c05e872f09fa177c03282c505e2000490e94250ace152c425803100a643843ec885d0f7a0aac1164001867a1cbc27e801f0bbe0bc40fe846f000217fc83d888510fa193422592df21c2047c144822c8003152c2b5836b210221bc43b88710e9a1dc43a892c10b12000423d83488adf0e3c0ef80bd0e5e177c88091a70f8a4384429877b10fa145ca2480df254617fc018854b261111ae237833d003e177c17881fd0f8217f48f888850c9a112c96f811f05130a24149846b121913e60ef801f017a1cbc27e85df05e2481c8f9877523f61134870885d045a0a242c6416b9182054415388f7233a1e4400f872f0bbe05ac3e2888522024a8c2ff854b0ade0edc1dd90f089cf139cb23416b803e23dc0ef80bd0ef6037406f872f10a6145c93f84fd05e2467486d807507720db42d9844d08e206bc0b584f910821ffcac992d5125516ce05e85df0b6621f48709101045a4b5483790b68b67177c95185ff2b2641bc959456fa5aa1ffc44542a791820a9c474830700c90a9e00f81510bbe1e440ef91b1017a1cbc27e8065058a0bc48d19547254246dc9f1917f054e16cc36087ed0fca1fac42e877b21c222042b787f12202316c018837700e619dc8dd4791900223fc3c8929311a5200600f81510bee24ba3c8c8c110021e440b3938700c920060a8880111fe5104474480183a2007c05e8065058a1cc4950953f012e23dc88788f28f23007c0a887910bee0194112966512111e460a88723053e019416288c103a220040a6869d0f2223e2400c8e7062e23f20a8c151048a24020a8c8c5118223a447f88f7003e01941628733233245fc3f6877b0fe200c43f290e1103a46dc9f185e123be46948ee80c1077201d40a884b3100105461b6805306260194162917f0fde1ccc0ef84fd003e02f417881f11112112c85b88091006003c40892d502a2132c49088a7121520068ef91a523ba03041b692d5102e203c3b4880125ea11f485b48c592024ce49a18065058a007c01280170162231446088d311ee07449ac944111d20f4c1c491df103e1fbc17e5359804a23142a083a926b1231601285410b9a0ea4a64801f05e2230446988f311fa02f44625359804a005c05895e111e523164629644a687) (ReplayFast.packedGroup 6 0x4ed63358576a763151c650c66b1941102e205811ca73f0bd40e546ef8ada1bbc6ca4e918e063a423adc75b17614e1e0219600a6f709e4726535f84b2151a50fc555086e1b1c50f535988fa2e12305c60b1d854d467608d8d07763ad26f4c0991bd2072a9a5c7370dcd4d0e2e185c91e9e47829a0c6db0b3a175a99dcb5523aa2e2299cc0492a954c8e0c281caa6270ab412f853f1ced085e10b82ad262319a414945ad8b5a151a984c087044110269a5840917414c1645786468d6f0b0c35986b686330c644dd4e67a21a399a05bc045016d3fee1d88ffaa2430bd4285870f8e1e448296fd0ed0d2d4a1e48085d0a1cb028c87242b38b520aca940c6b927f949862e785c70cd149562a085370ba148c6147826085670acc10e52198c4244921cfc39f0f69485604c835ea40b22bc32385310ce147ee38582b1052547ce48890d0a3e350b420651e38b861cdc2e486db23c319a4285502da3c20e026b3cd671f9e0dd481651e1870e1284a5d51bb8e6a226a8dac46f29550a2685c8288a34f10e448f51a3923e10f489d51998b3a448635985469c33478c3358546965f386459794611d9532861a8857698df077c89086f7223d2e5e6378068971f29745c78b97172632845c851978ac239ba8bfc1db12a11ade35b8546a2ab0be448590eaa25b1884895c0fb224944362198435085e3f5286bc90b06b9390686b8e371a0a0da472050d7a1ae0dd41b38cfaa1af33e41b78e2c8cd319b43348546a17f1ac485bc1630991273e32a89cea15b48fc82c50a98b4e142a853c48f28e1427634586910a15421668a8ec906ea3a82841cfc719ea0dd47b84141891e04340a0508184de36a283bc6230c9541be9e49615137541b636d86e10a1541a614e90598d1a1a542854f75807a36da6eac5d70d52151a69acd371baa3e5a010c0211a6a3dd26eac36f1f0d33a66ea8ce91b793f0e374870b0aee3d3a7c4c38108ba0e1a7b3c5c121a13ade03f944b0435396672c8f789d171cd43734e81837a22de0da818e8a5314a42c34007886604ec9d888b70ffa001c3b491569a6b3e241ba8d34983f307c7cd4e599f2a0ec47c64e31a1da1c6270fc6dd115d387602383cb016537a622e835a9b6f153c8544cd384f236da668c0510ada4c42661c8c1016532de07a802c9963038c07081ca9957158cb0b4c9f993e04340878948993f254c084896299273d3c3724c8d8bb211b2645c163098d3226370952c990b1ac42614c838d9a1b2c80c458f8e221322201c52b0b1e100c25783ac988b4a541114c2d80763adc61644678bb2119a616c03b2c0905162ca814498433aec806826f1eb9307e13c8e22983b09e47d34c17a01a391c13c8eba9817188c1304be984ea099c7b34bdd8b4e0eb225fc4bf1bf12f6e2cb95fa978b3b0475e86cd1d25216e35884c88a5f1824664400b8aa6165418984b10c12216c29788110ea6002a597ce1904f209b47b54b119d7a05bc6c64afd9c8e3aec1368f5c95ef124c8ea4a8da76a0af2542d21927d129b60f1877c934b58e47408de8932710a46ae49458912043439982d328ed25061569074927f1574a0e493591be08da499c1bd21ce41142f583f0925f153482c492b82fa072a490c469025e046248fc91f1242396421b8e309243107c2108e3a923f5004733491d8d5e0b74374491b810e072a48cc1e502b20b6c0c5491795c62b5c2da8ae692230ea41d385a7098d222e0e590ff111524362af93452bf2186430d86a10ba1026604c9280921702648aa46a181321a82344c0990d11242604c958092030264b0c44bd813212f247fc0992bf923f604c90a691f30264a8648f7813255f2479c0992bdd239e04c957e918b026498948c18132528a310c0990c4122be04c9576914f0264aa8489b81325622445c0992105031604c80c4902f026485646238132188a3e3c09924a91df604c926081f7026407d471d8132226a38cc0991f851c3e04c90be8e0f0264834468f813241b2285c0990e39072e04c81ca8a131c84a2c420183a60b4cab88200882b026431084148a0f0fbc90a450581324a041ae44fb8e7e127cade44b38f461d4498544718c12300a226c53b0c8d0fe64e193f315610f6e1e094f2865300f419342118046088204cc099196d075635e863a8017564c00582108393165c84e41b98a9e0104194409983aa30b40dc8cb1013204ec6054099839202644d242ed80a2455a0eac099022d06e68968693037107260dc81c9082e311465841c9837244ac65541b983aa1c3c38385090a0e142c37281c92aa6324c011840f05da06e4668841f191906e621081b885db141c5838099146e14142688b0883ab02640ea847115090756282850726be075426584d5151d0756283850526be2a342708a8a839307540e48cab26a20fe20eac5af01321df438787070a0a141c2858471150a1ba42e682c5193e075453f8a7314fa2a0425985dd2cfa542416e8a4905da142c53985dd0a0a29fc397850914f613ec8f886530cba2a0c14b8a4683ab1c3c383809908e22a1437482c50efa17342d785050a1213ec283850b0d1e13440ea8bd1178a2f6c39785dd2a32542416e8b4f05da052c38c83db2462214c0d7844d0a311c66283850b178a1c64442881d21b646944c9823f165d1c66283850b178a177439785fc8d1f14145844471813214142838471260a)) (q (ReplayFast.packedGroup 6 0x1d6e3ad8bbf0912121c5014587a246161ab51c33b002a23fab50c62108195a7e7d38f7d084a3e72759c5571d6537168058dc50786401a965d2cb03fd2bbe06a8706957325b45768a3315de2bac55c81d10f19546e0f5951aad3b03e41305205a40a142a10cc219046d03ee07d81caad37062405a56999b1251d411b56958be65a52b4bc66306bd3fe61d98ff89d5f34541b78eaead2b034c11b569381022f72b48c50b121619c2addc0112b755a3e0da93d8a44b40fc5fc80f301e232c4912426581f20992b46c5dd178d5a2e0c48c5c8d1f03843475689ab124d12b43c07f293708c4a4d56858bbe45c2b41c0fd058159fe07c8262acab098485c8ea69b0b36140b68de2aca71f84565510d84da3cf281ec2d517c90e3e81e838f085e594a1c7d03d2caa0e3a719ce331ca2107c72d4a0bacfe282a733ce67221959fe23e8bd0acfb475456855898a7e5622b3dcb8907ee2d52b08cf6104da3afa5a4cb9311562d5a167cb49059e2dfaaaccf3f04da388aa6ac27529a9307e60f8e9294df29bc50055078c66499a85ac605216a52926f8cdf12a0d370eaac8dc32c210a8e1518a7eacf312840365673959222ac584460b8c163a127bdcfbf04de3d224d0c10f021a2682741c28f055e072a6ddcdbb04ea099c7a84dbb9d5209ac7414c33883636ea5b1c43108363dea4d2cc3313492936b398b6305b22932b39c2d32ce559de5878ac905ae28dab33ce1b1d31599636e86d71b8d52ee2f994baacc70e2c1f74dc3877e370a1cec34d073a151a5e8cbd7099e2f42ae5c0650312572ab2bc6b1098d52460c38181039551ee131947b118903e607c9490ac9b38a42ea51a799423d3a89dc5b30bca15da48fd13b123e10ec8d356478e7e1ce432246658cca1a5ab22c55f12021b5c2e851d98aa247640ff564397ba0f5299dc6d90c9103ee25f80fa88f311e499d5621a86e187c9cfc0fd01f24e7c12f56199d3a37446c655fbabf63aeab0bc9f102122972854d47b115d168e2d190a8ac2b2f749d1889a8ae315c47f456119b720ee47d856059f7e53cc76155fd84d609d47424331a2a2154419849298e2624a4b06447988f22e22afdd4f31f6d57be2d485a5213957b66e28fef0772401a771cd991e8e3b8aa51c6f923894786a518ac49ba71cd43744dc785ee47825d6cf951b8e05b47244a218e6a4b7a1d3d4a507520e9c35a909c8927374c0b68e5a890b12145108493175957a61ce8360abc349642e04a6789c6138453355bd93862c5423b8b0aab2b1c2c3808696ab272bd44db8ac7150a2bc2ac5c41f203d551e39a9546ab1314d42e85585a52a4072ac1d0c507e138a62af86dd1202174a70dce2904e6099c70d4e299e8609b471455819d0637ac1348e8eaaff0b54933400786e6001a400c47d100155f623a966688a313542284d4f884e353a78fc1db1e3d1f5e03287d6aad30764ab45335839e4cd2abbc72d2cc555063139540923b1cec48e5111808644422d9c5b3048e0002a71c5c90b86091c0008546889f11dc227476385de1d8a296c15929c50fee29683faaae707dcaca4bff83b22ffaab4c4752ad14cd60939572863b0c74916478d859a1e320f0c1e126692a3e2f1857689e313c42758a8eaae329c42788a7e95272a4c5694f67875e3d9a733c42b1ccd4436ab8910d2c2155c67e58fd1087638caab7cdff04da3b722d6c247000216b2733c4311ccd55965bf8b6109d62daaaaccff11b8e0ed47dc51a78846469c7e4555199ee4c5c011908ca92303f40e5546b9c9210f48094a21890a27ea278c4ed09e22f924ecca2113d259ec4ec539984ba4a7c12f4a6f978229bc9ff8bac91f74e6447d52678e4e51aa642c6211909468e2ec84688b5b178c2d6514d89c22d8a89dd13b2346453448f4a718a1a499c53840fb81f623fa538c56909c2138c538535989ca137c5b849fd9aae3ee41ba900e88f34d6423c849313f94d669ac89eea65f2b14997943e9c333864285546da92251b456a428b85aa0a2aaa7c9b515ca2a949f98ae0a6ef1cdc3754021a6ee39041398020aa972b848ea8ac4aa8f43b496f86d70a155506158825eaa7f02241d3552b814602a40165525a7fa2c22a86cad509ca2b1aa43c2b1118929b61748a6d05c9439609990e4a90b5164a43950d1381517ea2f948513821234570532f85a628c2164c2c9265d4d2e357934aaa2f4754591550da90e120458955098e6e466c2e694cd8e1a1baaa63caad027d52ae0f180ad01c9528e57382d714611e0e19f8782a9230b541698a42a90f516423c84931379520e21e84291ef551de39682fea8c32bc49f18ac6a8b326d4570847d15b94cce99982e8a8ab19a42bb51f9958a2b8456e91f915b5512e94a841125012c765698a41161a080458e543f958a4f8c570542b830232c2a0ec90b2429506630290b52745500684983d32bfe0b0a99fc3c5267d47fe0ec91fea7fb5154a0c4b1989aa2c629fbc36f1a2542fe1a88353217d058e0b184c48b1f06fc2c74a5394a654229f7c0652cee063a0aec2c102ba302c15e53ed85ee3d1401681cb01fa0a4a320c55f0c814fa60118cf6a7af13a452e53d3815a4d06849955a9417282c50684cf1421309e2af8c27268242725ddc7c117762eb426b8a6e8f83560c3e051b588de0e148da50cba196493c00d83608c8322bc32053b9894e0e1a659c3bf1965) (q (ReplayFast.packedGroup 6 0x1c34b5596c4adcf070447b56e584720352b41c2612d06097ab71d66b0e761ba47a78ca1094d5b8614a82f304720c2c4d290b904c2097cb4e8023003a03f4097924f01aa0b0438594d8a9d708e4a754bad85e6171cb35873b14b105c60b88bacadbf28f41698aceadbb03c423656db812e25c20b0c5a102c24722b4cc9b323aa2702b31caa323aa2abaa31d46312e1544e108850aa8cf598cb4a546395f22b2458595132d012f8e5b791d517c5446e0698248a12b5acc12445c191ee170408b508d8b424724a27969d02c13986130825f01fa446a6b1c7391de908d611a944e9a8f08cc12445c18b8223dc64dc045264a04622e0c5c1052a1e445d8c8f70c9653022e0c8f70baa092417c85c10e72326c821966b2cc224040e08221046d170612485d5208659acb4c82370ac217045d883868b8317046e1959297635584253420d8e064252098c13104192ebe2b083869753358c6a34a4d949a4232534cbaf176227ec5af8a6917521ca4a334c1d81f209725fbcc1d1cc2518c6f942d7944a26a416b89ea8df31be44584b7d97ee0fd45f74b7596fa0fd45ba56d986de3f8a642c34d0bde0faa0abc1570119163e29d858f190933b617b8291120130767128c1d1d29337e66f8cdd04f233b2678ccf10876108472256d79f263e5c33d8f9a9a7750240c64ca38906194c0938ca308a505c60b88d3aadab37bc75c84291d855b4e6788fff08523922678ce4f19e2401272dce5b205610a480d56d19aa63ae47ef81a520015b3e14e908b13e946363348d0c9d53199c49048cd919a0a7222cd18d120e3aa42a68ea481f7116422b80faad9b0bd48cc9058ad770a44158850a819b03341f84e219c4209e47c24f7b9ef63a72b25c2f504b90e7e01680cd073d5566b5d8eba9eff38dc1368f4c9e8706d483f4e9f85e62962184c3090e913a2604c8f7e9c2f09e47204bf1a0fe06cc0364b81a846064a513ce2f1c960dd467e446b887618dc31c8a2717e211ac5c04d5f9c5e09e47df4beda3323d0c12c82c282e305c40b98d7c926735a42128d5e916f0fc449988b69723556413982671c2d2d165a2919f17d909ae7448e9904d63b4a52cce9f1c311a06395868089b7136c52c8b8309ae2e1a26dd64b1722136c52e564b89a613b452f4b6396c6592ab65c1171c55508e08c80f3032142a601b804119dd40f681e8b988f8342a432342a38f82508c15156c9968e0b3452756c788aa1042134c26904d6393a852c12b233e429478f56c585325b0a312d6771586189448f56c38896129ab60c35500594ca69948d94ad6b4cb4a5bd311053952b69f18b569e8706ec157829299ef021467b4d0d838204647a280f505252776a5689dd06e20ddc6a049dd9f760dcc6ac42b9851e0a4415c8df90395275674c826f1e850ca6b5a89d51d3239c47478d0d1b2a4ca419449d598da4634a5b42c793aa0b1c16a89dcad7f09a46f756bd9f2e34dc74981a51f0d03461f18380819b033406856bb98963edab5cd0171f7e0dd46ae54b783fe312c3d08f811dca52dc69956b791ee4e54a60566b8e0a59aab5acd8b189636c2b30c7032cc14c5e0b68df4a2b3456498b435786ae4ed29f4c40d224a4fa4a164c0d98fe32b41b9837118195ace8758236a9833daca6056b199fe0adc6ca8e029ea355747a8908a9c7709cc13a8e3aac5f31fc6258c36ac5b02342ec56259fe60dd46a855fd9f7640042129016832f15b40cb558b9e9e1ba292fce8f1e7a09bc7c24627a45e192c313925e8573072c15c967e95032a0452789632d0229caab8cf45052542365e1908caa871154b50548d84be2692a09c6ad2c49469e34294fea31b241c2ad85511fb1423674d94f31f093b1e1a583809d3f1c348d34e6b9cd63b1c74f4f7f8946127c1ad4ecf9732297426e8b909d8b18848944e97a91a50a2692ce9718963dfa5a9cb531a493a7e74f8ea89cd73b3c7628ea29ac7358c6a184211a952eee84693a896a3550c5b882c716a12d4eb178b53086e39aa5a9d62f2b163f42167c2cf05aa0b1c5a942a38f820a8c5dd503d899e2e42811d03d16d53ea68458a088c4b4634a6586249a4b58b46928fd50832408a312c2bd05761894a094e279f52389aa11cbbb09a613b4545514d9ffe404c2128fb8967b137c8a64a019402508c59e54c382b613122b4d5710ad14e7e35789089f6b10847da4f519ea2532a88cc19322324e527a8d18d20e92fa61338be904ea107c7a84ec7886e107c7634d0b9a3609ac685514b9bea09dc7694329920e0ca27b5d5fd29853d067a08e879ed609ac7434f6b9ed6099c7654f419f4e3d041378e94a12b1c2c38987171c313f069cf82609cd710847e04c1f9216151a47bcc1f29aa3b0c13b8dee8b4f169c86a45bb8306330a2d4d0950b750ade735914b1caa109471b42118b520adc10888f68b0f2b1c8ea8af0880f01442b6858687430e842038546ad5f138c1fb491b8106246ab56c22f2bfd4f2e00a93caad5703d446256a9a88e2b5a675c4a3070d33a667496a919d60dc467156a986e60ddc6df44bd88ae12f2b53c01d01aa03e2b4bc6612d2d12961a6835709495a9656a8985a3aa2c92227c44f0fd12596680843d1ad1257e4b2898512bd448e4b491d512e9425684a8324a243387c36b890b29c536de35782e298e308f4aff4bbf8aee4482501c32518e236da33ec8950cf9) (ReplayFast.packedGroup 6 0x19a414c8ceb09421e543ab89850d1a1a4c33983af0b5e1c9c18287e9105e0c8c15b81170382493c16a863924ce23cc34c92b920b10c8e22c846f14220b541fb84cf0f8a42ec17291c909e248bc08b925f11e60c8c3fa87510b162752278c56909e11f163e28bd08f2b0e1c33484a119d60a641c0833d08de09143ca8b7116ee2cdc5bf90a513d91e561c386690d1a1a4c2508ceb0532113c2e583af07020cf423786030c0208f412285f706c600043ca8639056e045c0e0924f11e60b9462496cd2176573a479c6272c7e2b0c7c28fab1dde4e1c74d42b7856e42e44d292b905ca42ecb5042b79c06357c15b479596ce2dac59a917f0e4a480c8cf4669889e172c2e28381067a0e1c30182450bee0d8c0008795093a482c32293f5022e1164141866913b255ec47949d988220b3a479c5f724160ba408b828311e64b8c23785af238923ce3228459290e55ec20889a48f8b467c59f4795889e0e041c386030c0209149dc83512d860a742d982f70c4515a61728ac3134a188c6268c7f186e4e1c63c44f185ca5232227c381067a0e1c237823d048a16bc98192f709e20a6467584a10d26432c3ca87c50eae54942278569020a4ab43258e6b17d20bf43f48785105e28042758b44889f138426f90c31772113c50247c5aaca4d6459e8b5e8f2b1a4c23788f30eae0fdc50887c507ee0b9412f8ac3134a0bf44ec81050fd22d0c3ca4a11941a2f4c5f28b4123824992479c69315924d0c3e2d44b081a4532278d2f726060e041c3823d048a0d8c92284f1093a432c3e2920b05d202d45fa961314991f16981823d07020e1c278849d21964bdc922824506c6482c1748d248d772f9c508942917ad15a648f90b9081a2694a2582e489e34fbc97b9245070e11bc1c08603048a16bc14e96c3094e1d5c17b866f19da0d2c22a86a12aa21a6447984f129861aec15888f71936370c5e187c50ad22f02479c757229a0fdc81188f2a7df0e1c12293ef093a4ff2abdce03056e55ecb58548796de2dc45b389bb0e4218d465153fd95922b2c4d9896915a62b54329812703ae1c84a3453efa5ee49141c38381048a2b2459e84a708aa45329a1c2e52d6d49b66c68dcd04f235f259ecb3d2ac9476e0ec81dd12a545fe0ef917ea38b2c3c586828b159109c67248f5f04e2404a8e1c001005a470c0584c0bac96302a74fc4a71d3e0a725ecd3fd09d62c9226ccbe509b22f622ddc0b5008a16ea60fc901183d357e6f883af270e357a089c17f0225389e183831c9b5705540c74d8f930247544ca48f3a26a47145f2466d8cda23ca68acac916f34f8c5844b61a5020a4485d4b51a5c62672577cd691a5609bc68a4a719bb236ac1378d8e94df006487688f2858f0b1c5a84569aafe2de426c8b6089e315a4538956509e229ba430c11925525b72042c0852b0512d62a884b4859f2184b6242c7859e1224163411597f22bbc08a4d25822e2fd47138d2497eb045c3124bdf9fc6355c75e81a5201d139626684e517bd134e26f84d309d62fd28e1d0ff0205305e17b91c280170edc005438f88de0e3a205c701182d057e0af840a86af0b6c8ed42198bde0d5a065c0cb04313cb616e8f2c846b169411a4cb783fa32da48ac9150001399e733961ea3e70ebc8f944098a6a10220bdc1d102f5470e39b9342a31b078c9f7421783f6085a005c42100154466040926ca20f0b548e14f518abe441a60bc70d290d287e1de8a1e975b5a34458439fab1244621a7d49b2a250c762e0834f065a0f2c2b0832900020c74179852106160e7c08b8bf714122eb4ac496e0873f410c47c8192863b0d3c2b0832904920a7418e95c30a3a17448b4968e863b1704000856107960cb48e68249073e045c1948f510b420c745048c169ea33d445048bf6873f410c0c982370b424632066c0cd073d281e5038bc7150a2f221d1c83f0d5a0e8c3b954fb96ca2db4a7d8b6a869f0ca41c340cd869e0332b16c4e9161150e60dd81c32c594736b359478952f59f45904717952e475454e446d9e1250e47f1432988da0ca43a3919121b90ca623685c106520f2c9fa82f70e2e437608b88f68e2f079c0c990430e0e494a194c46d0b8200049fa8329251e171c2e7966b0e72358c8df81b31b8e1abc3548f4f2512098c01193cb2b9d0ca623693f500020ca408b81e723221c0c38b80451a191c5eac4904722320a4a194d58908da12749fa85c10e2e0ca49e590dd2b1226948e68262a1bb4dfc1e4952d24a20fbc86e51cda39a1c0438282c1037a27fa8e6d52d0a3e06c48e6935e865311b424e93f52b121c5c4d28411123e0d8c194535f84925acc1c04329a8da0a0c194471783ce4644b18818f0e0605540ac949888db170447b935f07960dec9298807094e045c82380f308da33640c8870b0e261c5c0f29068a6bf23dc9af8116ab9f40741a68380a6bf1704ae785cf00025b8c47b935f008a5b9a9afd5cf0b825984b3585cf0b8e23dc0009043208e5b8c14e89ff0526129c0e08ca126be1dcaae7c8f72b9e045ab72d6950491573e47b85c12b9e01141e480a703065b94b73d36b2d855b9617984a702324aa400e87072dd25764b7256aba936142aae7d58911ee1704b7384a72d56410c82383cf11c64074897834b2b9e0fc2b74c34b2dc95aae2e088f72dce129cac48749053a0bdc1e7838106964ab4aa993a9252a)))) (q (q (ReplayFast.packedGroup 6 0x3e42ec891f00b20e0469f8ada9bb7038405480ad03c6377c6ed93931f81377e9bc8c569bb70b941628247015a2a34380959523223266237846a966b038453682af853a0a3c2d840a5814a23da055ce211d1d029659a8ddb04860a6439a82e30d5e038407185b103fa0abc07c8fc11962302c4728ddf235a02940558ddd21b2176404c8c989bbf1cd412387910dc937761e586e49bb7090c07080e305c60a7474185b0966b2cd447b4dcf9a6e0ddc7cb4dcb83c659c26ddc35d093a0d826afc6e10db6171c70c4d439a2e04ec6fa4d31aa5a158492a91690d6d34be5709135158934962848d118dee51c22b9c5732a01343e26a84ef147533c66ae901706de3fa209bccf12da5016602c813688bb11742544379a65e1c5c54b8ceb0bbe0de2685cae315b254c45624ca5858a091c685446b8e2e518454b85df2d4a16d42358ca49a17598cb4c8125152e1f8c0868d148fc71f8cb158ace8fc71cc45ff43798b0253dc3f18378810f0a3c04381ca9a0b385c9aa4ca5994a22c4567446b916211ac5674cebaa2e2b4a66dca3f09da2c2a1b6c36d1d61335ea398ad0967745d4a96885a956b0b341698ab4956f53848228f8e94d328b453449f3894e52f4256414f95ce2a940a78ab693974b4c56a412b967627cc09589ca996715b41044ca199c23d1c6974c799ac21a5c605801d2c1931262b78bdd0dc9311e9e885888dcf1c1438686e6986f4c2411b4c338aae46249464c239b9e30ca5eccbd92a49305e485835e97fb0dcc1b88d1697eb5574944836097d3106c6a144c18aae1532044c089098237e25f3d4ad17252f865f084e309c2290a5f2cc571d6e14fc7e046778cee3dcc76a826d1cd92f8659284ef14792f6e2b195d0898313041d5444d8a6211325ebc6ad28592f4e6ee903507823f525e8c0651e9e374a5e0ca6127c6292a15acb210b022c8a043c087056a3bfcb3f4bb98ac6492a5d8c61f1cc10ece1d98bda975b342c13382751a612e4651882d315892dfe8868e8e96ef0ef49a44b459aba344c1378d289687493c9994b41877a3fea59ec16122d12cde8ea8a2e966b090c1744a819c36580cb334a69956a0b345174a4d9a1e0ddc7524a11846e5a54a544a07940e36fc6ef83bd1bb5281e5038fd7077e40ca503c3c307823f4a500c1bf037a2802502c70b0e025912500c0f9286d15362a68ed10aa63b4a2a6c5510a9a152c76a46b5a52a445c11086b5098527a61378f688d0b160434249d98ac236224eaceaf06ee0dac68849cfa80e01aa4c2cd6f254e34124c1d69d289e5a0a479cb911d0a5afc74948ef9d9a39941368f6c8d7f17e435f47578eae45fa3cac7570f2a075c4c147d3a4e20bf23e2c57506c11e563ab917f13d11aee39285188cd3194c4e7446ba7c654321a6cdcb1c9a05b47cc42cf8bca3282144d22d05110ade2e485c328aa305a09fc5af056e04fc14c829b070e0e049fa846f09421a3434982cf255e092435d906d0ae652ec2f9801d25de19a4162834d05be097423546bb827e0e1c34a82cf0d260a6437486a90d5e097ca6042cf827e0e1c250838105360adcac485d52a5a0b3c17282e905ea092487586bb06c2006c00e8059224a5244ac246bbad2a17cc92b90ac88d70d8497785b0859f0adc09f83870d260a64ac48bb0827f0e1c09f82b725e61b742af846b2516191c92593f50c320b3a235c13f0abe129c925844b056e04fc2af84a70c8e14fc97982f329d6387a191d5c30a424e9c174413f870e0c8c15b800108de127418e830727ea0bdc09f91bf0e721b6c17181170a3e06cc1c0890b0492085c2358669923e15a620885b088d7045c23582e2842f1b6c2e385cf1b8e151c10b946488d71b6c3c88a69016a370c14594572d290a2e9f49158827f0c8c15b849d063a0c1c9fa82f7058a11bc2d780012b121754a9682e505d246440f381590e3e1c0c382824926be0e048758215067a02640e5912b27da047c057804b020a04fc8a6846b200a107c7df413fa90e476c17e87e90f0a20bc09f86bb0516283a191c3870ad20adc18e82c50702389c12492af08de16bc14e84a70cde04d4ab0845520da0c8c119891f022e05fc9914569870e0adcac485af0ad21d2433482e505d209241c082f5058a11bc253829d2d8619bc09a956108aa0ac4191850b046649ac0c2891e8cd30adc18e4569856e389a278cf0f1cea09e4700434d97c22a041a688ef29f5133e7a0864b17ed113e6dd925e869b4f8c5d6432386461d5c8bf8b6a86472f84a7d93e3140e5a044ca42b780020914300838707020adc19184a106a2305c14e4323856e17242e183870c0618042fb836300020d341918283053259946e384a708b2504c90581172af50c8e1a682b70b9a0e1c30082450bee0d8c19186730d261a3422c8817089e326c91794c120da31fc5fe84cf064a1fd43a8858b19ae10dc66d44cf99663062227c4cf11ed0d3615b85c90b8617341c083870c0618041228001089e0bdc14c9665182e478c6e384a70ed60d346b187d315763964575444f856e0e1c3018601048a17dc1b183230ce61a4c3468459102e2aec227922f298241b463f8bfd064e1ff43fa87ab0ea2162c0ff8c46889f113c267d06d18460b8a227c9a52c5e2422191c387048a4fd415b85c90b86180c30080011d3d0ade1c0833d070e11bc3018601047a09142fb8363089e) (ReplayFast.packedGroup 6 0x1b66428a3d0b0628c42ed82470bce17a44ae8a35145202fc4cc806303ae425c3ba88192c9e0f8451c833d093e01b40d995048bff17fc51c41a38ca61a741fa927d105a20bc41d885f034644f2646c0bf03ae53fc8b987ed0ef620749f280dc8b0728dc64689990b061c14945851b145e1274ab48a38991b290438289992aaa160a3b6c8e50c7e40941c64583947a1db42c18a408edb1db451e4c858eda29044cc85838b0628da2ffd5690bfd316e394948b146d1db64cc8a85182a28ba2c1c6730a1a12243a5895d0b06316c51f474b8e96122451b474b84862cda2ffc243145d160e0ed872f0bb62354468927f22e2212c428885721c2206482988810bfe152c0948a290be628d42c1923721b6481c02f83bb00ea3c0c3b6809e8253152c0ed84fd05e202f444191012c76037c028856d0b2e00c403980630b12218c82e874b2ae6490c094879898bb28a42f98a3498b728f42448c5b14820a6c59b4c5b950a09145174c2387360f3c9138c8506561ac260fc245147d305614a899927e628aa5eec23914512f0e2cf8e8c96c3437c00b4b5d9ed2099c7d14b5b84ba097c0118efe968748fcb554a978b2e084a1a0c03d0682474a50ed4ef18b5261e3318c8c8d671acc81c49299f7a3ec41db8fb8912f0ef4b1a47e38e0a53323e5d47f0f811ace35994511f9d1ace1df83bd1bad150e2858291121111e601a90b088d711549da436d94c6258452d9681149503960319698818b2e545ab8b8d2d02261a061ca1d1846370205bc57b1a89016639c85cf2b1500a64ea836d1a2d005e07280c5016e0a6402c801704761acca5580c3249e189ca60401780b2039406283af016e0a64121846b0db61acc05691b902fe4474a55925d245e030c01484591c2603dc08c801708ca41b481693a11a7e035c7bd8b451dfa4f1a014d11d245e1b8436d85cf0b8e46b41628105100e012408c802908ca4b7c3158c1f10c211bcb4c8aad0fc511ae123958905d20b9432580ad237205fc11d94ab1a620f3c06195532bfe4a02072c6b3018a039444b94ab016e0a6402c83d70092150ca6040e5818a02dc359889701ca1cd48dc94ab07a6030c62440e580b21acc062889704860b9411d91b9295649741eb83d30186201c0248cb7252a2f74a0040c5816e0a6402c824708d60314072909324221e4432591272d6d039602c87cb18b9031614c8243048e5a2ca749093047648443c886e10c96461c54b81e32bb6031407294e719ee41b4331892927160e0469f8dc308f12a5e5fc8b42919315845e847e3848e5a643f18a9688d71acc0f1846b112e486a373c34f2c1d11ae37386b3016e090c02c82c5031222a423591bf2ac65654237946088d7016435981890dce22a42358387115b277456b446b84760b1405b8243048e11bc34a918708d51b9e35981e3016e0a6402c8049112e03942a194c1016e0a6402c86e7048622b4ab1959508de3292456c0b70532016402486b303c6225c07285430186424c11d824305ca22b4aca82c326f2087a456c0b700b20b1411d86e70486091c64c489780b21acc3e5c1e301c21c1c63346e7a49a542a255c06720f23c0a17fc72b0dcd02de05b82ff29e21aca17fc243053a016411d84ab178602dc162811703824bbc8dc817f29d20bfc3e580f5196e102c0248e13070e5b1c1c047cbaaba0a4c5fa8703230e369217fc117295653a40e0924f23720a742d78105048e4ce41e7901d0b3e48ec149824b01ea2eec91e841123de54b42fa949d16c234fc144871f174a11bc13e87cd0f961fa4456889705fe2d6c4648b5c97cb02b49124bc3848612ac05b805904760a745e183af01ae0f5c1e980492bfe4dacaae96c314123cca5e1c117235a46441eb87030e02012460a8d0c895702dc056922500b102de05b8059048e53a4849824304760a745e185d50f221acc0f195db018a46fc07280c319ee493c8f793952aba2fd48da938b070234fc56b84ab2a512f0e05b90930d66078c0c880b70d66078c07280c3212653a40628243053a016411d8bc317ca22a4ac94be5809232dc149870b22724edc9b2821e978753a48df91870e060a4c07a925311522f0cb5c96048d67045c02c40b797ca019402c804518ba02dc05182430d6632c25ffcb5315b52f96b458058956f34a47b083751e911dae6bb8cd31b15124e3b58d7f09251dae7128db502de3e82373c72f164d1ace7a2829c8a931bec9c84155876e3eca052c7350dce4e7c745405991ee01649a0805904861acc0528155235a517a052c05904861acc02c8155235a02921bcc5df2a31029611d8243048e152498f80a506ea0dbc1bc829919491ace1b180a489e348245ff40a5a076035c2788549263e49b4028856d2b2202943b4828310da0a74339892f22a23b0a157c76b1b75055647b805904864d0417440a589e21524028944c80b302940f180590476038415786b300ca038405180a9015a078c1238f4519621df40aa86ed2cc21e44a4c42af81c2090c052805903c60b7ca1582af053230742d84059814a078c121823b01c2016455b82990d671acc4d24b359586540a359cc1d1f8205643598be505812ade03280e1048e02b42ea80a30152078c14e8f450efa2cd44d290752cfe247c29f8abb156e2baa59ac9a5272659fa02cc0e10476090c05280a30152078c5368b350532376c2d881fd2172)) (q (ReplayFast.packedGroup 6 0x361c3d0905d04121e8c3a887a90ece15441ba883100ce209446887292cbd318e02992dd256530a60b8806c981b06f40da818c951f028408b91bf26792846b4a9545142116ce2e58a8f0b652d3638693a92745053e0a78ae488f71fcc23d87f496731c0c38587130d1104e661e8139198a2c66614826f18c52aee5618c748e374b4409f413985ee4af409c82f3053a1c6c0e3811715764abca55915f070d2aee0e082472b8238741c3413982724af4656413997b611bc60682f7209232945ed8c7f16320bd417b82f316722d3455d8138994b4b240df82f303124cca58cc42b083201149548ccc903f207c58c8b248f5b1eb46ca42558d4609549104c9985121042646ce772612062a089c159022532164ca91b71301317684d807525850fb60ac8627057508d61f5823507d9316e71e84291fd1044eb1082c281e703cc0894c599b0a39c261bc3af20cd307e01d92e89473167c51c4c158b2e427c84c4bdd839e074c4d94b4980760cc259bc547204a032a521c7030522302a3c5c127039e135c15c810b0f1529061e29194947f16746ea4a3d84e63e4a51dc563180910060b6806c87bf3c0c985840125660f7c97a4a398ac20f142e944b38aa24a741b784b2946f48944d2476fa51a1f243d1852725fd0b46039905b0ede21cc95f809f05a219fa51ac5970b2a3cc2519ca311ade352c1b88d68946328c41b98375205d28c67ec83771fa128be83a8cd927311a26285868924260652516d58f080128ae7fc9028945345f488049998e6e18124aed12f08d1235606e963b0f2922de45b90d491a738ec05548d180a211e2453c5572595221e56d8add12d62b14abe8ae490bf217c9928262910b1abca07485f9a76064a41dc45b283920b69f88950902f14e4299921319251f6e81282488b4b091414e42218442086c29c85a505f21c623d7c06521ca411a3c3c7130e3659ac71487e28f0700ec96b90f88eef2b64562896b2d022b8a3b6c69324951d7696091e70cfd1d2e874953f03191c962ee8c8c8dab1ab439d82e10dd1196eb6d8aea8187030cb2045ff9dde39c41378eda8b072d2481e8b9289271c14246c1bd02b230da238c193092601b2229d0b9252a48e21f0c31508e10ae60a6916c835f20648ce41a98d0a235a036c06d133104e61268c58825312248ea407780c61c9436a813923d901b60368a3d146e122459b824500ee25740368a3d146e122446a88d1147e1cbc93f884b10a2215c8709053110208e451485df2546487460a8128827b049478f4139834e067c0d4813880ef01b43a58a3c80db4a2c036862d091a28a409e8a39024e28bc2f58a410b0625741f080771462018c920878720a61fc203bca2f027a28e4036862d0bd629042c1895d094601dc46b959b147d01de09e8a3900da18b451785eb1482128c1f08077024e1fa44178453067a0e1203bc48d145204f451c806d0c5a17ac520858312ba02f40ec82f1024e140446a88d10de61bec32d865d1b361fa43f687e50f0a06bc8708883045601dc15c81d9024e4bb48c980e900ba017c3d792428bd7076424194d68b07091c51f813d147249345188481024e160a036c5eb12ba075c09e8a3900da290451b9569145e091462d8a3e8bd701b45208a37027a17fa036c5eb146e04f451c806d11a60a6c51791ff058a51b4516934b0b86172487688168bd704f451c8a3708ee049c51f829b145e160e7d7966e892f02f42ef90bc891b04f451c8239145e1234ab48a36891b1234aab8a40891b04f451c8a31090208ec4ae8239145e049c92087850fd2235c11e8a3e87c304f451c82b988ee28da09ec13d1482050624f95c8827b050451f8743027a28c424e928312ba075c03682b9146a1484517872d060a1fb440e8141147e0f8419e91a5047a28a21f0c13d146212741c242b9893a0d2c8518f4307e1050615c8a2b0caa050451794ff0fd2226409e8a31093a570c52190a7146d0ae60a08a2f29fe1fb440e813d14621274a189527067a28d486d95e512b9050609e95b3146104f609e814112ba0cfc5178c1f0bbe2f720a0c497048e28fc2c085df1452469c11f8a2e827b05044ae8247147e160409e414180c6075c19f8a2f028228ac84494dd147e1e1c12090530eba28a20a0c33f145e1d1c0f681d700c601b417b955d0c460ae405d80df0eee1e140a08a36867f075c03184970e5a55b48c0406d8b0628c40368a41067e28fc12385e712ba28d44cc806303ae425c3bb87851f5e1f6a19fc999067e25740368a410bb6160c51894f7110a1dec03181d7217a425c05e8c5c867f01b45208583146216042ed8999027b090c4438a2e817f02fc84b833f0ee901b6382871307c21a5c09e853f0a6601b46428a3d11a61924941876c87c3266409e85eb146a321451e858314621c6c3868705093e28e4453848c827b04f42f78a350e0a1c6c386890b1332321451e858314620f8424f8a39091b3ebc08b9668827b26646428a3d0b0628c4382871311a604f434b8521003251b41748faf022e28dc2468e24827b26646428a3d0b0628c4469846f093e28e451b8127105a00645218faf022e20ec72484eb14663e2c88a895d146a018c0eb80bf0f0604f241dca37147228ec68795371ca520b6237899900da28fc2c18a310e360a6414d8017145628bc92d895c87c326642c18a311f5e045c51b848d1c8d) (q (ReplayFast.packedGroup 6 0x29660db8a589ca706dcb504a19836e2862661c1b7198508460db82108a8b06dc2a24e3b836e5a42719c1b7243138c60db967e81f306dc07c4e29836e4a1a502c1b71409389e0db95ee9c4b06dca4845a3836e168a1d3c1b7074d38860db964c9c3f06dc8364e19836e386270bc1b72a8d37a60db8de8998b06dca154cbb836e4852658c1b720d131ae0db90d698c306dc84e4c51836e4162626c1b71c3d30f60db8e30986306dc658488b836e222a486c1b7121910560db84148a0b06dc2824099836e0262485c1b712151a860db86a0921306dc4844901836e240247fc1b711fd23f60db88fc91f306dc47c48e7836e239a462c1b7118923060db88c08c4306dc31048af836e22ba311c1b70c451f1e0db87c68e3b06dc38e4719836e1c62383c1b70e0d142e0db850a839706dc0e54c25836e44b25d4d5fd2d722ea41ba8fb5229930661c28c0498270dec1e64b2d88722cb20afc0232426191c0af83ac97d706dca3d80232d4d2b7e56d8add17d62b7a608c1d72379301e7309144939707648fe42c980da0b244e54c01836e4bbc06a88f8967b09d4b5c470f8e161c3a553c231167915261218aa6892312442c08548954f0a6c14a8aa697f70c1c7114aa795e62a9c4db8af512da049432a872903ae51a457541978aa2065a4fdc1171c4526860b38109134227ea5b8c4310866393a494c92b016907c61b181f0912f24a444b8ff50762404211ad2592bfe08d25b6c3c72b692d4633d8e4e965b10dc7274017836e005a1d2c1b707492c6617582f1165929b6b23851e8f5b075c8b792408cb7196c03642f996be2dc42da8b6c85eb3df47d283db1d290bce2b687ac84470dd480a41c5a3d60e020dbc1b7187906fe03a8595219106de0db8a6d263a301c0e28bdb17f609b460041b7838a301c5368563180a4c745ed82f5036e06fc179818d044601b46088c3102e60b8c6124223980e158c0e28c052b8e32ec94e87a90ee215441d7803505ea0be41368c6b182605bc960878318a2088c6304abb806a0ddc1984a6d998a2c6461e4711aba214d49564709a42e4bb217bc56d0969071e072954a838b30640e282f5038e0bcc95882f714da2aea17bc2f725620bcc14e87112ac62d4460380470e220bd40e3870905e6158c19d86eb29560b8a60ccb5125a2301a5a8cc1921be4abc2fb8363189a32ec2b68c3d0aa24b942a890f8843b0874a3e8b5098ff19543404c079976301c63f8c3d189a0dd42b682f30969380e02880370a9e15b41ba8c46971318749564b8388aa4c1a4f7cb89170627bc244967a9bf30f9c1e94815841a468a2ccc599221220547aa4ddb80a2377c33d8dda9bbf0ddc8ab4ddba0f224ba1d9c5550765375e1dd909a9bab3d841ba8d289b770dd4b004da5a90644da491c1e503150a1649182850876108c80f44ab86de014c2554d9b99ee37bc0198d129b1749a433194849b0b028c0be8f45196108b62ef822c9aff0a64aa090589aef44e466a436b8ad60dac2c44d6f9b920f0c8074d3b9fe60edc80744098a7e1022687d31b20ed2cde21c8d0e94df009459b41458aae0512521c55529b516ee2a794c48573135c15c4139827216ea272c4df09c90846380821094031ce42b747958e26290a3abc1b1140117b63ca850d0ead102e388840a819717b4065492b848e29ba058c0450162060c09c892a9a1b329cb5a4bed8a6a2fb263dc46f2d9d280e2a58a02941714345054bff91b6343225ec4bd243116a62aa85a882bb0bd40ae45458ac64c12204c545081124cea7e893294331cdc89042118e1a084248dc13924491bfe1c78e3285df0bbc39086550dfd0e9648d821e874741e48ab425b8092415a042c3ab010a0e9210ec1cf03a2074c4a84215842a2ffc9638d3b043a096c82c421d97fe08542e785a103f6087410684a8855f3afc9fb8eac84b708c42d092511add0876537928b0e72085469d8249258e08c42854215a51e06c49458bff093a173c8df85a103f6085450c821d18f61dcc8df8bf92ad630a210ec7730046103c5fc91170b4208741f78a6f0b5e04dca314215842a0f14537813e842b4a2c537824917fe29bc15783cf06f60cb494781b5036607ec10a920117fe0e8c94781b303621ce424e84a30b9e46fc963811704b6040c11896a084b729bc156825b0c8e0ca2157d1bf24a201fca50937f07de0abc1c04d3b8d5e55ac88b8d3b0ee52ffeae1851d03ce148453785af22d22ebc2b0855f13ba47845ff911505d25b2c0624bffa2d22ebc2b089dd0abe56245ff912f1cce2b6a537d2c714de005a6b7c21f2bfe34ee009954c94df08ec63d855f22d229bc9258b3c94df07ec2af87350b421b5c5378b3d043e008c14c943697c301b45f0962d161d34c62b0933e9a2f0b140c99676966b0b9459a4d0f876206e267bc035007e33f2669c13b11a128f67238a3d1d7533361bb8d5081cb03948914cad805e02c481d4ca5994a3afc2a78e9c994b15442ae8fba98eb09e47ec4b3b87ae2b5a50cce77222e2cec1e94923850a396a418c051006e155449383750ada1fccb0093c721de286482e85fb03ae421c6ca44dd8baa1e449928923016905161dd8075251a05142ca83bb0f06137461941a580a600d423c81ff1172069425981d70f421ca497d959c841300d46c387a30ea215442b68375189620c4104848f11a108262b68051006a) (ReplayFast.packedGroup 6 0x4e9c615842f09fa04ec506411b983601e408d8c8122be2f6c1d7837b181232f46578cb5187e045c0b384172b1a211a12dc7ab253a30fa08dcc9100f213fc28084fd1902457c1d78cbd068620144018753108a20440ea8cc10a9632d408d816709ee1af43228673062e302208dc04909fe140412d9063023632a463280e70809105e03c84ff09fa13d427b84170d7a10b66558ca8877f0d0c1cc8c0e87730dc42a78326876b20441c843998a061404acb4079998e01e460d8c3f04f230ac137827518ca42bc63b4393908a1fe437a43698312246a03cc079198e330465a8c3f06d209e4615436986d232bc363850719020e4c654839919220dec3884369872632a42168369108a21d413a931904de31dc62a894118c90e662818cbd145a30221c9ccb50786208a1b5c0750a0613fc1dc95a30d950da61e195aa835b1d34431836a833b06b41b44079998e067403c8c81077e306a03cc3b506c60674663807906f6306c65e8c910686200c40881d5271626420eac3af078a0e4c64e4079876a067466384ff09fa306c6578079075e0f141968c9d196a0e4c21688130ea62114ad786cb09ea32a4ad88c2a80f332bc0ce8c1b0ac20ed46638437193a01d42ac80790cf632f203cc3630a0613fc28084fd093220d441b87ff111a01e41cc8c550a4a14ac0ea8e6e8ab310d49c58c2a886f32bc2b08cc709fa167c51c8d31048e1cdc0008cbd25be19ecae18b22876b16846408437198e156437e86d507691e5e1b38cbc8dfb067460d4437886e3272365c4ff09fa0ee4ad345a1886e067466385611836327465a84ff09fa0ee41c98813108a5744615843b2b4d10de0ce8cc718360efc5208c80877f0efc35e850719690efe65a84ff09fa244c1df84370a0e1fe4365884518ee13d40b387968a0f13fc27e8913077e10dc42143b5876a0e4c406938889e7306c65a83bf190106b68508342833b13cc2d0819d198e141c0d692d107924be428084fd190246b45848b1315e20c847638ae089e74b4464e8c81198e13cc36ac437196913ce2838c5500f2204c4228cc70b4206b435e8cb509fe13f41d884f2835b17541d783c90796315464e8c810dfa32d20cec5a10a0e023c2d78cc709fe13f436a81ad12521af40ce80b5075e315465a8c9d086e01e4ad084f2925317541d78c55196a327437ec43700f21ffc3f986f5927e30fa0d6c08f0b5e06b40ce85d5079632020d6d59f1901067637e84ff033a06b437a84fd237e2f545f990c7132d1b562d0850725f24b6c1e485d5016a1b54b7245a1a5a230fc6408cbd0a0e31541238cc70b4224a464e80790ffe1fcc13a8c77279a32d459b8c2a9253091c1e4920b0169168612384fd12ea023c12281ad190232f412386f509fa396c09f8c0906ea2d62283d251047a331c2d7808f125624a44c7807f0b42456c2839327132330ac13c8c3e931f1bf4281819d035a1bd427e8991218e2f3a494d2511256023c2d786fd0a0613fc0ce81ad0dea3ac449483c907de332c4c790c717993ac611e9250925324a48df85d4999720fcab54b41807a0da62aa9274868b140c280805306d20d12046d093011905565a081551f9d28ae5158fca8d13157c48686dd0d111036665840c9a7734ec80a4eafa41e42aa752c15905b6063a74fd25904913a6e69f832f2a453a667278a2717493a5646b948121b5396e0ee953a9bbb02641ad4db7a37e191260ccc190705324e1c4883e972b28340848a7e926f155c8c481fe8257570c09589370d2612a474c876d2882112a49bc12b1d321db434991ad0002510494781b324264c449fa463b8002092481289fe850b1bb46db86e4842f394414295151c9d04ae10b91bf0256045ca2087390c761abc37486e5078a085428f94c903623a5499948c59b8e302a31dd1bf28820b8c74d43298be2092210bd493233504ae8d68001237e510439c863b078a0f2c2e6851b0a3e06c40d981b50256085c196963306f60ca410a86db05c6023449b9200842f085c56d412b8e7218ec28d846f0b9a085c8df9441118a0a7424f8b5714ba27c45ca812b28dd231639c851b28824fd231dc7391cb5085e74c91ad00021ce41b1863b0672005410b86e51ce6324c35788c5251e06cc94442178e72147c0da81b30b9a51048d68215237e045c31d800111ee092417185f1042d18ee39c9441237e3a6c17186af0dca0f148d685cd04920fbc28f81b50362171c6ee83631d32000435e8215229256e481d85f10a8e181c311829d0ce613eca548cf1055e156c31d92e7112117c62f882369d3746b4a2087390dda5424b3582490a3e06d410a823685534304154814b14f93a662e787390ac6396a74ad4cb026d3a3e73b89fe9cb71b9435786ed237e51041714e51850a396c72784211ca1364e83585bc9b0b364c98b8e98836f06dc6c24d7f836e35fa132c1b704c92ce60db8b388d1306dc344483b836e20ea744c1b71d1128de0db8a3697cb06dc5f24b43836e2d0a3d7c1b70f5d357e0db8d5e8d1f06dc3474e8d836e5a8a373c1b70dcd02960db80a48a8706dc2a14c17836e305a043c1b7010d3a0e0db8e828f9706dc3e547c1836e1f02745c1b7240930760db8c1c9ce306dcb5d4983836e260a320c1b70c8104560db8114869f06dc1a74e6d836e544a733c1b7211903ee0db80fa9ccb06dc7624e59836e550a25ec1b70979)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67436c8c61033a0b8431e863f09360004177449b833a061c0c4869305be18f48df80a9014602b40708cc51c6218fc19d89dd070e23b42ec945915f9007e112801f20491266009937c890b08c4a47419d833a47bc357848500fe526c6304485833a2e748f786af090a41240e0949b237512160ce863d02b21abc032863f12464eec630902505df178c124419d8536067417784851c4e39da242c2e70d2618fc8df8485015a4b341c389dd28be552a242c63d0c7e3a0431d42ef833a023c14d82990d261cd48698065237e041497792a518ce05f402281831d4e03c44458c31017617b47f296992246531c8d580dc833b1cd4032863d0c7e067414d868b00ca18fc3f181932086070411094f913fd015e02b82ee8347015c0d1447b80ae1afa227c0570ec510de02b907a885b015ca0d441980ae1e6a20bc0570eb1101602b879887ff015c44443fd80ae21721f5c6df0db2142a1dfd41120e90ee62588d92876b1abc64343b18ada11ea1cdc6af28a50e666e390ed05390e4e18e84ac825326dc5788aeb02522b1a1c8cad7090a51821b5c64506cf46fc25643458abe57aa1a1c72f1176144a1a0c341174629842778b928683299c9eb8b9885cf01e439e8247000218f431f819d8bc618120aac155145501e603c819d04b71cf434589010d26157c12380010c7a178c70b419d921a01e696880788237389417340798c021cf4123824500f2188c08d85cd027e0a6468790b908a6098448f93cb2416160cb5c941f04f2289a08dd32501630a6460540798c02091439e824700f21c2c08d80b1003a1ef42e685cb033a319c4d2419d8022091c00082e527ce061c04c8bbe8163046c0588079048e04fcaca870b047a091439e8247033a326c2d8419d8c02091c00085cd0b9602bc05390ff01aa00b40ce89a503061c1a0cec24700020b940c38de9177d046e1238245023502c612382450162046e05a85cd05d228da058c079048e04fcaca8601048a1cf433980010bee02c41d783c90b9a172c8c883eb094a46643588b3505ca396456d95fd1cd6162c4359539089d02c612386012b4a02cc02285b080f308f492882450d42197c33094e3151a0b94a604057833a324402b80b11902046c03c804702670dec8e340579812015c6578c3f197a096c615813319521154208826d18c9096e6048cbd06ea30fc02b8caf00f22e241a18ca9083e32d2099c427228e2282058ccaf00af32f402b80b102763022058c057016210cc020850109fa0dc49b183b88163320402b811b00f2140427e8563008e32d4217834106c6302409d849b106a0cec96890370ffe0ebc66083911939015e61580570236060c08b405780ae02c408d804508de01e409990571902158c5ed90370a3a2f2cae595bb02c504ce058811b008a05f49548c81023601e42b18bdb206e29b42628bca816306746484057833a046c03c825b0c3a30ac022912900ae02c409988c1068a118c639818920ad04ce08d80790c3a44a4099800101ee0114977802c868b046c03c861d225201140ce8503010201fc9b588c108c6317c64a8c53191e0ec444940b183ce415a02bc11b008a015c058818320ad015e08d80790c3a44a4099800101ee01140ce807b005a015c64840b1823601e430e912902660d140dd807d01610d1603c861d2252067427e81cb08c632542158b08826703dc02290572b9605f40c1952b20a204cc0e5425b985632f460483710a9e00dc12d83270fe620841a1811b09fe140462183ff01ce319a1a1c54f006e0c9cac687fc84b71064654419d981232f40ce8c81068a096c404419d833a0d0603c8563180a046a0cec3630236011c03c856318120e649689067206e200c66083af076a32720b9c55f0dba171c48585468237046c18f807909fe1404279819d19820d040b98c770dc60d0c61f8ca9127e1fcc41083fd0c0e4d120b9c341196a046c18f84f3183613fc27e8173072613d21a1c61d189d0d060ce8cc1196a046c03c841f195218746278c77196a306c0b9811b083e32a42158caf068630ac03c861d255a324418f84f30f2e30fc08d8c1b0a0614042ae88e106821fcc00295a8833b32d408d8343185601e41b3842b083e32bc654861d255a32440ce8cbc86cf046c18f8cb509e60d0c6158c1b09fe13f445187f9108a4e3c27a419d9836046c01e836703390d0e65e811b063e306c27f84fd0a9e13cc65a843902de1fdc9b6411b983601e408d836319022f6c2b1839b185632f419c8c09068630fc00a836f195e32445c18ca9196a108c0b783af09fe13f41b584f5193a211c1e287ab251a33021cdc0791902158cafb811a868730241bb8cbc862f056c0eac1e70319046e08d8c1b00f2320461581d5196a05bc18b95c7183632d40b7831700f2140c27f850106860e6c53b8a75093a57721cdcc1b196a05bc03c84ff0a02559c9b38a6b150e32741e195dd1982578cac38a38868705bc27e89a7021a29fa18bc0790ac6140c27f850109fa0c5c196834314f223745458a89073642fc9114343996a01e42b185030a02555c09592cf1952108c539956714f50c5e28184ff09fa296c530911514bd07560b38c1b185601e418b8caf181232d40ea95e3187e324465e958f077d07561d783431082211c3ff87ab03aa33049468c3e868701e427f84fd09ee13d435e842308590c5e65a8c0908de) (ReplayFast.packedGroup 6 0xf5c194427d8dc6012c83086e305ce0a24025862d07ae22a416e82c50496087403689b7158e04243e9827c86a74b1416e92ba865322a4a3042e78512187c0fe856305ce098c12f9627002a008c323906705de0f4a173c5630c3e07f417385e30ac6579a173c61f0ac60b9c1f5868b0c8d0b9e30f82dd0ac607f43ed42898dbe1b64025861f06520b749e5826105ce092433682890ac629bca50428980960ca49e5903f05ba187c13082e7055a0924b4a937f016a023ca0486df0db20b1412583cd01020df4635837f0a360d9464c8289023a58541a9437f8c5a11bc69f83bf06fe258452d952f14950dfe1bf827d193e278c087952f17190efe4fb8a6302120dfc13e437d870e187c13094090dbe0e047388b83023a4e8a173c61f00960ca49e5826126fe02d416e82ad011e502436f86d9058a07f431685f705ce3a441f585db0bd2178c2f38563207e0f340409419195a0474a25844706fa0e9e1c08b83070d0df614183af049631ac69f8c9908de0df41bf94e504f90dfe3e787cd0f261e243f493d50056277a1bec96114ca267c52e8a4b148a227c086932b2c021634716435393ea2e3c5e0810f0dfd0ca630f804b2796098a177c6df0db2226c87196148097187c0fe80b900960b8436f82df2c4e098c12f8023003a04b417783291c4a09fc1f58e912a92205c1d6432980960b7c30f962704c6008c177831b0dbe1b642a1431b8c3e07f48b293a30ac64312177c04b0c3e0b7c131825f025a007401190752c4e1b7c36c82e1058a02e48df82910a862d0c13f8e2505de18ec2b1819d07aa4344a3042ef8c3e07f42f185e70ac64074868812884ff08cc13f8d46843708bc10d419d88de3ea2025c04b272e0ca4740870105de1c340ce831b0c3e098c299932523363a3a194c19d00960c6c9cb85330fc64ddc0c98e811d1d0c6e30f829504bd09fe2f380d480970674299861f0d5e012c0f28239052a260a025d1ef04fe012c0e0807f032509fe05c819d053a095c2b1861f0c5a449413f91bf0bda2b2c56787e115a509fe8df80b91412129c8ea83870ebe46fc50484a713ba3ff4aac8b9f07ea2e6a025c0b9053a0a4412b86af237e187c125862d0096104c1df90bb26ee0c6c24a91d5092a1c7c1f985ed15a62b2456889b30a321244086884f0f9a20a413f844329a253ca18dc0b9033a158c8df89f313ba0e1c570404b8172067414e825723de05643578563237e07f48458cd9095a0d2c1a9802d0096319c7b38e130251012e8f7875f270606742b191bf009602bc44b812885df22149cb819284cb415493f41b7944e507c1399502833b02e492541738dba1b5c371855f010a142c350947502e6064c0ce861f272e007c1ab911d049106760ce80b90dae1b74042823b0abe142c350947523721f2a0cec6d7010a1b8c3508173032606dc5ed80b9237e06741248295151e2774aa741b78dc605cc82181930dae1b74042850b0d42157ca3a94ab036e007c30f819c836f09240f2870724a604fa0cec6d70dba021428586e30abe1a8455381732086411c05c91cf04720a720b9c6d70dba021428586a10abe51d437180ad0796029ca4d91ef033a06dc09f8172836f187c9cb801f1d0209240f282952829067636b86dd010a142c350855f28ea0f245ea80ad0dc61874952801f1d0209240f2940282e702e436b86dd010a142c350855f28ea0f2c1e491bf0d7a059c93484ad0635021604281730dc606dc0c9915f04ca067438980650dae2f0c3449529027e22b20b9c6e3010a1864032855f0dae02e48df85c724c205cc10684a705de28e41be83652a9d0bbe05c87130dba15140db83ce84cb06dc37193ac836f021430c86e300ca02e4132818302fa011417780e1186202b40db87af25fa19c2177c265271a0bbc95292db033a1b8c032855f017246fc35e81670652171c930820d2092129c18d432984ca4e3417792a525b60674042855f017246fc35e81671b1204e48f793970636117c253431b9ffa401c7f78fb725c23d72132c6e30e26157c04282651b1247bc36b86dd0a8623ca132c6e32c623a0417780850c321c4c032855f0dae1b742e3926102e602b405380af041a151c18d832924ee099402d91c2865302143718e810b8e02b42af80650c32151c05c81e5049217c4ab5924b17390c6e9a78415173a079473b832885df186438986e300ca2f543af831b0b3e15d433591f503260f2445b419d81721b8c032819d0abe171c10691bf1411067630c86e300ca157c05c819d0aea484c2a3419d8dc60bbc23780b9237e0dfc93440858c321c4c37180650abe170c50c820d0dc601942e185cd048e157c36b86dd01720bbc45f8385033a11cc042419d80ca2f549ad828b036a560a042c0852a6e310205cc63f01721b5c3718065033a170c87686a0833b02e436b819d18c10bbe968938b0325067605c86e300ca18f431f801f21c60e340f19475015a064c94d8b810932056c024901c817318f431f82ef0936007c0ce8391071a078c05c84990bde0e9c5a693a3220a201c1eb4391848e00042f1419d833a0b7c24d84850db218f431f83910bca16b21c8c19d05c20bbc34982c5237e13cc1c3839089e718fc31e849b003e0e34177934107a6457a1c8d0d107aa0e4205cd5db01711296ae98e9e8937067436c8c6085df067436c863d0c7e0bbc00f8c6085df)) (q (ReplayFast.packedGroup 6 0x174a08ac6932489035636b8300819f16842c7859f0b5a033c300838501aa482c120870b0229033e09f856128f2066406783850483314425341158b1e04fc48685a10b3201242b08001022e4dac08a86010c0653041838bbf05c904568b481990b66174482140d5827e01245fc8d312c52045411e924f01a90456add8241061604522d9d1692b1238a4186863a8b5b163c09f859f0b4216640248561000216b42e2820d10c116b609f890d00921584698800122d2033ca1c96790a0216cc71445a18b1e04fc2cf859900921584698800106f624342d090bf06a216b4b11866322d25624a1c895c8b5b07bc2d686030a0116b609f890d0092158400085ad0b8a24042d9c66f0b65174618393b68b674d1c18e45ad8ba2151c30086211d5116862d0858f027e167c301856100920dec2e28245000224349b5811925be03c4a5b45a18b1e04fc2cc80490ac245a4a969479212a0c1c1858b81022d167e2c7938b027d166638d858f848e17545f282472d122d822c1c09700d9110e22196168aeb193c34d862f0e420ff49d7455982fe06140e54555893e4a422a7c0432151150e020803f27bd14ae9e489fa8a4b025c950451981ea494a262d65d0989028e0518f451c49141e7418e308a07355cb6c900e86131a5418444fd808e419c02385030a0e13f2289d36b2981141e0c18c6711f203c4070813889fb23dc28192cd0a6a011c1aa8017264a13f2281d2cd0a6a011c08b88f727c202d499084fd18611406186874889fb48c42d844f786de392a1aaccc5030e330a167d5e306f60cbc1998531066a00441af84552a160b3a045c08b0d6a0e2a167ce451d7209e480241ef975e566caf295c30baa45a4ac484f682c71ce42ea40d58c02180c09f85c507960f141968561000213f4611858f0a8e13dc167942d0e1616cc1aa81631c66008c06a81ef184913f63008603027e17142b0800109fe0ba427e44ff9ca618849d844fda8da04fc1e583c506c616bc7ca8f8d1e4634dc7498ee71f223e5c6d9821d0962166401a8331163e2c1c566869f2a0d13de09f80cf239606c4acd837b241617dc00084f70e1616ca27bd28b05d20b041648d371d263e5c2598f86819f04fc945955707960cb42b080012b1245a4979831d049218ec0da80cf05d2147c93c870309eb2ffc14e44f3903e21f458444ef808e2db208dc6b70235136e3638f94897f19a44e9865d142d12f605e80df22ce477a24dcd7d1c5e0f047264449889242621a4c5570f050c0636e850a84c70794752412d855a39dc03f93130a7e086c13194091c6200540968c31069106b60d683008933045c72744858c72393a1a1c10b09c60d0a22fd2f724890fae34583eb0c7a18fc8124443821a043c4cf441583ba075c4d943ffa0221b2480943d1824e50ca042d1e9010a59821e4c173063902fe09381d700c602fa01ec3c1007a15543d487a50ee21fec43988cf10aa13bc33f43bf898e04749d586b0871f2c849f18ad086ff1fbc1ff437dabe61874a174353a1ce2442194c3830ac6306218dc72d1cb50bbe177837306e235b2177cfd706ee3522173cbfd14990a469ce8b2485131c2c3318c1684fb1b1c4534261877a3af211fcb2d16ed07f601a941683d3091c00082e50e1e4eda0bbcd5d0d8e356a0aac4bd1c6623fc42d8457097d03f608482d31c4503e612180a10c3e18b40aa81e9053a0a3c07e808f01c6038461880f91c621df40a38165207e01b4a2e8e23144e2e441c381c5067a07f4237806d048e2c741698ad1159a26cc39484d7194605dc565878f093a213489f96de83fb0b4c56440fd83d2187c61c81e9047603f4aff829d051e055490983a503c607ac1e890d10eb601b45758ac72d5e2bc207ec0a103fa187c9cb826301fa4eec036945d156a388a0fec6af21260b020f4c0a10c3e1a2c39a829903d10556050861f17721cd4345815503d309847308023069d055614c8bb8820338d471c83c31af102860508101070e0404050861f28121b8c0fe856305ce191c0aa93bf04c242e42299609002a008c00e906718620f4c18d83eb21da1984af4838482ab187c14c86468203040414c81010c7e02e436c80a10c3e1b7c82493bf04c242e42299609002a007460b833902aa01b4a2e8e3f15bd0556080863f0c3e098400a8339014242e49df960920920e3ca58410182024b1416e829c8203040414883ea82031b8c0aa82e70512012c08080a10c3e5024208811d03d2098c011831b07aa434455c41e9858a0ab416e81e904922844239811728ba38fc44341e9ab3627748fc41558dbe055408080a10dc64a0c4fa861f2812191c2b194df051e30c43598b3a82ab040405086df250627d430f94090dc61b640fe890b197652a40f181e9218a0f8c2b189dd079a45d40aa84db13dd040605086df0dc61b6430f81fd0cde422c91683eb020241d44858817082620fc1f1823f048e08ec2fa423f8cde0fac050922d211641d430f8101082620fc1f186d90dbe31ac00d94a50dc6191c2b1828907ad028636f827d230e028413e83530c3e502411f828f186108fe13e86df230e091c1a9861f281207f4194939704c6589caad80150046007417781c5047e1b7c37184a7102e19bc9e283ea847f08fc17142ef8dbe1b8c36c889b21c60bbc81683d320cd0ca6349861f04fa1b7c8c382dd08de1b8c16281c506f6) (ReplayFast.packedGroup 6 0x56c88a855515fe2c9c247863328e21a0cabb86f70c9e19445589267026a152c0e586d323ba2a7c0638977274e127419f8ae282cb01b40b28b2905fa2b4417f8b21161652549ff8b2708de572217fc4e90ea50bf6036816516520b64183852a8403090c4bb416580da05945908b0b128a2b4414d806d02ca2c84585894515a2122408481cf164e0bfc31b90870e2d05960368109022e05941008bfb053a127cae142018e0e5104568416582ca1c1c14a8ad082cb045c036810917f614ac337811716161ce40368109039e2b4417182fd0d5e08043f6850b163620742ed816522ea0e248d689770cea44548bc8afe8ceb25dc57980b50cea336c6c0475387ee2c2c24489c28e2f0a54558413d827a0a5c55846758b062bca2f3cec11b1a39f475e8ec327661edc98c45a5875e02d46e145a392b22bd22b2cb0b161e16d4575418f83ca056c4718045031d13d6ae391951401119e44191a104550ae615c86f707a10e8605c87350d2e119489c435180fe2d0a194c4fd070109fe05c8eae830731141c5417d8bda448c6758717017a235482988510fd6206c9988ace8273403475d82751f25011613f829b04fe060c02288f9027202e49d5862d005a4aa408c8ea702fa4e9c082835121d60ca45ed968913ba3424a2c8fe11d7635540d2900886a3060c02288f901c205f4124427f808a4aa4022936b005a4e9c0c4827f03820a740ce835100ca0214ab8427f848600b49d3804526d6070413f8a0903120d4439d8c9b075e3d040b987e30a8a19d21a8c6451e8109fe0c48183008a23e49d380651242119c042864501c208e4600834b24d23d020bec02d008a05f495489212116198c2d2417d848a060c02288f90232179c0be8e912b8213d20bec183008a23e408c85e702fa466c0c48245048e00b49d392d100f21c6c4ee8a090c8a2e94a9a8fa682fb091c64d402d805a05f4253804523221c0c3a384f482fb1a4c09cc0450312144a097c24700f21c6c254402d805a04bc633402d808a4aa40be8c310ea601140c188c1031201940168987095a4dacb61823918020e0427795d8805b05f46188139030623043a9818900ca116c016830d04fe12b41bd813f18260d2c1a885a3075a0e849ad933d0ac909fe14d802d808a05f4618936b0312060c04c802d2c7e230408c81cb0ea65b0c13f84a10d261d6412480792b811d66b4a929f2d6d1d4e022849f26d64a2c2254679926619e23a4cf811dca0bdc699473d91ee1cde6bf85b08c7318e456d43b39bee37947118de71bda0a841d9472da0323fdc76183491b991c7e018875c8e230f0441842f585ea36d2387c117193e388c4b4870785a601b237fd44105090fe614a83f8892f2bcc4b68ad71532125c57a46fd8596045a317c62f242516b616685ac86930eec1a443d188ee0f4205fc481017d1bd62ab90988d7f00dc6dd469b8e161afa044c5a30111102633384088437004c34d40838106086a373c173009507f602181fc8d0f158c34345e7848e179a36ad66b1f851b4e0fb8c148da3199463c46cb8a762fb2110c31118c5068e26a81a283f707ec110447b8bf611ea35fc70310751ade23b878a8d6b173c6af405980ca0162014c46f00511ac61d78bd881f703ec61242e785ce421220fc6b11cc638dc20f8e548d633f1421c90208b3b05cc4cc45778b6a13aca519518834f018cb2881a70f59130e2379282883b4e5442f437f96861b9a144c2890d2d0d1630086a10aee28fa0c6cced0ba104560c691950ac20cec00a92cd271617dc48a86030c0204542e18a591c660d1409b8aea868b0d140b98c2883bb2b1c57a8aed15d655a44db4115831a180c8ca85610bae24042ce92f71a624e2c1228601022a07bc1c281dd09861184a1641dd9d1a203c8038e491ffe1074b394115831a180c12385610bae2404326859d26064bdc698833b002a4b349c5823d048a17dc48a8601059e04540aa9629098604dc4c48b5f17662c6454d8ba71756345c0ee82fd0e4e178434e837e89ef13dc71e4549832630a20c6c561066615848b1818d03de1ac42b092fd28ea17544ec86b71c3e1ad42a495928d6f158497e85d50d621adc0b9806d2b3e05c235bcbd10b811ad63318549212a0e120c6c5d50d6215843c8938b09fa11bc4ec85490c7606f40da928f031a01b40b882c528c11ac690884fd2716424caad806d002e1b8c0b8408d804a008c009905101191a6e011807f126905763578dc702b905868e4924f02c21abc01188c48ab7156c2ab90188d13158c3b646799a8a2fa46a5467593ba57ea336d191022d19ae9d495bb191519a6018803b1a25198633090651a25198601a803b19cd197639a84650a1518be08b80b92bf1188e14282e88c43158c30f83908037004c00d81c10fad1866093966e8bd32e1c3c68b848bcf17a42f394448c0f0c4c0df4499a8ba12622facaaf27c62a8a1fccb2107f22c9a2f7cb0d16122aac9f989ba8bc71cb43948ad08bb31c84a1386d28b671a7c43f86d08b5b052c91945a1a7824f3a0e2c3850702071483386450c3a04aca8f459f9b663a4c7cb92731e4516662ab876e805b0194898807f02fa060c65b802d1d6e08bc38345918c3e0284324458f86ee376a2a0c377125d06fe018854b037d10de77686750cf2164c2c884368a6f4ca445044198762244a180c4190f8608aa120c5410a6e))) (q (q (ReplayFast.packedGroup 6 0x517474c402b827e00040b185af0056019439c91bf0b9e4a3c0d881b5042a096410c815b053a11940a096e5018a540c69f94a91c3d09668df81168433247c4ff863b239a18a4999415b858a0ed4374406580560a7439f91910dfa0ba4a36945d1c4500b616582e8805704fc0b183af05320a2c09a832300ca00ac0169503174a3e147d589071a7a3bbc02cc3b1109100ae0328059064611bc1458135053204fc0b185af0e7246fc2e7815b1ac61ba408b870f25120ed471194cb20de278c48f802b2d0203143428bc880cb0a2c337800102c608648df85cf0d6a0b8c00082ab0462019210cc13f058a016414581350b5e54b417282e903ce1df4a4e8d3f0eed016614581350002058c10c825905160c8c0b182c3043204d402c9503005b51b456181e724921df40168e8085870a2c0b1813f04320b0c02c9535073d0b0e09a800104b3096417282e903ce446c3be4259a37e173c2e3928f0db60b8c2a381b104b20854161439f827e058c1458299043201645d28f9a86474e9c19190dc85170a6409f84a906460a6409f847309523d0414c813f08e612a45fb811703ce46fc022839e82c712642af85d502c646fc86e416389d612642ea86db237e13a405a85610abe14d415585f302c613ec08b828b23e2140a0b1c4990baa1ce42b0813f09d213ac15585f30a3e073411285db02c60b148df80b50abe12242d781170952111c28184551a7e0db4062850909da11b2284cb8b22e62d52281c91f22b2370c57544eb893217540b182c5237e13a42af8561027e12242d78e1f0d1a045c254845b08ae34fc252891f018913a68d685d489ab07bc251831c893317543c88d890e7246b4945851f036a18ea24bce19095112262448295048a0c2c18382390f22399c60396b689131cec14a829b2882173c18384ad24d2133c29d815a8903403c281930b1fc50d661ac92de88fb53b455e89f9092244ca22fca0518c10ed653486af28d90e360b9966a82c7566c0b1851a82870a6c0a191bf01721cd434b8d8b038f071c6aa4143876a09fc1cd80b9071a11bc346814308be314435796b688bf08c48f796b6828746fc70f85db02850ed613f839b017246fc000853b0a7e14d44728c3d08de176c8e681438b5e0b140b381430bda22c48b88ace873702e41da913919aa11bc39a839b237e0a6c14c922f038e2d121dac0b90e6a0e6c1da86651ac224242d843b581721bb4739873684ff02e439a8001076a09fc300838f1ba61aa4b5b417782ee355a204d2d9027d0fe62d0849887eb1b8c2eb859b0dc6309c22f438f8b92170c8768e1e86b70c1c82043598172243218bc04522610bfe082831685fb076474b933085734a3494e90148407197c315420180a230d4101413f803204fa0e7cb632d3d059624b89b6811b0cb42048f108033006400b40658d96007a00cc0190d2605948d680f9094e090c225401982ca1b8c03280f90dae1b742af892b048e0e141c3890b1472073c2e383cb065a00640ca8243011a55c414e41cf870e05948d686e3048e1e1c36b8c6122be4b4424a847082cb091cb44415b80ca562a09ec35906b614ecad6410b932a32fc4b140c7818e2c544e1814302ce2c2c0858ad10e0e47fa085c14313862c2c0858167027a045c12186748287050c593815b1386031c58a812702ca2ca43938b0b2b7a0434384416580da04f457991bf16420bf43a94143818e2c544e1820100da050c59091bf165204f4579816509d62c2a0b2c06d02862c848df8b29018e2c544e184830ca605940c782c505b62afc31a869f0bb1059658d806d02862c848df8b290e42031c58a89c30906194c6b2889d10660f445854143818e2c5432989c3024e076c3959469161504f64e180c7162a050c59081db027a194c0b28b29223e2c2a0b2cb0b02862c8409e872b1386031c58a81272ad22b440b291f722ba01b20b2c9c3027a031c58a956915a219cc0a184a7164211f458d88bd07ea132c55f901b2a6e247209ecb2705362b440a18b210ea60ae416281cf02862c840b28b1b027a1cd405c8ef482cb050c0b28b208573031c58a89c302862c8423e838e827b04f459441cf82862c8403681cf09c62c2a0e7c75315a1050e0a18ae3039e555c59341cf839e4a2c56841cf818e2c540e789c284032b440e7d5691615050e0638b151386049c240814300da073c8d6944112ee2b4405f8aff222a2c6c585814d0216135caf887088287270c0638b1505962c9c0a1929315a1073e59489c3018e2c54036820115a2335c0a18b27039e2c6c88a8f8b05fd073e39389c3039e0c0c3f6880b0fd220bc0638b1505722c2a100c3f91636080458543f99386031c58a8865222a0bfe4bb80bf15fd08064e180c7162a1a7435b80630401031e06389c2827b138458540c7818e2c8409e8b27150a0fe456842fd89be2c2a0b2c4cb161504f609e8ae3018e2c8457b815b85362b4209ecb0b018e2c84244813d0e8259f209ec0c716421224250866303b6059434b80b923aa2ca4568813d1c161aea063c0c725260592063cad102ca46fc5948b0b05aa05948df8b290e4e076418187e90fce226444780c702b60bf49488b2685fb14242478d1082b7031c0b291bf16521c9c0ec83030fce223c3f4889908de127c6928b26818f05948df8b290e4e076418187e521c21fa444c81e7120613542758b1b15e6) (ReplayFast.packedGroup 6 0x91c000805503de0dec15b829c80ab004430186010ac2015406a80cb0b86091c0008a590b9a4e2cacf8495094e11c2065c0cb0db600442b085c3005504564a5956912e5032e02a80cb002104462218e2281ab00442b095d1048e0154acf8549232a00442e680550197091417440558022091412380550c06032c9428561232a171406a8103a4d2071a06ac0110c06091c00083588197004402a83370ac21804ae88193019635fc34985b081970154008920b09590196008824704fe12b202ac561002218043018247000201548df85cd0b86167452c871b0812045400980151c661d7c8e8806506f60d1487684a680cb46fc0008a21141257b202ac011048e1c6c008920b019e34c42b086010c060914123800103263034aea805526064bdc08a91970bae28fc1fa818d1202032c1bd80651c761b440f44065a416118403240cb870a3144338845700cb1ac409b967280ab00440678d310ac217141968011048a064c9d28c0d047a1804301824700020b940ac883f09fe00ac38582b3056246645df815702065b02015c0110c02180c122824700020e643504027974a393a008c027027e00ac2b080111b12174c03282ab01964f6470e80552716303202ac02b004e04fc2b080111b12174c03282ab27b206f402a950f1c3e0c1c9998795002a1022032c01100aa009c09f802b00ca1c6c2a44065a5fa457c46485c08023009c09f83cb002201942a44085832a0352032c01100aa171c013813f065a1584015813d04920194088811702e6021424681c126d60c7489381fa827b009c02a802b05360f2408b41118022009c09f83cb00560cb4124822500ca08dc49a81bd208603d408882bb14d104467498d371dce3e5c01a80eb80a2065a032c01100aa0e3408b4011804e04fc19680550056158437186db05560c1c008880700ca1c4c00f936b0c55019602a86db0dc2171c013813f0ac200ac0008dc700c900460158027027e28e402a86db060e018415586e3002203ac2d84061907e463c1714011804e04fc01582ab060e015436d86e10dc60b142e38561000200442d780611a8e1ad427f9155026e0e142378d1480c308dc2ed80c7235222c48268ac880ab009c09f802b0ac217548b494792d12033c1e588f705560c1c11b8c0d05d1013678390090af63552013c04d004e2f6c19b96890dc61522026c04d004e2774349801109590136013815b005601346528055075e5a240b986e31722084202ac5d502e602d2026c02b02b6009cb4481730dc62e446d99447194a0842013c055009a00ac0ad801102c6092415180eb2dca0b142d79123018e1ddc4ba896912de0ddc0134055809a00ac0ad801102c6092415180eb2dca0b142d78d57018e448c4ba896912de143ca99404d8056056c0b18249054603acb72822500c204f413c81111a3a33f4690821501ea339c20581ab009a01546a6835d191231aa09ecf0f202e357479c80510af606ac3d98dcd0ff604f2075c2ad01d61dcc0118794827b0cdc26e8fbf075e249a088c061054600ac0ad824902c60b142d7827902223c2c70080f50f2a03acb72877706ea1464779411180c20a8c015815b0492058c0288111044a4c7c10a80f51b921e540d580eb1e6d04460288061006a00ac0ad8249044a065a075c2311c3e4dd2030c02b02b60044124822502c60b147618e751d7e344c2bd87b320ba1dfc43182bd1d760184497863717cd0186689941f00c601841578561066e28e4ae88d8d07de3af46f7843b02de04440758eb908aa04f215ec67b0a810a8e0ad85b1042a4ce414585b1020a2d146528f7b05460b041378ab705790b067878209202d0af67b08edf1ebe0ec4abc42a3994a507c7618e751d7a106475f41f983e607e4742428b9b9a42046c6416382c6530412cc51911ed090675d8d131bde3b0c75f858f1ce908667dd8ef30af6350210ac045123505c64b68ad7158e24f45744163802200ac0ad81630b5e17b40b842119a6e3e5c77380591ef105c606381710333540c59e941e82e32b644a38ac482c700ac008816305320e4c0b18299002249a409c41638056056cb72802b02b609241188011298242e41088cb111ee04e43258c7b11ca56220adc011053612b4183829502c6056c2449589099d056e183815b066e2f6c238416380220a6c934415b8536277414a80112a9d031634a85008057005c2af96890056117c62686468057005c01596890dc605cc121892b01f2281415e8a690d1e388c0088a550b5e176c837951913c5019632e829c805700641218011002e424c2af802b242209043c892fd07ea38840b980f9224e3d443458a5508fa0a8c7ca402b802e424c121892b01ae0ebc01586e302e603e48938a690b3d004600891ad00575a2400b401182c600ac095813f288200442af95c30d261db4466402bad1200460b1802b0ac20f2c09583c5251606648b494792a5a5624062836300ca0ce4008801502b60b2c9d39191231e4e9460684a90e06104c3da94ce82b70d8c31d96e5037a527417482c1059234d2062c163005604ac945856128f245a41e5806502b6031426a8163005604ac94582e882b700ac2b08163251604ac8b496e502c600ac945812b0b5e0f2c2b0916928f201940ad91e106da0ba40b8415ba516031660689fe80cb158406795d0805700ac3a3866d027e00ac244829b2526)) (q (ReplayFast.packedGroup 6 0x1af440386490c3613cc9d48be0839300440d581c5038f1af432241c580f6136c7cd41ab9f323b0403d85630d7a192430f82671ec506366c682671b51060e024851282c74dac7b540f38b2e3cba073c00b001a01245ed851280f7320c1ff400b801a002c0738f0b00f63c3c33d8e7500223c344038f05083618241b48d9f251a1e9c43d86c51e11039e0738011100e03cc33d81631d723b0420d8609030624bc434887b0d8a3af20c1c16301ce0ddc6894083860e03d49b882ad030a020c043825c82c7039c079867b00222aec403836919ce354c6ad928d083618243d3887b0d8a355a079c0e700f63b0c18380ef83323572073c01100f6405465c90171d7e201c8008369083618246e4928d0f4e1e9443d88731ade403c3628437116503562a58ec080f7457c4038563009211bc07981170c5e494c46d81c103124e9c1df88150f8e282405c86490c36004463083d307ce4e8a005c00d001601ec8048f071d7640345ed83630ada0c1c25a8d5480f7004408b925302ce01143e380d500f65ab4396407b8a32201c00880d51aba3c3c80c807b1e710356183804917b64aec3498133038901ee2cb81f9202e40147618615098215b494e831524f5002e0068807002218b4024851903f2060c08b811901e6059c02287c700f63a143058ebf1cea363475c8ec10a9a3af42b683c3062a1084363800b1d6a039c25780d5039239f206ac0d52705039e94c80ee81ab0f9411a407b822e011446d801100f609bc7b1407b900e01ec1378f5a80f7012408c80e70382201c0c6807b04de3b7a03dc07b075e03541378f5e81ab18b414586c70842182401d928d18661e843d38eb304de1d34410887b1ec2100c36283d907ca16041a38f5280f71824024950b06760b3c48883630a6601ec1f383ab01aa19ac38595d70ce619845ef8331084237240b18d58831b059c316818d06920a2a0c6c26f1ead060e28c862d1841058e2a986c51cae224473e87ab261905163a2949b0c0900360088fbd1d3a060c6dc814500223ef474e81831b724a343d0905d001a058c79341459f6205147dc416382c657fa0c1c00d1e4e3a740c18f79025a3d2413683691c5d060e74e8273042a38ba0b9d4770fd22264abb4163844a0862006c00d00223ef2006cd41001a058c6dc83691ef23a740b98fbf1f764a743d0905d1de63654141904904ce3d220b9c00d02c636e41b48f7904ea3a720b1ce9d006a058c2ab90fc801b350471781630b2e3a742ab8c7d1f764a743d087a90f4a1e8c838905d0ece21cc3a88213041e001400682251bbe3edc7798d95045215b41418c0302e617dc0c18f79060e092495d8016830738bc1398e9c82e716e42ba858482c7060c0b98db918d238bc0c681631f7d06360c1829f1d3a155c9cb861f1f7638bc01f825f1de60a0c0ff87a120ba36546a041839d3a3d240c1826d1c5d060e0b98db905420da47bc417382e63efc14f8e9d03063de41508f49272e09cc7174183830638bc0398e9d0b5e4a343d48771031906662b683770969063674e803b011e3ee4454909083073efc1838fbb1d3a3504779856d096a0d8c54789dc82e70a7c74e81631c5e05cc7a4922f05063bcc6a0930f0f4241746ca8fba82e709bc74e416384f23a720b0cceb2a96124456794f50d0a33aa0aec9170b02168a0add017200210a4725415998b63f7a0abc10d090904fe1188e6c8237046c727827519dd046e13982771a3501fe2d593d880fb14fc30d861f270901eeaf08182804b009403f807d00f6046a059c047016504f68718718825f0434a4b41118c862b0c30d82be8207594c56940d5837a06d4b2d84c6819f150c6f540cb99f209b4693401980320f5a042d0d5112d01e6b2387c080cb412c6ad40558e72130a015c14b03a60b4c092824d1e3a0c0c37886f30fba16b2008c02b0022015409f86010c06091c000806500f202142e185c90db6125a042c07900ca00ac0088055027e0914256920b05d101e601582c5002218041238001071e01942378055027e0914174920b05ca314435c86931afe01e42798d2e80f3507cb5c826f156d0196008959b00ca004402a89dd005604fc3008247000249a4a2c838f121a56fa032c011048e091402a813f2b36071a015c055027e00aca0f89dd2a0609d413996b9151e289a015c5af0022091402a813f00ca02142e285cb0056091c03c920b0bda54d434c8ac515ce18e4933408580ca01e4008823d0c02180c97b9345010a032c927802318165302065c8f707da5ada042c06525ee4d1402a819905060154008806525ee4d1422c813f048a17dca9a8d371f2e1bbc773406580aa04fc008824500f246fc123827f00ca040a03cc01100f217341238055027e032cb5480b50b92170c300824500022e4404281170ed5032e00880790b92170c02a823d0c02180c12282470002540c0b0815d14d101e608b805500f2004411e95ff027e091448686252a06044203cc011048a51b4008824700aa18043018e23019601e43208011048e015409f95031c46032c05a86031f2a0d04acd851f025e06cc0678455123e131476740cf8022172c2e2824700020834300860311ce44ea065c5a5079e2684036405580aa243406a80cf019623da02ac0550022170c06580d50ac2180430182470002096c70b837b0da9045608a897880ab0044300824501aa) (q (ReplayFast.packedGroup 6 0xc7c03a824709de011c00782c9002203542fb80030d7a01ec6cd81ff0f4a21cc83384f3075e426c7f840038ac6091c277800f0592000400885f701b2000c30e91530d0d03660238c36800716f443c87ab1b0e4a740018d511aae0ee46a9407580ea010400782c901b2036c006823f28d6312a06dc0d91b36004400782c90bee036c2cb88a702ee4c541d784fc81b7383413c8f3881b3003c16482470bee036400680e700f6002c277818301b6165407940db914e00d413a8d5c81b3003c02182c90022091c2fb80d90b2e53cc45383af2d36071206ccf391e6a0ef43638a0280eb0104123807509de0d8c18f80e7001e0b242fb80d904f23fdc8098d5d146a0edc98a40d99b36003c16485f71c9e390c724859504f901d600796b904f209d451383692a05010602092b718ae0044748871d2d0e57041238317265a515c47b4041801e0b240f495ff001e0b0c2fb801101aa0b240c690f90f4a21cc6eb800d1aa201d425980411fb901d66668fee808300441e982ce801f00440208d13028a003400782af06ee3aec16783d30082003c1578145001a344c1bb8ebb059e0ebc0b6800b1bde0634018823d0592004406a85f72bfe2c442248e7c801f0104008822302da05140058def008206346898031047a0b2400880d50bee0ce4431886d10ce1ffc43990991cfa57fc73a8eb503ea014466886ef27f2101c18980750b2a0e5400780db01b204942f080e9056505160208d13031a00442fb8dd1028905b6020818d1a2600c416480110bee05b46e8832682db3a4c020818d066e37bc0b680111a2600c416480d50bee003418e82af06ee3aec16783af0892317473e8c711d690c767498041031a0cdc6f780111a2600c416480d50bee0ce4433887306821af43648ec31cea0c7499e8eba8683010400882c90bee088c2de4337802201041118011059203542fb833701ce01ec1b183410b790cde020818d1a2600c416485f7064f0dd42d485271ee9010602082151bdd051635f8e7480830cdc75e8145001a10e4020801101aa0c9c3fa87510bee0ce20a2cebd068a00442b181450c3a0e44af341459d7a0b2412384ef1d6a0edc2ca8337002203542fb8eb908460d1c2db86bd178a05144318338828b12c400887ff10424b541cb8c971cfa01bc742814526e90d1e437887110421d442948cc8868b0cdc164801101aa091c2fb8ec3068e003427783451d690d1e7618105143e165c47b85b1025a39f21a2c6c70b2a0edc2db834190e21d4419cc8251ce90cde164801101aa483c12385f706c60abc689941f06ea0ddc27780e71d763ad46f782cf147616541d78ebd1d861b1c2db886f104214bc75c8455180a14d48f842c980223b041648337001a004419c836301ce393413682791ec61a2480c43398022356c01a8551002217dc6c387a30ea2209478642c98022402c6ad8377048a0b2219bc55100220cdc16180430aa200442fb900b06e23c34412886b0ff60c9c21982151c990cde19b83751ab50cde0088f0d058608546ad8e4d002217dc377827904e60a0c80c8f9906470c1c95d431d86ee04ec2034315859e3c1a0f4c5f7058607a403d8315063907a60c6928d0f461d443d28873007607a46b785bc863b063494687a30ea2155c2fb8e4b104a380218ac10504f209b4161818d251a1e8c3a88557001a17dc18a88250b163c3c76f867317710c56008827f202e18842b195c124950c067c38f97096634da161c31f047a17dc0c682c307821f241ed85950b2e5894aff944285870b0c00890151c9a356c1ba82731f320c1c16442c385860c7c0c6830106c6277454796b88603041400882cb87b640546ad82091e190b0e0c68011048a0b0c1ed90151ab60b2617b8f0c85870c7c2ae818d21f21ea43fd891313f903562a880d4858353cc73e42bf91520f5c2c3418d802206346c6831f287a0ade45494f2831b06346be82b71b9a09e46c642b79b1a0afc6dc8563031a35f42c882b6857f36340c68d7d04e636ca0c6cdb9001636cc28c818c8577158c0248693022e2ce43228861117d0ade1368da885670bc418042b1822e110c5c88e228547070460042a18ad615b4778428b86c6450c07384f719f909feb088e4a82470c7c07341218242048c3aa425b9b4a388a11bc2371a9633e421a8d44846f2dc44b24235866a0032114c16f2021088e6c68ec107863af210cc36301ae53cc68993fb1ce9084e1118d5a80f350840f582472126546c4ee8e890a0a005c2988078825f04bc5ca4211a4d20582107c6eb076a388a106d10705aa1be20fdcecd1b220f047514039807233ec0188d7a807300cc01c8ce483f3571c00b41ef8e62178c569402993aa00a476441c98dce19120d2c00d02c7002c07381830092058a0c1c011039206943228182834b3e5c1b181051d2607bc7c9837b0a323e1c79f8d371f32152c13781a483df3a4c1b18d371f3207247cb803508de152c02481ef23b25b5cae1880723d63aa450988d11dcd07be2b68ee683d3152c83e88a683933e5c69b8e93006a19cc1b183311dcd01ee073800b001a1af40d5837b00f600447cc81c50c8a19ccb5e407b83560724008869300f5072635e80110c8a01ea0d5c6bd0016003400881ab038a1914006800b01ce00440d581c90d9a401c0e280492aae1a2c40389211fc907260e495571f2a00440d581c50ac6) (ReplayFast.packedGroup 6 0x37bc033813b0ec2417c42c88950c260ff200cc03b00223b04130800c80130bec00c803b006605143988ebf138a2704004846f2bc900ce03c809b00763afc0a2873100660024237848f2b8a2c3a019c2fb00660154595409b807639d475f8d1305f6035c04d80331c0604ec03d8dee8137004401d8ec1028a16d475f854b1cea344c39880d700121604237813b27f606ac6f74079802e071c00b862d028a1cc4175803b0022091c7608ebf29fe17e43f487e50faa026c051806f00f20ebc87b8b23155e03e42f5955d1625028e01d80111d8208ec0358d131cea014475f856d03ea152c12380d710b21d8415a959100ce02760c682151b35026ea7f87ed103a0c4418989431d5a0bf41ee8581127624b41a5892480f300ec0088ec1028a08ec03594ff0fd21f5473a87e51d7e17e42a58d130e620bac0378d950f6221cc2df406f824a19641fe8613051901ae2ca85971d6a57fc73e40658c1a18441fe403b802e00ec032821501c2038c725827304fe01bc7cb403b80ca085407080e300d600ec67e8363048628ec4ee92bb04e609b469b8ab70c3e141a035c06501c6038410a806b1c0209cc1368ee71dbe01be30f85072c4101ae0288065042a366c06b806b02da019c141876910da454412192b480d701941b1837514760032032c065031a00440a280d700f20034005806b00de356c72690151fce15fc1bb900b059e0ebc114809c80df01ac0328307031a19a484980d70aae4a343d487710146027404d816717ba01bc0548363060e05141088307002e08ec14c82e90d221a2c050837f266502a618391ad05d1028e03c806b001a0ebc1b181f880d7019403c800b001a0634334801101ae00ec15c87a90ece1dc4033806b000a014404d83af1dfa0c5409d8e0080f3004418f82b7063e0194183801106c634fc4ee807908de0afa032c18d00ca0c7c0518dcb0152289c20095028153063403280110146372c03683db0699028e032831f031a004408280170c5a028c4ee82ca81470414032818d002218b454783630595019603281170a91019684981e32682002c0c84037893610f48eb402f83ea181a004c247018e15f42c0806500760bac11d80d70022005c31680091d8239d42fc802f00d6273c4da87610eca127482e89bb137a3654329926f02e64cdc44e8895033620cc87083fd2cb21b0411586c30b260a9430886a6805f18b401d80d703b217ac99b865502da163401780371d5a04cc0064009848e031c2c0803b0af215f406b81f3006a4d5c6c38931117207643d087ab1e1a002499b864f0f3e300c2ca8ed72bfe3c02032c03b01ae3c1c4988eba806733acaf28247018e2714a7f87ed103a1fa4417878504762a842ef81d922e6152c67580d700ca2acc09289cb25da00cc25591a5233e2c0458b80c928421274572922906ea52ac054823480cb091c06389c529fe1fb440e87930fd21e1411d8aa10bbe07648b9854b19d607ac06b806515ca028c87a818d160246948ef833d077630b415740a381c2023c4e28247018e46b40ae94ab00da2a4c9ea40658506091c06389c529fe1f9487087e90f0a08ec55085df03b245cc2a5890506c6127401d8b1705e6049c11680c125da02ec5808105245252bc09880a32319006612380c701ae00646ab80112022403c2a588ab15a63c2475e85811261006628680650032564c26f8ac8803301944d981db0a1a006403684e31591006612380c7015a4f4ca78800b063e006410840658a1a12548ea403b80ca004400b8d13047600ec10a8d9b19fa34746ac8563066219cc925817784da34a201dc18d1ab6035c01d928d0f521dc43df8d512bfe348460f83c31aad01961218065001a005c14e92bb2c360e1c6aa951d0856312c689406582ee00440068d1300ca53ca0bbc00d0506035c01b81771e160144033876120ba490c29180d712623afa0bbc0370506035c0b68e7500223c34a7983bd1e1105b69de8d94828b091c06340a38152028a074c13b1c45036e008899880eb00449074043871212f2020d61d084a10f472240259d82003e9bd9018800708f40088003202a3afc2ab85f71ab24c3c3d28873001e3fccaff8f370dea00940088003202a091c1e183bd1b9213bc00640258006403a007c011000640542fb83891a76426a001c23d0006063416480250786355c001800f0586004401283af001a01041bb8043059e3712021c003031a0b241e1800f0022035487c87a30ea217dc2404041801e000c0f482c8804b003c001818d0022035402090f90f4a21cc16485f70b3242642de86730d7a3cd436386451e71000e06d8003001a01d4020800f0592091c2fb934d0f521e943d187fb10e61d4452185bb004a0ebc99283bd13fa4444219842700863f747f78b831fd9010e03a8003001a003c9a682470022036c2fb82c9008200941de89fd00860ebc79a8597114e1af43d187510b1619cc9968081075242d4acc874501d103ce1398d3681d3003404780e906c612b44ee40e9a69a1ea43fd9111086605f2012d34d0f4a21cc01240db80060034020800f059217dc9a687a510e600940068011048e0ebc1de88972b6e3922012d4f30dea510a001c2470022483c02384ef00ea03642b1800f0bee091400187432b36482c8e5860509fa28ec1bd94a103661794310812b004a51b418040d9800242dc8c7937e8007))))) (q (q (q (ReplayFast.packedGroup 6 0x5e48a780a1028e452407140658552036c31e863f0722031c14d801f15362c640fc85db0c5a2be48c287e521c244040fb8883017a074c3f68793020e20743bd87ef0e625a04a979097233a436c8bb8597012a024418981bf0442119c32b86a304a6019430b42a981b60a6c31e863f0722031c0fc80b90262293c539917b2a7a29fc0fed63314b9036e14d80b901b61c1c52740fd8ef2145a06dc2d303f901d631e863f0722036a025c0fd0fb21f9435786d9053602e403a821d0096031ca88918281fb18fc35586ad0d5e1b6434c829b01721cd416580fd022e012ca888e2305f60b04154824b06121a4c83f81b305bd0c26a4489cc859702e435786d90096544439994b50d321ab418187ed10a6143438680db018e0a64165404b822e012a17dc9d70212292207ecb6b14fe045c07e8a0c85970bec52a95110e5e145c39782cb05822cfc2688a4685972924a248b4e858316b491a8a7c83df17dc0f742bb81422ec2150c01107ad026e04d880e850f00449f54085810a57e2138c0110dd90996008967480670044019426180220b843dd41f586de0f7a0dfc1f5037d057e0af864484770d8c74d41a38e42068a109ca27001a27f4a0f843916ee084a111ca9b234a2d9210dcf9706ea34da10cc2652c7507f614d8ac883f736f47508fcd16923bda0aad10b24fd04f630d933a807321dc43887fb0ea216242b582a100720c9209bc6632cf2088c25081bb2ac613241be4113a98231a447b410185e202f420240f781ee055207dd0cf21d214e429992132bf20b2c09e40cf91de033c0fd8f47078209b408040cf9b5a36041368d90816746fc05a408b8a9e07f4067404b93c65b24711403b84ce385200bc007002202d4022803b11e5001e00880b5060e09840018007009600cc1948219002e02e405086d90dbe242c2258360802f000c05a8011009600cc1838219000e0ca41558261030201140c38e73043602cc1c380170e0203ec1b08455011503ee29d82c10b61021605c92128097021499e808509fa001c00182ab016a060402281870022012c24e851f0e0215a4045c4c7123e519c3a58346809702140018309002f13f40038003055608a41308307016a01140c380110652022c00b800d06a20364119850b0816169c13888970095036671285f11f120d82045c5f30572034c1f780fb011502160038387000e000c155822904c20c1c05a8045030e004402380b3063a08ec1aa88df04361c14386928501b20ca4a5d8463026a044c09b8aeb0aca026c8084007a35e000c18380b5008a059c0088d09001a021414389171c9a356c7609011202a3c3413c8007087214dc80c900b05064aea143c28700060c1c05a8181030e00440a1803304320aec1a289f5145e112a1a2c5051bba14ec160844a85770c1c1438085058a50fa042c003001a0c1c05a8181008a061c0088d3f13ba289ca0f89fd08720aec01982190a0a14e40428aea857702d40c381810d360a1c001822904c20c1c1848351057231ac205826d1ba90a1e00182ab060e02d40c08187058a00448df851f050e147438284fd04360d14069822f057634fc50884550c8a24445d48347912e2baa1a2c003016a061c28f87050a3a13f414391bf060e0b14712845d094a34fc15dc9171a15044e08982e480972cb457540098012012a019c0090065000600082ba81b3002406c42a380120a8a0e4c00903910d060009656827b000409e40b3801202ca08ac009022905c60048170867300246c741438012050a19bc0090e1d0236000808c82170024085432780020e820b2c00902c90c7600484ee862f00041f541558002055218ac0090dcd0c3e004865a860300245f5421d8012087216fc00126210b2e0008b388593002464240e580120392155c00905550b0e004882c8583002420e42bf801227fa15cc0092dc90ad600485ec8567002464d42af8012351a066c00101990a960008c8a851b0004686427d80124f2a13dc0010739098600487bc849300244af42478012448a122c00926fd090e00091a2847f000493c423d8012327a11dc009278508d6004827a845300249924223800243ea10cc0092a9107e600090c4832b00040ca41eb80023d3a0f4c0011e8902d600480b483c7002412441db8012254a0ecc00912e1071e004897a838b00244a541ab801225a20cdc00912f1060e004896682fb00244a7416d8012256a0aec00912d50516004898c826300244b14127801225f207cc0091301038e004897e81c300244ca40d78012255206ac009129903260048948818300244a840ad801225b2054c00912ad028e004898a80030024000409d8946191204dc4d309ca136203cce2505c61abc174406f86e253ca035c30f0f3a2d02033c3cd2d260f5a02ac003018d012e8df839b095900ee07c804a80672e7416f86e70dd9006697882c0802f116c3e24009803200ec68980090ce6004406b80171d7e1a4c73a80d51d7601442b68377188d006601d8d1300620272004c03b1d7e05140088e750ada344c02881f51d8208ec035824301aa17ec2fc80170c5a30ec00480d711d22b4c4d988eb0b022b1400c8ac7043200341958ac92496123c7428ebb0c1e0dec82f82bb112a366c3e8806702da01bca1d401991d626cc01d8d131cea01440fa862d00223b0461d814501ae0ebc9ed80f91d0a183c00c915f1b36) (ReplayFast.packedGroup 6 0x2cc05183630642003401c8335059e14d400a823b09ea104a059c0b3237e0c3c0c6404b814600448df84a3019a02d414d804b022e110c24d40cda37e045c008802b1402127c251832f059e103411d84431c89028e94781ed039a46fc036801115d6028c01595570282558c50086af009617a45a540a3a51e46fc08b806d13422bac0f68ac7136e06cc0d881cd08de004406c80a3023a24e450083f3014218b49b7864d08ae4cd499b8bb6814707b456389b701462ef4066833f2b99036626b8e48819b028c5da957d177902ee00886ea8113484c0a8864480cf31d471b401980320b84138801904c20b840f2801104ca1f8c354808901760c74057804500ce36ac06640bb808647ac150408980220b848f487e304c21cec0f291190112064200cc10b029a47bc13880190022062418e81bf0102312439a808f030e060403a91bf070e0e04237809901b202ec0809075123e01545f18339063608645b5410b803205340df810b01020c7411483a706a5042e00c831d029a004435e8363075e0034a798ec11cfa35ac689401986c605340df81a50032042c19691bf0216158c18a802b02be125408c8afd0266064a085c02b22be064c60686d90d0e4ea408540198022059c4548d09001a00640c641a580ea08940a6836303860c7c0088e73029a069460681d083870044454800d29e6179a0a6c033222d040613882e1002244e40e1936e81e703cc67e4001829a0004080868911e5053608084fd0267158c2c88693267a0c1c09596c28003040402381330001040618f84fd078e0ebc96881011fee40642ca814d00f63b0c6ae8035126d05360808e4f1e1e3b0c01f82731f36076c6ae822500a2065c80b4101842a13f4237810120e637bc75e843b0d8e05341628b0f02560c1c68a414d8d8e10ec96886ed161d0406968937b09fa0f1c1d791a90d8e04042ca8cf7126d040613c8e42812f4644452849300e9025639c86fe8123042439884f080e7089403a404f812208b2018c72f28922144440905310961f648708857029a13440ef82f10bbe139c05e8101045a4404b1e82a725464d74027856d00e602542a580970061083e08684770c31082ea79800c83fb0f8c9b993a0818b4e044794003800603120b2c00302c907e6001906e83ef000c17c41e380060c020edc0030555074e0018d0a83a3000c15f41bf80060ae20d1c00316f905ee00182ae82f3000c16b416f80062dea0b5c00313b505560018a228297000c50a4149800626a20a3c00317dd05160018a1a826f000c4f5413180062dca093c003152104860018a248217000c1c582b91f5a0afa083c1f30ad6152c94e84b325d61e8207cc47b0fc9038e05e81d7089d031e383806d15a60b3416c8ac11e5a2caa02ec003018e2bc454c80ad11e201744db40df86ee15b402883a30b11010600689f3008103761338f6481b700ac6bb4069858a01a205fcbad1a6d02e631b82691ec902966cc826d1ae501a6021946c80bf1c8432983d103461144367882b0bf219f202ec5df017a0bc40ef942502aa5a1490e82191096215c02e805f21c24404441859700e6025cab9806909f1025e21684171b2a04843d94069817a01a2048c051006101a60a5814908cd00c62cb8073006201a43a787610eca41c442c82d104aa2a5a03ac00303c501962c183af016a0632025c01106c6050c02540618006295a025c02b0e6a0a12021c02b0532004405294c080570a6c015403982560cca015c6930072010c00887350dd61abc01580b914d2083c7ca842f1f25010e03a831703c500e605c81168057012c630829b0c7a18fc39a81f9003e2a6c030802b01f22d944dd80bd00721dd440c8223067a010c5ab80bf16ce127c5f84043ac66018201cc29b01f23044b198b5680570a6c05c8061043a18fc31e81f90022012c39a86eb01420b1400f8391018e2a6c389873106061f948708039026205140ed91dd04161a4c83f81b10366452414980e30056049a01cc29b0172010c030821d022e18fc31e801100961cd437582c50722031c00f8a9b017a01942928a9b018e1cc418187e521c2440405e86730d7a2bac0958379143a4a842a5808f02de19fc1ea85731c8200e2032c0610c7e18f40fc801100961cd437582c50722031c05c8a732a7a07f2030c63f0c7a07e4008804b0e6a010c37582c50536007c1c880c71536176c05c862d0d7a2954584872f00ca01841818379143a04c43f687e50a9602f4950877b21c2037c11583c30e3d018616293e3230a1fb440e8091021605148ef838900c102468c287e521c21fb43bd87e90f9a45dc05e92a10fe2220c0b781990501019631e863f0722031c584872f00860a6c00f8a9b03f2004405c86bd01f2294c5b2816b233a436c1c4833d17ae04dc4f189bb23da2d5a021c29b0c7a18fc00f8391018e2a6c0fc85db017219cc35e80db0552010c52a8b09236e0b240b584e7054e4d748b58b65233a436c2a585951e0646cc2df40438552036c14d863d0c7e007c1c880c7153607e403280f916ca074405e804301ba05ec3ba814b029a20645a38b6919264672021c63d0c7e0a6c03280f903f22d9415481d1003e2a6c008808f012e2bac4dd963302562d5c1ea80630085019615480db0c7a18fc00f8391018e2a6c0fc80b903a646143f687e50f264384032814523ba082c08b823d1c46)) (q (ReplayFast.packedGroup 6 0x1c249ee8ace816b02d44d340b9881e247a059c06b021a2baa056d25906f60f5a054c01907a5028e0708b6b2a5e2f1a04ac2ef1acd024e67a8f7106ee2cba03ec1e7047d01ae02089b680cb37c4a6a825a80af0c1c14d80570c8a044a030c3151739015e48e823905ba01f414a8c072426315a020c055038a019402081c51382003c4e38057138a0a6c4d9841513760b542bb4057808227040078011138e16d4030806b0472063c4d68295137e177c2b389af0d3a220402b406b801e271c4d982d51f31018602089c1001e271c2da863500c208344d94061858a01044e0800f138e16d4391823905b626b44d885b30acd010602089b32cda26ea020c239038a230c463804103be1cbc4d685df2362271c03a82e104c226fc26684bb01fa26c2020c065038900ce11e89fa802b18dc2438015008200cc1f9806100d6052c61780a280d718dc020803307e614f2030c53d01ad010606c8015090e1cac31b86730082035c06a926f113a225414e88330fa2596491580a90496018411a4041890e18dc02080d1135e213c44c8c7e8083005433984bf015a0362019c0d9090e1cac019804103be034493f85150ebe132c0a24041802a18dc06b804103c20302020c01501ae00cc14180d90ce614342538093020a121c395863724de227441991130166191410b4033802a18dc4278899008200cc66780d68083005431b8ccf029500ce06c86730a1a00542538093020a121c617829513ca194c05686451ca1005604a84870a1a18dc339806b002a03240a4927f109e212c44c881918fe266c337813519b2422c19e84ad21b653644d1401580d602ec04981050a1a19cc01980152aba19cc2868093020a02ec0358033002a121c05c8040815b121c39586370d02440c44e89b710a602b4265851081732bf419188f28083024c08284870c6e3d9405c826d046a206c8ea884f113231fc4e482e11d25005618a80cd04be0974333801500462e840208242806700cc05d406b8176036401980bb01b20fcc04984870c6e41d40358101020e03ec16184af07ee02b426f89b6820f19cc617927f109e226463f86811392193409a936e8203121c09b966d07ee26dc26580ac80d7098407d81df00d605140b584cb08fe483445a40fb890e1cac0be80a902a6132c35284b91072212c288406b890e1cac31b81df2abe49fc248857d0af2213c42588511052226441c888118fe1a0405986f70df6193c26584b9096e17f421f847f03421654465806b248d03660498095090e18dc064814924fe30bc42789e3113231fc14a899a8177025403680d901f641d4049810504c619cc31b84870126191406c81c501a2213c41483f3020210fc27080bb00a904060828b2d202503ee31b8487038a0344427889918fe26bc42b87ef03be19cc3228093020a1cac05c8c6f06060a544f640d98ce619140498105090e1cac2868637019a26bc63f889d10a603440b684e10a21034624381df24fe50d409040cd99b2422c020c4ad06f6010205dcc2f13d9024e05d86370ce6024c32290128177024c27089c68127025424386370126132c26f89b7015a01b205acc2f133902b60568261016602a463f9141103502ce130829513a102b68ea80c1026e279c40d8bd52316212c1c481af13c1024e243872b0c6e19cc288884f1052111422083f30125028e14a89e481270c7c00890132426024c3af80a3136e02b40e083ab112d02b672394a701f6126a051c2a1042a392204ac4e3021e059c049c1171c91024632283f88113194c23a94708103010c170806c80f300ac2b7406185b6577a029d0491ac2343a025c57b00a22e5a01cc7130462516a01bc9b7015a059456b8af504720cfc563400f801e04ac00883d7011e0f3401b82c5251e06d40d981b12b8611bca208739237e00e40a0849d297e012c02a80530db2018469f8b5714ba02444f8406188aa116c08e81fd0a15014e1eb80790dc9012e00791bf022e04ac00883d7079a020494781b52b861ce40258e730ade312448f8e5907e1012eae18039093a050401b94410142233201cc00f025600441eb808f079a020401b82c5251e06c4ae1846f237e510410e8739012a09f4122862d0056113436c8d09260e07c4254811d011203442858e8b0c9a0a0c01c80550096278c4dd8b6f2a422d9a025c055266e283c0488a828073012c08b821d0072278c087810d266e26aa025c21d00964cdc09b813100c205bc99a404b8346051c0aa9335024d00e620f821d1c8a340c01c933705e6380201cc21d243e2dd4394905f28d24bec44e819f02ea294201bc271006e00448f240378e72003c0958043054246fca20928f036600dc2e791e926de09f49c04037808611340f580ba801f570c00780a3002200dc00b88a8806f003c8df81170166028c00880b5006e0032007d1bf022e012c00880cd001e532c34385b0801f00040c691bf022e40ec16780390166028c00880d90ac65b540ad81590202003c4c98cfc801f0c44029800f253a041c3d083fb012642ca080c3112da2400c6a990050c62041a06cc001031a46fc08b903b059e00e405980a300220cec06c96d502b60564755855b0622014c00783bb253a041c3d087a90f4642cc3a687670ea2024c1fd81f481b3012c90991eb032a187c39c928b0a3e06cc9b740cd8e72280428f844d0ac61a1c0d883408073) (q (ReplayFast.packedGroup 6 0x4dac63387950026038485c90490186073c7ed827507b6034c18680b9022d02d601f8023007a02d430f80e1277e01d4185829b242619141d282ba81db388cb24810f021a3df46a78f9c816b5354715403f8022342405d824b03e602ac01f80b504ea038485c9049042a31b40ff8c4b0f4237047e48fd91a963bec82e83311b2a2344498805101da038a069cfd11fb2352c0cc8efa816b00fc0558023002200f47cb8075052a085482482f51a6e312c7c28ee50cf62aea01fc0ab004602ec01e824b01c201d4185829b007e09cca6a8757258a015c0c5838718962b94552806d02ba26d46bc816901c500fe85c803d1a6e388c05a8757258a015c0c5803e816b2fdc09d831881572774011c03d01a602ac349933d24260384a1b82bb0046087a019ce230066043c08680b503f100fe0368109007d03de6ff8e3705ee33e2070c29500e902ae00180111a1253540558d371c4609e4777805101ab312c086847881a7000c01e81b680cf535410d80aa807f00544da403d807e03d41b48003002200f4824864b245e42e4a4f853f055a076cb4a936b0026045c5dd8b5323e60eb49cd403d807e000c1c38299007e000c0088d0906d231b418381ff010601e400782e9250a591c24585a1205640c47e88f3b007a376201fc06701421914033830701aa038430f80a10e2a0b1433982990d2250dc96290b92a82595400e829f070e305c1b2805515ce034c01f808f037e0362069cc4b0f0253ca01fc08b1a1207fc3d0907106ca034c0fd803f257e3c947948d1f035a3caa070c06701424cf206ac0a126e9034e6df8ce305ee3672033c0d300ce023c1628307025a06fc4ee838701b1019e0698007075e023c1628307025a06fc06a80d929e6019a06cc05502ba2b64a978ac481ab034c183812d00ea001c1d7801121e6022c1b18d05142207fc22a87a90ff64c7c5138ba903720032069c0d300220adc06a40d381aa0044069809519d228cc1e0827901b20dd41b98e5c81b308dc9a440d39a0a034c1ba931e81a743349a496c719fd019e1b1830701a6036417b806681b33bec13c8dfe81ab019c04580d301b209e406a8efa81b3019c0698dff011603560288197044a076a069ccf904f2352a068c687005632aa05ecf650cf63d3201fce391fae3be401f833080f30ad403c40819e9a369c5a48edc80f3084402a404f809e388a01dc03b04e62dfa01dc03b1c45013e1368eda8083015c1ab403183b22b2474a8af8802b010494580bb00aa071439d801106c6270446188c7002a27140408079006226fa00ac9c1002a26ea020d28b06c602ec0e2804100aa0a6c4e089c71186231c4e280bd0bbe58dc02790f0817b13844dd404f817a177c8b0935d054e212c2a5857921c21f640279100817726b405d80750536003c54d8645021a148400181571c9e18dc59940bb80ea0a6c54e80bb16622a8403a80bb81764fcc14a8a948177005454d40ad934a42e4032409d9d76403409c82790016391a03bc05513660714a9e89b880d70154562966f1369017601280748013156c0ff40038012045c0018025252601d2001c0030012004410a811700ba02a499e806a8007017408b82150022002402a846f020a0b140ed8307030a05fc1e996990032000c17296a50e4602ec08f8125039617d40bd822f23f639c42e8406b80ba085400894c10a320f5a02ec05d063e457c0b1405d80120174012928b00e90176035800900aa11bc082805d094201dc5848b13041e0a6c567407780aa475439793dd10022ab414b8aca80bb11bc03b95930472017203bc117042a004400490d10032168432286b117a500de02a82472d32552cb5281a700ee2b3a004c03702460a1c34a8215151e004402a81c1022e002414d8299013a01d40de817b01a6343c62880d129820b948f992952c8605c204ec011022e002497781c1006e1a3434a8a8f05360a64056855901720272068c0f708d6399205cc34f0c4d02b602a846f020a047c0dd81b311fa127cb4c96a50e4602ea04ec559298100de04e80370a32233201bc21500220f5c4548036813b4a2c256409780aa0ad40b0405d91ea0172044cca7022101fe51e837719fa09cc689407ba9aa452a02fd0191a32341a012c00f00aa128c24e846f00f600945868b0513762c3c0ec8af90ca6075c2ee823915920bac46b936122e603e4aba402580f6009403f84a3093a11bc02a800f047207bc0488097011226cc0d58ad515961054319805f25f60bfc5664089812e01540f7811511ae10543f4910f11322c0c0448afa812f01540f7819b15a62c0420a910f060901ee012807f002202b2012c09d001e128c24e823903ba01ac008805501720c7c1bd9259012e16d403d80248173027400784a3093a08e40ee801100fe16848eb409d801e4cf204bc055038e2b543928b0280ff003c04e823901a2000400880d901720f3402280971d0201fa05cc4a304721274007846f01aa03640688001093a08a415995f501710366251800f0121034611c80d101af003c17440d181a20004251849d001e0624322891f0822001c14e80af014e46440f4960681ab2c345828ac9161e498c0ec40d18002128c24e8b0d160a2b244dd929705f900b601680cd801e0c1c064829c805b003c14d802c81930a3c0038e7b05d2076c12b80af11be389202fc63300bd0306514927e8177) (ReplayFast.packedGroup 6 0x33a019c0051efe281ca79401f8022084a009c013003e0854000804c803f004c1b4802100260da40008033000a2bf2009c009000a004c00f804d00a6017c82740538012004c00f804d17b60d8c029805fa2be2f6c92981170c5e070407893a7011a3f92029c005009e0bdc5ae404f800a3ba41338ee0809b001447d8e1b01e60ddc025c2f7008f001402382730fbd011e002804e803f00242b18011000a007c8af8049027a494c08b862f01e206143e38195008e31849b740479bf208cc151401f803e008201fccdd04da3382016c005211d007e00f8013005a00ce002827f0332001476f826d1c0100b6002940b05ee503200fc00906c62f6c00f8021800a05dc67e401f80120d8c5ed800504fe0d8c1bb800500122f6c57e801380120014349933d0017003cb614009802200149a9801f00160c1c05f89a51f2e17fc00182151e820d6c6e78b49001219ec40382091f0900266e780351f2e156c0028009169223443d0867b0906123c4108f6525563e7a005c00b00260854008855b000a4d4cb1c8cf51ee2393c7e39083000e09bc1d780591bf9004e008800b0026000c63680090f521fec01089dd005a53cc62584310856004450390cd03323c62016c00501a609bc05e8080804300442ad800515de29c4a5980210782501404a82f71e25009600189dc8043001457794b310920dd44f48a32802700149a986771c9e3f1c841826f07b635d2005c01f000a004c00580031f2e02fc2ff81991e81007e002827501b9002e009831f0015004e4138005803e001410a8013007a23da00fc307003e004c01e8020803f004c01085630c3e00140508bb901921a4434580752a82007c2854021804a004c0028001008e4daca6a8bf71a6e3e5c71180211b9e00d413c8eef00e6012a012c00500ea004c096800125a2011c18f802d004a0a640648e73126a534c504809c804b004c002802d025a06fc10a8075058a00049688047011e0c7c85c954108a6085c02a80a3013a46a414e8d612ac624d47538a0a800b00cc0128307000a00ce30f8033002500f62b1802280674c0401591ea800b0014012c25900250016008801300ea001402480f50006020c46f89350e0a3584739862305ca0614741829c800b01d411280110ab6001401e8363004a0a0c0198985007e09e48178cd31e3500fe6c18e07040243e2019c075044a001401f903b002200243d0905d006500fe03a8225000a00f413c903b002200243d0905d007e19ec029403f9a0215ec702402586c640ec00880b100121e843d490710ece009402f82791b0639a49d98e10804b40ec00880090f4241740128033812200ca01ec005207601d4112801100121e8482e803d053201e400785a1091600cc817403da076004403a80090f42417400282250162013498f8025012100ce78a857b1ad100963d187510f424174838801104f200fc01993b3107a337a002d03b00ea0894008801308de019c1418299000a00941bd805500121e8482e8ceb263e00f42bc8279040a3802002c06705320a0c237903b0022025c004800f0f424dd42d0905d000a00f2033c46f207601d411282c5002600442ad90b900ce0d8c9fa837b0012345498f87a10f46056446c905d0ea23d642c486371e1d019e98f8075015640ec00880090f4241c405881bf08de0894162806700d62b1406c81d302e62d249d98ed880d7393c0df82c500ee04340358cf080cf01d42378279015a019a058c2ad16b502b6237828b053a35fc1188a1109f6039467e40ab80aa11bc5518aa5030606a449e8ab3155217cc6bf409181de3c3a02fce4f205e26141768f1a80a70d8c81d8279263e0cc4700401d9ac202c400e8288807f09e402f8e09057a397a019cdfb1c1e0664019400580260b3c1d7837b207600243d487710f4241742378e4f010e059c0298005013e00fc6f04087a45207e411e89e30352110a029d03b00121ea43b887a120ba405c81d803f19664b0476c403f99be36546d1403d8ae23c3a019cd2304f233ca010c0e91a6d004e019803d002608e485c803f00a650dc00e90490c3e0044684829d00864aec348868b2756595409f81bf06c200841c1953501d9014e00880ad000608540e786791fb6030c13a8a3107b6034a01fc033002608e401e829d008600fc001904900a61cfc043836318961d2413a80d2810f004401b80b501560a4201fc03d002608e4019829d008642e401f861f25761a4434593bf08d204fc1c380b514220082032c22f010d00ce05c82990022004c11c80330006085408b81c9070e342463681ff0f4241740098225007a01e4245800f121e02dc9e094cb204e376451983da806702e414c8013047200f40488033070e01e2019c03d00260a6405c809100aa08e423784ad06c6019499e831528ba01b4019833701ee0b4cb6f94f31366160c1a1406581720a6401e809113e60192048c00f0c8a024403295f5299502e60098239053200446848013044a00f405c836318961d2413a827301ee000c10a80d318da07fc3d0905d016e12540078db728d902de77b80b71f9902e601e8079001e02d405c8d3904ea51b46db8a328173003c01e80030c8a00fa05acc4b2a6a1d22055cd3914661b2404a406b867a01540df803080cf2a940358125136900fe0338c4b11a5008e925804326d1004e008803d004600fc05580b501ea)))) (q (q (ReplayFast.packedGroup 6 0x360038079053a0a0c0058007001e079c00a807505ca0a7c1b588cd0b420194066800c802b0014007864509161684765400b800a002c00a80691d25005600580070562005400784ad000a0064173801301a231ec75d4015800e002c158801500330014749800305ce2f6cadc826b1d0e0ddc5d64015800a0ac47498a93002a4cf4124811b00f6018c2c08178802b001474982e70026158c04481bb0519004e0028e93023601ec1bb8bf68017045c00280070016005406b801308de00b2009c2e90e6a00ac0094015800a001c174800f095a49a40438df280270014014801d012500360028ed31a363b5473c8d971cfe36542cb87b91fd5002e0028007088637ba004c645004d001e002800d000600241858307000e002c00080130d264cf404286bd001e018418a958104720a5400c8c8d002a17bc08683b28027000c186830b060e269411c829504c6078c60e890907d20e02005c00d000600241858307000e246407f80c5001500360038009060e00340098387008a158c01188f2802700340048307022500361c38009060e001c186800d0536004a00bc29b1b6d0036183830b0036002c9778049196e3d0414d85210929002e48c80ff134a0a5412e4009800e00240068693267a0c54005400d800a002400b800100060e0419e800d003e12842d884111be2015403a80310be61cf200fc00500020e0419e8003297227cc6f8803100a9005e002800900060d8c00b961900720f5c0594017800a0024001903b08de001c1b1837b003e02a4196933d0a9a008400b84a1000a19cc73a8d131d823afc2d88ead1d8615b449784110956218cb6896d520ba0f8402a8b0901823d6200bc363053a0a0c00b4021a74a303402d807c803f00240038021267a001c0048021000611bc00f84a10946001476085b111ee104416296d516f207da010c005001e00649a88128803f0a74141800906f60d8c0068017894e111c0028e750b1a3ab2006c05d0013001c0068017070e01d405780a7274e011419583c707de002419380210d221a2c0129369027a2d0c2e84009800a3064022829d03d200240c3818101322fd49258240802f003427e8386801b0e1c003800d274e0cb41958017064e0e1400f880726d64bbc08c8ea700664eac348864906c222bc1f183d28067201c19681191d4e4bbc0e0832b2b2a080c1e993a904f6582a00fc385001a001c9d38017064e0cac01080d10d224da4324861b003e22ba012c00526d23a4c47d852d058d007e1e9819327520f8c9c185d0802f005c4038024801b001c0068049100e4dac8af92ef023203c400f80252b2a001406d82a501363af2012c005053a067475d401fa5224a14381936e801b001400680170ce63aec6f78e751a263b0475f854b01bd005e002829d0482007c75d400d800a003c94886450481002602288f302260c541464007800a00242378003001a000400380250c5a4cf400b83af28ba33bc6f180331bed00961838003134a0a5413e805704b9001e002800d00120004684800308de0d8c003802f0c5a4cf4007802519de378c6fb8df51bd6005c1d78830805f000c47b4007800a001c1d7945d19de378c6fa80591bd50036002802f060e0024001846f006a0034316806d28ba31646c28cef1bee35c43888dea801b00bc01a800900060c1c0064035805e0c1c0048003006a0c1c00188f2805f00240018363005e517401cc0051a1233bc6f18df71bea35c46f583b1168100ce6fa88311bd500be0048003005e00cc01ac68911ed00ce004800311e600be0028009000611bc06b802d9bde0096097823d03f230bc4f14009804a08e400a8307005a0e1c002829b1d2656e401e8bf702360024063402d804a0c1c08b88f2804b045c1c3800500420344316821d004a3a4c034870728da0a74007908b02065b7a012c02100ea0ba4171802b0db21b7c050829d00721512010c0050481007e068819c801b0014a0f9619000a3a4c6f782772c0900260028d4302762d42002c005002200240068239060e0c3414d801f1a6e03cc1338003042a004c016401f80220014010801f15023e5c00182150049007e0088d09003e00ec00182151a1218b4002802f009e00cca798c4b1dc610ac1338eea8067001476e82671dc900be01a81ff0f521dc43d0905d20e202ec002803311a20cc44988d95007e099c127824d04a236c47c1802f257e3ddcaff8f20807f3cf46d380e3044e01c40b4809e807718b4002803b008e00ce02880d50411008614d8011002715143f18644801b0024009800d004200cc10a80f2806700140198215150100ce00f82150095007e002836306ea007c547803a804300341b48021001a0da4019800504fd00ce0068075044a001c1d7801306d200cca798013001a0da403a82250066001417b956e8067022c002837501d655ba016cd27194234ac0378d2c804b099c6d78f4d1ed23dbc1b983da803f001469c837506ee099c7a5400d8026003400890cd003e0094105400d802600cc0088a07003e000c012802d040e0032019c013003e000c0088025005a31b468481ff05ee1ea43fd8033114210ac6d083db1e2d00ce009800c805b0044359802d29e63f32016d4f305ee3bda00fc011000a00cc016804d003e0f6c01f404d800a032a019cc6d00223424002801f03fe1ea43fd803305ee55bc05294f32af2) (ReplayFast.packedGroup 3 0x3c99e88f68017001400680010016001c1738029002a050c948801d0026158c0124015801a00040058007002a01e200fd269002614647a0401b800a0b9c18f8e9301ce01fc75f4015800a0b9c00781e70c8a004c022804928450036003800b001a050c00d800d2522002a006c005000e00349348eba801b00140078645174a122c7654001800a0054a0f800d003e11bc0058007028600dc0008693000616c40ea8299293d007e0058007001a050c948801a803b070497795d10092201cb4b853104860d7a00ac00b000e00340a180150037517c01b4015800e01540068015093e26d45628adb041e2b7200ac00b2522)) (q (ReplayFast.packedGroup 2 0xb9c01e926911f5002e021800f095a004a004c00105361914003800300020c1c00c88f68007001c00083070006003c02180088007000414d80070002000c0208295029d000e000829b0002001c0018009852a553a001c001000e0a6c08b800f08860022000c0070002002c001800d095a1a4c47b400d8006) (q (ReplayFast.packedGroup 1 0x16000829b0012000c000830d060e001c322800b005e001400f82e68017005c01792848013000c0008307000e002400780430032002c25680050032) (ReplayFast.packedGroup 0 0x11000e000418380030012001402183670035)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31351 : (runProg 6 (evenMask 217) (s31351,get4 s31351 0) p31351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h40 h76 h84 h86 h88 h92 h104 h106 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31351 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u1 Z3 1)⟩,⟨Z934,(R Z5025 u76 76),Z934,Z934⟩,⟨Z2107,(R Z5978 u68 68),Z2107,Z2107⟩,⟨(R u88 Z2889 88),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u26 Z1314 26) u28 28),(R Z5175 u106 106),(R (R u26 Z1314 26) u28 28),(R (R u26 Z1314 26) u28 28)⟩,⟨Z2251,(R (R Z6543 u40 40) u104 104),Z2251,Z2251⟩,⟨(R Z3094 u28 28),(R Z7216 u82 82),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4302 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1629 u28 28),(R (R Z5395 u22 22) u86 86),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6743 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),(R (R (R Z7370 u40 40) u83 83) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z705,(R Z4852 u106 106),Z705,Z705⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5752,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2664,(R Z6897 u110 110),Z2664,Z2664⟩,⟨Z3420,(R Z7694 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3697,(R (R Z7837 u110 110) u116 116),(R u65 Z27 65)⟩,⟨(R Z1074 u86 86),(R Z5053 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2142,Z6096,Z2142,Z2142⟩,⟨(R u113 Z2952 113),Z7118,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3866,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1452,(R (R Z5325 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2276,Z6608,Z2276,Z2276⟩,⟨(R u63 Z3136 63),(R Z7252 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4554,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1723,(R (R Z5412 u22 22) u86 86),Z1723,Z1723⟩,⟨(R Z2505 u104 104),(R (R (R Z6786 u40 40) u68 68) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3265 63),Z7434,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4912 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1905,Z5784,Z1905,Z1905⟩,⟨(R u113 Z2733 113),(R (R Z6928 u83 83) u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3488,(R Z7723 u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3742,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1217 88),(R (R Z5086 u22 22) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2159,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2159,Z2159⟩,⟨(R Z3012 u106 106),(R Z7142 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z3986 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1497,(R (R Z5361 u22 22) u86 86),Z1497,Z1497⟩,⟨Z2341,(R (R Z6647 u40 40) u104 104),Z2341,Z2341⟩,⟨Z3185,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3185,Z3185⟩⟩,⟨⟨(R Z589 u28 28),Z4706,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1783,(R Z5634 u106 106),Z1783,Z1783⟩,⟨(R u113 Z2536 113),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3297 127),Z7583,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1943,Z5813,Z1943,Z1943⟩,⟨(R Z2779 u22 22),Z7000,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3536,Z7754,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z154,Z3774,Z154,Z154⟩,⟨(R Z1285 u90 90),Z5153,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2229,Z6418,Z2229,Z2229⟩,⟨(R u127 Z3049 127),Z7166,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4186,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1542,(R (R Z5378 u22 22) u86 86),Z1542,Z1542⟩,⟨Z2360,(R Z6718 u68 68),Z2360,Z2360⟩,⟨Z3218,(R Z7327 u83 83),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z658 79),Z4758,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,Z5721,Z1817,Z1817⟩,⟨(R u113 Z2573 113),(R (R Z6870 u68 68) u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3351,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z768 15),(R Z5004 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2002 u40 40),(R Z5847 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2826 63),(R Z7035 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3596,(R (R Z7777 u40 40) u104 104),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R (R (R Z7824 u40 40) u104 104) u116 116),(R u1 Z11 1)⟩,⟨(R Z941 u20 20),(R (R Z5036 u76 76) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2125,(R (R (R Z6003 u40 40) u68 68) u104 104),Z2125,Z2125⟩,⟨(R u49 Z2920 49),(R Z7066 u83 83),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3841,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1361,Z5179,Z1361,Z1361⟩,⟨Z2255,(R Z6556 u110 110),Z2255,Z2255⟩,⟨Z3100,(R (R Z7224 u82 82) u116 116),Z3100,Z3100⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4310 u22 22) u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u92 Z1645 92),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6747 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3252 127),(R (R (R (R Z7379 u40 40) u83 83) u104 104) u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z714,(R Z4869 u106 106),Z714,Z714⟩,⟨Z1871,Z5757,Z1871,Z1871⟩,⟨(R Z2671 u20 20),(R Z6904 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3437,(R Z7702 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R Z7844 u110 110),(R u65 Z31 65)⟩,⟨Z1142,(R (R Z5073 u22 22) u86 86),Z1142,Z1142⟩,⟨Z2146,(R (R Z6142 u40 40) u104 104),Z2146,Z2146⟩,⟨(R u113 Z2958 113),(R Z7125 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z284,Z3874,Z284,Z284⟩,⟨Z1470,(R (R Z5344 u22 22) u86 86),Z1470,Z1470⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6631 u40 40) u104 104),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3151 127),(R Z7256 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4610,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1737,(R (R Z5416 u22 22) u86 86),Z1737,Z1737⟩,⟨(R u49 Z2515 49),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),Z7447,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4918 u76 76),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1920,(R Z5796 u106 106),Z1920,Z1920⟩,⟨(R u113 Z2744 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3495,(R Z7729 u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5131 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2191,(R Z6228 u82 82),Z2191,Z2191⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R (R Z7154 u40 40) u104 104) u110 110),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1503,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1503,Z1503⟩,⟨(R Z2345 u110 110),(R (R Z6652 u40 40) u104 104),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3195,(R (R Z7284 u82 82) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z619 15),(R Z4733 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1789,Z5659,Z1789,Z1789⟩,⟨Z2541,(R Z6846 u68 68),Z2541,Z2541⟩,⟨Z3316,(R (R Z7590 u40 40) u104 104),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z755 79),(R Z4980 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1960,(R Z5821 u106 106),Z1960,Z1960⟩,⟨Z2790,(R (R (R Z7019 u40 40) u104 104) u116 116),Z2790,Z2790⟩,⟨Z3563,Z7758,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3797,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u26 Z1294 26),(R Z5158 u106 106),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2238,Z6432,Z2238,Z2238⟩,⟨(R u127 Z3057 127),(R Z7170 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4270 u22 22) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5382 u22 22) u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2364,(R Z6726 u68 68),Z2364,Z2364⟩,⟨(R Z3226 u110 110),(R Z7348 u83 83),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z679,(R (R Z4788 u22 22) u86 86),Z679,Z679⟩,⟨Z1822,(R Z5733 u106 106),Z1822,Z1822⟩,⟨(R u49 Z2595 49),(R Z6877 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3359,(R Z7624 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z792 79),(R Z5008 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2022,Z5853,Z2022,Z2022⟩,⟨(R u127 Z2841 127),(R Z7042 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3616,(R (R Z7781 u40 40) u104 104),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R (R (R Z7828 u40 40) u104 104) u110 110),(R u65 Z19 65)⟩,⟨(R Z1046 u22 22),(R (R Z5041 u76 76) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2133 u106 106),Z6030,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2929 49),(R Z7079 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z249,Z3849,Z249,Z249⟩,⟨(R u92 Z1371 92),Z5190,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2259,(R (R Z6575 u40 40) u104 104),Z2259,Z2259⟩,⟨(R u92 Z3110 92),(R Z7239 u82 82),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z481,Z4482,Z481,Z481⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5403 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2475 u40 40),(R (R Z6755 u68 68) u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3256 127),(R Z7387 u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z721 u110 110),Z4879,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1892,(R Z5769 u106 106),Z1892,Z1892⟩,⟨(R u49 Z2701 49),(R (R Z6913 u82 82) u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3455,(R (R Z7712 u40 40) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,Z7848,(R u1 Z36 1)⟩,⟨(R u88 Z1159 88),(R (R Z5078 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2150,(R Z6154 u110 110),Z2150,Z2150⟩,⟨Z2968,Z7131,Z2968,Z2968⟩⟩,⟨⟨(R Z294 u86 86),Z3879,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1480,(R (R Z5349 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2300,(R (R Z6636 u40 40) u104 104),Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R (R Z7262 u82 82) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4653 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1757,Z5504,Z1757,Z1757⟩,⟨(R u113 Z2525 113),(R Z6817 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3273 63),Z7467,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1929,(R Z5800 u106 106),Z1929,Z1929⟩,⟨Z2756,Z6982,Z2756,Z2756⟩,⟨Z3501,(R (R Z7741 u40 40) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1239 26),Z5142,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2212,Z6298,Z2212,Z2212⟩,⟨(R u63 Z3023 63),Z7158,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4125 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1510,(R (R Z5370 u22 22) u86 86),Z1510,Z1510⟩,⟨Z2352,Z6672,Z2352,Z2352⟩,⟨Z3199,(R (R Z7290 u82 82) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z631 15),(R Z4740 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1799,(R Z5692 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2545 49),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,Z7596,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z760 15),(R Z4986 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1973 u104 104),(R Z5838 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2801 u86 86),Z7026,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3572,Z7762,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3811,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u26 Z1298 26),Z5164,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2243,Z6448,Z2243,Z2243⟩,⟨Z3068,(R (R Z7177 u82 82) u83 83),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4277 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5386 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2368,(R (R Z6732 u68 68) u83 83),Z2368,Z2368⟩,⟨(R u63 Z3232 63),(R Z7353 u83 83),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z690,(R (R (R Z4792 u22 22) u86 86) u106 106),Z690,Z690⟩,⟨Z1832,(R Z5737 u106 106),Z1832,Z1832⟩,⟨(R u49 Z2610 49),(R Z6884 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3378,(R Z7631 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z811,(R (R Z5014 u76 76) u106 106),Z811,Z811⟩,⟨(R Z2028 u104 104),Z5862,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2850 127),(R Z7047 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3620,(R (R (R Z7799 u40 40) u104 104) u110 110),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R (R Z7832 u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z1065,(R Z5047 u76 76),Z1065,Z1065⟩,⟨Z2138,(R (R Z6074 u40 40) u104 104),Z2138,Z2138⟩,⟨(R u113 Z2940 113),Z7102,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z269,Z3860,Z269,Z269⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5318 u22 22) u86 86),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2263,Z6600,Z2263,Z2263⟩,⟨Z3124,(R (R Z7245 u82 82) u116 116),Z3124,Z3124⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4534,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5408 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2479 u40 40),(R (R Z6762 u68 68) u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3260 127),(R (R Z7394 u83 83) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1897,(R Z5773 u106 106),Z1897,Z1897⟩,⟨(R u49 Z2719 49),(R Z6919 u83 83),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3463,(R (R Z7716 u40 40) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5082 u22 22) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2154,(R Z6204 u82 82),Z2154,Z2154⟩,⟨(R u26 Z2984 26),Z7135,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R Z299 u86 86),Z3884,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1492,(R (R Z5354 u22 22) u86 86),Z1492,Z1492⟩,⟨Z2318,(R (R (R Z6641 u40 40) u104 104) u116 116),Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z569,(R Z4670 u106 106),Z569,Z569⟩,⟨(R Z1762 u106 106),(R Z5610 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2530 113),(R Z6834 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),(R (R Z7473 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1933,Z5806,Z1933,Z1933⟩,⟨(R Z2775 u22 22),(R (R Z6994 u40 40) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3519,(R (R (R Z7750 u40 40) u104 104) u110 110),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1274,Z5148,Z1274,Z1274⟩,⟨Z2219,Z6406,Z2219,Z2219⟩,⟨(R u63 Z3031 63),Z7162,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z354,Z4146,Z354,Z354⟩,⟨(R u26 Z1519 26),(R (R Z5374 u22 22) u86 86),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2356,(R Z6698 u110 110),Z2356,Z2356⟩,⟨Z3210,(R Z7306 u83 83),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z647 79),(R Z4747 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1812,Z5713,Z1812,Z1812⟩,⟨(R u49 Z2549 49),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,Z7611,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z764 15),(R Z4998 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1977,(R Z5843 u106 106),Z1977,Z1977⟩,⟨(R Z2805 u86 86),Z7030,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3589,(R Z7767 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3817,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1308 26),Z5168,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2247,(R Z6522 u116 116),Z2247,Z2247⟩,⟨Z3083,(R (R Z7187 u82 82) u83 83),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2373,(R Z6738 u68 68),Z2373,Z2373⟩,⟨(R u63 Z3238 63),(R Z7360 u83 83),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z694,(R (R Z4797 u22 22) u86 86),Z694,Z694⟩,⟨(R Z1839 u40 40),Z5743,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2652,Z6891,Z2652,Z2652⟩,⟨Z3395,(R (R Z7690 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5019 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2096,(R (R Z5926 u40 40) u104 104),Z2096,Z2096⟩,⟨Z2860,(R Z7052 u82 82),Z2860,Z2860⟩,⟨Z3637,(R Z7808 u110 110),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R (R Z7821 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R Z938 u20 20),(R Z5027 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2108,(R Z5980 u68 68),Z2108,Z2108⟩,⟨(R u88 Z2900 88),(R Z7062 u83 83),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,(R Z5176 u106 106),Z1341,Z1341⟩,⟨Z2252,(R (R Z6544 u40 40) u104 104),Z2252,Z2252⟩,⟨(R Z3095 u28 28),(R Z7217 u82 82),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z455,(R (R Z4303 u22 22) u86 86),Z455,Z455⟩,⟨(R Z1630 u24 24),(R (R Z5396 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6744 u68 68) u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7376 u83 83),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z708,Z4855,Z708,Z708⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5754 u106 106),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2668,(R Z6898 u116 116),Z2668,Z2668⟩,⟨Z3432,Z7695,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3701,(R Z7839 u110 110),(R u65 Z28 65)⟩,⟨Z1075,(R Z5054 u76 76),Z1075,Z1075⟩,⟨Z2143,Z6118,Z2143,Z2143⟩,⟨(R u113 Z2953 113),(R (R Z7121 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z275,Z3868,Z275,Z275⟩,⟨Z1455,(R (R Z5341 u22 22) u86 86),Z1455,Z1455⟩,⟨Z2285,(R Z6616 u110 110),Z2285,Z2285⟩,⟨(R u63 Z3137 63),(R (R Z7253 u82 82) u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4561 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1733,(R (R Z5413 u22 22) u86 86),Z1733,Z1733⟩,⟨(R u49 Z2509 49),(R Z6792 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R (R Z7437 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4913 u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1906,Z5785,Z1906,Z1906⟩,⟨(R u113 Z2738 113),(R Z6931 u83 83),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3489,(R Z7724 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3745,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5087 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2160,(R Z6211 u82 82),Z2160,Z2160⟩,⟨(R Z3013 u90 90),(R (R Z7145 u40 40) u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4057 u22 22) u76 76) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1499,(R (R Z5362 u22 22) u86 86),Z1499,Z1499⟩,⟨(R Z2342 u110 110),(R (R Z6648 u40 40) u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3186,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R Z590 u28 28),Z4715,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z1786,Z5639,Z1786,Z1786⟩,⟨(R u113 Z2537 113),(R Z6842 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3298 127),(R Z7585 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1944,Z5816,Z1944,Z1944⟩,⟨Z2781,(R (R Z7009 u40 40) u104 104),Z2781,Z2781⟩,⟨Z3540,(R Z7755 u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z159,Z3793,Z159,Z159⟩,⟨(R Z1286 u90 90),Z5154,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2230,(R (R Z6422 u40 40) u104 104),Z2230,Z2230⟩,⟨(R u127 Z3050 127),(R (R Z7167 u110 110) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4254 u22 22) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5379 u22 22) u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2361,(R Z6721 u68 68),Z2361,Z2361⟩,⟨Z3221,(R Z7330 u83 83),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z659 79),(R Z4761 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1818,Z5724,Z1818,Z1818⟩,⟨(R u113 Z2575 113),(R Z6873 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,(R (R Z7616 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5005 u76 76) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2015,(R Z5848 u106 106),Z2015,Z2015⟩,⟨(R u127 Z2834 127),(R (R Z7037 u82 82) u83 83),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3613,(R (R (R Z7778 u40 40) u104 104) u110 110),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3658,(R (R Z7825 u40 40) u104 104),(R u1 Z12 1)⟩,⟨Z1023,(R (R Z5037 u76 76) u106 106),Z1023,Z1023⟩,⟨Z2128,(R (R (R Z6004 u40 40) u68 68) u104 104),Z2128,Z2128⟩,⟨(R u49 Z2921 49),(R Z7067 u83 83),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3842,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1363 u28 28),Z5183,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2256,Z6564,Z2256,Z2256⟩,⟨(R u92 Z3101 92),(R Z7225 u82 82),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z472,(R Z4442 u106 106),Z472,Z472⟩,⟨(R u92 (R u88 Z1649 88) 92),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6751 u68 68) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3253 127),(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z718,Z4871,Z718,Z718⟩,⟨Z1873,Z5758,Z1873,Z1873⟩,⟨(R Z2672 u20 20),(R Z6906 u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3439,Z7704,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R Z7845 u110 110),(R u65 Z32 65)⟩,⟨(R Z1153 u24 24),(R (R Z5075 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2147,(R (R Z6143 u40 40) u104 104),Z2147,Z2147⟩,⟨Z2961,Z7127,Z2961,Z2961⟩⟩,⟨⟨Z286,Z3875,Z286,Z286⟩,⟨Z1471,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1471,Z1471⟩,⟨(R Z2293 u76 76),(R (R Z6632 u40 40) u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3152 127),(R Z7257 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4630,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1750,(R (R Z5417 u22 22) u86 86),Z1750,Z1750⟩,⟨(R u49 Z2518 49),(R Z6813 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),(R Z7450 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4919 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1922,(R Z5797 u106 106),Z1922,Z1922⟩,⟨(R u113 Z2745 113),Z6966,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3496,(R Z7731 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3758,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1235,Z5138,Z1235,Z1235⟩,⟨Z2197,(R Z6264 u83 83),Z2197,Z2197⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R (R Z7155 u40 40) u104 104) u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4073 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1504,(R (R Z5367 u22 22) u86 86),Z1504,Z1504⟩,⟨Z2349,Z6656,Z2349,Z2349⟩,⟨Z3196,(R Z7286 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1796,Z5663,Z1796,Z1796⟩,⟨(R u49 Z2542 49),(R Z6847 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,Z7592,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z757 79),(R Z4981 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1969,Z5828,Z1969,Z1969⟩,⟨Z2791,(R (R Z7020 u40 40) u104 104),Z2791,Z2791⟩,⟨Z3564,(R Z7759 u110 110),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3799,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u26 Z1295 26),Z5159,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2240,(R Z6434 u110 110),Z2240,Z2240⟩,⟨(R u127 Z3061 127),(R Z7171 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4271 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5383 u22 22) u86 86) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2365,(R (R Z6728 u68 68) u116 116),Z2365,Z2365⟩,⟨(R Z3227 u110 110),(R (R Z7349 u83 83) u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z680,(R (R Z4789 u22 22) u86 86),Z680,Z680⟩,⟨Z1826,(R Z5734 u106 106),Z1826,Z1826⟩,⟨(R u49 Z2597 49),(R (R Z6880 u68 68) u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,Z7626,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z793 79),(R Z5009 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2024 u104 104),Z5858,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2846 127),(R Z7043 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3617,(R Z7788 u116 116),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,(R (R (R Z7829 u40 40) u104 104) u110 110),(R u65 Z20 65)⟩,⟨(R Z1048 u22 22),(R Z5043 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2134 u106 106),Z6050,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2930 49),Z7096,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z251,Z3854,Z251,Z251⟩,⟨(R Z1393 u83 83),Z5192,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2260,(R (R Z6576 u40 40) u104 104),Z2260,Z2260⟩,⟨(R u92 Z3113 92),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4494,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5404 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2476 u40 40),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3257 127),(R Z7390 u83 83),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z722 u110 110),(R Z4884 u106 106),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1893,(R Z5770 u106 106),Z1893,Z1893⟩,⟨(R u49 Z2705 49),(R (R Z6914 u82 82) u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3456,(R (R Z7713 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R (R Z7849 u110 110) u116 116),(R u1 Z37 1)⟩,⟨(R u88 Z1165 88),(R (R Z5079 u22 22) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2151,Z6162,Z2151,Z2151⟩,⟨Z2977,Z7132,Z2977,Z2977⟩⟩,⟨⟨(R Z296 u86 86),Z3880,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1482,(R (R Z5350 u22 22) u86 86),Z1482,Z1482⟩,⟨Z2303,(R (R (R Z6638 u40 40) u104 104) u110 110),Z2303,Z2303⟩,⟨(R u127 Z3163 127),(R Z7263 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4654 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1759 u106 106),Z5508,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2526 113),(R Z6829 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3274 63),(R (R Z7469 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1930,(R Z5801 u106 106),Z1930,Z1930⟩,⟨Z2764,(R (R Z6985 u40 40) u104 104),Z2764,Z2764⟩,⟨Z3505,Z7743,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1242 26),Z5143,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2214,Z6315,Z2214,Z2214⟩,⟨(R u63 Z3024 63),(R Z7159 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4126 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1512 26),(R (R Z5371 u22 22) u86 86),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2353,(R Z6674 u110 110),Z2353,Z2353⟩,⟨Z3200,(R (R Z7291 u82 82) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4744 u76 76) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1800,Z5704,Z1800,Z1800⟩,⟨(R u49 Z2546 49),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,(R (R Z7598 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z761 15),(R Z4989 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5839 u106 106),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z2802 u86 86),(R Z7027 u110 110),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3574,(R (R Z7763 u110 110) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3813,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1305 26),(R Z5165 u106 106),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2244,Z6499,Z2244,Z2244⟩,⟨Z3071,(R (R Z7179 u82 82) u83 83),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4278 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5387 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2369,(R Z6733 u68 68),Z2369,Z2369⟩,⟨(R u63 Z3233 63),(R (R (R Z7355 u40 40) u83 83) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z691,(R (R Z4793 u22 22) u86 86),Z691,Z691⟩,⟨Z1833,Z5740,Z1833,Z1833⟩,⟨(R u113 Z2632 113),(R Z6885 u83 83),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,Z7632,Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5015 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2083,Z5863,Z2083,Z2083⟩,⟨(R u127 Z2852 127),(R Z7048 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3632,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R Z7833 u110 110),(R u65 Z24 65)⟩,⟨(R Z1070 u86 86),(R Z5048 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2139,(R (R Z6075 u40 40) u104 104),Z2139,Z2139⟩,⟨(R u113 Z2943 113),(R Z7104 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3861,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2264,(R (R Z6602 u40 40) u104 104),Z2264,Z2264⟩,⟨(R u63 Z3125 63),(R Z7247 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4538,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5409 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R Z6763 u68 68) u82 82),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u127 Z3261 127),(R (R Z7396 u83 83) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4908 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1899,Z5775,Z1899,Z1899⟩,⟨(R u113 Z2727 113),(R Z6921 u83 83),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3464,(R (R Z7717 u40 40) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5083 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2155,(R (R (R Z6205 u40 40) u82 82) u104 104),Z2155,Z2155⟩,⟨Z2986,Z7136,Z2986,Z2986⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨Z1494,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1494,Z1494⟩,⟨Z2319,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2319,Z2319⟩,⟨Z3175,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z580,Z4679,Z580,Z580⟩,⟨(R Z1763 u106 106),Z5611,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2531 113),(R (R Z6836 u68 68) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3294 127),Z7482,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1934,Z5807,Z1934,Z1934⟩,⟨(R Z2776 u22 22),Z6995,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3521,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3769,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1280,Z5149,Z1280,Z1280⟩,⟨Z2223,Z6407,Z2223,Z2223⟩,⟨(R u63 Z3035 63),(R Z7163 u110 110),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z364,Z4158,Z364,Z364⟩,⟨Z1529,(R (R (R Z5375 u22 22) u86 86) u106 106),Z1529,Z1529⟩,⟨Z2357,(R Z6706 u116 116),Z2357,Z2357⟩,⟨Z3212,(R Z7321 u83 83),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z648 79),(R Z4750 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1813,Z5715,Z1813,Z1813⟩,⟨(R u49 Z2550 49),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3328,(R (R Z7612 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z765 15),(R Z4999 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1990,(R Z5844 u106 106),Z1990,Z1990⟩,⟨Z2806,(R (R Z7031 u110 110) u116 116),Z2806,Z2806⟩,⟨Z3591,Z7768,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3823,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u26 Z1310 26) u28 28),(R Z5172 u106 106),(R (R u26 Z1310 26) u28 28),(R (R u26 Z1310 26) u28 28)⟩,⟨Z2248,Z6540,Z2248,Z2248⟩,⟨Z3085,(R Z7193 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4290 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1606,(R (R Z5391 u22 22) u86 86),Z1606,Z1606⟩,⟨Z2401,(R Z6739 u68 68),Z2401,Z2401⟩,⟨(R u63 Z3241 63),(R Z7361 u83 83),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z695,(R (R Z4798 u22 22) u86 86),Z695,Z695⟩,⟨Z1846,Z5744,Z1846,Z1846⟩,⟨Z2653,Z6892,Z2653,Z2653⟩,⟨Z3397,Z7691,Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5022 u76 76) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2099,(R Z5958 u68 68),Z2099,Z2099⟩,⟨Z2870,(R Z7053 u83 83),Z2870,Z2870⟩,⟨Z3639,Z7810,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R (R Z7822 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R Z939 u20 20),(R Z5028 u76 76),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2109,(R Z5988 u68 68),Z2109,Z2109⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7063 u83 83),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3831,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1355,(R Z5177 u106 106),Z1355,Z1355⟩,⟨Z2253,Z6548,Z2253,Z2253⟩,⟨(R Z3096 u28 28),(R (R (R Z7220 u40 40) u82 82) u104 104),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z459,(R (R Z4306 u22 22) u86 86),Z459,Z459⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R (R Z5397 u22 22) u86 86) u106 106),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6745 u68 68) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3250 127),(R (R (R Z7377 u40 40) u83 83) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z709,Z4858,Z709,Z709⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5755,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R Z2669 u20 20),(R (R Z6901 u82 82) u83 83),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3434,Z7696,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3703,(R Z7841 u116 116),(R u65 Z29 65)⟩,⟨Z1129,(R Z5055 u76 76),Z1129,Z1129⟩,⟨Z2144,Z6126,Z2144,Z2144⟩,⟨(R u113 Z2955 113),Z7123,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z277,Z3869,Z277,Z277⟩,⟨Z1456,(R (R Z5342 u22 22) u86 86),Z1456,Z1456⟩,⟨(R (R Z2290 u76 76) u106 106),Z6624,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3140 63),(R (R Z7254 u82 82) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4575,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1735,(R (R Z5414 u22 22) u86 86),Z1735,Z1735⟩,⟨(R u49 Z2510 49),(R Z6807 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),Z7444,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4914 u76 76) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1918,Z5788,Z1918,Z1918⟩,⟨(R u113 Z2739 113),Z6960,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3491,Z7725,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5092,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2162,(R Z6216 u82 82),Z2162,Z2162⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z7152 u40 40) u104 104),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1500,(R (R Z5363 u22 22) u86 86),Z1500,Z1500⟩,⟨(R Z2343 u110 110),(R (R Z6650 u40 40) u104 104),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3189,(R (R Z7279 u82 82) u110 110),Z3189,Z3189⟩⟩,⟨⟨(R Z591 u28 28),Z4718,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z1787,Z5649,Z1787,Z1787⟩,⟨(R u113 Z2538 113),(R Z6843 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3299 127),Z7586,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1956,(R Z5818 u106 106),Z1956,Z1956⟩,⟨Z2782,(R (R Z7017 u40 40) u104 104),Z2782,Z2782⟩,⟨Z3542,(R Z7756 u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3794,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1287,Z5155,Z1287,Z1287⟩,⟨Z2236,(R (R Z6423 u40 40) u104 104),Z2236,Z2236⟩,⟨(R u127 Z3051 127),(R Z7168 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z4262 u22 22) u86 86),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5380 u22 22) u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2362,(R Z6722 u68 68),Z2362,Z2362⟩,⟨(R Z3224 u110 110),(R Z7343 u83 83),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z660 79),Z4767,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1820,(R Z5725 u106 106),Z1820,Z1820⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6875 u68 68) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3353,(R (R Z7617 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z787 79),(R Z5006 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2016,(R Z5849 u106 106),Z2016,Z2016⟩,⟨(R u127 Z2837 127),(R Z7038 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3614,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3661,(R (R Z7826 u40 40) u104 104),(R u1 Z14 1)⟩,⟨Z1038,(R (R Z5038 u76 76) u106 106),Z1038,Z1038⟩,⟨(R Z2130 u106 106),(R (R Z6018 u68 68) u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2926 49),(R (R Z7075 u40 40) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z244,Z3843,Z244,Z244⟩,⟨(R Z1364 u28 28),Z5186,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2257,Z6568,Z2257,Z2257⟩,⟨(R u92 Z3107 92),(R Z7226 u82 82),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u26 Z475 26),Z4446,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u92 (R u88 Z1650 88) 92),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨Z2454,(R (R Z6753 u68 68) u82 82),Z2454,Z2454⟩,⟨(R u127 Z3254 127),(R (R (R Z7381 u40 40) u83 83) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4876 u106 106),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1885,(R Z5761 u106 106),Z1885,Z1885⟩,⟨(R Z2673 u20 20),(R (R (R Z6910 u40 40) u82 82) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3451,(R (R Z7705 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R Z7846 u116 116),(R u65 Z34 65)⟩,⟨(R Z1154 u24 24),(R (R Z5076 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2148,(R (R Z6144 u40 40) u104 104),Z2148,Z2148⟩,⟨Z2965,Z7128,Z2965,Z2965⟩⟩,⟨⟨Z288,Z3876,Z288,Z288⟩,⟨Z1478,(R (R Z5346 u22 22) u86 86),Z1478,Z1478⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6634 u40 40) u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3153 127),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4635,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1751,(R Z5457 u106 106),Z1751,Z1751⟩,⟨(R u49 Z2522 49),(R (R Z6815 u68 68) u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3271 63),Z7460,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1923,(R Z5798 u106 106),Z1923,Z1923⟩,⟨Z2750,(R Z6967 u110 110),Z2750,Z2750⟩,⟨Z3498,(R (R Z7734 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,⟨(R u26 Z1236 26),Z5139,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2198,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2198,Z2198⟩,⟨Z3018,(R (R Z7156 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),(R Z4110 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1506 26),(R (R Z5368 u22 22) u86 86),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2350,(R Z6658 u110 110),Z2350,Z2350⟩,⟨Z3197,(R (R Z7288 u82 82) u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z622 15),(R Z4738 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1797,(R Z5665 u106 106),Z1797,Z1797⟩,⟨(R u49 Z2543 49),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,(R Z7594 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z758,(R (R Z4984 u76 76) u106 106),Z758,Z758⟩,⟨(R (R Z1971 u104 104) u110 110),Z5829,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2793,(R (R Z7021 u40 40) u104 104),Z2793,Z2793⟩,⟨Z3566,(R Z7760 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3800,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u26 Z1296 26),Z5160,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2241,Z6442,Z2241,Z2241⟩,⟨(R u127 Z3062 127),Z7172,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4274 u22 22) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5384 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2366,(R Z6730 u68 68),Z2366,Z2366⟩,⟨(R Z3228 u110 110),(R Z7351 u83 83),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z688,(R (R Z4790 u22 22) u86 86),Z688,Z688⟩,⟨Z1827,(R Z5735 u106 106),Z1827,Z1827⟩,⟨(R u49 Z2598 49),(R (R Z6881 u68 68) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3373,(R Z7628 u110 110),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z794 79),(R Z5011 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2025 u104 104),Z5859,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2847 127),(R Z7045 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3618,(R (R Z7797 u40 40) u104 104),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u65 Z21 65)⟩,⟨Z1063,(R Z5044 u76 76),Z1063,Z1063⟩,⟨Z2135,Z6059,Z2135,Z2135⟩,⟨(R u49 Z2932 49),Z7097,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z258,Z3858,Z258,Z258⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5314 u22 22) u86 86),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2261,(R Z6587 u110 110),Z2261,Z2261⟩,⟨(R u92 Z3116 92),(R Z7243 u82 82),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4510,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5405 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2477,(R (R Z6759 u68 68) u82 82),Z2477,Z2477⟩,⟨(R u127 Z3258 127),(R Z7391 u83 83),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4885 u106 106),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1894,(R Z5771 u106 106),Z1894,Z1894⟩,⟨(R u49 Z2706 49),(R Z6915 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3458,(R (R (R Z7714 u40 40) u104 104) u110 110),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3725,(R Z7851 u110 110),(R u1 Z38 1)⟩,⟨Z1171,(R (R Z5080 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2152,Z6166,Z2152,Z2152⟩,⟨(R u26 Z2978 26),(R Z7133 u110 110),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z297 u86 86),Z3881,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1490,(R (R Z5352 u22 22) u86 86),Z1490,Z1490⟩,⟨Z2304,(R (R (R Z6639 u40 40) u104 104) u110 110),Z2304,Z2304⟩,⟨(R u127 Z3164 127),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4658 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1760 u106 106),(R Z5601 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2527 113),(R Z6830 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),(R (R (R Z7470 u40 40) u104 104) u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4942 u22 22) u76 76) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1931,Z5802,Z1931,Z1931⟩,⟨Z2767,Z6987,Z2767,Z2767⟩,⟨Z3506,(R (R Z7748 u40 40) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1254,Z5144,Z1254,Z1254⟩,⟨Z2217,(R (R Z6323 u40 40) u104 104),Z2217,Z2217⟩,⟨(R u63 Z3025 63),(R Z7160 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z349,(R (R Z4127 u22 22) u86 86),Z349,Z349⟩,⟨(R u26 Z1513 26),(R (R Z5372 u22 22) u86 86),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2354,Z6688,Z2354,Z2354⟩,⟨Z3201,(R Z7292 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z645 79),(R Z4745 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1801,Z5708,Z1801,Z1801⟩,⟨(R u49 Z2547 49),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,Z7604,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z762 15),(R Z4991 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1975 u110 110),(R Z5841 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2803 u86 86),(R Z7028 u116 116),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3575,(R Z7765 u110 110),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3814,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1306 26),Z5166,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2245,(R (R Z6506 u40 40) u104 104),Z2245,Z2245⟩,⟨Z3074,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4279 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5388 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2370,(R Z6735 u68 68),Z2370,Z2370⟩,⟨(R u63 Z3235 63),(R Z7356 u83 83),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z692,(R (R Z4795 u22 22) u86 86),Z692,Z692⟩,⟨Z1834,Z5741,Z1834,Z1834⟩,⟨(R u113 Z2634 113),Z6888,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3392,Z7688,Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5017 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2084,Z5865,Z2084,Z2084⟩,⟨Z2855,(R (R Z7050 u82 82) u116 116),Z2855,Z2855⟩,⟨Z3633,(R (R Z7801 u40 40) u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,Z7835,(R u65 Z25 65)⟩,⟨(R Z1071 u86 86),(R Z5051 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2140,(R (R Z6076 u40 40) u104 104),Z2140,Z2140⟩,⟨(R u113 Z2946 113),Z7105,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3863,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u92 (R (R Z1443 u76 76) u90 90) 92),(R (R Z5323 u22 22) u86 86),(R u92 (R (R Z1443 u76 76) u90 90) 92),(R u92 (R (R Z1443 u76 76) u90 90) 92)⟩,⟨Z2273,(R (R Z6603 u40 40) u104 104),Z2273,Z2273⟩,⟨(R u63 Z3127 63),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4546,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5410 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u127 Z3263 127),Z7412,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4910 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1900,Z5777,Z1900,Z1900⟩,⟨(R u113 Z2731 113),(R Z6922 u83 83),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3465,Z7718,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5084 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2156,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2156,Z2156⟩,⟨Z2992,(R (R Z7138 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z308 15),Z3886,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1495,(R (R Z5359 u22 22) u86 86),Z1495,Z1495⟩,⟨Z2338,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2338,Z2338⟩,⟨Z3177,(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110),Z3177,Z3177⟩⟩,⟨⟨Z587,Z4682,Z587,Z587⟩,⟨Z1765,Z5621,Z1765,Z1765⟩,⟨(R u113 Z2533 113),(R Z6838 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),Z7578,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1941,Z5809,Z1941,Z1941⟩,⟨(R Z2777 u22 22),Z6996,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3524,(R (R Z7752 u40 40) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z146,Z3771,Z146,Z146⟩,⟨(R Z1282 u90 90),(R Z5150 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2224,Z6410,Z2224,Z2224⟩,⟨(R u63 Z3037 63),(R Z7164 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4174,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1530,(R (R Z5376 u22 22) u86 86),Z1530,Z1530⟩,⟨Z2358,(R Z6713 u68 68),Z2358,Z2358⟩,⟨Z3214,(R Z7322 u83 83),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4752 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1814,Z5716,Z1814,Z1814⟩,⟨(R u49 Z2551 49),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3335,(R (R Z7613 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z766 15),(R Z5001 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1998 u40 40),(R Z5845 u106 106),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2814 63),(R Z7033 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3593,(R (R Z7769 u40 40) u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3826,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u26 Z1311 26) u28 28),(R Z5173 u106 106),(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨Z2249,(R (R Z6541 u40 40) u104 104),Z2249,Z2249⟩,⟨Z3092,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4294 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z5393 u22 22) u86 86),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3244 63),(R (R (R Z7363 u40 40) u83 83) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z702,(R Z4831 u106 106),Z702,Z702⟩,⟨(R (R Z1865 u104 104) u116 116),Z5745,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2658,(R (R Z6894 u40 40) u104 104),Z2658,Z2658⟩,⟨Z3399,Z7692,Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5023 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2104,(R (R Z5962 u68 68) u82 82),Z2104,Z2104⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7055 u83 83),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3641,(R (R Z7818 u40 40) u104 104),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R (R (R Z7823 u40 40) u104 104) u110 110),(R u1 Z9 1)⟩,⟨(R Z940 u20 20),(R (R Z5029 u76 76) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2121,(R (R (R Z6002 u40 40) u68 68) u104 104),Z2121,Z2121⟩,⟨Z2912,(R (R Z7065 u83 83) u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z237 65),Z3832,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1356,Z5178,Z1356,Z1356⟩,⟨Z2254,Z6552,Z2254,Z2254⟩,⟨(R Z3097 u28 28),(R Z7222 u82 82),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4308 u22 22) u86 86),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u92 (R u88 Z1643 88) 92),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6746 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),(R (R (R Z7378 u40 40) u83 83) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z711,(R Z4861 u106 106),Z711,Z711⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5756,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R Z2670 u20 20),(R Z6902 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3436,(R (R Z7698 u40 40) u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3706,Z7842,(R u65 Z30 65)⟩,⟨Z1141,(R Z5056 u76 76),Z1141,Z1141⟩,⟨Z2145,Z6130,Z2145,Z2145⟩,⟨(R u113 Z2956 113),(R Z7124 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z282,Z3873,Z282,Z282⟩,⟨Z1465,(R (R Z5343 u22 22) u86 86),Z1465,Z1465⟩,⟨(R (R Z2291 u76 76) u106 106),Z6628,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3149,(R Z7255 u82 82),Z3149,Z3149⟩⟩,⟨⟨(R u15 Z519 15),(R Z4593 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1736,(R (R Z5415 u22 22) u86 86),Z1736,Z1736⟩,⟨(R u49 Z2514 49),(R Z6808 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),(R (R Z7446 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4917 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1919,(R Z5789 u106 106),Z1919,Z1919⟩,⟨(R u113 Z2743 113),Z6961,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3493,Z7726,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3749,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5120 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2189,(R (R Z6222 u82 82) u116 116),Z2189,Z2189⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z7153 u40 40) u104 104),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4059 u22 22) u76 76) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1501 26),(R (R Z5364 u22 22) u86 86),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2344 u110 110),(R (R Z6651 u40 40) u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3194,(R Z7282 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z618,Z4722,Z618,Z618⟩,⟨Z1788,(R Z5656 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2540 113),(R (R Z6844 u68 68) u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3300 127),Z7587,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1957,(R Z5819 u106 106),Z1957,Z1957⟩,⟨Z2787,(R (R (R Z7018 u40 40) u104 104) u110 110),Z2787,Z2787⟩,⟨Z3543,Z7757,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3795,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u26 Z1293 26),Z5156,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2237,Z6428,Z2237,Z2237⟩,⟨(R u127 Z3056 127),(R Z7169 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z406,(R (R Z4266 u22 22) u86 86),Z406,Z406⟩,⟨(R Z1550 u86 86),(R (R Z5381 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2363,(R (R (R Z6724 u40 40) u68 68) u104 104),Z2363,Z2363⟩,⟨Z3225,(R (R (R Z7346 u40 40) u83 83) u104 104),Z3225,Z3225⟩⟩,⟨⟨Z671,(R (R Z4786 u22 22) u86 86),Z671,Z671⟩,⟨Z1821,(R Z5732 u106 106),Z1821,Z1821⟩,⟨Z2594,(R Z6876 u68 68),Z2594,Z2594⟩,⟨Z3357,Z7622,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z788 79),(R Z5007 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2019,(R Z5852 u106 106),Z2019,Z2019⟩,⟨(R u127 Z2840 127),(R Z7040 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3615,(R (R Z7780 u40 40) u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R (R (R (R Z7827 u40 40) u104 104) u110 110) u116 116),(R u1 Z18 1)⟩,⟨(R Z1045 u22 22),(R (R Z5040 u76 76) u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2131 u106 106),(R (R Z6019 u68 68) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2927 49),Z7077,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z247,Z3847,Z247,Z247⟩,⟨(R u92 Z1370 92),Z5189,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2258,Z6571,Z2258,Z2258⟩,⟨Z3109,(R Z7238 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u26 Z478 26),Z4470,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2467,(R (R Z6754 u68 68) u82 82),Z2467,Z2467⟩,⟨(R u127 Z3255 127),(R (R (R Z7382 u40 40) u83 83) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z720 u110 110),Z4878,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1886,(R Z5768 u106 106),Z1886,Z1886⟩,⟨Z2700,(R Z6912 u82 82),Z2700,Z2700⟩,⟨Z3452,(R Z7708 u110 110),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R Z7847 u116 116),Z35⟩,⟨(R u88 Z1158 88),(R (R Z5077 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2149,Z6150,Z2149,Z2149⟩,⟨Z2966,(R (R Z7130 u40 40) u104 104),Z2966,Z2966⟩⟩,⟨⟨Z291,Z3878,Z291,Z291⟩,⟨Z1479,(R (R Z5348 u22 22) u86 86),Z1479,Z1479⟩,⟨Z2295,(R (R Z6635 u40 40) u104 104),Z2295,Z2295⟩,⟨(R u127 Z3154 127),(R Z7260 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4646,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1754,(R Z5489 u106 106),Z1754,Z1754⟩,⟨(R u49 Z2524 49),(R Z6816 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),(R (R Z7461 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1924,(R Z5799 u106 106),Z1924,Z1924⟩,⟨Z2753,(R Z6968 u116 116),Z2753,Z2753⟩,⟨Z3500,Z7736,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u26 Z1238 26),(R Z5141 u106 106),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2211,(R Z6292 u83 83),Z2211,Z2211⟩,⟨(R u63 Z3019 63),(R (R Z7157 u40 40) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4114 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1507 26),(R (R Z5369 u22 22) u86 86),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2351,(R Z6660 u110 110),Z2351,Z2351⟩,⟨Z3198,(R (R Z7289 u82 82) u110 110),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z630 15),(R Z4739 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1798,(R Z5688 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2544 49),(R Z6851 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3319,Z7595,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z759 15),(R Z4985 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5832,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2796,Z7022,Z2796,Z2796⟩,⟨Z3569,Z7761,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z194,Z3810,Z194,Z194⟩,⟨(R u26 Z1297 26),Z5161,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2242,Z6444,Z2242,Z2242⟩,⟨(R u127 Z3063 127),(R (R Z7173 u82 82) u83 83),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4276 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5385 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2367,(R (R Z6731 u68 68) u82 82),Z2367,Z2367⟩,⟨(R Z3229 u110 110),(R Z7352 u83 83),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z689,(R (R Z4791 u22 22) u86 86),Z689,Z689⟩,⟨Z1828,(R Z5736 u106 106),Z1828,Z1828⟩,⟨(R u49 Z2609 49),(R (R Z6882 u68 68) u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3375,(R Z7630 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z810 u76 76),(R Z5012 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z2027 u104 104),Z5860,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2849 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3619,(R (R Z7798 u40 40) u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R (R (R Z7831 u40 40) u104 104) u116 116),(R u65 Z22 65)⟩,⟨Z1064,(R Z5045 u76 76),Z1064,Z1064⟩,⟨Z2137,Z6064,Z2137,Z2137⟩,⟨Z2935,(R (R Z7100 u40 40) u104 104),Z2935,Z2935⟩⟩,⟨⟨Z262,Z3859,Z262,Z262⟩,⟨(R u92 Z1427 92),(R (R Z5316 u22 22) u86 86),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2262,(R Z6588 u110 110),Z2262,Z2262⟩,⟨(R Z3118 u116 116),(R (R Z7244 u82 82) u110 110),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4526 u106 106),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5406 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2478 u40 40),(R (R (R Z6761 u68 68) u82 82) u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3259 127),(R (R Z7393 u83 83) u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4894,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1896,(R Z5772 u106 106),Z1896,Z1896⟩,⟨(R u49 Z2707 49),(R Z6916 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3460,(R (R (R Z7715 u40 40) u104 104) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3726,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1181 u83 83),(R (R (R Z5081 u22 22) u86 86) u106 106),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2153,(R Z6190 u82 82),Z2153,Z2153⟩,⟨(R u26 Z2981 26),(R Z7134 u116 116),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z298 u86 86),Z3883,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1491,(R (R Z5353 u22 22) u86 86),Z1491,Z1491⟩,⟨Z2316,(R (R (R Z6640 u40 40) u104 104) u110 110),Z2316,Z2316⟩,⟨(R u127 Z3165 127),(R Z7270 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4662 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1761,Z5607,Z1761,Z1761⟩,⟨(R u113 Z2529 113),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4943 u22 22) u76 76) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1932,Z5805,Z1932,Z1932⟩,⟨Z2774,Z6991,Z2774,Z2774⟩,⟨Z3517,(R (R Z7749 u40 40) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1273,Z5145,Z1273,Z1273⟩,⟨Z2218,(R (R Z6324 u40 40) u104 104),Z2218,Z2218⟩,⟨(R u63 Z3030 63),Z7161,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z353,Z4142,Z353,Z353⟩,⟨Z1516,(R (R Z5373 u22 22) u86 86),Z1516,Z1516⟩,⟨Z2355,(R (R Z6690 u110 110) u116 116),Z2355,Z2355⟩,⟨Z3208,(R (R (R Z7300 u40 40) u83 83) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z646 79),(R Z4746 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1808,(R Z5710 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2548 49),(R (R (R (R Z6865 u40 40) u68 68) u104 104) u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3326,(R (R Z7605 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4995 u76 76) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5842 u106 106),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R Z2804 u86 86),Z7029,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3579,(R Z7766 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3816,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1307 26),Z5167,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2246,(R (R Z6507 u40 40) u104 104),Z2246,Z2246⟩,⟨Z3079,(R (R Z7186 u82 82) u83 83),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4282 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5389 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2372,(R Z6737 u68 68),Z2372,Z2372⟩,⟨(R u63 Z3237 63),(R Z7357 u83 83),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z693,(R (R Z4796 u22 22) u86 86),Z693,Z693⟩,⟨Z1838,Z5742,Z1838,Z1838⟩,⟨(R (R Z2645 u83 83) u116 116),Z6890,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3394,Z7689,Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5018 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2095,Z5866,Z2095,Z2095⟩,⟨Z2859,(R Z7051 u82 82),Z2859,Z2859⟩,⟨Z3635,(R (R Z7802 u40 40) u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3688,Z7836,(R u65 Z26 65)⟩,⟨(R Z1072 u86 86),(R Z5052 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2141,Z6080,Z2141,Z2141⟩,⟨(R u113 Z2947 113),Z7106,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3864,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1447,(R (R Z5324 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2274,(R (R Z6604 u40 40) u104 104),Z2274,Z2274⟩,⟨(R u63 Z3128 63),(R Z7251 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,Z4550,Z512,Z512⟩,⟨Z1712,(R (R Z5411 u22 22) u86 86),Z1712,Z1712⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6783 u68 68),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3264,(R (R Z7416 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z731 15),(R Z4911 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1901,Z5779,Z1901,Z1901⟩,⟨(R u113 Z2732 113),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3467,Z7722,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1216 88),(R (R Z5085 u22 22) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2157,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2157,Z2157⟩,⟨Z3002,Z7140,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z3911 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1496,(R (R Z5360 u22 22) u86 86),Z1496,Z1496⟩,⟨Z2340,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2340,Z2340⟩,⟨Z3182,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R Z588 u28 28),Z4694,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1770,(R Z5633 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2534 113),(R Z6839 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3296 127),(R (R Z7581 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1942,Z5812,Z1942,Z1942⟩,⟨(R Z2778 u22 22),(R Z6998 u116 116),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3525,(R (R Z7753 u40 40) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z152,Z3773,Z152,Z152⟩,⟨(R Z1283 u90 90),Z5152,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2225,Z6415,Z2225,Z2225⟩,⟨(R u127 Z3045 127),Z7165,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4182,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1536,(R (R Z5377 u22 22) u86 86),Z1536,Z1536⟩,⟨Z2359,(R (R Z6714 u68 68) u82 82),Z2359,Z2359⟩,⟨Z3216,(R (R (R Z7325 u40 40) u83 83) u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z657 79),Z4757,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1815,(R Z5718 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2572 113),(R Z6869 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3341,(R (R (R Z7614 u40 40) u104 104) u110 110),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z767 15),(R Z5002 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2001 u40 40),(R Z5846 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2815 63),(R Z7034 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3595,(R (R Z7776 u40 40) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3827,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u26 Z1312 26) u28 28),(R Z5174 u106 106),(R (R u26 Z1312 26) u28 28),(R (R u26 Z1312 26) u28 28)⟩,⟨Z2250,(R (R Z6542 u40 40) u104 104),Z2250,Z2250⟩,⟨(R Z3093 u28 28),(R Z7201 u82 82),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4298 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z5394 u22 22) u86 86),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6742 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7369 u83 83),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z703,(R Z4842 u106 106),Z703,Z703⟩,⟨(R (R Z1866 u68 68) u104 104),Z5749,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2659,Z6896,Z2659,Z2659⟩,⟨Z3418,(R Z7693 u110 110),Z3418,Z3418⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5024 u76 76),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2105,(R Z5972 u68 68),Z2105,Z2105⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7058 u83 83),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3642,(R (R (R Z7819 u40 40) u104 104) u110 110),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31351 ok31351)
